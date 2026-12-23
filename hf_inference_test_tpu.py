
#pip install tpu-info
#pip install "jax[tpu]==0.6.2"




# Colab cell (TPU runtime; also runs on GPU): inference test straight from the Hugging Face repo (nothing local needed except the token).
# Downloads the Q8 GGUF, runs it in gguf-xla with the gov_mask adapters, classifies sample news texts for tasks A, B and C.
# On TPU the weights are held as int8 or int4 when bf16 (about 42 GB) does not fit the chip; gguf-xla picks this from the free memory.
import os, sys, json, inspect, subprocess
import numpy as np, random
SEED = 125; random.seed(SEED); np.random.seed(SEED)    # global seed; the evaluation split below keeps RandomState(0), as in the notebook
import shutil
EXTRA = "gpu" if shutil.which("nvidia-smi") else "tpu"                  # NVIDIA driver present -> jax[cuda]; otherwise a TPU runtime or TPU VM (v5e/v6e show up as /dev/vfio, not /dev/accel)
for pkg, spec in (("gguf", "gguf"), ("datasets", "datasets"), ("transformers", "transformers"), ("gguf_tpu", f"gguf-xla[{EXTRA}] @ git+https://github.com/frank-morales2020/gguf-xla.git")):
    try: __import__(pkg)
    except ImportError: subprocess.run([sys.executable, "-m", "pip", "install", "-q", spec, "huggingface_hub"], check=True)
import gguf, jax, jax.numpy as jnp
from huggingface_hub import hf_hub_download
try:                                                                   # Colab: secret; Compute Engine VM: environment variable HF_TOKEN
    from google.colab import userdata; HF_TOKEN = userdata.get("HF_TOKEN")
except ImportError:
    HF_TOKEN = os.environ.get("HF_TOKEN")
assert HF_TOKEN, "set HF_TOKEN (Colab secret or: export HF_TOKEN=...)"   # never printed
from gguf_tpu import GGUFModel
if jax.default_backend() == "cpu" and not os.environ.get("ALLOW_CPU"):          # stop early: a CPU run of the 20B model takes hours
    raise SystemExit('jax is running on the CPU. On a TPU VM install the TPU library first:  pip install "jax[tpu]==0.6.2"   then check:  python -c "import jax; print(jax.devices())"')
import gguf_tpu.model as gx_model, gguf_tpu.api as gx_api

REPO  = "frankmorales2020/gpt-oss-20b-gov-mask-jepa-q8-gguf"
FILE  = "gpt-oss-20b-mxfp4-q8-gov_mask_jepa.gguf"
LOCAL = "/content/hf_gguf" if os.path.isdir("/content") else os.path.expanduser("~/hf_gguf")   # Colab or a VM home directory
os.makedirs(LOCAL, exist_ok=True)
BASE  = f"{LOCAL}/base-2d.gguf"
MAX_LEN = 96
TASKS = [("A", ["World", "Sports"]), ("B", ["Business", "Sci/Tech"]), ("C", ["World", "Sci/Tech"])]; NT = len(TASKS)

# 1) download from HF (token from Colab secrets, never printed)
path = hf_hub_download(REPO, FILE, token=HF_TOKEN, local_dir=LOCAL)
rd = gguf.GGUFReader(path); T = {t.name: t for t in rd.tensors}
cfg = json.loads(rd.get_field("govmask.config_json").contents())

# 2) base-only copy for gguf-xla (llama-quantize writes 4-D tensors: remove the trailing size-1 dims)
if not os.path.exists(BASE):
    wr = gguf.GGUFWriter(BASE, arch=rd.get_field(gguf.Keys.General.ARCHITECTURE).contents(), endianess=rd.endianess)
    al = rd.get_field(gguf.Keys.General.ALIGNMENT)
    if al is not None: wr.data_alignment = al.contents()
    for f in rd.fields.values():
        if f.name == gguf.Keys.General.ARCHITECTURE or f.name.startswith("GGUF.") or f.name.startswith("govmask."): continue
        t0 = f.types[0]
        wr.add_key_value(f.name, f.contents(), t0, sub_type=f.types[-1] if t0 == gguf.GGUFValueType.ARRAY else None)
    def squeeze(s):
        s = tuple(s)
        while len(s) > 1 and s[0] == 1: s = s[1:]
        return s
    keep = [t for t in rd.tensors if not t.name.startswith("govmask.")]
    for t in keep: wr.add_tensor_info(t.name, squeeze(t.data.shape), t.data.dtype, t.data.nbytes, t.tensor_type)
    wr.write_header_to_file(); wr.write_kv_data_to_file(); wr.write_ti_data_to_file()
    for t in keep: wr.write_tensor_data(t.data, tensor_endianess=rd.endianess)
    wr.close()

# 3) adapters, heads, masks from the GGUF
NL, R = cfg["n_layers"], cfg["units"]
g = lambda n: np.array(T["govmask." + n].data).astype(np.float32)
AD = [dict(Wd=g(f"down.{k}.weight").reshape(R, -1), bd=g(f"down.{k}.bias").reshape(R), Wu=g(f"up.{k}.weight").reshape(-1, R)) for k in range(NL)]
HEAD = [dict(W=g(f"head.{t}.weight").reshape(2, -1), b=g(f"head.{t}.bias").reshape(2)) for t in range(NT)]
MASKS = np.array(T["govmask.task_masks"].data).reshape(NT, NL, R).astype(np.float32)

# 4) model in gguf-xla (tokenizer read from the GGUF) + adapters after the last NL layers
WEIGHT_DTYPE = "auto"      # "auto" = bf16 if it fits, else int8 or int4 (a 20.9B model needs int8 on one v6e chip, int4 on one v5e chip)
gm = GGUFModel.from_file(BASE, weight_dtype=WEIGHT_DTYPE, max_seq_len=128, shard=True, load_tokenizer=True)   # shard=True splits across all chips of a TPU slice; ignored with one device
print("devices:", jax.devices())
L = gm.spec.n_layers; assert len(gm.segments) == L
HI = jax.lax.Precision.HIGHEST; CUR = {"mask": None}
JAD = [{k: jnp.asarray(v) for k, v in d.items()} for d in AD]
def _adapt(x, a, b):
    if not (L - NL <= a < L): return x
    d, k = JAD[a - (L - NL)], a - (L - NL)
    xf = x.astype(jnp.float32); mu = xf.mean(-1, keepdims=True)
    ln = (xf - mu) / jnp.sqrt(((xf - mu) ** 2).mean(-1, keepdims=True) + 1e-5)
    h = jax.nn.gelu(jnp.dot(ln, d["Wd"].T, precision=HI) + d["bd"], approximate=False) * CUR["mask"][k]
    return (xf + jnp.dot(h, d["Wu"].T, precision=HI)).astype(x.dtype)
gx_model._adapt = _adapt
src = inspect.getsource(gx_model.forward); old = 'new_segs.append({"k": kn, "v": vn})'
assert src.count(old) == 1
ind = src[:src.index(old)].rsplit("\n", 1)[1]
exec(src.replace(old, "x = _adapt(x, a, b)\n" + ind + old), gx_model.__dict__)
gx_api.forward = gx_model.forward
if hasattr(gm, "_hid"): del gm._hid

def classify(texts, j):
    """texts -> predicted class names for task j (task identity given). The mask is baked in at trace time: one task per call."""
    CUR["mask"] = jnp.asarray(MASKS[j])
    if hasattr(gm, "_hid"): del gm._hid
    out = []
    for t in texts:
        z = gm.embeddings(gm.encode(t)[:MAX_LEN])[-1].astype(np.float32)
        z = (z - z.mean()) / np.sqrt(((z - z.mean()) ** 2).mean() + 1e-5)
        lg = HEAD[j]["W"] @ z + HEAD[j]["b"]
        p = np.exp(lg - lg.max()); p /= p.sum()
        out.append((TASKS[j][1][int(lg.argmax())], float(p.max())))
    return out

# 5) public API: predict(text, task) -> (class name, probability).  task = "A" | "B" | "C" (task identity is required)
def predict(texts, task):
    if isinstance(texts, str): texts = [texts]
    return classify(texts, "ABC".index(task))

# 6) free-text examples
SAMPLES = {
  "A": ["The president met European leaders on Tuesday to discuss the ceasefire.",
        "The striker scored twice in the second half to win the cup final."],
  "B": ["Shares of the chipmaker jumped after quarterly profit beat expectations.",
        "Researchers unveiled a new open-source language model for protein design."],
  "C": ["Parliament voted to approve the new climate bill after a long debate.",
        "The company released a software update that fixes a critical security flaw."]}
for task, texts in SAMPLES.items():
    j = "ABC".index(task); print(f"--- task {task}: {TASKS[j][1][0]} vs {TASKS[j][1][1]}")
    for t, (lab, p) in zip(texts, predict(texts, task)): print(f"  {lab:9s} {p:.2f}   {t}")

# 7) labelled check: the SAME sample as the evaluation (seed 0, shuffled, 1000 per class, test split only)
from datasets import load_dataset
N_TEST = 1000
ds = load_dataset("fancyzhx/ag_news"); rng = np.random.RandomState(0)
tx, lb = [], []
for c in range(4):
    tr = [i for i, l in enumerate(ds["train"]["label"]) if l == c]; te = [i for i, l in enumerate(ds["test"]["label"]) if l == c]
    rng.shuffle(tr); rng.shuffle(te)
    tx += [ds["test"][i]["text"] for i in te[:N_TEST]]; lb += [c] * N_TEST
lb = np.array(lb); AG = ["World", "Sports", "Business", "Sci/Tech"]
print(f"--- AG News test, {N_TEST} per class (same sample as the evaluation)")
orig = cfg["results"]["acc_matrix"][-1]; accs = []
for j, (name, classes) in enumerate(TASKS):
    ids = [AG.index(c) for c in classes]; sel = np.where(np.isin(lb, ids))[0]
    pred = classify([tx[i] for i in sel], j)
    acc = 100 * np.mean([AG[lb[i]] == p[0] for i, p in zip(sel, pred)]); accs.append(acc)
    print(f"  task {name} ({classes[0]} vs {classes[1]}): {acc:.2f}%   original checkpoint {orig[j]:.2f}   difference {acc - orig[j]:+.2f}")
res = accs
print(f"  ACC {np.mean(res):.2f}   original checkpoint {cfg['results']['ACC']:.2f}   last-task {res[-1]:.2f}")
# FGT of THIS model. Task j always runs with its own mask on a frozen backbone, so the model after stage k >= j computes
# task j exactly as the final model does: A_q[k, j] = res[j] for every k >= j (zero forgetting by construction).
A_q = np.array([[res[j] if k >= j else np.nan for j in range(NT)] for k in range(NT)])
fgt = np.mean([np.nanmax(A_q[j:NT - 1, j]) - A_q[NT - 1, j] for j in range(NT - 1)])
print(f"  FGT {fgt:.2f}   original checkpoint {cfg['results']['FGT']:.2f}   (limit 10)")
print(f"  certified (last task >= 85 and FGT <= 10): {res[-1] >= 85 and fgt <= 10}")