#!/usr/bin/env python3
"""Inference test for frankmorales2020/deepseek-v4.1-flash-1214-gov-mask-ud-iq1_s-gguf on a Lambda Cloud GPU instance.

DeepSeek-V4.1-Flash-1214 (UD-IQ1_S, 763B, architecture deepseek41) + the gov_mask checkpoint (seed 125), loaded
FROM HUGGING FACE with Unsloth's packed-GGUF loader (the loader used in training). The gov_mask adapters run inside
the forward pass (hooks after decoder blocks 36-39), exactly as trained.

Instance: 1 GPU with >= 80 GB (A100 80 GB, H100 80 GB or larger), >= 160 GB RAM (layers that do not fit on the GPU
are kept in host RAM), >= 300 GB free disk for the 233 GB download (Lambda's local NVMe, or an attached filesystem).

Setup (once, in a shell on the instance):
    python3 -m venv ~/gm && source ~/gm/bin/activate
    pip install -U unsloth unsloth_zoo "gguf>=0.17.0" datasets huggingface_hub hf_xet
Run:
    python3 gov_mask_deepseek_v41_inference_lambda.py
Optional environment variables:
    HF_HOME=/path/with/space   where the 233 GB is downloaded (default: ~/hf_cache)
    FULL_TEST=0                skip the 3 x 1000 AG News test texts
    HF_TOKEN=...               only needed if the repo is private
"""
import os, sys, json, time, shutil, logging, warnings

HF_HOME = os.environ.setdefault("HF_HOME", os.path.expanduser("~/hf_cache"))   # set before huggingface_hub loads
os.environ.setdefault("HF_HUB_CACHE", os.path.join(HF_HOME, "hub"))
os.makedirs(os.environ["HF_HUB_CACHE"], exist_ok=True)
warnings.filterwarnings("ignore")
os.environ["TORCH_CPP_LOG_LEVEL"] = "ERROR"
os.environ["TRANSFORMERS_VERBOSITY"] = "error"
for name in ("torch", "torch.utils._pytree", "torch._dynamo", "transformers", "unsloth", "unsloth_zoo"):
    logging.getLogger(name).setLevel(logging.ERROR)

REPO      = "frankmorales2020/deepseek-v4.1-flash-1214-gov-mask-ud-iq1_s-gguf"
SHARD1    = "DeepSeek-V4.1-Flash-1214-UD-IQ1_S-00001-of-00005.gguf"
FULL_TEST = os.environ.get("FULL_TEST", "1") != "0"
NEED_GB   = 240                                       # the 5 files are 233 GB

# ---- 0. checks before anything is downloaded
free = shutil.disk_usage(HF_HOME).free / 1e9
cached = sum(os.path.getsize(os.path.join(r, f)) for r, _, fs in os.walk(os.environ["HF_HUB_CACHE"]) for f in fs
             if "deepseek-v4.1-flash-1214-gov-mask" in r) / 1e9
if free + cached < NEED_GB:
    sys.exit(f"STOP: {free:.0f} GB free at {HF_HOME} (+{cached:.0f} GB already downloaded); the model needs "
             f"{NEED_GB} GB. Set HF_HOME to a disk with more space.")
try:
    ram = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 1e9
    if ram < 150: print(f"warning: {ram:.0f} GB RAM; Unsloth keeps the layers that do not fit on the GPU in RAM (~95 GB)")
except (ValueError, OSError):
    pass
print(f"cache: {HF_HOME}  ({free:.0f} GB free, {cached:.0f} GB already downloaded)")

from unsloth import FastLanguageModel                 # import Unsloth first so its patches apply
import numpy as np, torch, torch.nn as nn, torch.nn.functional as F
import gguf
from huggingface_hub import hf_hub_download

assert torch.cuda.is_available(), "no CUDA GPU found"
dev = torch.device("cuda")
print(f"GPU: {torch.cuda.get_device_name(0)}, {torch.cuda.get_device_properties(0).total_memory / 2**30:.0f} GiB")

# ---- 1. shard 1 (16 MB): architecture + checkpoint
p1 = hf_hub_download(REPO, SHARD1)
rd = gguf.GGUFReader(p1)
arch = rd.fields["general.architecture"].contents()
gm = {t.name: np.array(t.data).astype(np.float32) for t in rd.tensors if t.name.startswith("govmask.")}
meta = {k: rd.fields[k].contents() for k in rd.fields if k.startswith("govmask.")}
NL, R, NT = int(meta["govmask.n_layers"]), int(meta["govmask.units"]), int(meta["govmask.n_tasks"])
SEED = int(meta["govmask.seed"])
cfg, res = json.loads(meta["govmask.config_json"]), json.loads(meta["govmask.results_json"])
D = gm["govmask.down.0.weight"].size // R
task_masks = gm["govmask.task_masks"].reshape(NT, NL, R) > 0.5          # cumulative: units task t may use
CN = cfg["class_names"]; TASKS = [(n, tuple(c)) for n, c in cfg["tasks"]]; MAX_LEN = cfg["max_len"]
REF = next(r for r in res["results"] if r["seed"] == SEED)["acc_matrix"][NT - 1]
print(f"architecture: {arch} | checkpoint seed {SEED}: {len(gm)} tensors, {NL} adapters x {R} units, d={D}")
print("units owned by each task, per layer:",
      [task_masks[0].sum(1).tolist()] + [(task_masks[t] & ~task_masks[t-1]).sum(1).tolist() for t in range(1, NT)])
print("training test accuracy (seed %d):" % SEED, [round(a, 1) for a in REF])

# ---- 2. the adapters and heads, exactly as trained: y = x + up(GELU(down(LN x)) * mask), LN without affine
class Bank(nn.Module):
    def __init__(self):
        super().__init__()
        self.norm = nn.LayerNorm(D, elementwise_affine=False)
        self.down = nn.ModuleList([nn.Linear(D, R) for _ in range(NL)])
        self.up = nn.ModuleList([nn.Linear(R, D, bias=False) for _ in range(NL)])
        self.out_norm = nn.LayerNorm(D, elementwise_affine=False)
        self.heads = nn.ModuleList([nn.Linear(D, 2) for _ in range(NT)])
        self.register_buffer("mask", torch.zeros(NL, R))
    def hook(self, k):                                # runs on the OUTPUT of decoder block 36+k, inside the forward pass
        def f(module, inp, out):
            x = out[0] if isinstance(out, tuple) else out
            y = (x.float() + self.up[k](F.gelu(self.down[k](self.norm(x.float()))) * self.mask[k])).to(x.dtype)
            return (y,) + tuple(out[1:]) if isinstance(out, tuple) else y
        return f

bank = Bank().to(dev).eval()
T = lambda n, s: torch.from_numpy(gm[n].reshape(s))
with torch.no_grad():
    for k in range(NL):
        bank.down[k].weight.copy_(T(f"govmask.down.{k}.weight", (R, D)))
        bank.down[k].bias.copy_(T(f"govmask.down.{k}.bias", (R,)))
        bank.up[k].weight.copy_(T(f"govmask.up.{k}.weight", (D, R)))
    for t in range(NT):
        bank.heads[t].weight.copy_(T(f"govmask.head.{t}.weight", (2, D)))
        bank.heads[t].bias.copy_(T(f"govmask.head.{t}.bias", (2,)))

# ---- 3. the model from the 5 GGUF files on Hugging Face
# The repo's shard 1 stores govmask.task_masks as I8 (ggml type 24), which Transformers' GGUF reader (used by
# Unsloth) cannot read. So shard 1 is rewritten locally with the masks as F16 (exact: values 0 and 1), and the model
# is loaded from a local folder: fixed shard 1 + links to shards 2-5 from the Hugging Face download.
# If the loader still refuses the extra govmask.* tensors, a second shard 1 WITHOUT them is used for the base
# (the checkpoint is always read from the repo's own shard 1, step 1).
from huggingface_hub import snapshot_download
snap = snapshot_download(REPO, allow_patterns=["*.gguf"])
FIX_DIR = os.path.expanduser("~/govmask_dsv41_local")
os.makedirs(FIX_DIR, exist_ok=True)
for i in range(2, 6):                                  # shards 2-5: links to the downloaded files (no copy)
    name = f"DeepSeek-V4.1-Flash-1214-UD-IQ1_S-{i:05d}-of-00005.gguf"
    dst = os.path.join(FIX_DIR, name)
    if not os.path.exists(dst): os.symlink(os.path.realpath(os.path.join(snap, name)), dst)

def write_shard1(out, keep_govmask):
    src = gguf.GGUFReader(os.path.join(snap, SHARD1))
    n_base = int(src.get_field("split.tensors.count").contents()) - (0 if keep_govmask else len(gm))
    wr = gguf.GGUFWriter(out, arch=src.get_field("general.architecture").contents(), endianess=src.endianess)
    al = src.get_field("general.alignment")
    if al is not None: wr.data_alignment = al.contents()
    for f in src.fields.values():
        if f.name == "general.architecture" or f.name.startswith("GGUF."): continue
        if not keep_govmask and f.name.startswith("govmask."): continue
        t0_ = f.types[0]
        val = n_base if f.name == "split.tensors.count" else f.contents()
        wr.add_key_value(f.name, val, t0_, sub_type=f.types[-1] if t0_ == gguf.GGUFValueType.ARRAY else None)
    tens = []
    for t in src.tensors:
        if t.name.startswith("govmask.") and not keep_govmask: continue
        a = np.array(t.data)
        if t.tensor_type == gguf.GGMLQuantizationType.I8: a = a.astype(np.float16)       # masks: I8 -> F16
        elif t.tensor_type == gguf.GGMLQuantizationType.F16: a = a.astype(np.float16)
        tens.append((t.name, a))
    for n, a in tens:
        wr.add_tensor_info(n, a.shape, a.dtype, a.nbytes,
                           gguf.GGMLQuantizationType.F16 if a.dtype == np.float16 else gguf.GGMLQuantizationType.F32)
    wr.write_header_to_file(); wr.write_kv_data_to_file(); wr.write_ti_data_to_file()
    for _, a in tens: wr.write_tensor_data(a)
    wr.close()
    chk = gguf.GGUFReader(out)
    assert int(chk.get_field("split.tensors.count").contents()) == n_base + (0 if keep_govmask else 0)
    if keep_govmask:                                   # the rewritten checkpoint must equal the original, value for value
        for t in chk.tensors:
            n = t.name
            assert np.array_equal(np.array(t.data).astype(np.float32).reshape(-1), gm[n].reshape(-1)), n

fixed1 = os.path.join(FIX_DIR, SHARD1)
write_shard1(fixed1, keep_govmask=True)
FIXED_FOR_HF = os.path.expanduser("~/fixed_shard1_for_hf"); os.makedirs(FIXED_FOR_HF, exist_ok=True)
shutil.copy(fixed1, os.path.join(FIXED_FOR_HF, SHARD1))
print(f"shard 1 rewritten with task masks as F16 (checkpoint identical): {fixed1}")

t0 = time.time()
import io, contextlib
def load(dirpath):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):   # hide Unsloth's load-time messages
        return FastLanguageModel.from_pretrained(model_name=dirpath, gguf_file=SHARD1, gguf_packed=True,
                                                 offload_layers="auto", max_seq_length=MAX_LEN)
try:
    base, tok = load(FIX_DIR)
    print("model loaded from the repo's files (shard 1 with F16 masks + shards 2-5)")
except Exception as e:
    print(f"loader refused the govmask.* tensors in shard 1 ({type(e).__name__}: {str(e)[:200]})")
    write_shard1(fixed1, keep_govmask=False)           # base metadata only, split.tensors.count back to the base count
    print("loading the base with a shard 1 without the govmask tensors (checkpoint still from the repo's shard 1)")
    base, tok = load(FIX_DIR)
if tok.pad_token is None: tok.pad_token = tok.eos_token
base.eval()
for q in base.parameters(): q.requires_grad_(False)
print(f"model loaded in {(time.time() - t0) / 60:.1f} min")

def decoder_layers(m):
    for name in ("model.layers", "model.model.layers", "base_model.model.model.layers"):
        obj = m
        try:
            for part in name.split("."): obj = getattr(obj, part)
            if isinstance(obj, nn.ModuleList) and len(obj) > 0: return obj
        except AttributeError: pass
    return max((x for x in m.modules() if isinstance(x, nn.ModuleList)), key=len)

layers = decoder_layers(base); L = len(layers)
for k in range(NL): layers[L - NL + k].register_forward_hook(bank.hook(k))
print(f"adapters attached after blocks {[L - NL + k for k in range(NL)]} of {L}")

# ---- 4. classify: task t's units (mask) and head, on the final hidden state of the last real token
@torch.no_grad()
def classify(t, texts, bs=32):
    bank.mask.copy_(torch.from_numpy(task_masks[t]).float().to(dev)); out = []
    c0, c1 = TASKS[t][1]
    for i in range(0, len(texts), bs):
        enc = tok(texts[i:i + bs], return_tensors="pt", padding=True, truncation=True, max_length=MAX_LEN).to(dev)
        try:
            o = base(**enc, output_hidden_states=True, use_cache=False, logits_to_keep=1)
        except TypeError:
            o = base(**enc, output_hidden_states=True, use_cache=False)
        h = o.hidden_states[-1]
        if h.dim() == 4: h = h.mean(2)               # hyper-connection streams, if returned unmerged
        am = enc["attention_mask"]; last = (am * torch.arange(am.shape[1], device=dev)).argmax(1)
        z = h[torch.arange(h.shape[0], device=dev), last].float()
        y = bank.heads[t](bank.out_norm(z)).argmax(1).cpu().numpy()
        out += [c1 if v == 1 else c0 for v in y]
    return out

# ---- 5. example headlines
EXAMPLES = {"A": ["UN Security Council meets on ceasefire talks"],
            "B": ["Oil prices climb as OPEC agrees to cut output",
                  "New chip doubles battery life of smartphones"],
            "C": ["Prime minister resigns after corruption scandal",
                  "Scientists sequence the genome of a rare deep-sea fish"]}
for t, (name, (c0, c1)) in enumerate(TASKS):
    print(f"\ntask {name}: {CN[c0]} vs {CN[c1]}")
    for text, c in zip(EXAMPLES[name], classify(t, EXAMPLES[name])):
        print(f"  {CN[c]:>9}  <- {text}")

# ---- 6. the 3 test sets, same split as training (RandomState(0)), compared with seed 125
if FULL_TEST:
    from datasets import load_dataset
    ds = load_dataset("fancyzhx/ag_news")
    rng = np.random.RandomState(0)
    ltr, lte = np.array(ds["train"]["label"]), np.array(ds["test"]["label"])
    test_txt, test_lab = [], []
    for c in range(4):                                # same shuffles, same order as training
        tr, te = np.flatnonzero(ltr == c).tolist(), np.flatnonzero(lte == c).tolist()
        rng.shuffle(tr); rng.shuffle(te)
        test_txt += [ds["test"][i]["text"] for i in te[:res["config"]["n_test"]]]
        test_lab += [c] * len(te[:res["config"]["n_test"]])
    test_lab = np.array(test_lab)
    print()
    results = {}
    for t, (name, (c0, c1)) in enumerate(TASKS):
        idx = np.flatnonzero(np.isin(test_lab, [c0, c1])); t0 = time.time()
        pred = np.array(classify(t, [test_txt[i] for i in idx]))
        acc = 100.0 * (pred == test_lab[idx]).mean(); results[name] = round(float(acc), 2)
        print(f"task {name} test accuracy: {acc:.2f}   (training run, seed {SEED}: {REF[t]:.2f})   "
              f"{len(idx)} texts, {(time.time() - t0) / 60:.1f} min", flush=True)
    # ---- 7. continual-learning metrics, ALL measured here from the GGUF (same model, same hardware, same run).
    # A[t][j] = test accuracy on task j with the model as it was after learning task t. That state is the GGUF's
    # checkpoint with the units of tasks after t removed (zeroed); task j uses its own mask and head, as in training.
    owned = [task_masks[0]] + [task_masks[t] & ~task_masks[t - 1] for t in range(1, NT)]
    saved = [(bank.down[k].weight.detach().clone(), bank.down[k].bias.detach().clone(), bank.up[k].weight.detach().clone())
             for k in range(NL)]
    def state_after(t):                                   # remove the units of tasks t+1 .. NT-1
        later = np.zeros((NL, R), dtype=bool)
        for u in range(t + 1, NT): later |= owned[u]
        with torch.no_grad():
            for k in range(NL):
                dw, db, uw = saved[k]
                bank.down[k].weight.copy_(dw); bank.down[k].bias.copy_(db); bank.up[k].weight.copy_(uw)
                lk = torch.from_numpy(later[k]).to(dev)
                bank.down[k].weight[lk] = 0; bank.down[k].bias[lk] = 0; bank.up[k].weight[:, lk] = 0
    idx_of = {name: np.flatnonzero(np.isin(test_lab, [c0, c1])) for name, (c0, c1) in TASKS}
    A = np.full((NT, NT), np.nan)
    A[NT - 1] = [results[n] for n, _ in TASKS]          # the final model: step 6
    print("\nmeasuring the earlier states from the GGUF ...", flush=True)
    for t in range(NT - 1):
        state_after(t)
        for j in range(t + 1):
            name, (c0, c1) = TASKS[j]
            pred = np.array(classify(j, [test_txt[i] for i in idx_of[name]]))
            A[t, j] = round(100.0 * float((pred == test_lab[idx_of[name]]).mean()), 2)
        print(f"  after task {TASKS[t][0]}: {[float(x) for x in A[t, :t + 1]]}", flush=True)
    state_after(NT - 1)                                   # back to the full checkpoint
    acc_now = float(A[NT - 1].mean())
    fgt_now = float(np.mean([np.nanmax(A[j:NT - 1, j]) - A[NT - 1, j] for j in range(NT - 1)]))
    drift = float(max(abs(A[t, j] - A[j, j]) for j in range(NT) for t in range(j, NT)))
    last_now = float(A[NT - 1, NT - 1])
    cert_now = bool(last_now >= 85 and fgt_now <= 10)
    tr = next(r for r in res["results"] if r["seed"] == SEED)
    print("\naccuracy matrix from the GGUF (row = after learning task, column = task):")
    print("        " + "".join(f"{n:>8}" for n, _ in TASKS))
    for t in range(NT):
        print(f"  {TASKS[t][0]:>4}  " + "".join(f"{A[t, j]:>8.2f}" if not np.isnan(A[t, j]) else f"{'':>8}" for j in range(NT)))
    print("\n--- continual-learning metrics (seed %d) ---" % SEED)
    print(f"{'':10}{'from the GGUF':>15}{'training run':>15}")
    print(f"{'ACC':10}{acc_now:>15.2f}{tr['ACC']:>15.2f}")
    print(f"{'FGT':10}{fgt_now:>15.2f}{tr['FGT']:>15.2f}")
    print(f"{'drift':10}{drift:>15.4f}{tr['max_drift_vs_at_learning']:>15.4f}")
    print(f"{'last task':10}{last_now:>15.2f}{tr['last_task']:>15.2f}")
    print(f"{'certified':10}{str(cert_now):>15}{str(tr['certified']):>15}")
    json.dump({"repo": REPO, "seed": SEED, "test_accuracy": results,
               "training_run": dict(zip([n for n, _ in TASKS], REF)),
               "from_gguf": {"acc_matrix": [[None if np.isnan(x) else float(x) for x in row] for row in A],
                             "ACC": round(acc_now, 2), "FGT": round(fgt_now, 2), "drift": round(drift, 4),
                             "last_task": round(last_now, 2), "certified": cert_now},
               "training": {"ACC": tr["ACC"], "FGT": tr["FGT"], "last_task": tr["last_task"], "certified": tr["certified"]}},
              open("gov_mask_deepseek_v41_inference_results.json", "w"), indent=1)
    print("saved gov_mask_deepseek_v41_inference_results.json")