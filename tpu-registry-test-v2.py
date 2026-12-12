"""Test every GGUF model of a Hugging Face user on TPU with gguf_tpu (no llama.cpp).

Colab (TPU runtime, fresh session so no other process holds the TPU):
    !pip install -q transformers sentencepiece huggingface_hub git+https://github.com/frank-morales2020/gguf-tpu.git
    !python tpu_registry_test.py                      # every GGUF repo of frankmorales2020
    !python tpu_registry_test.py --only gov-mask      # repos whose name contains "gov-mask"
    !python tpu_registry_test.py --fresh              # ignore earlier results (resume is the default)

Two machines (Colab v5e for what fits, a bigger TPU for the rest):
    Colab:      python tpu_registry_test.py
                -> also writes tpu_registry_results_todo_bigger_tpu.txt (models that need more TPU memory)
    Cloud VM:   python tpu_registry_test.py --from-file tpu_registry_results_todo_bigger_tpu.txt --out v6e_results
    Merge:      python tpu_registry_test.py --merge tpu_registry_results.json v6e_results.json

For each repo it:
  1. lists the .gguf files (skips mmproj / LoRA adapters / split files) and picks the best quant
     that fits this TPU's memory, using file sizes only (big models are skipped before download);
  2. downloads it, reads general.architecture, skips architectures gguf_tpu does not support yet;
  3. GGUFModel.from_file (weight format picked automatically: bf16 -> int8 -> int4, sharded over
     all chips), then checks: tokenizer, finite logits, greedy generation (chat template when the
     GGUF has one) and tokens/s, embeddings(), hidden_states(), and set_lora() if the repo ships
     LoRA adapters;
  4. deletes the file and writes the row to results (CSV + JSON) right away.

Each model is tested in its own Python process (default), so all TPU memory and host RAM of the
previous model is released when that process exits. The parent process never touches the TPU
(only one process can hold it), so run this with !python in a fresh runtime, not from a notebook
cell that has already loaded a model. --no-isolate tests everything in one process instead.
"""
from __future__ import annotations

import argparse
import csv
import gc
import json
import math
import os
import re
import shutil
import subprocess
import sys
import time
import traceback

import warnings

import numpy as np

warnings.filterwarnings("ignore", message=r".*Transparent hugepages.*")

HF_USER = "frankmorales2020"
# best quality first; a file is used only if its estimated int4 footprint fits the TPU
QUANT_PREFERENCE = ["Q8_0", "Q6_K", "Q5_K_M", "Q4_K_M", "Q4_K_S", "Q4_0", "IQ4_XS",
                    "Q3_K_M", "Q2_K", "BF16", "F16", "F32"]
# for models that will run as int4 anyway (too big for int8): smallest good file first
QUANT_PREFERENCE_INT4 = ["Q4_K_M", "Q4_K_S", "Q4_0", "IQ4_XS", "Q5_K_M", "Q6_K", "Q8_0",
                         "Q3_K_M", "Q2_K", "BF16", "F16", "F32"]
BITS = {"F32": 32, "F16": 16, "BF16": 16, "Q8_0": 8.5, "Q6_K": 6.6, "Q5_K_M": 5.7, "Q5_K_S": 5.5,
        "Q5_0": 5.5, "Q4_K_M": 4.85, "Q4_K_S": 4.6, "Q4_0": 4.5, "IQ4_XS": 4.25,
        "Q3_K_M": 3.9, "Q2_K": 3.0}
PROMPT = "Explain in two sentences what a TPU is."
RAW_PROMPT = "The capital of France is"


# ------------------------------------------------------------------------------ helpers
def hf_token():
    if os.environ.get("HF_TOKEN"):
        return os.environ["HF_TOKEN"]
    try:
        from google.colab import userdata
        return userdata.get("HF_TOKEN")
    except Exception:
        return None


def tpu_memory():
    import jax
    devs = jax.devices()
    try:
        per = (devs[0].memory_stats() or {}).get("bytes_limit")
    except Exception:
        per = None
    return (per * len(devs) if per else None), devs


def run_streamed(cmd, token=None):
    """Run a child process and copy its output (progress bars included) into this process's
    stdout, so it shows in a notebook cell too. Returns the exit code. The HF token is passed in
    the environment: child processes cannot read Colab Secrets themselves."""
    env = dict(os.environ, PYTHONUNBUFFERED="1",
               PYTHONWARNINGS="ignore::UserWarning:jax._src.cloud_tpu_init")
    if token:
        env["HF_TOKEN"] = token
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
    while True:
        chunk = os.read(proc.stdout.fileno(), 4096)
        if not chunk:
            break
        sys.stdout.write(chunk.decode("utf-8", errors="replace"))
        sys.stdout.flush()
    return proc.wait()


def device_label(devs):
    try:
        return f"{devs[0].device_kind} x{len(devs)}"
    except Exception:
        return str(devs)[:40]


def needs_bigger_tpu(r):
    n = (r.get("notes") or "").lower()
    return ("bigger tpu slice" in n or (r.get("status") == "ERROR" and any(
        x in n for x in ("resource_exhausted", "out of memory", "process died", "oom"))))


def write_results(rows, base):
    keys = []
    for r in rows:
        keys += [k for k in r if k not in keys]
    json.dump(rows, open(base + ".json", "w"), indent=1)
    with open(base + ".csv", "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=keys, restval="")
        w.writeheader()
        w.writerows(rows)


def print_summary(rows, base):
    print("=" * 128)
    print(f"{'status':7s}{'repo':52s}{'arch':12s}{'params':>8s}{'dtype':>7s}{'load s':>8s}{'tok/s':>8s}  device")
    for r in rows:
        print(f"{r['status']:7s}{r['repo'][:51]:52s}{r.get('arch', '')[:11]:12s}{r.get('params_B', ''):>8s}"
              f"{r.get('dtype', ''):>7s}{r.get('load_s', ''):>8s}{r.get('tok_s', ''):>8s}  {r.get('device', '')}")
    cnt = {s: sum(r["status"] == s for r in rows) for s in ("PASS", "FAIL", "ERROR", "SKIP")}
    print("=" * 128)
    print("  ".join(f"{k} {v}" for k, v in cnt.items()), f"| results: {base}.csv, {base}.json")
    for r in rows:
        if r["status"] in ("ERROR", "FAIL") or (r["status"] == "SKIP" and "no .gguf" not in r.get("notes", "")):
            print(f"  {r['status']:5s} {r['repo']}: {r.get('notes', '')}")


def merge_results(paths, base):
    """Later files override earlier ones, but a PASS is never replaced by a non-PASS."""
    merged = {}
    for p in paths:
        for r in json.load(open(p)):
            r.setdefault("source", os.path.basename(p))
            old = merged.get(r["repo"])
            if old is None or not (old["status"] == "PASS" and r["status"] != "PASS"):
                merged[r["repo"]] = r
    rows = sorted(merged.values(), key=lambda r: r["repo"].lower())
    write_results(rows, base)
    print_summary(rows, base)
    return rows


def quant_of(name):
    up = name.upper()
    for q in sorted(BITS, key=len, reverse=True):
        if re.search(rf"(^|[-_.]){q}([-_.]|$)", up):
            return q
    return None


def est_params(size_bytes, quant):
    return size_bytes * 8 / BITS.get(quant or "Q8_0", 8.5)


def list_ggufs(api, repo, token):
    files = []
    for f in api.list_repo_tree(repo, recursive=True, token=token):
        p = getattr(f, "path", "")
        if not p.endswith(".gguf"):
            continue
        low = p.lower()
        kind = ("mmproj" if "mmproj" in low else
                "adapter" if ("/adapters/" in low or re.search(r"(^|[-_./])(lora|adapter)s?([-_./]|$)",
                                                                  os.path.basename(low))) else
                "split" if re.search(r"-\d{5}-of-\d{5}", low) else "model")
        files.append({"path": p, "size": getattr(f, "size", 0) or 0, "kind": kind,
                      "quant": quant_of(os.path.basename(p))})
    return files


def choose(files, mem_bytes, free_disk):
    """Best-quality single-file model whose int4 footprint fits the TPU and the disk."""
    models = [f for f in files if f["kind"] == "model"]
    if not models:
        if any(f["kind"] == "split" for f in files):
            return None, "only split GGUF files (merge with llama-gguf-split first)"
        return None, "no model .gguf file (adapters/mmproj only)"

    n_est = max(est_params(f["size"], f["quant"]) for f in models)
    pref = QUANT_PREFERENCE_INT4 if (mem_bytes and n_est > mem_bytes * 0.8) else QUANT_PREFERENCE

    def rank(f):
        q = f["quant"]
        return (pref.index(q) if q in pref else len(pref),
                f["path"].count("/"))                       # prefer base/ over deeper folders
    reasons = []
    for f in sorted(models, key=rank):
        n = est_params(f["size"], f["quant"])
        if mem_bytes and n * 0.6 > mem_bytes * 0.85:
            reasons.append(f"{os.path.basename(f['path'])}: ~{n / 1e9:.0f}B params, needs a bigger TPU slice")
            continue
        if f["size"] > free_disk * 0.9:
            reasons.append(f"{os.path.basename(f['path'])}: {f['size'] / 1e9:.0f} GB > free disk")
            continue
        return f, ""
    return None, "; ".join(reasons[:2]) or "nothing fits"


def _tree_bytes(d):
    n = 0
    for root, _, files in os.walk(d):
        for f in files:
            try:
                n += os.path.getsize(os.path.join(root, f))
            except OSError:
                pass
    return n


class DownloadMonitor:
    """Prints download progress every `every` seconds (plain lines, so it shows anywhere)."""

    def __init__(self, local_dir, total, every=15):
        import threading
        self.d, self.total, self.every = local_dir, total, every
        self.stop_ev = threading.Event()
        self.t = threading.Thread(target=self._run, daemon=True)

    def _run(self):
        t0, last_b, last_t = time.time(), _tree_bytes(self.d), time.time()
        while not self.stop_ev.wait(self.every):
            b, t = _tree_bytes(self.d), time.time()
            rate = (b - last_b) / max(t - last_t, 1e-6) / 1e6
            pct = f" ({100 * b / self.total:.0f}%)" if self.total else ""
            print(f"  download {b / 1e9:6.2f} / {self.total / 1e9:.2f} GB{pct}  {rate:6.1f} MB/s  "
                  f"{t - t0:5.0f}s", flush=True)
            last_b, last_t = b, t

    def __enter__(self):
        self.t.start()
        return self

    def __exit__(self, *exc):
        self.stop_ev.set()
        self.t.join(timeout=2)


def download(repo, filename, local_dir, token, tries=5, size=0):
    """hf_hub_download with progress lines and waits on rate limits (429) / dropped connections."""
    from huggingface_hub import hf_hub_download
    wait = 60
    for k in range(1, tries + 1):
        try:
            with DownloadMonitor(local_dir, size):
                return hf_hub_download(repo, filename, local_dir=local_dir, token=token)
        except Exception as e:                                                # noqa: BLE001
            msg = f"{type(e).__name__}: {e}"
            transient = any(x in msg for x in ("429", "Too Many Requests", "503", "502", "500",
                                                "Timeout", "timed out", "Connection", "reset",
                                                "CAS Client Error", "reconstruction"))
            if not transient or k == tries:
                raise
            print(f"  download problem ({msg[:90]}...); retry {k}/{tries - 1} in {wait}s", flush=True)
            time.sleep(wait)
            wait = min(wait * 2, 600)


def finite(x):
    return bool(np.isfinite(np.asarray(x, np.float32)).all())


def chat_ids(m, text):
    tok = m.tokenizer
    if tok is not None and getattr(tok, "chat_template", None):
        try:
            s = tok.apply_chat_template([{"role": "user", "content": text}], tokenize=False,
                                        add_generation_prompt=True)
            return tok.encode(s, add_special_tokens=False), "chat"
        except Exception:
            pass
    return m.encode(RAW_PROMPT), "raw"


def free_tpu():
    import jax
    gc.collect()
    try:
        jax.clear_caches()
    except Exception:
        pass
    gc.collect()


# ---------------------------------------------------------------------------- one model
def test_repo(api, repo, args, mem, token):
    from gguf_tpu import SUPPORTED_ARCHS, GGUFModel
    row = {"repo": repo.split("/")[-1], "status": "?", "file": "", "arch": "", "params_B": "",
           "dtype": "", "load_s": "", "tok_s": "", "gen_mode": "", "embed": "", "hidden": "",
           "lora": "", "sample": "", "notes": ""}
    path, m = None, None
    try:
        files = list_ggufs(api, repo, token)
        if not files:
            row.update(status="SKIP", notes="no .gguf files in repo")
            return row
        f, why = choose(files, mem, shutil.disk_usage(args.workdir).free)
        if f is None:
            row.update(status="SKIP", notes=why)
            return row
        row["file"] = f["path"]
        print(f"  file {f['path']}  ({f['size'] / 1e9:.2f} GB)", flush=True)
        t0 = time.time()
        path = download(repo, f["path"], os.path.join(args.workdir, row["repo"]), token, size=f["size"])
        dl = time.time() - t0

        import gguf
        r = gguf.GGUFReader(path)
        fa = r.get_field("general.architecture")
        arch = bytes(fa.parts[fa.data[0]]).decode()
        n_params = sum(int(t.n_elements) for t in r.tensors)
        names = {t.name for t in r.tensors}
        has_blocks = r.get_field(f"{arch}.block_count") is not None
        has_embed = "token_embd.weight" in names
        n_tensors = len(r.tensors)
        del r
        row.update(arch=arch, params_B=f"{n_params / 1e9:.2f}")
        if not (has_blocks and has_embed):              # adapter / heads / custom file, not an LLM
            missing = [k for k, ok in ((f"{arch}.block_count", has_blocks),
                                        ("token_embd.weight", has_embed)) if not ok]
            row.update(status="SKIP", notes=f"not a standalone language model ({n_tensors} tensors, "
                                            f"{n_params / 1e6:.1f}M params; no {', '.join(missing)}): "
                                            f"adapter or heads file, needs its backbone")
            return row
        if arch not in SUPPORTED_ARCHS:
            row.update(status="SKIP", notes=f"architecture '{arch}' not supported by gguf_tpu yet")
            return row

        t0 = time.time()
        m = GGUFModel.from_file(path, weight_dtype=args.dtype, max_seq_len=args.ctx,
                                verbose=not args.quiet_load)       # layer-by-layer load progress
        row["load_s"] = f"{time.time() - t0:.0f}"
        row["dtype"] = args.dtype
        try:
            from gguf_tpu import pick_weight_dtype
            row["dtype"] = pick_weight_dtype(path) if args.dtype == "auto" else args.dtype
        except Exception:
            pass
        notes = [f"download {dl:.0f}s"]

        if m.tokenizer is None:
            notes.append("no tokenizer")
            ids, mode = [1, 2, 3, 4, 5, 6, 7, 8], "ids"
        else:
            ids, mode = chat_ids(m, PROMPT)
        row["gen_mode"] = mode

        lg = m.logits(ids[:64])
        if not finite(lg):
            raise RuntimeError("non-finite logits")

        list(m.stream(ids, 4, temperature=0.0, stop_ids=[]))            # compile
        t0 = time.time()
        n = len(list(m.stream(ids, args.speed_tokens, temperature=0.0, stop_ids=[])))
        row["tok_s"] = f"{n / (time.time() - t0):.1f}"
        out = list(m.stream(ids, args.gen, temperature=0.0))
        row["sample"] = (m.decode(out) if m.tokenizer is not None else str(out[:12])).replace("\n", " ")[:90]

        E = m.embeddings(ids[:64])
        row["embed"] = f"{tuple(E.shape)}" + ("" if finite(E) else " NaN")
        if not args.no_hidden:
            H = m.hidden_states(ids[:32])
            row["hidden"] = f"{tuple(H.shape)}" + ("" if finite(H) else " NaN")

        adapters = [x for x in files if x["kind"] == "adapter"]
        if adapters and not args.no_lora:
            a = sorted(adapters, key=lambda x: x["size"])[0]
            ap = download(repo, a["path"], os.path.join(args.workdir, row["repo"]), token, size=a["size"])
            t0 = time.time()
            m.set_lora(ap)
            E2 = m.embeddings(ids[:64])
            m.set_lora(None)
            diff = float(np.abs(np.asarray(E2) - np.asarray(E)).max())
            row["lora"] = f"{os.path.basename(a['path'])} ok ({time.time() - t0:.1f}s, max|dE| {diff:.3g})"
            if not finite(E2):
                raise RuntimeError("non-finite embeddings with LoRA")

        ok = finite(E) and (not row["hidden"] or "NaN" not in row["hidden"])
        row["status"] = "PASS" if ok else "FAIL"
        row["notes"] = "; ".join(notes)
    except Exception as e:                                                    # noqa: BLE001
        row.update(status="ERROR", notes=f"{type(e).__name__}: {str(e)[:220]}")
        if args.verbose:
            traceback.print_exc()
    finally:
        if m is not None:
            del m
        free_tpu()
        if not args.keep_files:
            shutil.rmtree(os.path.join(args.workdir, row["repo"]), ignore_errors=True)
    return row


# --------------------------------------------------------------------------------- main
def main(argv=None):
    if argv is None:
        argv = [] if ("ipykernel" in sys.modules or "IPython" in sys.modules) else sys.argv[1:]
    ap = argparse.ArgumentParser(description="Test all GGUF models of a HF user on TPU with gguf_tpu")
    ap.add_argument("repos", nargs="*", help="repo ids (default: every GGUF repo of --hf-user)")
    ap.add_argument("--hf-user", default=HF_USER)
    ap.add_argument("--only", default="", help="test only repos whose name contains this text")
    ap.add_argument("--from-file", default=None, help="test the repos listed in this file (space or newline separated)")
    ap.add_argument("--todo-out", default=None,
                    help="where to list models that need a bigger TPU (default: <out>_todo_bigger_tpu.txt)")
    ap.add_argument("--merge", nargs="+", default=None, metavar="RESULTS_JSON",
                    help="merge results files from several machines into <out>_merged.{csv,json} and exit")
    ap.add_argument("--dtype", default="auto", choices=["auto", "bf16", "int8", "int4"])
    ap.add_argument("--ctx", type=int, default=1024)
    ap.add_argument("--gen", type=int, default=40, help="tokens in the printed sample")
    ap.add_argument("--speed-tokens", type=int, default=64)
    ap.add_argument("--workdir", default="/content/gguf_tmp" if os.path.isdir("/content") else "./gguf_tmp")
    ap.add_argument("--out", default="tpu_registry_results")
    ap.add_argument("--fresh", dest="resume", action="store_false",
                    help="ignore earlier results and test every repo again (resume is the default)")
    ap.add_argument("--resume", dest="resume", action="store_true", help=argparse.SUPPRESS)
    ap.set_defaults(resume=True)
    ap.add_argument("--keep-files", action="store_true")
    ap.add_argument("--pause", type=int, default=20, help="seconds to wait after each downloaded model")
    ap.add_argument("--no-lora", action="store_true")
    ap.add_argument("--quiet-load", action="store_true", help="hide gguf_tpu's layer-by-layer load messages")
    ap.add_argument("--no-hidden", action="store_true")
    ap.add_argument("-v", "--verbose", action="store_true")
    ap.add_argument("--no-isolate", action="store_true",
                    help="test all models in this process (memory of earlier models may linger)")
    ap.add_argument("--child", default=None, help=argparse.SUPPRESS)
    ap.add_argument("--row-out", default=None, help=argparse.SUPPRESS)
    ap.add_argument("--mem", type=float, default=0.0, help=argparse.SUPPRESS)
    ap.add_argument("--probe", action="store_true", help=argparse.SUPPRESS)
    args, _ = ap.parse_known_args(argv)
    if args.merge:
        return merge_results(args.merge, args.out + "_merged")
    if args.from_file:
        args.repos = list(args.repos) + open(args.from_file).read().split()
    os.makedirs(args.workdir, exist_ok=True)

    from huggingface_hub import HfApi
    token = hf_token()
    api = HfApi()

    if args.probe:                                   # child: report TPU devices + memory, exit
        mem, devs = tpu_memory()
        print("PROBE " + json.dumps({"mem": mem or 0, "devs": str(devs), "label": device_label(devs)}),
              flush=True)
        return None
    if args.child:                                   # child: test one repo, write its row, exit
        row = test_repo(api, args.child, args, args.mem or None, token)
        json.dump(row, open(args.row_out, "w"))
        return None

    script = os.path.abspath(globals().get("__file__", "") or "")
    if not os.path.isfile(script) and not args.no_isolate:
        try:                                         # pasted into a notebook cell: save this cell as a file
            src = get_ipython().user_ns.get("_ih", [""])[-1]          # noqa: F821
            if "def test_repo" in src:
                src = "\n".join(l for l in src.splitlines() if not l.startswith("%%"))
                script = os.path.abspath("tpu_registry_test.py")
                with open(script, "w") as fh:
                    fh.write(src)
                print(f"[note] saved this cell as {script}; each model runs in its own process", flush=True)
        except Exception:
            pass
    isolate = not args.no_isolate and os.path.isfile(script)
    if not args.no_isolate and not isolate:
        print("[note] no script file (pasted into a cell?): testing in one process", flush=True)
    if isolate:
        env = dict(os.environ, PYTHONWARNINGS="ignore::UserWarning:jax._src.cloud_tpu_init")
        if token:
            env["HF_TOKEN"] = token
        out = subprocess.run([sys.executable, script, "--probe"], capture_output=True, text=True, env=env)
        line = next((l for l in out.stdout.splitlines() if l.startswith("PROBE ")), None)
        if line is None:
            print(out.stdout[-2000:], out.stderr[-2000:])
            raise SystemExit("could not open the TPU from a child process. Is another process "
                             "(e.g. this notebook) holding it? Restart the runtime and use !python.")
        info = json.loads(line[6:])
        mem, devs, dev_label = info["mem"] or None, info["devs"], info.get("label", "")
    else:
        mem, devs = tpu_memory()
        dev_label = device_label(devs)
    print(f"devices: {devs}\nTPU memory total: {(mem or 0) / 1e9:.1f} GB | "
          f"HF token: {'yes' if token else 'no'} | one process per model: {isolate}\n", flush=True)

    repos = args.repos or sorted(
        (x.id for x in api.list_models(author=args.hf_user, token=token)), key=str.lower)
    repos = [r if "/" in r else f"{args.hf_user}/{r}" for r in repos]
    if args.only:
        repos = [r for r in repos if args.only.lower() in r.lower()]
    print(f"{len(repos)} repos to check\n", flush=True)

    jpath, cpath = args.out + ".json", args.out + ".csv"
    rows = json.load(open(jpath)) if (args.resume and os.path.exists(jpath)) else []
    done = {r["repo"] for r in rows if r["status"] in ("PASS", "SKIP", "FAIL")}

    for i, repo in enumerate(repos, 1):
        name = repo.split("/")[-1]
        if name in done and not args.repos:          # repos named on the command line are always retested
            r = next(x for x in rows if x["repo"] == name)
            print(f"[{i}/{len(repos)}] {repo}\n  -> {r['status']}  {r['arch']} {r['params_B']}"
                  f"{'B' if r['params_B'] else ''} {r['dtype']} {r['tok_s']}{' tok/s' if r['tok_s'] else ''}"
                  f"  {r['notes']}  (earlier run)\n", flush=True)
            continue
        print(f"[{i}/{len(repos)}] {repo}", flush=True)
        t0 = time.time()
        if isolate:
            row_file = os.path.join(args.workdir, f"_row_{os.getpid()}.json")
            if os.path.exists(row_file):
                os.remove(row_file)
            cmd = [sys.executable, script, "--child", repo, "--row-out", row_file, "--mem", str(mem or 0),
                   "--dtype", args.dtype, "--ctx", str(args.ctx), "--gen", str(args.gen),
                   "--speed-tokens", str(args.speed_tokens), "--workdir", args.workdir]
            cmd += [f for f, on in (("--keep-files", args.keep_files), ("--no-lora", args.no_lora),
                                    ("--no-hidden", args.no_hidden), ("-v", args.verbose),
                                    ("--quiet-load", args.quiet_load)) if on]
            rc = run_streamed(cmd, token)                       # child output shown live; memory freed on exit
            if os.path.exists(row_file):
                row = json.load(open(row_file))
            else:
                row = {"repo": name, "status": "ERROR", "file": "", "arch": "", "params_B": "",
                       "dtype": "", "load_s": "", "tok_s": "", "gen_mode": "", "embed": "",
                       "hidden": "", "lora": "", "sample": "",
                       "notes": f"test process died (exit code {rc}; out of host RAM?)"}
                shutil.rmtree(os.path.join(args.workdir, name), ignore_errors=True)
        else:
            row = test_repo(api, repo, args, mem, token)
        row["total_s"] = f"{time.time() - t0:.0f}"
        row["device"] = f"{dev_label}, {(mem or 0) / 1e9:.0f} GB"
        rows = [r for r in rows if r["repo"] != name] + [row]
        print(f"  -> {row['status']}  {row['arch']} {row['params_B']}B {row['dtype']} "
              f"load {row['load_s']}s  {row['tok_s']} tok/s  {row['notes']}", flush=True)
        if row["sample"]:
            print(f"     sample: {row['sample']}", flush=True)
        if row["lora"]:
            print(f"     lora: {row['lora']}", flush=True)
        write_results(rows, args.out)
        print(flush=True)
        if row.get("file"):                      # a large download just happened: let the CDN breathe
            time.sleep(args.pause)

    print_summary(rows, args.out)
    todo = [r["repo"] for r in rows if needs_bigger_tpu(r)]
    tpath = args.todo_out or (args.out + "_todo_bigger_tpu.txt")
    with open(tpath, "w") as fh:
        fh.write("\n".join(todo) + ("\n" if todo else ""))
    if todo:
        print(f"\n{len(todo)} models need more TPU memory than this machine ({(mem or 0) / 1e9:.0f} GB) "
              f"-> {tpath}:\n  " + "\n  ".join(todo))
        print(f"  on the bigger TPU:  python tpu_registry_test.py --from-file {os.path.basename(tpath)} "
              f"--out bigger_tpu_results")
        print(f"  then merge:         python tpu_registry_test.py --merge {os.path.basename(jpath)} "
              f"bigger_tpu_results.json")
    return rows


if __name__ == "__main__":
    main()