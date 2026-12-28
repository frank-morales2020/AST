#!/usr/bin/env python3
"""Test all 5 GGUF shards of frankmorales2020/deepseek-v4.1-flash-1214-gov-mask-ud-iq1_s-gguf.

For every shard:
  1. size          = the size Hugging Face reports
  2. SHA-256       = Hugging Face's LFS SHA-256 (the whole file is read and hashed)
  3. GGUF header   parses with gguf-py; every tensor's data lies inside the file
  4. split keys    split.no = shard index, split.count = 5
Across the set:
  5. tensor count  shards 1-5 together hold split.tensors.count tensors, with no name twice
  6. checkpoint    shard 1 holds the 19 govmask.* tensors and govmask.* metadata; shards 2-5 hold none
  7. base          shards 2-5 are byte-identical to unsloth/DeepSeek-V4.1-Flash-1214-GGUF (UD-IQ1_S), by SHA-256
Optional (SAMPLE_DEQUANT=1): a few base tensors per shard are dequantized and checked for NaN/Inf.

Runs on the Lambda machine (uses the files already downloaded to HF_HOME, default ~/hf_cache).
    python3 gov_mask_deepseek_v41_test_shards.py
Writes gov_mask_deepseek_v41_shard_test.json. Exit code 0 = all tests passed.
"""
import os, sys, json, time, hashlib, warnings
os.environ.setdefault("HF_HOME", os.path.expanduser("~/hf_cache"))
warnings.filterwarnings("ignore")
import numpy as np
import gguf
from huggingface_hub import HfApi, snapshot_download

REPO      = "frankmorales2020/deepseek-v4.1-flash-1214-gov-mask-ud-iq1_s-gguf"
BASE_REPO = "unsloth/DeepSeek-V4.1-Flash-1214-GGUF"
QUANT     = "UD-IQ1_S"
NS        = 5
NAMES     = [f"DeepSeek-V4.1-Flash-1214-{QUANT}-{i:05d}-of-{NS:05d}.gguf" for i in range(1, NS + 1)]
N_GOVMASK = 19
SAMPLE_DEQUANT = os.environ.get("SAMPLE_DEQUANT", "0") == "1"

api = HfApi()
results, failures = {"repo": REPO, "shards": {}}, []
def check(ok, what):
    print(f"  {'PASS' if ok else 'FAIL'}  {what}", flush=True)
    if not ok: failures.append(what)
    return ok

def sha256(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 26), b""): h.update(b)
    return h.hexdigest()

def lfs_sha(info):
    l = info.lfs
    return None if l is None else (l["sha256"] if isinstance(l, dict) else l.sha256)

# ---- what Hugging Face says about the files (no download)
remote = {i.path: i for i in api.get_paths_info(REPO, NAMES)}
base_remote = {os.path.basename(i.path): i for i in api.get_paths_info(BASE_REPO, [f"{QUANT}/{n}" for n in NAMES])}
print(f"{REPO}: {NS} shards, {sum(remote[n].size for n in NAMES) / 1e9:.2f} GB")

# ---- the files (already downloaded: nothing is fetched again)
snap = snapshot_download(REPO, allow_patterns=["*.gguf"])
all_names, n_split, gm_meta = [], None, {}
for i, n in enumerate(NAMES):
    p = os.path.join(snap, n)
    print(f"\nshard {i + 1}/{NS}: {n}", flush=True)
    r = {"path": os.path.realpath(p)}
    size = os.path.getsize(p); r["size"] = size
    check(size == remote[n].size, f"shard {i + 1}: size {size:,} = Hugging Face {remote[n].size:,}")
    t0 = time.time(); h = sha256(p); r["sha256"] = h
    check(h == lfs_sha(remote[n]), f"shard {i + 1}: SHA-256 = Hugging Face ({(time.time() - t0) / 60:.1f} min to hash)")
    try:
        rd = gguf.GGUFReader(p)
    except Exception as e:
        check(False, f"shard {i + 1}: GGUF header does not parse ({type(e).__name__}: {e})"); continue
    check(True, f"shard {i + 1}: GGUF header parses ({len(rd.fields)} fields, {len(rd.tensors)} tensors)")
    end = max((t.data_offset + t.n_bytes for t in rd.tensors), default=0)
    check(end <= size, f"shard {i + 1}: all tensor data inside the file (last byte {end:,} of {size:,})")
    sno = rd.get_field("split.no"); scount = rd.get_field("split.count")
    check(sno is not None and int(sno.contents()) == i, f"shard {i + 1}: split.no = {i}")
    check(scount is not None and int(scount.contents()) == NS, f"shard {i + 1}: split.count = {NS}")
    names = [t.name for t in rd.tensors]; all_names += names
    gm = [x for x in names if x.startswith("govmask.")]
    r["tensors"], r["govmask_tensors"] = len(names), len(gm)
    if i == 0:
        n_split = int(rd.get_field("split.tensors.count").contents())
        gm_meta = {k: rd.fields[k].contents() for k in rd.fields if k.startswith("govmask.")}
        check(len(gm) == N_GOVMASK, f"shard 1: {len(gm)} govmask.* tensors (expected {N_GOVMASK})")
        check(all(k in gm_meta for k in ("govmask.n_layers", "govmask.units", "govmask.n_tasks", "govmask.seed",
                                          "govmask.config_json", "govmask.results_json")), "shard 1: govmask.* metadata present")
        types = sorted({t.tensor_type.name for t in rd.tensors if t.name.startswith("govmask.")})
        r["govmask_types"] = types
        print(f"  info  govmask tensor types: {types}" + ("   (I8 masks: Transformers/Unsloth cannot read type 24)"
                                                          if "I8" in types else ""))
    else:
        check(len(gm) == 0, f"shard {i + 1}: no govmask.* tensors")
        b = base_remote.get(n)
        check(b is not None and h == lfs_sha(b), f"shard {i + 1}: byte-identical to {BASE_REPO} ({QUANT})")
    if SAMPLE_DEQUANT and rd.tensors:
        for t in list(rd.tensors)[:: max(1, len(rd.tensors) // 3)][:3]:
            try:
                x = gguf.quants.dequantize(np.array(t.data), t.tensor_type)
                check(bool(np.isfinite(x).all()), f"shard {i + 1}: {t.name} ({t.tensor_type.name}) dequantizes, no NaN/Inf")
            except NotImplementedError:
                print(f"  info  {t.name}: gguf-py cannot dequantize {t.tensor_type.name}; skipped")
    results["shards"][n] = r
    del rd

# ---- across the set
print("\nwhole set:")
check(n_split is not None and len(all_names) == n_split,
      f"{len(all_names)} tensors in the 5 shards = split.tensors.count {n_split}")
check(len(all_names) == len(set(all_names)), "no tensor name appears twice")
if gm_meta:
    cfg = json.loads(gm_meta["govmask.config_json"]); res = json.loads(gm_meta["govmask.results_json"])
    r125 = next(r for r in res["results"] if r["seed"] == int(gm_meta["govmask.seed"]))
    print(f"  info  checkpoint seed {gm_meta['govmask.seed']}: {gm_meta['govmask.n_layers']} adapters x "
          f"{gm_meta['govmask.units']} units, tasks {[t[0] for t in cfg['tasks']]}, "
          f"test {[round(a, 1) for a in r125['acc_matrix'][-1]]}, FGT {r125['FGT']:.2f}, certified {r125['certified']}")
results.update({"tensors_total": len(all_names), "split_tensors_count": n_split,
                "failures": failures, "passed": not failures})
json.dump(results, open("gov_mask_deepseek_v41_shard_test.json", "w"), indent=1)
print(f"\n{'ALL TESTS PASSED' if not failures else f'{len(failures)} TEST(S) FAILED'}  "
      f"-> gov_mask_deepseek_v41_shard_test.json")
sys.exit(0 if not failures else 1)