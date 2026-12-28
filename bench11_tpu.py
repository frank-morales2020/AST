"""Run 11 GGUF models on one TPU, each in its own process. Same tests as the GPU notebook."""
import csv, json, os, re, statistics, subprocess, sys, time

RUNS = 3                 # timed runs per model; speed is the median
MAX_NEW_TOKENS = 2000
MAX_SEQ_LEN = 4096
DELETE_AFTER = False     # True: delete each model file after its run, to save disk
OUT = "bench_results_tpu"

PROMPT = (
    "A farm shop starts the day with 240 apples. In the morning it sells 35% of them "
    "at $5 each. A quarter of the remaining apples then spoil and are thrown away. "
    "In the afternoon it sells all the apples that are left at $3 each. "
    "What is the shop's total revenue in dollars? Work step by step, then finish with "
    "one last line in exactly this form: ANSWER: <number>"
)
EXPECTED = 771

# name: (repo, file, weights used on the TPU, text added to the prompt)
MODELS = {
    "Qwen3-4B": ("Qwen/Qwen3-4B-GGUF", "Qwen3-4B-Q4_K_M.gguf", "bf16", " /no_think"),
    "Qwen3-8B": ("Qwen/Qwen3-8B-GGUF", "Qwen3-8B-Q4_K_M.gguf", "int8", " /no_think"),
    "Llama-3.2-3B": ("bartowski/Llama-3.2-3B-Instruct-GGUF", "Llama-3.2-3B-Instruct-Q4_K_M.gguf", "bf16", ""),
    "Gemma-4-E4B": ("unsloth/gemma-4-E4B-it-GGUF", "gemma-4-E4B-it-Q4_K_M.gguf", "int8", ""),
    "Mistral-7B-v0.3": ("bartowski/Mistral-7B-Instruct-v0.3-GGUF", "Mistral-7B-Instruct-v0.3-Q4_K_M.gguf", "int8", ""),
    "DeepSeek-R1-8B": ("bartowski/DeepSeek-R1-Distill-Llama-8B-GGUF", "DeepSeek-R1-Distill-Llama-8B-Q4_K_M.gguf", "int8", ""),
    "GLM-4-9B": ("bartowski/THUDM_GLM-4-9B-0414-GGUF", "THUDM_GLM-4-9B-0414-Q4_K_M.gguf", "int8", ""),
    "Sarvam-1": ("bartowski/sarvam-1-GGUF", "sarvam-1-Q8_0.gguf", "bf16", ""),
    "DeepSeek-Coder-V2-Lite": ("bartowski/DeepSeek-Coder-V2-Lite-Instruct-GGUF", "DeepSeek-Coder-V2-Lite-Instruct-Q4_K_M.gguf", "int4", ""),
    "Kimi-VL-A3B-Thinking": ("ggml-org/Kimi-VL-A3B-Thinking-2506-GGUF", "Kimi-VL-A3B-Thinking-2506-Q4_K_M.gguf", "int4", ""),
    "GPT-OSS-20B": ("ggml-org/gpt-oss-20b-GGUF", "gpt-oss-20b-MXFP4.gguf", "int4", ""),
}

# Sarvam-1 is a base model: it continues text instead of following instructions
CAPITALS = [
    ("The capital of France is", ["Paris"]),
    ("कर्नाटक की राजधानी है:", ["बेंगल", "बैंगल", "बंगल"]),
    ("পশ্চিমবঙ্গের রাজধানী হল", ["কলকাতা"]),
    ("தமிழ்நாட்டின் தலைநகரம்", ["சென்னை"]),
]
END_TOKENS = ["<|eot_id|>", "<|im_end|>", "<|return|>", "<|call|>", "<turn|>", "<end_of_turn>",
              "</s>", "[EOS]", "<|endoftext|>", "<｜end▁of▁sentence｜>"]
ANSWER_STARTS = ["</think>", "◁/think▷", "<|channel|>final<|message|>"]
GLM_SPLIT = (
    r"(?i:'s|'t|'re|'ve|'m|'ll|'d)|[^\r\n\p{L}\p{N}]?\p{L}+|\p{N}{1,3}"
    r"| ?[^\s\p{L}\p{N}]+[\r\n]*|\s*[\r\n]+|\s+(?!\S)|\s+"
)


def _rss_mb():
    try:
        with open("/proc/self/status", encoding="utf-8") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    return round(int(line.split()[1]) / 1024.0, 1)
    except OSError:
        pass
    return ""


def _hbm_mb(device):
    try:
        stats = device.memory_stats() or {}
        used = stats.get("peak_bytes_in_use", stats.get("bytes_in_use"))
        return round(used / (1024.0 * 1024.0), 1) if used is not None else ""
    except Exception:
        return ""


def _delta(after, before):
    if after == "" or before == "":
        return ""
    return round(after - before, 1)


def run_one(name):
    """Load one model, test it, and return a result row."""
    import jax
    import numpy as np
    from gguf_tpu import GGUFModel, __version__
    from gguf_tpu.tokenizer import _read_metadata
    from huggingface_hub import hf_hub_download
    from tokenizers import Regex, pre_tokenizers

    device = jax.devices()[0]
    if device.platform != "tpu":
        raise RuntimeError(f"Expected a TPU, but JAX is using {device.platform}")
    repo, file, dtype, suffix = MODELS[name]
    path = hf_hub_download(repo, file)

    rss_before = _rss_mb()
    hbm_before = _hbm_mb(device)

    t0 = time.perf_counter()
    m = GGUFModel.from_file(path, weight_dtype=dtype, max_seq_len=MAX_SEQ_LEN, verbose=False)
    load_s = time.perf_counter() - t0

    rss_after_load = _rss_mb()
    hbm_after_load = _hbm_mb(device)

    vocab = _read_metadata(path)["tokenizer.ggml.tokens"]
    true_id = {t: i for i, t in enumerate(vocab)}
    backend = m.tokenizer.backend_tokenizer
    if m.spec.arch == "glm4":    # fix 1: keep numbers separate from the space before them
        backend.pre_tokenizer = pre_tokenizers.Sequence([
            pre_tokenizers.Split(Regex(GLM_SPLIT), behavior="isolated"),
            pre_tokenizers.ByteLevel(add_prefix_space=False, use_regex=False)])

    def in_vocab(ids):           # fix 2: undo token IDs moved past the end of the vocabulary
        return [int(i) if i < len(vocab) else true_id[backend.id_to_token(i)] for i in ids]

    stops = set(m.spec.eos_token_ids) | {true_id[t] for t in END_TOKENS if t in true_id}
    if m.spec.arch == "glm4":
        stops |= {true_id[t] for t in ("<|user|>", "<|observation|>") if t in true_id}
    if m.spec.arch == "gemma4":
        stops.discard(true_id.get("</s>"))      # ordinary text in Gemma 4
    if m.spec.arch == "gpt-oss":
        stops.discard(true_id.get("<|end|>"))   # only closes the thinking section

    def generate(ids, limit):
        out, first, t0 = [], None, time.perf_counter()
        for tok in m.stream(ids, limit, temperature=0.0, stop_ids=stops):
            first = first or time.perf_counter() - t0
            out.append(tok)
            if len(out) >= 50 and len(set(out[-50:])) == 1:
                break            # stuck repeating one token
        total = time.perf_counter() - t0
        speed = (len(out) - 1) / (total - first) if len(out) > 1 else 0.0
        return out, first, speed

    def decode(ids):
        return m.tokenizer.decode([t for t in ids if t not in stops], skip_special_tokens=False)

    note = ""
    if name == "Sarvam-1":
        texts, correct = [], 0
        for prompt, accepted in CAPITALS:
            text = decode(generate(in_vocab(m.encode(prompt)), 24)[0]).strip()
            texts.append(f"{prompt} >>> {text}")
            correct += any(a in text for a in accepted)
        ids, limit = in_vocab(m.encode(CAPITALS[0][0])), 128
        first_compile = None
        runs = [generate(ids, limit) for _ in range(RUNS)]
        response, answer, ok = "\n".join(texts), f"{correct}/4", correct >= 3
        note = "4 capital cities, not the apple problem"
    else:
        text = m.tokenizer.apply_chat_template(
            [{"role": "user", "content": PROMPT + suffix}], tokenize=False,
            add_generation_prompt=True, **({"reasoning_effort": "low"} if m.spec.arch == "gpt-oss" else {}))
        ids = in_vocab(m.tokenizer.encode(text, add_special_tokens=False))
        first_compile = generate(ids, 2)[1]
        runs = [generate(ids, MAX_NEW_TOKENS) for _ in range(RUNS)]
        response = decode(runs[0][0])
        for mark in ANSWER_STARTS:
            response = response.split(mark)[-1]
        found = re.findall(r"ANSWER:[\s*$\\]*([\d,]*\d(?:\.\d+)?)", response, re.IGNORECASE)
        if not found:
            found = re.findall(r"\\boxed\{[\s$]*([\d,]*\d(?:\.\d+)?)\s*\}", response)
        answer = f"{float(found[-1].replace(',', '')):g}" if found else "none"
        ok = answer == str(EXPECTED) and runs[0][0][-1] in stops

    emb, hid = m.embeddings(ids), m.hidden_states(ids)
    finite = bool(np.isfinite(emb).all() and np.isfinite(hid).all())
    if not finite:
        note = "NaN in hidden states"

    rss_final = _rss_mb()
    hbm_final = _hbm_mb(device)

    return {
        "model": name, "arch": m.spec.arch, "device": device.device_kind, "weights": dtype,
        "load_s": round(load_s, 1),
        "first_compile_s": "" if first_compile is None else round(first_compile, 2),
        "first_warm_s": round(statistics.median(r[1] for r in runs), 3),
        "tok_s": round(statistics.median(r[2] for r in runs), 1),
        "tokens": len(runs[0][0]), "answer": answer,
        "rss_mb": rss_final,
        "rss_delta_mb": _delta(rss_after_load, rss_before),
        "hbm_mb": hbm_final,
        "hbm_load_delta_mb": _delta(hbm_after_load, hbm_before),
        "error_log": "",
        "result": "PASS" if ok and finite else "FAIL", "note": note,
        "version": __version__, "response": response.strip(),
    }


def main():
    os.makedirs(OUT, exist_ok=True)
    env = dict(os.environ, PYTHONWARNINGS="ignore", TF_CPP_MIN_LOG_LEVEL="3",
               HF_HUB_DISABLE_PROGRESS_BARS="1")
    rows = []
    for k, name in enumerate(MODELS, 1):
        saved = os.path.join(OUT, f"{name}.json")
        print(f"[{k:>2}/{len(MODELS)}] {name:<24}", end="", flush=True)
        if os.path.exists(saved):        # finished in an earlier run
            with open(saved, encoding="utf-8") as f:
                row, reused = json.load(f), True
        else:
            reused = False
            p = subprocess.run([sys.executable, os.path.abspath(__file__), "--one", name],
                               env=env, capture_output=True, text=True)
            if p.returncode == 0 and os.path.exists(saved):
                with open(saved, encoding="utf-8") as f:
                    row = json.load(f)
            else:
                log = os.path.join(OUT, f"{name}.error.txt")
                with open(log, "w", encoding="utf-8") as f:
                    f.write(p.stdout + p.stderr)
                last = ([x for x in p.stderr.splitlines() if re.match(r"\S*(Error|Exception|EXHAUSTED)", x)]
                        or [f"stopped with exit code {p.returncode}"])[-1]
                row = {"model": name, "result": "ERROR", "note": last[:150], "error_log": log}
        rows.append(row)
        if row["result"] == "ERROR":
            print(f"ERROR  {row['note']}  (log: {row.get('error_log', '')})", flush=True)
        else:
            print(f"{row['result']}  {row['tok_s']:>6} tok/s  load {row['load_s']} s"
                  + ("  (saved earlier)" if reused else ""), flush=True)

    fields = [
        "model", "arch", "device", "weights", "load_s", "first_compile_s", "first_warm_s",
        "tok_s", "tokens", "answer", "rss_mb", "rss_delta_mb", "hbm_mb", "hbm_load_delta_mb",
        "error_log", "result", "note", "version", "response",
    ]
    with open(os.path.join(OUT, "results.csv"), "w", newline="", encoding="utf-8-sig") as f:
        w = csv.DictWriter(f, fields, extrasaction="ignore")
        w.writeheader()
        w.writerows(rows)

    done = [r for r in rows if r["result"] != "ERROR"]
    print("\n" + "=" * 124)
    print(f"Device: {done[0]['device'] if done else 'none'}   Speed: median of {RUNS} runs\n")
    print(
        f"{'Model':<24}{'Arch':<11}{'Weights':<9}{'Load s':>7}{'Compile s':>11}"
        f"{'Tok/s':>8}{'Tokens':>8}{'Answer':>8}{'RSS MB':>9}{'dRSS':>8}"
        f"{'HBM MB':>9}{'dHBM':>8}  Result"
    )
    for r in rows:
        g = lambda key: str(r.get(key, "-")) if r.get(key, "") != "" else "-"
        print(
            f"{r['model']:<24}{g('arch'):<11}{g('weights'):<9}{g('load_s'):>7}"
            f"{g('first_compile_s'):>11}{g('tok_s'):>8}{g('tokens'):>8}{g('answer'):>8}"
            f"{g('rss_mb'):>9}{g('rss_delta_mb'):>8}{g('hbm_mb'):>9}{g('hbm_load_delta_mb'):>8}  {r['result']}"
        )
    print("=" * 124)
    print(f"{sum(r['result'] == 'PASS' for r in rows)}/{len(rows)} passed. Saved to {OUT}/results.csv")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--one"]:
        result = run_one(sys.argv[2])
        with open(os.path.join(OUT, f"{sys.argv[2]}.json"), "w", encoding="utf-8") as f:
            json.dump(result, f, ensure_ascii=False, indent=1)
        if DELETE_AFTER:
            from huggingface_hub import hf_hub_download
            os.remove(os.path.realpath(hf_hub_download(*MODELS[sys.argv[2]][:2])))
    else:
        main()