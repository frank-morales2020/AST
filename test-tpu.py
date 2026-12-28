import time
import numpy as np
from gguf_tpu import GGUFModel

MODEL_PATH = "/home/f5555morales/Qwen3-4B-Q4_K_M.gguf"
END_TOKENS = [
    "<|eot_id|>", "<|im_end|>", "<|return|>", "<|call|>", "<turn|>",
    "<end_of_turn>", "</s>", "[EOS]", "<|endoftext|>", "<｜end▁of▁sentence｜>",
]


def build_stops(model):
    stops = set(getattr(getattr(model, "spec", None), "eos_token_ids", ()) or ())
    tok = getattr(model, "tokenizer", None)
    vocab = getattr(tok, "get_vocab", lambda: {})() if tok is not None else {}
    for t in END_TOKENS:
        if t in vocab:
            stops.add(vocab[t])
    return stops


def run_prompt(model, prompt: str, max_new_tokens: int, stops: set, use_chat: bool = False):
    tok = getattr(model, "tokenizer", None)
    if use_chat and tok is not None and hasattr(tok, "apply_chat_template"):
        text = tok.apply_chat_template(
            [{"role": "user", "content": prompt + " /no_think"}],
            tokenize=False,
            add_generation_prompt=True,
        )
    else:
        text = prompt

    t0 = time.perf_counter()
    first_tok_t = None
    tokens = []

    if hasattr(model, "stream") and hasattr(model, "encode"):
        ids = model.encode(text)
        for tid in model.stream(ids, max_new_tokens, temperature=0.0, stop_ids=stops):
            if first_tok_t is None:
                first_tok_t = time.perf_counter()
            tokens.append(tid)
            if tid in stops:
                break
        total_s = time.perf_counter() - t0
        decode_s = (time.perf_counter() - first_tok_t) if first_tok_t is not None else total_s
        out_text = tok.decode([t for t in tokens if t not in stops], skip_special_tokens=False) if tok else ""
        n_tok = len(tokens)
    else:
        out_text = model.generate(text, max_new_tokens=max_new_tokens, temperature=0.0)
        total_s = time.perf_counter() - t0
        decode_s = total_s
        n_tok = len(out_text.split())

    ttft_s = (first_tok_t - t0) if first_tok_t is not None else total_s
    steady_tps = ((n_tok - 1) / decode_s) if (n_tok > 1 and decode_s > 0) else 0.0
    return out_text, n_tok, ttft_s, total_s, steady_tps


def main():
    load_t0 = time.perf_counter()
    m = GGUFModel.from_file(MODEL_PATH)
    load_s = time.perf_counter() - load_t0
    print(f"Loaded in {load_s:.1f}s")

    stops = build_stops(m)

    # 1. Raw completion check (matches your earlier baseline)
    out, n_tok, ttft_s, total_s, tps = run_prompt(
        m, "The capital of France is", max_new_tokens=128, stops=stops, use_chat=False
    )
    print(f"\n[raw] {n_tok} tok | ttft={ttft_s:.2f}s | total={total_s:.2f}s | ~{tps:.1f} tok/s\n{out}")

    # 2. Short chat-bounded QA check
    out, n_tok, ttft_s, total_s, tps = run_prompt(
        m, "What is the capital of France?", max_new_tokens=64, stops=stops, use_chat=True
    )
    print(f"\n[qa] {n_tok} tok | ttft={ttft_s:.2f}s | total={total_s:.2f}s | ~{tps:.1f} tok/s\n{out}")

    # 3. Longer chat-bounded paragraph check
    out, n_tok, ttft_s, total_s, tps = run_prompt(
        m, "Write a short paragraph about the Eiffel Tower.", max_new_tokens=200, stops=stops, use_chat=True
    )
    print(f"\n[para] {n_tok} tok | ttft={ttft_s:.2f}s | total={total_s:.2f}s | ~{tps:.1f} tok/s\n{out}")

    # 4. Quick NaN/Inf sanity check if exposed by the runtime
    if hasattr(m, "encode") and hasattr(m, "embeddings") and hasattr(m, "hidden_states"):
        ids = m.encode("The capital of France is")
        emb, hid = m.embeddings(ids), m.hidden_states(ids)
        finite = bool(np.isfinite(emb).all() and np.isfinite(hid).all())
        print(f"\n[finite] embeddings+hidden_states: {finite}")


if __name__ == "__main__":
    main()