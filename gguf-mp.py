import argparse
import os
import time
import jax
import jax.numpy as jnp

import warnings

warnings.filterwarnings(
    "ignore",
    message=r".*Transparent hugepages are not enabled.*",
    category=UserWarning,
    module=r"jax\._src\.cloud_tpu_init",
)

import time
from huggingface_hub import hf_hub_download
import jax.numpy as jnp
import torch
from gguf_tpu import GGUFModel



def run_benchmark(
    model_path: str,
    prompt: str,
    dtype: str = "auto",
    max_seq_len: int = 512,
    max_new_tokens: int = 64,
    temperature: float = 0.0,
) -> None:
    devices = jax.devices()
    platform = devices[0].platform.lower()
    print(f"=== Platform: {platform.upper()} | Devices: {len(devices)} ({devices[0].device_kind}) ===")

    # 1. Load unmodified GGUF (unpacks tensors and selects target precision)
    t_load_start = time.perf_counter()
    model = GGUFModel.from_file(
        model_path,
        weight_dtype=dtype,
        max_seq_len=max_seq_len,
    )
    load_sec = time.perf_counter() - t_load_start

    # 2. Warm-up pass (triggers JIT/XLA compilation so steady-state decode is clean)
    t_warmup_start = time.perf_counter()
    _ = model.generate(
        prompt,
        max_new_tokens=8,
        temperature=temperature,
    )
    warmup_sec = time.perf_counter() - t_warmup_start

    # 3. Timed generation pass
    t_gen_start = time.perf_counter()
    output_text = model.generate(
        prompt,
        max_new_tokens=max_new_tokens,
        temperature=temperature,
    )
    gen_sec = time.perf_counter() - t_gen_start

    token_ids = model.encode(prompt)
    gen_tokens = model.encode(output_text)
    new_token_count = max(1, len(gen_tokens) - len(token_ids))
    tok_per_sec = new_token_count / max(gen_sec, 1e-6)

    # 4. Internal representations check (embeddings + every layer's hidden states)
    emb = model.embeddings(token_ids)
    hs = model.hidden_states(token_ids)
    emb_finite = bool(jnp.all(jnp.isfinite(emb)))
    hs_finite = bool(jnp.all(jnp.isfinite(hs)))

    print(f"Load time:       {load_sec:.2f} s")
    print(f"Warmup/JIT time: {warmup_sec:.2f} s")
    print(f"Decode time:     {gen_sec:.2f} s ({tok_per_sec:.2f} tok/s est.)")
    print(f"Embeddings:      shape={tuple(emb.shape)}, finite={emb_finite}")
    print(f"Hidden states:   shape={tuple(hs.shape)}, finite={hs_finite}")
    print(f"Output:\n{output_text}\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Run a GGUF model with gguf-tpu across CPU, GPU, and TPU.")
    parser.add_argument("model_path", help="Path to local .gguf checkpoint")
    parser.add_argument("--prompt", default="Explain in two sentences what a TPU is.")
    parser.add_argument("--dtype", default="auto", choices=["auto", "bf16", "int8", "int4"])
    parser.add_argument("--ctx", type=int, default=512)
    parser.add_argument("--tokens", type=int, default=64)
    parser.add_argument("--temp", type=float, default=0.0)
    args = parser.parse_args()

    run_benchmark(
        model_path=args.model_path,
        prompt=args.prompt,
        dtype=args.dtype,
        max_seq_len=args.ctx,
        max_new_tokens=args.tokens,
        temperature=args.temp,
    )