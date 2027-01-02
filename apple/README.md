# Apple M4 GPU, whole numbers only (Way D), January 1, 2027

The unchanged `tpu/whole.py` and `tpu/int_model.py` run on the Apple GPU through a small stand-in for the part of JAX they use (`mpsjax`, PyTorch 2.8.0 MPS). jax-metal 0.1.1 did not run with today's JAX (it stopped on `jnp.arange`).
No silent CPU: `PYTORCH_ENABLE_MPS_FALLBACK=0` (an operation MPS cannot do raises), and every result of a whole-number operation is checked to be on the GPU; the count of results on the CPU is printed at the end (`MPS_CPU_RESULTS`). Moving bits between the host and the GPU is not counted as computing. The model's own moves (views, slices, cat) stay on the host; they only move bits (`tpu/ALLOWED_MOVES.md`).

Before the model: MPS exactness check (`mps_check.py`): 664,577 of 664,577 results exact (int32 and int64 add, multiply with overflow, shifts 0 to 63, bit operations, int32 matrix products); `torch._int_mm` and fp64 are not on MPS (they raise). `whole.py` against IEEE fp32 on the CPU (`apple/mps_whole_test.py`): 98,400 of 98,400 the same.

**What this code is:** the hand-written whole-number code of way D (`tpu/int_model.py`, `tpu/whole.py`), not printed from the definition; nothing in it is proved, the bits are compared with the record. The printed and proved code is in `generate32/` (CPU and NVIDIA A40).

## Result (January 1, 2027, from the early morning to about 16:45, one Apple M4 machine at low priority; see results_M4_gpu_2027-01-01/progress.txt)

| runs | result |
|---|---|
| Qwen3-0.6B, 8 prompts, attention 1 and 2, reading | 16 of 16 SAME 1,848 of 1,848 |
| Qwen3-1.7B, 8 prompts, attention 1 and 2, reading | 16 of 16 SAME 1,848 of 1,848 |
| results of whole-number operations found on the CPU while computing | 0 in all 32 runs |
| spoilt: the last bit of the 3rd reciprocal root changed | DIFFERENT at operation 38 (layer 0, rsqrt), as it must |

Reading only: no words were written on this GPU. Time per prompt: 0.6B about 1,070 to 1,650 s, 1.7B about 1,300 to 3,300 s (the Mac was also used for other work).

Run one prompt (from `tpu/`, with the model files and the records of `tpu/bits`): `PYTORCH_ENABLE_MPS_FALLBACK=0 JAXSITE=../apple/mpsjax CSPEC_SAME=all CSPEC_ANY=1 TEXT=0 CSPEC_ATTENTION=1 WRITE=0 python ../apple/run_int_mps.py MODEL_DIR bits/qwen3-0.6b.json 1`

## Where the 1,442 s go (not fixed now; speed is the integer model's work)

| kernel | calls | seconds | share |
|---|---|---|---|
| softmax | 448 | 701.5 | 49 % |
| dot (the exact products) | 1,102 | 534.5 | 37 % |
| rsqrt32 | 113 | 65.5 | 5 % |
| add32, mul32, mean32 | 226, 930, 113 | 45.2, 42.6, 40.9 | 9 % |
| the rest | | 3 | |

Why: on the TPU, JAX compiles each kernel into one program (reading one prompt of 1.7B there takes about 28 s). The stand-in has no compiler: every `jnp` operation is its own small GPU launch, and `lax.scan` and `lax.map` are Python loops. softmax divides bit by bit in a scan of 112 steps, and the exact dot product walks its places in a `lax.map`, so each call is hundreds of tiny launches, each waited for by Python.
