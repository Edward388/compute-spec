# The same model with whole numbers only, on a TPU

Qwen3-0.6B, its code unchanged. Every operation that computes is done in 32-bit whole numbers through JAX (`whole.py`); no floating-point arithmetic is used, because this TPU sets subnormal numbers to 0 and its fp64 is not IEEE fp64 (`results_v5e-1_2026-12-30/chip.txt`). PyTorch on the host computer runs the model and moves numbers (`ALLOWED_MOVES.md`); an operation that is in neither list stops the run.

**Result, December 30, 2026.** On a TPU v5e (Colab v5e-1), 8 prompts, both attention versions: 1,848 of 1,848 operations the same as the record of a Xeon, each of 16 times. The same on a CPU. Compared is the reading of the prompt up to the scores for the next word; the model did not write on. The larger model has not been run this way. Records: [`results_v5e-1_2026-12-30/`](results_v5e-1_2026-12-30), [`results_cpu_2026-12-30.txt`](results_cpu_2026-12-30.txt).

It is slow: a text took 25 to 60 s, most of it for translating programs in the first one. It is a check of the rule, not a way to run a model fast.

To try it: open `whole_numbers.ipynb` in Colab, choose the runtime v5e-1 TPU, run all. No token and no key are needed. Or on any computer, in a new folder:

```
git clone https://github.com/Edward388/compute-spec kit && cp kit/tpu/*.py kit/pytorch/
pip install jax && python kit/tpu/run_tpu.py cpu install chip ops text0
```

Files: `whole.py` the kernels; `int_model.py` the model; `moves.py` operations that only move bits; `check_chip_jax.py` 84,137 questions about the arithmetic of a chip; `one_op.py`, `test_whole.py`, `test_funs.py`, `test_allowed.py` tests; `run_tpu.py` runs the stages.
