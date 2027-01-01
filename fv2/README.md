# fv2: a fast version with a definition of its own

fv2 changes only the seven linear layers of each decoder layer (q, k, v, o, gate, up, down); everything else follows the definition of the rest of this repository. It is **not** the bits of the ways A to D in `pytorch/` and `tpu/`, and its results are kept apart from theirs.

The definition, per linear layer:
- every row of the weights becomes 8-bit whole numbers with one bf16 scale a row (once, the weights do not change);
- every row of the input becomes about 16 bits, held as two 8-bit pieces with one power-of-two scale;
- the products are summed exactly in 32-bit whole numbers;
- the result is rounded once to bf16.

Exact whole numbers and one rounding: there is no error bound to trust and nothing undecided, so any chip that adds whole numbers exactly gives the same bits. It is int8 quantization, known and in use; it changes the answers of the model a little. Its quality was judged once, against a rule written before measuring, on text it had not seen: perplexity at most 1 % above ordinary bf16 and at most 0.5 % above int8 PyTorch (torchao), for both models. The rule and its figures are not yet published here.

## Files

| file | what |
|---|---|
| `fv2.py` | the definition in PyTorch, on any device: the reference |
| `fv1.py` | the helpers it shares with the first fast version |
| `fv2fast.py`, `fv2_join.h`, `fv2_join_kernel.cu`, `fv2_round_fast.h` | the same in one kernel (CUDA and HIP), and a fast CPU path |
| `fv2_mfma.py`, `fv2_mfma.hip`, `fv2_xscale.h`, `fv2_xscale.hip` | the AMD Matrix Core kernel (MI300X), and the input scaling in one kernel |
| `test_*.py`, `test_fv2_round_fast.c`, `fv2_compare.py` | tests, and the comparison of two records |
| `layers/` | the layer kit: every linear layer of Qwen3-0.6B and 1.7B on the inputs of one prompt, a hash a layer, against the CPU's hashes (`q*_refs.json`); `fv2_tpu.py` is the same in JAX with 32-bit whole numbers only |
| `bench/` | the long-text measurements on an MI300X (8 texts of 512 tokens in one pass), with the two session scripts |

`hip.py`, `cspec.py`, `same.py` and `joined.py` are in `../pytorch/`; put that folder on the path. `bench/whole.py` is a newer copy of `../pytorch/whole.py` with the 8-text pass, and is used only by `bench/`.

## Results

| where | what | result |
|---|---|---|
| Intel CPU and NVIDIA A40, December 31, 2026 | whole texts: 8 prompts, every operation, both models | 137,081 of 137,081 for each model: `results/a40_whole_texts_2026-12-31/` |
| Google TPU v5e, JAX, whole numbers, January 1, 2027 | the layer kit, both models | 196 of 196 and 196 of 196: `results/layers_2027-01-01/tpu_v5e/` |
| AMD MI300X, our HIP kernel, January 1, 2027 | the layer kit, both models | 196 of 196 and 196 of 196: `results/layers_2027-01-01/mi300x/` |
| Apple M4 CPU, January 1, 2027 | the layer kit, both models | 196 of 196 and 196 of 196: `results/layers_2027-01-01/apple_m4_cpu/` |
| AWS Graviton4 CPU, January 1, 2027 | the layer kit, both models | 196 of 196 and 196 of 196: `results/layers_2027-01-01/aws_graviton4/` |
| AMD MI300X, January 1, 2027 | speed of long texts, Qwen3-1.7B, 8 texts of 512 in one pass | ours 239.1 ms, then 118.5 ms; the fastest PyTorch we could set up 32.7 ms. We lose: `results/mi300x_long_texts_2027-01-01/` |

Each layer-kit run also changes the computation on purpose three ways that must be found (one weight scale off by one, the last bit of one output, two output rows swapped); every one was found on every chip. Whole texts in fv2 have been compared only on the CPU and the A40.

To run the layer kit on your chip: [`layers/README.md`](layers/README.md). The inputs we used are files attached to the release [`fv2-layer-inputs-2027-01-01`](https://github.com/Edward388/compute-spec/releases/tag/fv2-layer-inputs-2027-01-01) (83 MB and 143 MB), with their hashes in `layers/inputs.sha256`. Made again with ordinary PyTorch on another chip they differ (on an Apple M4 CPU, 43,045,034 of 51,380,224 numbers for Qwen3-0.6B, most by about one step of bf16 in the first layer and growing from there); the next version makes them with our definition, the same on every chip.
