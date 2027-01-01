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
| AMD MI300X, January 1, 2027 | speed of long texts, Qwen3-1.7B, 8 texts of 512 in one pass | ours 239.1 ms, then 118.5 ms; the fastest PyTorch we could set up 32.7 ms. We lose: `results/mi300x_long_texts_2027-01-01/` |

Each layer-kit run also changes the computation on purpose three ways that must be found (one weight scale off by one, the last bit of one output, two output rows swapped); every one was found on every chip. Whole texts in fv2 have been compared only on the CPU and the A40.

To run the layer kit on your chip (CPU shown):

```
cd layers
python layers_make.py MODEL_FOLDER text.txt 256 mine0.6B      # the inputs: the plain bf16 model on the first 256 tokens of text.txt
python layers_run.py fastcpu MODEL_FOLDER q0.6B out.json      # needs q0.6B_x.npz (the inputs we used) beside q0.6B_refs.json
```

The inputs we used (`q0.6B_x.npz`, 83 MB, and `q1.7B_x.npz`, 143 MB) are not in this repository: they are too large. `inputs.sha256` gives their hashes, and the hash of their names and bits. They were made with ordinary PyTorch on one x86 CPU; on another chip (we tried an Apple M4) the same steps give other inputs, so compare the hash first. The next version makes them with our definition, the same on every chip: see `layers/README.md`. `text.txt` is the start of WikiText-2 (raw), CC BY-SA 3.0.
