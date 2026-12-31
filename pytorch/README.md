# PyTorch code, unchanged, with the same bits on every chip we tried

## Try it on your chip

Linux, Python 3.10 or newer, `g++` 11 or newer, about 4 GB of memory and 1.5 GB of disk for the model.

```
pip install torch==2.8.0 transformers==4.57.1
python check_chip.py             # short: Qwen3-0.6B, 1 prompt, 32 new tokens. Start here
python check_chip.py full        # 8 prompts, 14,777 operations, 224 tokens
python check_chip.py full --model 1.7B
```

| | short | full |
|---|---|---|
| Xeon 6760P, 16 threads, no GPU | 20 s | 51 s |
| A100-PCIE-40GB | 28 s | 57 s |

Measured in a new folder with only the commands above, checking the files included, download not counted. The first line of the output is the result:

```
SAME: 1,848 of 1,848
DIFFERENT: first at operation 700 (prompt 0: model.layers.10, neg.default)
NOT RUN: why
```

**What is compared.** A hash of the output of every floating-point operation of one pass over each prompt, the scores of every step of the generation, and the text. The reference is in `bits/`; it was made on a Xeon 6760P. Any one bit gives another hash.

**It checks itself first.** Every run changes hashes of the reference on purpose and must see `DIFFERENT` each time, before the real comparison; if that fails, no result is printed. `SAME` is printed only if the number of operations compared is the expected one (1,848, 14,777). `--flip 700` changes the last bit of one computed value and must end with `DIFFERENT: first at operation 700`; we ran it on the Xeon and on the A100.

**What is fixed.** The model comes from Hugging Face at one version (commit), and the hash of every file is checked before the run (`models.json`): other weights would give other results. PyTorch 2.8.0 and transformers 4.57.1: other versions may call other operations, so the program stops unless you add `--any-version`.

**Compiler options that matter.** The program sets them itself.

| | Needed | Why |
|---|---|---|
| g++ | `-ffp-contract=off`, never `-ffast-math` or `-Ofast` | `a*b+c` must round twice, except where the source writes an `fma` |
| NVIDIA (comes with PyTorch, no CUDA toolkit needed) | `-fmad=false -ftz=false -prec-div=true -prec-sqrt=true` | the same, and subnormal numbers are kept |
| AMD | `-ffp-contract=off -fno-fast-math -fno-gpu-flush-denormals-to-zero` | the same |

With fast-math on, `cr/crmath.h` does not compile: the build stops.

**No GPU:** nothing to change; `--device cpu` chooses the CPU on a machine that has a GPU.

**AMD (ROCm).** Run on an Instinct MI300X on December 30, 2026: the same bits, see below. We used AMD's own container image, fixed by its hash (ROCm 7.2.4, PyTorch 2.8.0), with driver 31.60. The machine needs only the driver and docker:

```
docker run --rm -it --device /dev/kfd --device /dev/dri --security-opt seccomp=unconfined --ipc=host \
  docker.io/rocm/pytorch@sha256:d909ec7b7251b2882340d66c0001e77f5e7c3848566d2cf81b4c08b34683cd31 bash
apt-get update && apt-get install -y g++ git
pip install transformers==4.57.1
git clone https://github.com/Edward388/compute-spec && cd compute-spec/pytorch
python check_chip.py
```

`hip.py` compiles the same source with HIP's run-time compiler (`libhiprtc`). Our run used a script around these steps; these lines typed by hand on a new machine are not tested yet. Other AMD cards and ROCm versions: not tried.

**Tell us:** [chip, driver, first line, time](https://github.com/Edward388/compute-spec/issues/new?template=chip-result.yml). Please no names, host names or paths.

Other switches: `--unit` runs the integer model of the circuit instead of the quicker way (same bits), `--plain` runs ordinary PyTorch against the same reference, to see that it differs.

# The same bits on an AMD MI300X (December 30, 2026)

**Qwen3-0.6B and Qwen3-1.7B, their code unchanged, 8 prompts each: on an AMD Instinct MI300X every operation and every final score is the same, bit for bit, as on an Intel Xeon and an NVIDIA A100.** This is measured on that range, not proved. It ran as software; no chip was built.

These are not the bits that ordinary PyTorch gives. Our results follow a written rule: a linear layer, for example, is the exact sum of its products, rounded once. In our quality test, 102,200 predictions for each model, neither model could be told apart from ordinary PyTorch, by the rule we had fixed before the runs. The rule and its limits are below the table.

| MI300X against the record of the Xeon | 0.6B | 1.7B |
|---|---|---|
| Operations the same, attention versions 1 and 2, each | 14,777 of 14,777 | 14,777 of 14,777 |
| Steps with all final scores the same | 224 of 224 | 237 of 237 |
| Texts the same | 8 of 8 | 8 of 8 |
| Everything again on a newly rented machine | the same | the same |
| Every product through the new kernel | the same | the same |

The newly rented machine ran one package from start to end: 25 of 25 steps that had to pass did pass. We do not know whether it had another card than the first one, because the card numbers of the earlier machines were not recorded.

**Functions.** cos, sin, exp and the reciprocal root on all 4,294,967,296 fp32 inputs each: 0 different between CPU and MI300X. **Arithmetic of the card:** 1,678 questions with answers worked out in exact fractions, 0 wrong. **A comparison that must fail:** one bit changed at operation 700 was reported at operation 700.

| Speed, per cent of ordinary PyTorch on the same MI300X | 0.6B | 1.7B |
|---|---|---|
| New tokens, one at a time, without the new kernel | 16.5 | 16.2 |
| New tokens, one at a time, with the new kernel | 59.8 | 60.3 |
| Long texts, 8 of 512 tokens, without the new kernel | 18.1 | 11.4 |
| Long texts, 8 of 512 tokens, with the new kernel | 19.4 | 16.5 |

**Each number compares with ordinary PyTorch on the same chip. It does not compare chips.** Attention version 2, measured in turns in one process, three rounds. The figures are read from the raw records. Our own check marked these two speed steps as failed: the program printed a part of the folder name in place of the model name, so the result line was not recognised. The measurements themselves are complete. Both ways give the same bits. Long texts are still slow. Our target is 70 % for each.

| Quality, WikiText-2, 102,200 predictions | 0.6B | 1.7B |
|---|---|---|
| Ordinary PyTorch: loss per token | 3.30027 | 3.01703 |
| Ours, attention version 1: difference, 95 % interval | -0.00014 [-0.00051, +0.00023] | +0.00031 [-0.00020, +0.00083] |
| Ours, attention version 2: difference, 95 % interval | +0.00007 [-0.00046, +0.00061] | -0.00021 [-0.00065, +0.00023] |
| Limit for "cannot be told apart", fixed before the runs | 0.00048 | 0.00094 |

Measured on an A100. The limit is the far end of the interval between ordinary PyTorch on the Xeon and on the A100. The rule, word for word, where U is this limit and D the difference: "A line with |mean of D| <= U 'cannot be told apart from ordinary PyTorch'. Its own interval is printed beside it, also when it does not contain 0." So the rule looks at the mean, not at the whole interval. All four intervals contain zero. For the 0.6B model both intervals reach past the limit, so a difference of that size is not ruled out.

| What was established | How |
|---|---|
| The same bits: two models, 8 prompts, Xeon, A100, MI300X | measured |
| Four functions | compared on all fp32 inputs |
| The error bounds that decide when a quick answer is safe | proved in Lean (`KC/TreeSum.lean`, `KC/MeanFull.lean`), on the condition that fp64 rounds as IEEE 754 says |
| That the kernels compute what the theorems describe | tested, not proved |
| Any other model, prompt or chip | not known |

**What went wrong on the way.** One setting that is not the default left part of a long text uncomputed on the MI300X. A count of the outputs caught it. That setting started a kernel with more than 2^32 threads at once. With HIP runtime 7.2.53211 and driver 31.60 we saw the launch report success and run the number of threads modulo 2^32, in 9 of 9 cases. (**correction, December 30, 2026**: of these 9 cases 5 were above 2^32, and in all 5 the launch reported success and ran too few threads. In the one case of exactly 2^32 it reported an error and ran none; in the 3 cases below, all threads ran. [Record](results/mi300x_launch_2026-12-30.txt).) The [HIP 5.7 documentation](https://rocm.docs.amd.com/projects/HIP/en/docs-5.7.0/reference/kernel_language.html) gives this size as a limit, and [helion pull request 4998](https://github.com/pytorch/helion/pull/4998) already describes the same behaviour. Our software now splits such work, and stops with an error on every card if a launch would still be too large. The bit comparisons above stay below the limit.

**Others.** The same bits for language models on different chips have been reached before. [SamePath](https://arxiv.org/abs/2612.11575) does it across NVIDIA and AMD, on more GPUs and larger models than ours, and reports up to 55 % of default throughput; its [repository](https://github.com/Afterglow231/SamePath), as of December 27, 2026, also reports Google TPU v6e, equal to its GPU answers in [81 configurations](https://github.com/Afterglow231/SamePath/blob/main/tpu/README.md#validation) of two models. [Canonifier](https://arxiv.org/abs/2612.08359) does it on GPUs of several makers, and [BitExact LLM](https://arxiv.org/abs/2612.14014) on NVIDIA GPUs and CPUs, both with exact whole-number arithmetic. [Certunda](https://arxiv.org/abs/2612.12468) certifies kernels on NVIDIA H100 and AMD MI300X against one reference: the exact value, rounded once. Our linear layers follow that same kind of rule. What we are building is one written rule that software on existing chips and an open circuit design both follow. So far this covers matrix products. The circuit and the error bounds of the software are proved in Lean; the kernels themselves are tested, and no chip has been built.

**Not known yet:** other models, longer texts, sampling, training, several GPUs, other AMD cards, other versions of ROCm or PyTorch.

Tested on December 30, 2026. MI300X in a rented virtual machine, amdgpu driver 31.60, ROCm 7.2.4 in AMD's container image (fixed by its hash), PyTorch 2.8.0, transformers 4.57.1. Reference: Xeon 6760P. Code, proofs, records and commands: [public repository](https://github.com/Edward388/compute-spec/tree/main/pytorch).

## How the answers are made quickly

Every result has a written rule. A linear layer: the exact sum of the products, rounded once to bf16. `cos`, `sin`, `exp`, reciprocal root, `silu`: the exact value of the function, rounded once. A mean: the exact sum, rounded to fp64, divided in fp64, rounded. Attention, version 2: the exact scores rounded once to fp32; scale, mask and softmax in fp32, each step rounded; the weights rounded to bf16; the last product like a linear layer.
These are not the bits that ordinary PyTorch gives.

The first pass uses fp64 and an error bound. If both ends of the interval round to the same number, that number is the answer; if not, the output is computed again exactly. So the fast way changes the time, not the bits.

| | File | Status |
|---|---|---|
| Bound for a sum split over 256 threads | `KC/TreeSum.lean` | proved in Lean |
| Mean, with the division | `KC/MeanOne.lean`, `KC/MeanFull.lean` (`mean_never_wrong`) | proved in Lean, up to 2^40 fp32 numbers |
| Softmax, sum of the exponentials and division | `KC/SoftFull.lean` (`soft_never_wrong`) | proved in Lean; the kernel is **switched off** (**December 31, 2026:** switched on by default since then, `CSPEC_SOFT=0` switches it off; tested in `results/long_texts_2026-12-31/`) |
| That the kernels compute what the theorems describe | `test_mean.py`, `test_list.py`, `test_many.py`, `test_soft.py` | tested, not proved |

The theorems take as a condition that fp64 arithmetic rounds to nearest, as IEEE 754 says (`IEEE64`). `machine_check.py` tests that on the card with 1,678 questions whose answers were worked out in exact fractions.

`launch.py` is the only place that starts a kernel. It refuses 2^32 threads or more, on every card; larger products are split before.

`speed_new.py` measures against ordinary PyTorch in the same process: `CSPEC_SAME=all CSPEC_ANY=1 CSPEC_FAST=1 python speed_new.py MODEL_FOLDER TEXT.txt 3 1`.

## One token at a time, recorded and joined (December 31, 2026)

For generating with one text and the most likely token, on an NVIDIA GPU: the work for one token is recorded once and then played, and 8 kernels a layer do the work of many small ones. The bits stay the same. `replay.install(model)` keeps the loop of `generate()` as it is; with `loop=True` the choice of the token is recorded too.

```
import cspec, same, replay
lib = cspec.install(); same.ATTENTION = "2"
replay.install(model, loop=True)          # then model.generate(...) as always
```

Run with `CSPEC_ANY=1 CSPEC_FAST=1 CSPEC_SAME=all CSPEC_ATTENTION=2`.

| what | command |
|---|---|
| speed, by turns with ordinary PyTorch, also compiled | `python win.py Qwen/Qwen3-0.6B 5 3 compile` |
| long texts | `python long_now.py Qwen/Qwen3-0.6B SOME_TEXT.txt 5 1` |
| bits against the records | `BITS_REPLAY=1 BITS_LOOP=1 python bits.py Qwen/Qwen3-0.6B cuda got.json`, then `python records.py 0.6B 2 got.json` |
| every joined kernel against the single operations | `python test_joined.py Qwen/Qwen3-0.6B` |
| the loop against the untouched `generate()` | `python test_loop.py Qwen/Qwen3-0.6B` |
| inputs made to break the bounds | `JOINED_COUNT=1 python test_first.py 1024`, `python test_worst.py` |

The joined kernels (`joined.py`) are written by hand and tested. They are not proved and not printed from the definition. Figures and what is not done: [the entry](https://yoonsulee.org/compute#d2026-12-31-token), records in `results/token_a100_sxm_2026-12-31/`.

## Long texts (December 31, 2026)

Whole texts are recorded once for each length and played, weights are kept in fp64 for the products, softmax has a kernel of its own, and the steps between the products are joined (`whole.py`). The bits stay the same. Switches: `CSPEC_LONG=0`, `CSPEC_KEEP=0`, `CSPEC_SOFT=0`, `CSPEC_WHOLE=0`.

| what | command |
|---|---|
| all tests of long texts, and the 14,777 records | `bash test_long.sh SOME_TEXT.txt soft keep whole0.6B text0.6B bits0.6B` |
| speed of 8 texts of 512 tokens, by turns with ordinary PyTorch, also compiled and recorded | `python long_split.py Qwen/Qwen3-0.6B SOME_TEXT.txt whole 8 7` |

`SOME_TEXT.txt`: any English text of at least 25,000 tokens; ours was the start of the test part of WikiText-2. The joined kernels are written by hand and tested, not proved. Figures: [the entry](https://yoonsulee.org/compute#d2026-12-31-long), records in `results/long_texts_2026-12-31/`.

**Versions.** The records need PyTorch 2.8.0 and transformers 4.57.1: another version of PyTorch traces other operations, and the comparison of records then stops at the first one (seen with PyTorch 2.14.1). `test_long.sh` stops at the start if PyTorch is not 2.8.0, or if a torchvision is installed that does not fit it (transformers imports torchvision; on Colab, `pip install torch==2.8.0` leaves Colab's torchvision for a newer PyTorch: remove it with `pip uninstall torchvision torchaudio`). Tested from a fresh clone on an NVIDIA L4 (Colab, driver as printed in the record), and on an A100-SXM4-80GB and an MI300X (versions in the records).

**What keeping the weights guarantees.** A kept fp64 copy is found by the place of the weights in memory, their size and device. The place is not trusted: before every use, also inside a recorded program, the GPU computes a mark of all the weights and copies them again if the mark differs, so new values at the same place, written over the old ones or in another tensor, are noticed. The mark is a sum of the weights, four at a time as one 64-bit number, times odd numbers, modulo 2^64: a change within one group of four always changes it; changes in several groups are missed only if they cancel, by chance about once in 2^64. It is not a guarantee against changes made on purpose to cancel; `CSPEC_KEEP=0` switches keeping off.

# The same bits for the whole model (December 30, 2026)

**In the range measured, two Qwen3 models, 8 prompts, a Xeon CPU and an A100, every operation and every final score is the same, bit for bit.** Measured, not proved; software, no chip. Tables, speed and quality: https://yoonsulee.org/compute#d2026-12-30-bits . Raw record: [`results/bits_2026-12-30.txt`](results/bits_2026-12-30.txt); `page_numbers.py` takes every figure of that page from it again. What each operation computes and where it rounds: the head of `same.py`.
Speed of December 31, 2026: 2.26 against 2.31 ms (0.6B) and 3.71 against 3.87 ms (1.7B) for one new token, ours against the fastest ordinary PyTorch we could set up, compiled, recorded and with the same loop, on one A100, December 31, 2026; long texts 18.8 and 15.2 % of ordinary PyTorch: [entry](https://yoonsulee.org/compute#d2026-12-31-token). On an AMD MI300X: 114.8 and 104.6 % of the fastest ordinary PyTorch we could set up there, one token at a time (0.6B and 1.7B); long texts on the A100 and the MI300X: 11.1 to 30.1 % of that fastest PyTorch and 33.7 to 117.1 % of ordinary PyTorch, December 31, 2026: [entry](https://yoonsulee.org/compute#d2026-12-31-long). The first version was slower than ordinary PyTorch: 4.5 times (0.6B) and 5.1 times (1.7B) on the A100, 4.8 times on the Xeon (0.6B). These come from separate runs, and speeds can differ by more than 15 % from run to run (added December 30, 2026). A newer version, not public yet, measured side by side with ordinary PyTorch in three jobs: 15.0 to 15.6 % of its speed for new tokens (0.6B), so slower than this one's figures; [record](results/speed_2026-12-30.txt), [why, and what comes next](https://yoonsulee.org/compute#d2026-12-30-speed) (added December 30, 2026).

# Version 1.1: every bf16 linear layer rounded correctly

December 30, 2026. **This was run with a software model that matched the circuit in tests, not with hardware.** No chip and no FPGA has been built.

```
python cspec.py generate.py Qwen/Qwen3-0.6B cuda 56      # generate.py is an ordinary Hugging Face script and does not know about the unit
```

`cspec.py` gives the PyTorch operator `aten::linear` another implementation for bf16 inputs without a bias. We chose this way because the script stays as it is. `torch.compile` needs a call in the script, a new device would need every operation, and IREE is a larger step that we keep for later.

## What the unit in software is

`unit.h` is the recommended unit of version 1.1 (scale only up, window 38, `up38`) with its output circuit, in plain C integers. The same text is compiled for the CPU and, by NVIDIA's run-time compiler, for the GPU.

| Compared | Inputs | Result |
|---|---|---|
| software unit with the Lean definition, after each step and at the output | 140,000 of 140,000, 14 seeds | 0 mismatches |
| the same steps with the Verilog file that was synthesized | 112,000 of 112,000 | 0 mismatches |
| whole sums, computing again included, with exact fractions in Python | 28,000 of 28,000 | 0 wrong |
| whole matrix products with subnormal numbers, infinities and NaN planted, on CPU and GPU | 2,880 of 2,880, three seeds each | 0 mismatches; all 720 marked outputs stopped at the entrance |
| broken on purpose: software; Verilog | 1,000; 112,000 | 80 and 5,076 mismatches, caught |

This is a test, not a proof.

**Computing again.** That it always ends on the unit is **not proved** for the recommended design. The software therefore has a fixed limit of 8 passes; beyond it the output is computed once exactly in software. So an answer always comes, and it is not wrong without a sign: an output counts as settled only if both ends of its error interval round to the same number.

| Where | Outputs | Undecided at first | Settled on the unit | Went to exact software | Most passes |
|---|---|---|---|---|---|
| four orders, window 38: `model` | 170,208 | 1 | 1 | 0 | 2 |
| `last` | 170,208 | 1 | 1 | 0 | 2 |
| `cancel` | 170,208 | 40 | 40 | 0 | 2 |
| `pair` | 170,208 | 2,047 | 2,047 | 0 | 3 |
| Qwen3-0.6B, whole run, GPU | 35,345,408 | 136 | 136 | 0 | 3 |
| Qwen3-0.6B, CPU | 35,345,408 | 148 | 148 | 0 | 3 |
| Qwen3-1.7B, whole run, GPU | 45,982,976 | 615 | 615 | 0 | 5 |
| Qwen3-1.7B, CPU | 45,982,976 | 652 | 652 | 0 | 5 |
| **sums made hard on purpose** | 28,000 | 6,298 | 4,718 | **1,580** | 7, then software |

In the four orders and on both models every undecided output was settled on the unit. In the sums made hard on purpose it was not: 1,580 of 28,000 went to exact software. All answers in the table that were compared with exact arithmetic were right; for the two whole runs that was done on the GPU. The four orders were measured with the Python model of the unit, the rest with the software unit in `pytorch/`.

**At the entrance** rows and columns with a subnormal number, an infinity or a NaN are found before the product; their outputs go to exact software and are counted.

## Qwen3-0.6B

One prompt, greedy choice. A100-PCIE-40GB and Xeon Gold 6238R, PyTorch 2.8.0+cu126, transformers 4.57.1. Every count below came out the same in two runs.

- Prompt 23 tokens, 56 new tokens, so 78 positions were computed and the next token was chosen 56 times.
- 197 of 197 linear layers went through the unit: 28 each of `q_proj`, `k_proj`, `v_proj`, `o_proj`, `gate_proj`, `up_proj`, `down_proj`, and `lm_head`. 11,032 calls, 35,345,408 outputs, 43,063,967,744 products. None was left to PyTorch.
- **Checked against exact arithmetic, on the GPU: 35,345,408 of 35,345,408 outputs, 0 wrong.**

| | GPU | CPU |
|---|---|---|
| "Not sure" in the first pass | 136 | 148 |
| settled by computing again | 136 | 148 |
| most passes needed | 3 | 3 |
| computed exactly in software | 0 | 0 |
| stopped at the entrance | 0 | 0 |

On the GPU the 136 were: `down_proj` 55, `up_proj` 33, `gate_proj` 29, `o_proj` 15, `k_proj` 3, `lm_head` 1. The two columns differ because the inputs of the layers differ, for the reason below.

## Qwen3-1.7B

The same script and machine, 46 new tokens, 68 positions, 197 of 197 linear layers, 9,062 calls.
**Checked against exact arithmetic, on the GPU: 45,982,976 of 45,982,976 outputs, 0 wrong.** "Not sure": 615 on the GPU (the same in two runs), 652 on the CPU (one run). Most passes 5, in software 0, stopped at the entrance 0. The first difference between CPU and GPU is again `cos`, 248 of 2,944 values.
Seconds, one run: GPU 1.75 with ordinary PyTorch, 10.58 with the unit; CPU 5.69 and 33.26.

## Are CPU and GPU the same, bit for bit?

**Version 1.1: the linear layers are the same; the whole model was not yet, and the first difference was `cos`.** Since then the rest was done too, see the section above.

| | Ordinary PyTorch, CPU against GPU | With the unit, CPU against GPU |
|---|---|---|
| Linear layers on the same inputs, 11,408,000 outputs | 7,240 differ | **0 differ** |
| Text and tokens | same | same |
| Final scores (logits), 56 steps | equal in 0 | equal in 0 |
| First operation with a different result | `cos`, 248 of 2,944 values | `cos`, 248 of 2,944 values |

On those same inputs ordinary PyTorch was not correctly rounded in 1,435 outputs on the CPU and 7,056 on the GPU.
`cos` is the fp32 cosine of the rotary positions, the third operation compared. Everything after it gets different inputs. The comparison on the same inputs was made with the unit for any input (`up38all`).

**Not done by the unit,** but by PyTorch as usual: embedding; fp32 normalization (square, mean, reciprocal root, product); `cos`, `sin` and the product of the rotary positions; bf16 products and sums between tensors; the attention product and softmax; `silu`. These are the places where chips can still differ. Removing them one by one, from the front, is the next step.

## Speed

A software model of a circuit is slow, and this one is. Seconds for the 56 tokens, two runs:

| | GPU | CPU |
|---|---|---|
| ordinary PyTorch | 2.54, 1.94 | 3.81, 3.84 |
| with the unit | 8.76, 8.73 | 15.53, 15.56 |

## Limits

This section: two models, one prompt, one GPU type. A run on an H100 is waiting for a machine (**added December 30, 2026:** [it has been run since](https://yoonsulee.org/compute#d2026-12-30-one); [records](results/)). Inference only. AMD had not been tried. **Added December 30, 2026:** AMD has been tried since, see [the section on the MI300X](#the-same-bits-on-an-amd-mi300x-december-30-2026).

Files: `unit.h` the unit; `unit_cpu.cpp` for the CPU; `cspec.py` the connection; `generate.py` the script; `measure.py`, `compare.py` counts and comparisons; `test_unit.py`, `test_matmul.py` the tests. `test_unit.py` expects our folder layout and is here to be read.
