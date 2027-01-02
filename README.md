# compute-spec

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25794883.svg)](https://doi.org/10.5281/zenodo.25794883)

- **Paper (latest version):** https://doi.org/10.5281/zenodo.25794883
- v1.1: https://doi.org/10.5281/zenodo.25804762
- v1.0: https://doi.org/10.5281/zenodo.25794884

To cite, use the DOI of the version that you read; see the end of this page.

**Today: two small language models, code unchanged, give the same bits on an Intel CPU and on NVIDIA and AMD GPUs, for the 8 prompts we tried. Both also give them on an Apple M4 CPU and an AWS Graviton4 CPU, and read them with the same bits on a Google TPU, an AI chip, where each also wrote 32 words for one prompt. On an Apple M4 GPU, with hand-written whole-number code (way D, not printed from the definition), both models read the 8 prompts with the same bits too. For one operation, C, CUDA and HIP code now comes from one definition, with a proof up to the letters of the code. A fast GPU kernel now comes from it too, with a proof that covers its error bound. On a CPU and on an NVIDIA A40, every floating-point operation of both models now runs as code printed from its definition (C, and CUDA from the same programs), proved up to the letters of the code, sine and cosine included; this is about 1.7 to 2.5 times slower than ordinary PyTorch on the A40 and 4 to 6 times on a CPU.** One new token at a time, on an NVIDIA A100 and on an AMD MI300X, it is a little faster than the fastest ordinary PyTorch we could set up on each. Long texts are slower: 11.1 to 30.1 % of the speed of that fastest PyTorch, and 33.7 to 117.1 % of the speed of ordinary PyTorch. No chip has been built. [Figures](https://yoonsulee.org/compute#d2026-12-30-one)

Speed: 2.26 against 2.31 ms (0.6B) and 3.71 against 3.87 ms (1.7B) for one new token, ours against the fastest ordinary PyTorch we could set up, compiled, recorded and with the same loop, on one A100, December 31, 2026: [entry](https://yoonsulee.org/compute#d2026-12-31-token), [how to run it](pytorch/README.md). On an AMD MI300X: 114.8 and 104.6 % of the fastest ordinary PyTorch we could set up there, one token at a time (0.6B and 1.7B); long texts on the A100 and the MI300X: 11.1 to 30.1 % of that fastest PyTorch and 33.7 to 117.1 % of ordinary PyTorch, December 31, 2026: [entry](https://yoonsulee.org/compute#d2026-12-31-long), [records](pytorch/results/long_texts_2026-12-31/). Before that, Qwen3-0.6B on an A100: 15.0 to 15.6 % of the speed of ordinary PyTorch for new tokens, measured side by side in the same job, three jobs, December 30, 2026, with a version between the first and the one here now. The figure before, from two different jobs (December 30, 2026): about 22 %. [Why, and what comes next](https://yoonsulee.org/compute#d2026-12-30-speed). On an MI300X, December 30, 2026, with the new kernel: 59.8 and 60.3 % for new tokens, 19.4 and 16.5 % for long texts (0.6B and 1.7B, each against ordinary PyTorch on the same chip). On an H100, December 30, 2026: 52.5 to 54.1 % for new tokens, 13.3 to 17.4 % for long texts (both models, both attention versions, one job). [Table](https://yoonsulee.org/compute#d2026-12-30-amd)

PyTorch code should run unchanged on any maker's chip and give the same answer. Today it often does not: chips round and add numbers in different orders. We give every operation one exact definition, so that the answer no longer depends on the chip. The software comes first; the circuits we have proved are open blueprints for anyone to use.

In this repository: that software, machine-checked error theorems for matrix products, written in Lean 4 with Mathlib, and circuits printed from them.

## One definition, code generated from it

December 31, 2026. For multiply, add and round once, C, CUDA and HIP code now comes out of one definition in Lean, with a proof up to the letters of the program; the kernel gave the right bits in every place compared on three NVIDIA cards and an AMD MI300X: [`generate/`](generate/README.md), [the entry](https://yoonsulee.org/compute#d2026-12-31-gen). A second kernel from the same definition is fast (fp64 first, with a proved error bound): [`generate/fast/`](generate/fast/README.md), [its entry](https://yoonsulee.org/compute#d2026-12-31-fast). The compilers and the chips are tested, not proved. The smaller language model in whole numbers only, for a TPU: [`tpu/`](tpu/README.md). Which way of computing was compared on which chip, and what is not known yet: [the entry](https://yoonsulee.org/compute#d2026-12-30-one).

Ordinary PyTorch, for comparison (January 1, 2027): the plain bf16 model on the same 256 tokens gives other bits on an Apple M4 CPU than on an Intel Xeon 6760P. At the inputs of the linear layers of Qwen3-0.6B, 43,045,034 of 51,380,224 numbers differ, most by about one step of bf16 in the first layer and more from layer to layer. Different bits, not a worse answer. With our definition the two CPUs give the same bits: [record](fv2/results/layers_2027-01-01/apple_m4_cpu/inputs_made_again.txt), [entry](https://yoonsulee.org/compute#d2027-01-01-chips).

January 1, 2027. On a CPU, every floating-point operation of Qwen3-0.6B and Qwen3-1.7B now runs as C printed from its definition in Lean: 14,777 of 14,777 in all four full runs. Every printed file except sine and cosine is proved up to its letters; those two give the right answer on all 2^32 inputs and their proof is in progress. PyTorch still moves numbers and keeps the integer records of generation; the compiler, the chip and the connecting code are trusted. It is slow (154 s against 36 s for ordinary PyTorch, Qwen3-0.6B, the whole test). [`generate32/`](generate32/README.md), [`One/G/`](One/G), [the entry](https://yoonsulee.org/compute#d2027-01-01-allops).

January 1, 2027, later: sine and cosine are proved too, and the same Lean programs print CUDA and HIP. On an NVIDIA A40 every floating-point operation of both models ran as the printed CUDA: 14,777 of 14,777 in all four full runs, about 1.7 to 2.5 times slower than ordinary PyTorch in the same test. HIP is compiled only. Results are in [generate32/results](generate32/results); [the entry](https://yoonsulee.org/compute#d2027-01-01-allgpu).

## Try it on your chip

Does your CPU or GPU give the same bits as ours, for a whole language model with its code unchanged? One command, about a minute after the download:

```
pip install torch==2.8.0 transformers==4.57.1
git clone https://github.com/Edward388/compute-spec && cd compute-spec/pytorch
python check_chip.py
```

The first line says `SAME: 1,848 of 1,848` or where the first difference is. No CUDA is needed. Then [tell us which chip it was](https://github.com/Edward388/compute-spec/issues/new?template=chip-result.yml), same or different.
[More: the full test, AMD, what is compared](pytorch/README.md#try-it-on-your-chip).

## Version 1.1 in short

- **No number `H` any more.** The error bound comes from the unit's own register. Nothing has to be supplied by software.
- **Cost:** 1.21 times ordinary fp32 accumulation with 3 stages, 1.20 with 2 (area x time, both built the same way, Nangate45, estimates after placement).
- **"Not sure" (worst case measured, two models):** 0.002 % in the order of the model, 1.45 % in an order made hard on purpose (`pair`). Wrong among decided answers: 0.
- **Proved to the end:** from the bf16 inputs to the printed bf16 number. If the unit is sure, the number is the exact sum rounded once.
- **Compared down to the gates:** the synthesized circuit equals its Verilog for all inputs, after placement and after routing (checked by tools).
- **Qwen3-0.6B** ran with its code unchanged through a software model that matched the circuit in tests: 35,345,408 outputs of linear layers, 0 wrong; the same with Qwen3-1.7B, 45,982,976 outputs. With the other operations given one definition too, every operation and every final score of both models is the same bit for bit on a Xeon CPU and an A100, in the range measured (8 prompts each). [More](pytorch/README.md)

**Recommended design: one.** Scale only moves up, window 38, fixed adder rows (`up38_fix`), 50 register bits, 8 products per step.
**Conditions:** no subnormal numbers, infinities or NaN among the inputs, and at most 2^20 (1,048,576) products. The check for such inputs belongs at the entrance of the matrix unit, once for all accumulators; that is stage 2 and not built. If no condition is wanted: `up38all_fix`, which takes any bf16 input.

## The goal

An open alternative to CUDA: PyTorch code that runs unchanged on chips from any maker, with answers that carry a proof. No one owns it, and anyone can use it.

**What is different here:** the project does not stop at proving the parts. It goes on until unchanged code gives the same answer on any chip. We are not there yet.

We build it from the bottom up. Stages 2 and 3 now run side by side: the software uses a model of the circuit until the matrix unit exists.

| Stage | What we build | Done when | Status |
|---|---|---|---|
| 1. Arithmetic | An accumulator proved never to be wrong without saying so | Proof, Verilog and measured area are public | done December 30, 2026: [version 1.0](https://github.com/Edward388/compute-spec/releases/tag/v1.0), [measurements](synth/RESULTS.md); [version 1.1](https://github.com/Edward388/compute-spec/releases/tag/v1.1), [measurements](synth/UNITS_V11.md) |
| 2. Matrix unit | Many accumulators working as one unit | A matrix product runs in simulation, then on an FPGA | first step proved December 30, 2026: a tile of accumulators, [`KC/Tile.lean`](KC/Tile.lean). With one output circuit for all results, everything read in the same clock: [`KC/Whole.lean`](KC/Whole.lean), its Verilog compared by simulation up to 4 x 4. Computing "not sure" results again: not yet. FPGA: not yet. Circuit work waits; the software comes first |
| 3. Software | A connection from PyTorch to the unit, through an existing open compiler | A small language model runs with its code unchanged | [first result December 30, 2026](pytorch/README.md): Qwen3-0.6B runs unchanged through **a software model that matched the circuit in tests**; no hardware yet; [also in whole numbers only, on a Google TPU](tpu/README.md), reading prompts |
| 4. Many chips | The same connection for NVIDIA and AMD | One program, several chips, each answer with its certificate | begun: [the same bits on a CPU and an A100](pytorch/README.md), in software, December 30, 2026; [and on an AMD MI300X](pytorch/README.md#the-same-bits-on-an-amd-mi300x-december-30-2026); [on three more NVIDIA GPUs and a Google TPU](https://yoonsulee.org/compute#d2026-12-30-one); [both models on a Google TPU and on an Apple M4 and an AWS Graviton4 CPU](https://yoonsulee.org/compute#d2027-01-01-chips), January 1, 2027. [Reading on an Apple M4 GPU](https://yoonsulee.org/compute#d2027-01-01-applegpu), January 1, 2027. [C, CUDA and HIP code from one definition](generate/README.md), for one operation, with a proof up to the letters, run on NVIDIA and AMD, December 31, 2026. [Every floating-point operation of Qwen3 printed from its definition](https://yoonsulee.org/compute#d2027-01-01-allops) and proved up to the letters of the code, run on a CPU and, [as CUDA, on an NVIDIA A40](https://yoonsulee.org/compute#d2027-01-01-allgpu), January 1, 2027. Certificates: not yet |
| 5. Community | Chips and operations added by others | Someone outside the project adds one | planned |

Moved to v1.1: do the gates that come out of synthesis equal the Verilog that goes in? Six designs were tried; all timed out at 600 s, so this is not yet known. Two deliberately broken circuits were caught. **Added December 30, 2026:** circuits synthesized with borders between their parts passed, up to the gates after placement; for the circuits of the published tables it was not known then. **Version 1.1:** for the recommended design the answer is yes: the very circuit of the table equals its Verilog, with 2 and 3 stages, down to the routed gates. For the circuits of the version 1.0 tables it is still not known. See [`check/GATES.md`](check/GATES.md).

## Open to everyone

This project is not run for profit. It is pure research: we want to know what a machine must do for its answers to be trusted, and to share whatever we find.

- **Everything is open source.** Proofs, circuits, code, measurements and mistakes are all published.
- **No monopoly.** We hold no patents on this work and do not plan to file any. No one, including us, should be able to lock others in.
- **Use it for anything.** Study it, change it, build on it, sell what you build. Please keep the notice and cite this project.
- **Work with us.** Students, researchers, engineers and companies are all welcome. No affiliation or degree is needed. Take a stage, add a chip, check a proof, or tell us where we are wrong.

To start, open an issue on [GitHub](https://github.com/Edward388/compute-spec). See `CONTRIBUTING.md`.

Related patents held by others exist, and our license does not grant rights under them.

## What is proved, compared, tested, and missing

| Kind | What |
|---|---|
| **Proved in Lean** | - If the unit is sure, the printed number is the exact sum rounded once: recommended unit with normal or zero inputs, and the variant for any bf16 input<br>- No number from outside is needed for the error bound<br>- The order of additions does not change a fixed-width sum<br>- A tile of many accumulators, from any state after one clock of reset |
| **Compared by tools, no differing input** | - Lean's reference, Verilog, gates after placement, gates after routing: eight circuits<br>- Output circuit with its selector: Lean's reference and Verilog, and down to the gates after placement |
| **Tested or measured** | - The tile 2 x 2 in Verilog against Lean, clock by clock: 322,284 of 322,284 register values, 0 different; 17 kinds of broken circuits noticed ([record](stage2/GRID_TEST_2026-12-30.txt), `stage2/grid_test.sh`)<br>- The software unit against Lean (140,000 steps) and against the Verilog (112,000 steps)<br>- Adding up the passes, and the exact routine in software<br>- Two models with unchanged code, every linear output checked on the GPU<br>- Area, time and undecided rates |
| **Not there yet** | - Proof that computing again always ends for the recommended unit<br>- Proof for adding up the passes<br>- Proof of the printer from Lean to Verilog<br>- The rest of the matrix unit: shared output circuit, computing again, input check at the entrance<br>- The whole model equal bit for bit on more than two kinds of chip<br>- FPGA, chip, power |

## What this project is about

**A narrow accumulator, a signal when it is not sure, computing again on the same circuit, comparison down to the gates, and the measured cost of all that.**

Proved circuits for bf16 and proved matrix circuits are **not** unique to this project. The closest work we know of:

| Work | What it does | Where it overlaps with us | What is different |
|---|---|---|---|
| [S. Singh, systolic FP16 matrix multipliers](https://satnam6502.github.io/systolic-matrix-mul-fv/), November 2026 | Matrix units from 4 x 4 to 64 x 64 in SystemVerilog, proved in Lean 4 with control and reset, for all FP16 inputs | A matrix unit proved in Lean. There it is further than we are: our matrix unit is not built yet | Exact accumulator of full width (85 bits for 4 x 4), so nothing to signal; the exact sum is not rounded back; the reports we read give no area |
| [ARCH, S. Zhao, arXiv 2607.23715](https://arxiv.org/abs/2607.23715), July 2026 | fp32 and bf16 operators from one description to SystemVerilog, SMT and Lean 4 | bf16 circuits proved in Lean, one definition printed as Verilog and the printing checked by tools, figures for Nangate45 | Single operations, not sums of many products; no status flags |
| [Ledoux and Casas](https://arxiv.org/abs/2406.02579), 2022 to 2024 | Generator for matrix units on FPGAs with a fixed-point accumulator of chosen width, bf16 included | Narrow accumulators, rounded once, in a matrix unit | We found no proofs and no signal when the width was not enough |

Within what we searched on December 30, 2026 we found no matrix unit that does all of the above. The search had gaps: arXiv, web and patent searches, IEEE and ACM only through Crossref, and it missed ARCH at first.

## Where this repository stands

**So far this is a reference specification, a set of theorems and a circuit, written in Lean. No kernel on any real chip has
been certified with it.**

## What is proved

The reference is the exact real matrix product. A kernel is described by how it rounds and
by the order in which it adds (any binary tree that uses every term once).

| Theorem | Statement |
|---|---|
| `KC.matmul_certified` | Each output entry is within an explicit bound of the exact real value. |
| `KC.matmul_cross_chip` | Two kernels differ by at most the sum of their two bounds. |
| `KC.DotKernel.cross_chip_eq` | If the exact value is far enough from a rounding boundary, two kernels that store with the same rounding return the same number, for the same inputs. |
| `KC.fma_error` | The bound for kernels built from fused multiply-adds, in any tree order, started from zeros or products. |
| `KC.fmaChain_certified` | The bound for the plain loop `s := fma(a_i, b_i, s)` started from 0, including a rounded store. |
| `KC.fmaChain_eq_rounded_ref` | That loop returns the rounded exact value when the exact value is far enough from a rounding boundary. |

The rounding constants are parameters: 2^-24 describes fp32, 2^-8 describes bf16.

### Units that align and cut (`KC/Block.lean`, `KC/Window.lean`, `KC/Width.lean`, `KC/Sound.lean`)

A unit aligns its terms to the largest one, keeps `w` bits, cuts toward zero and adds exactly.

| Theorem | Statement |
|---|---|
| `KC.BlockUnit.block_error` | Error bound of one aligned block, with the chip's window and cuts as parameters. Model and paper proof: Certunda, arXiv 2612.12468. |
| `KC.width_iff` | Three or more terms of both signs, any length, any set of terms: software that sees the sum of the cut terms, the scale and one "something was lost" flag can always name the rounded exact sum if and only if the window covers the full range. |
| `KC.format_width_out` | The same for products of a floating-point format, with an output format that has a smallest step: four or more products need `w >= 2p + 2(b-a)`. |
| `KC.bf16_width_out` | For bf16 products and bf16 output this is 522 bits. |
| `KC.register_fits` | Sign and carries are not in `w`: the sum of `n` cut terms is at most `n * 2^w` steps, so a register needs about `log2 n` carry bits and a sign bit more. |
| `KC.flags_never_wrong` | If software answers only when its whole error interval rounds to one number, every answer it gives is the rounded exact sum. |
| `KC.blocks_never_wrong` | The same for many blocks added exactly. |
| `KC.run_never_wrong` | The same for block after block into an accumulator that is itself cut, when two running bounds, one per direction, are kept next to it. About the arithmetic, not about a circuit. |

### A circuit for one block (`KC/Circuit.lean`)

The circuit is defined from adders, shifters, comparators and multiplexers with stated bit widths.

| Theorem | Statement |
|---|---|
| `KC.Hw.block_never_wrong` | One block of products: the circuit's sum is the exact sum of the cut products, its two flags are raised whenever the assumption of `flags_never_wrong` needs them, so an answer that is given is the rounded exact sum. Any format, window and block size that fits the stated widths. |
| `KC.Hw.block_exact` | If the window covers all exponents, the circuit's output is the exact sum. |
| `KC.Hw.prod_val` | The multiplier in front of it is exact. |

### The whole unit: many blocks, one flag (`KC/Unit.lean`, `KC/Accum.lean`)

The register holds a sign, `w` significand bits, an exponent and one flag. Each step lines up the old sum and `n`
products, adds, and brings the sum back to `w` bits. Carry bits exist only inside the adder.

| Theorem | Statement |
|---|---|
| `KC.Hw.unit_exact` | After any number of blocks, up to the product count the exponent field has room for: if the flag is 0, the register holds the exact sum of all products. Bits cut while lining up and bits cut when the sum is brought back to `w` bits are both covered. |
| `KC.Hw.flag_stays` | A raised flag is never lowered by later blocks. |
| `KC.Hw.bf16_sizes36`, `KC.Hw.bf16_sizes38` | The conditions hold for bf16 with windows of 36 and 38 bits, 8 products per step and up to 2^20 (1,048,576) products. |

This is the design with one flag (48 register bits for a 36-bit window). For the design with two running bounds, `lossStep`, only the
arithmetic is proved (`KC.run_never_wrong`), not the circuit. Limit on length: with largest product exponent `E`, `c` carry bits and an
exponent field of `ew` bits, up to `2^L` products as long as `E + L + 1 + c < 2^ew`.

When the flag is 1, software needs an error bound (`KC/Bound.lean`):

| Theorem | Statement |
|---|---|
| `KC.Hw.unit_never_wrong` | Any number of steps `T` of `n` products. Software uses error 0 if the flag is 0 and `T * (4(n+1) + 2) * H / 2^w` if it is 1, and answers only when the whole interval rounds to one number. Every answer it gives is the rounded exact sum. |

#### Read this before using the flag: the number `H`

**What it is.** When the flag is 1 the register may be off, and `H` sets how far. It has to come from software; the circuit does not check it.

**If `H` is too small, a wrong answer can be accepted, and nothing warns you.** If it is too large, answers stay right but the unit is undecided more often.

**The way to use** (`KC.Hw.never_wrong_fp64`, `KC/Safe64.lean`). For bf16 inputs, in fp64:

```
X = sum of x[i]^2     Y = sum of w[i]^2      (any order, up to 1,048,576 entries)
H = 1.02 * (sqrt(X) * sqrt(Y))               (if stored in fp32: round UP)
```

Squares of bf16 numbers can neither overflow nor underflow in fp64, so nothing is assumed about that, and the 2 % covers all roundings on the way. `sqrt(Y)` is computed once per weight column.
It holds for up to 14,128,181 steps of 8 products with a 36-bit window and 56,512,727 with 38 bits.

**Conditions.** No input may be infinite, NaN or subnormal; zero is fine. If software first replaces subnormal inputs by 0, every decided answer is the correctly rounded
exact result **for the inputs after that replacement**, not for the original ones.

**Second way, norms in fp32** (`KC.Hw.never_wrong_euclid_computed`, `KC/Safe.lean`). The same formula, but **you** have to make sure that no square, sum, root or product
overflows or underflows, and that at most 83,883 roundings follow each other in a sum. Squares of small bf16 numbers do underflow in fp32.

| Theorem | Safe choice |
|---|---|
| `KC.Hw.never_wrong_fp64` | As above. No assumption about underflow. |
| `KC.Hw.never_wrong_euclid_computed` | As above in fp32 or any format, with the assumption on underflow. |
| `KC.Hw.never_wrong_euclid` | 1.02 times the exact norms: up to 35,458,966 steps (window 36) and 141,835,865 (window 38). |
| `KC.Hw.never_wrong_from_inputs` | `H = 2 * A`, with `A` at least the sum of the absolute values of all products. |
| `KC.Hw.never_wrong_from_norms` | `H = 2 * X * Y`, with `X` at least every absolute value in the row and `Y` at least the sum of the absolute values in the column. |

(There were no subnormal inputs in the models we measured.) Any larger `H` is safe too.
Not proved: that a given program follows these steps, and that it computes the interval itself without rounding errors. How `H` changes the undecided rate is in `synth/RESULTS.md`.

### Towards version 1.1: no number `H` needed, and computing again always ends (`KC/Peak.lean`, `KC/Up.lean`, `KC/Passes.lean`)

Not part of version 1.0. Proved for circuits defined in Lean. Their Verilog has been compared with Lean, and area and time are measured: [`synth/UNITS_V11.md`](synth/UNITS_V11.md). By the rule fixed beforehand the unit whose scale only moves up, with **window 38**, is the choice for version 1.1
([`measure/ORDERS.md`](measure/ORDERS.md)). With fixed adder rows its gates have been compared with its Verilog for 2 and 3 stages, so by the rule **it is now the default**, in place of version 1.0.

| Theorem | Statement |
|---|---|
| `KC.Hw.never_wrong_peak` | The unit of version 1.0 with one more exponent in the register, the largest scale used so far. Software takes the error to be 0 if the flag is 0 and `T * (n + 2)` steps of that scale if it is 1. Every answer it gives is the rounded exact sum. Nothing has to be supplied from outside. |
| `KC.Hw.never_wrong_up` | The same for a unit whose scale only moves up. The exponent in the register is then the largest scale itself, so no second exponent is stored. |
| `KC.Hw.bf16_sizesUp` | The conditions hold for bf16, 8 products per step, windows of 24 to 40 bits, up to 2^20 (1,048,576) products. |
| `KC.Hw.passes_exact` | An undecided output is computed again in passes, each taking the products whose exponents are within `D` of the largest one left. If `2^D * products < 2^(w - 15)` for bf16, no pass raises the flag, after a fixed number of passes nothing is left, and the registers of the passes add up to the exact sum. |
| `KC.Hw.bf16_passes36` | bf16, window 36, fewer than 8,192 products: `D = 8`, and 64 passes always suffice. This is the worst case; on the models we measured 3 passes were the most. |

**Assumptions left.** `H` is gone for `never_wrong_peak` and `never_wrong_up`; `passes_exact` does not use it, because the flag stays off. The condition on inputs is still there for all of them: no subnormals, infinities or NaN.
Also as before: up to 2^20 (1,048,576) products, and software computes the interval from the registers without rounding errors of its own (not proved). For the passes, choosing the products of each pass happens outside the unit.

### Any bf16 input (`KC/Subnormal.lean`, `KC/Full.lean`, `KC/Check.lean`)

| Theorem | Statement |
|---|---|
| `KC.Hw.sure_is_right` | **For any bf16 inputs whatever: if the unit does not say "not sure", its answer is the exact sum of the products, rounded once to bf16.** |
| `KC.Hw.runFull_snd` | The added bit is on exactly if an infinity or a NaN came in. |
| `KC.Hw.operand_val` | The operand built from the stored fields is the stored number, subnormal or not. |
| `KC.Hw.finishS_sound` | The output circuit also rounds to subnormal bf16 numbers, and is right whenever it is sure. |
| `KC.Hw.sure_is_right_check` | The same first sentence for a unit that refuses subnormal numbers, infinities and NaN with a check, instead of reading subnormal numbers. |

The only limit is the length: up to 2^20 (1,048,576) products. This is about the unit whose scale only moves up, 8 products per step, windows of 30 to 40 bits, with one more register bit (51 for window 38): `up38all`.
Half to even; infinity is printed exactly if the rounded sum is too large. **The conditions of version 1.0 have not changed**: they are about another unit.
**A check inside every accumulator was measured and dropped:** against `up38all_fix` it needs 1.0 % less area x time with 3 stages, which is within the noise, and 3.1 % more with 2. The check belongs at the entrance of a matrix unit, once for all accumulators, and `sure_is_right_check` is kept for that.
Costs: [`synth/UNITS_V11.md`](synth/UNITS_V11.md).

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

In the four orders and on both models every undecided output was settled on the unit. In the sums made hard on purpose it was not: 1,580 of 28,000 went to exact software. All answers in the table that were compared with exact arithmetic were right; for the two whole runs that was done on the GPU. The four orders were measured with the Python model of the unit, the rest with the software unit in `pytorch/`. `passes_exact` and `bf16_passes36` above are about the unit of version 1.0.

### The same unit with an fp32 output (`KC/Out32.lean`)

`sure_is_right32`: for any bf16 inputs, up to 2^20 products, windows 30 to 40, 8 products per step: if the unit with the fp32 output does not say "not sure", its answer is the exact sum rounded once to fp32. Subnormal results and results too large for fp32 are included. This is a theorem about the circuit defined in Lean; its Verilog has not been printed or compared yet.

### Many accumulators together: the tile (`KC/Grid.lean`, `KC/Cell.lean`, `KC/Tile.lean`, `KC/Restart.lean`)

Stage 2, first step. Operands move, sums stay: cell `(i, j)` adds up entry `(i, j)` of the matrix product. With `S` pipeline stages `S` sums take turns in every cell, so nothing waits. No computing again and no shared output circuit yet.

| Theorem | Statement |
|---|---|
| `KC.Hw.tile_right_after_reset` | **Whatever is in the registers when the power comes on: after one clock of reset, every number the tile gives without "not sure" is the exact sum of its products, rounded once to bf16.** |
| `KC.Hw.tile_right` | The same from a clean start. Any number of rows, columns and stages, any bf16 inputs, any length, pauses anywhere, other matrices directly before and after. |
| `KC.Hw.tile_restart` | One clock of reset and `F` clocks of waiting (`F` at least rows + columns + stages; the tile counts them itself) give exactly the clean start, whatever stood in the registers and on the wires. |
| `KC.Hw.count_exact` | The step counter hands over the number of valid steps of its own column, or "more than 131,072". It is never too small without saying so, and starts again with every matrix. |
| `KC.Hw.ring_turns`, `KC.Hw.held_result` | Sums that take turns in one cell do not mix; a finished sum goes to a second register and the next matrix starts from the beginning. |
| `KC.Hw.up_idle` | A pause (zeros coming in) changes no register: scale, sign, significand, flag; also with the flag on and with sum 0. |

What the theorems take as given is how the tile is driven: the mark "last step" comes with the last step of each matrix, for all `S` columns in turn, and not before. Pauses are not counted; in a clock that is not valid the circuit itself puts zeros in. More than 131,072 steps (2^20 products) turn on "not sure".
In Lean the loop register of a cell is one value; how the printed Verilog spreads it over its pipeline registers is compared by simulation, not proved.

### The tile with one output circuit (`KC/Whole.lean`)

All `R C S` results of a matrix are read by one output circuit, one per clock. The number of steps travels through registers and arrives together with its sum; sum, number of steps, warning, result number and matrix number are read from one register in one clock.

| Theorem | Statement |
|---|---|
| `KC.Hw.unit_right` | **Every answer given without "not sure" is the exact sum of the valid products of its own row, column, turn and matrix, rounded once to bf16; its matrix number counts the matrices up to the end of this very one, so a mark that comes later cannot shift it.** Nothing is assumed about the marks or the valid bits: the two assumptions of `tile_right`, about the marks and about reading at different times, are gone. |
| `KC.Hw.every_answer_once` | Whoever marks whole steps and waits for the signal `room` before a last step gets, for every matrix, all its results: one per clock, each exactly once, in order, with its result number and matrix number. A result that is "not sure" has its place too. |
| `KC.Hw.room_enough` | Whoever waits for the signal `room` before a last step, and marks whole steps, never sets the warning. |
| `KC.Hw.empty_is_zero` | A matrix without a single valid step gives exactly 0, and says so with certainty. |

If the next matrix ends before all results have been read, or a mark is in the wrong place, the warning comes on and stays until a reset: every answer from then on is "not sure". Its result number `n` and matrix number `q` (modulo 256) tell from where to compute again.
Left as assumptions: at least one pipeline stage; one clock of reset after power-on, and `F` clocks of waiting, `F` at least rows + columns + stages (the circuit counts them itself); the inputs are 16-bit bf16 patterns. The theorem is about the circuit in Lean; the printed Verilog is compared with it by simulation (`stage2/unit_test.sh`). **There is no circuit yet that computes "not sure" results again.**
Simulation: 48 runs of the right circuit, 591,856 of 591,856 values equal, no wrong answer; 12 circuits broken on purpose, each noticed where it had to be. Records: `stage2/results/unit_run1.txt`, `unit_run2.txt`; `stage2/unit_numbers.py` makes the tables of the web page from them.

### The last step: from the register to a bf16 number (`KC/Out.lean`, `KC/OutProof.lean`, `KC/OutUnit.lean`)

This circuit builds the interval, rounds both ends, and prints a bf16 number with one more bit, "not sure".

| Theorem | Statement |
|---|---|
| `KC.Hw.finish_sound` | If "not sure" is off, **every** number in the error interval rounds to the printed number, half to even. Powers of two, where the grid changes, are included. |
| `KC.Hw.output_up`, `output_peak`, `output_flag` | For each of the three units, after any number of steps the sizes allow: if "not sure" is off, the printed number is the exact sum rounded once, with the right sign. |
| `KC.Hw.bf16_out` | The sizes hold for bf16 and windows of 30 to 40 bits. |

- **Zero** is printed only if the exact sum is 0. **Too large** for bf16 is printed as infinity, only if the exact sum rounds to that. **Below the smallest normal bf16 number** the circuit always says "not sure".
- **Assumptions:** no subnormal, infinite or NaN inputs; up to 2^20 products; `K = T (n+2)`, with `T` the number of steps, is handed in correctly and is below `2^w` (`up`) or `2^kb` (`peak`). For version 1.0 (`output_flag`) software also supplies a safe `H` and an error bound rounded up.
- With this circuit the interval is no longer computed by software for `up` and `peak`, so that open point is closed for them.
- **Two faults were found in the first draft**, before it was synthesized or published. (1) When the interval reached across a power of two, the lower end was rounded on the grid of the upper end, and a wrong answer could be called sure. It was in the circuits of all three units, not in the ordinary one, which has no such decision. (2) A shift amount was one bit too narrow; only the circuit for version 1.0 had it.
  The decision published with version 1.0 rounds both ends separately and never had fault (1): 200,006 cases of 200,006 compared with exact arithmetic, 14,176 of them across a power of two, 0 mismatches. All published rates used that decision.

`check/compare_out.sh` compares the circuit with exact integer arithmetic.

### 8-bit formats on a fixed grid (`KC/Fixed.lean`)

For E4M3 the grid can stay at the smallest product, 2^-18, and nothing is cut. Then only the number of products matters.

| Theorem | Statement |
|---|---|
| `KC.Hw.e4m3_fixed_iff` | A two's complement register of `W` bits, sign included, shows the exact sum of `n` products for every input **if and only if** `n * 229376^2 < 2^(W-1)`. |
| `KC.Hw.e4m3_49`, `_50`, `_51` | 49 bits: up to 5,349 products. 50 bits: 10,699. 51 bits: 21,399. |
| `KC.Hw.e4m3_blocks` | The same count applies to the total over many blocks. |

Assumed: both operands are finite E4M3 numbers, no infinity and no NaN. Exact fixed-point accumulators for 8-bit formats are earlier
work: Desrentes, Dupont de Dinechin and Le Maire, DSD 2023 (cited above), who use 64 bits and leave room for about 4,000 products.
Our share is the machine-checked count. `dual` in `KC/Unit.lean`, one register for both modes, has no theorem yet.

### Area and time

**Version 1.1:** [`synth/UNITS_V11.md`](synth/UNITS_V11.md). What follows is version 1.0.

**Two recommended settings of version 1.0.** Both are the one-flag design, compared with ordinary fp32 accumulation, 3 stages:

| Window | Register bits | Area x time | Undecided rate (worst case measured) | Wrong among decided answers | Good when |
|---|---|---|---|---|---|
| 36 | 48 | 1.27x | 1.28 % | 0 | computing an undecided output again costs less than about 5.3 times ordinary fp32 accumulation |
| 38 | 50 | 1.33x | 0.25 % | 0 | it costs more than that |

The break-even point is arithmetic, not a measurement. With cost counted as area x time and ordinary fp32 accumulation as 1, one output costs 1.2735 + 0.012808 R with window 36 and
1.3285 + 0.002468 R with window 38, where R is the cost of computing one undecided output again. They are equal at R = (1.3285 - 1.2735) / (0.012808 - 0.002468) = 5.3.
Measured after version 1.0: computed again on the same unit, an undecided output takes 2.1 passes on average, 2.7 times ordinary fp32 accumulation. With that included, window 36 costs 1.308 and window 38 costs 1.335, so **36 stays the cheapest**. In software on an A100 our plain recomputation is far more expensive. Tables and limits: [`measure/RECOMPUTE.md`](measure/RECOMPUTE.md).

The main design, window 36, against ordinary fp32 accumulation, 8 products per clock step, 3 pipeline stages: 1.21 times the area, 1.05 times the clock step,
1.27 times area x time (2 stages: 1.25, 1.13, 1.41). Undecided rate (worst case measured): 1.28 %. Area and time: Nangate45, estimates after placement.
**Added December 30, 2026:** 1.28 % is the worst of the inputs measured for version 1.0. In an order made hard on purpose, with two very large products that cancel, it rises to 8.7 to 13.6 %; wrong among decided answers: still 0. With that order counted, window 38 costs less than 36 ([`measure/ORDERS.md`](measure/ORDERS.md)).
**The final rounding is not in these areas.** The unit ends at its register. The same holds for the ordinary fp32 accumulator it is compared with. Measured later: one output circuit shared by 16 accumulators makes it 1.28 times instead of 1.27; one for each makes it 1.40 ([`synth/UNITS_V11.md`](synth/UNITS_V11.md)).
On the models we measured, 0 decided answers were wrong (measured). With a safe `H`, every decided answer of the circuit as defined in Lean is the correctly rounded exact result (proved).
The rates come from a model of the circuit in Python, not from hardware or Verilog. It was compared step by step with the Lean definition of the unit, windows 36 and 38: 179,200 steps compared of 179,200 expected, 0 mismatches in value and flag, and 0 wrong among 4,400 final answers. The inputs were random numbers, a wide range of exponents, large terms that cancel, sums next to a rounding boundary, and real inputs and weights of both models. Four runs with a window made wrong on purpose were caught. This is a test, not a proof. The model was not compared with the Verilog directly; the Verilog has its own comparison with the reference circuit printed from Lean.
Full table, graph data, the rule fixed beforehand, the design that lost and what went wrong on the way: [`synth/RESULTS.md`](synth/RESULTS.md).
To repeat a run: `synth/flow.sh`. It first runs `synth/check_params.py`, which stops on settings that are too small (wrong circuit) or too large (area counted too high).

![Area x time against the undecided rate](synth/area_time_2026-12-30.png)

### Verilog

`Emit.lean` prints the same definition as Verilog. **The printing is not proved.** It was checked by comparing the Lean definition with the
simulated Verilog on every input of small configurations: four for one block (`check/compare.sh`), and for one whole step, on every input and every register content
(`check/compare_unit.sh`). Results are in `check/RESULTS.txt`.

For bf16 there are far too many inputs to try. There the printed Verilog was **equivalence checked** against a second printout in which every bit width is spelled out:
`check/equivalence.sh`. Two ways, line by line with SAT and the whole step at once with ABC, both find no differing input for windows of 34 to 42 bits. The exact files that went into synthesis were compared too; their hashes are in `check/RESULTS.txt`. This is a check
by tools, not a Lean proof: it trusts Yosys, ABC, Icarus Verilog and the second printer. Whether the gates that come out of synthesis equal the Verilog: six designs were tried; all timed out at 600 s, so this is not yet known. Two deliberately broken circuits were caught. **Added December 30, 2026:** circuits synthesized with borders between their parts passed, up to the gates after placement; for the circuits of the published tables it was not known then. **Version 1.1:** for the recommended design the answer is yes: the very circuit of the table equals its Verilog, with 2 and 3 stages, down to the routed gates. For the circuits of the version 1.0 tables it is still not known. See [`check/GATES.md`](check/GATES.md).

`KC/Order.lean` proves that a fixed-width adder gives the same bits for every order and every tree of additions (`fold_add_order`, `tree_eq_fold`), which is what lets a
synthesis tool rearrange the sum.

The width of the full range is not ours: O. Desrentes, B. Dupont de Dinechin and F. de Dinechin, "Exact Fused
Dot Product Add Operators", ARITH 2023, [doi:10.1109/ARITH58626.2023.00016](https://doi.org/10.1109/ARITH58626.2023.00016),
Table I, lists 522 bits for bf16. For 8-bit formats, exact accumulators are treated in O. Desrentes,
B. Dupont de Dinechin and J. Le Maire, "Exact Dot Product Accumulate Operators for 8-bit Floating-Point
Deep Learning", DSD 2023, [doi:10.1109/DSD60849.2023.00093](https://doi.org/10.1109/DSD60849.2023.00093). Our share is
the machine-checked "if and only if".

Circuits that carry an error bound along with a result and signal when too few bits are left are earlier
work by others: A. A. Jorgensen, "Apparatus for calculating and retaining a bound on error during floating
point operations and methods thereof", US 9,817,662 (priority 2015), and later patents of the same family.
Software that answers only when an error interval settles the rounding goes back to Ziv's method; Certunda
(arXiv 2612.12468) applies it to GPU matrix products. `flags_never_wrong` is a machine-checked statement
about this kind of test, not a claim to the idea.

## What is assumed, not proved

- **Relative error for every real number.** Each rounding is assumed to have relative error
  at most `u` on all of the reals. No finite format does that. It describes a format with
  unlimited exponent range and matches IEEE rounding only while nothing overflows or
  underflows. Overflow, underflow and subnormal results are therefore excluded.
- **FMA** is assumed to round `a*b + s` once.
- **The chip.** That a given instruction rounds this way, and that a given kernel adds in the
  stated order, is not proved here. GPU matrix units may align and truncate several products
  together; `KC/Matmul.lean` does not describe that, `KC/Block.lean` does for one block.
- **Width theorems:** the unit cuts toward zero, all terms share one grid set by the largest term, and
  software sees only the sum, the scale and one flag. A unit that reports more is not covered by the lower bound.
- **`flags_never_wrong`:** the flags are assumed to be raised whenever something was lost from a positive or
  a negative term, the grid and the number of terms are known, the sum of cut terms is exact, the output
  rounding is monotone, and the interval is computed exactly. `KC.Hw.flags_ok` proves
  that the circuit in `KC/Circuit.lean` raises its flags this way for one block; `KC.Hw.unit_exact` covers many blocks with one flag.
- **The circuit:** `natOps` is taken to say what the gates do, and inputs are taken to fit their widths. Timing, resets
  and physical faults are outside the model.
- The printed Verilog, the synthesis tools and the clocking are outside the proofs; see "Verilog" above.
- NaN and infinity are inputs only in `KC/Full.lean` and `KC/Check.lean`; everywhere else they are excluded. Signed zero is not modelled: for a sum of 0 the theorems do not say which sign is printed.

## Build

Needs [elan](https://github.com/leanprover/elan) and about 8 GB of disk space.

```
git clone https://github.com/Edward388/compute-spec
cd compute-spec
lake exe cache get
lake build
```

The build prints the axioms used by the main theorems. `AXIOMS.txt` holds the expected
output: only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`.
Versions: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## License

Free to use, modify and build on, including commercially. Please keep the notice and cite this project.

Apache License 2.0, see `LICENSE` and `NOTICE`.

To cite (also in `CITATION.cff`):

> Yoonsu Lee. An Accumulator That Is Never Wrong Without Saying So: Proved Arithmetic for bf16, from Theorem to Verilog. Version 1.1, December 30, 2026. https://doi.org/10.5281/zenodo.25804762

```bibtex
@misc{lee2026accumulator,
  author    = {Lee, Yoonsu},
  title     = {{An Accumulator That Is Never Wrong Without Saying So: Proved Arithmetic for bf16, from Theorem to Verilog}},
  year      = {2026},
  publisher = {Zenodo},
  version   = {v1.1},
  doi       = {10.5281/zenodo.25804762},
  url       = {https://doi.org/10.5281/zenodo.25804762}
}
```

Version 1.0, which describes the earlier unit that needs a number `H`, has its own DOI:

```bibtex
@misc{lee2026accumulatorv10,
  author    = {Lee, Yoonsu},
  title     = {{An Accumulator That Is Never Wrong Without Saying So: Proved Arithmetic for bf16, from Theorem to Verilog}},
  year      = {2026},
  publisher = {Zenodo},
  version   = {v1.0},
  doi       = {10.5281/zenodo.25794884},
  url       = {https://doi.org/10.5281/zenodo.25794884}
}
```

We hold no patents on this work and do not plan to file any. Related patents held by others exist; this license does not grant rights under them.
Known to us: A. A. Jorgensen, US 9,817,662, US 10,540,143, US 11,023,230 and US 11,797,300. This list may be incomplete.

## Contributors

- Yoonsu Lee

Names are added here when a contribution is merged.
