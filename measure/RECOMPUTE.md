# What does computing an undecided output again cost, and which window is cheapest then?

Measured December 30, 2026, after version 1.0. The rule was written down before the measurement: `RECOMPUTE_RULE.md`. Version 1.0 left this open.

**Result**, recomputation on the same unit included, area x time, ordinary fp32 accumulation = 1:

- **3 stages: window 36 wins.** 1.308 against 1.335 for window 38, which is 2.1 % more.
- **2 stages: a tie.** 1.448 against 1.467, 1.3 % more, inside the 1.4 % that the rule had fixed beforehand as a tie.

What the rule does: it chooses with 3 stages, so the choice is window 36. In a tie it picks neither; both windows stay recommended.

## 1. On the same unit

An undecided output is computed again in passes. The first pass takes only the products with the largest exponents, as many as fit without any cut; the next takes the rest. If that does not settle the
rounding, the rest is split again. Counted with the Python model of the unit, on the same sample as the undecided
rates of version 1.0: Qwen3-0.6B and Qwen3-1.7B, bf16 inputs and weights of every linear layer, three prompts, 42,552 outputs picked at random per run, two seeds per model.

| Window | Undecided rate (worst case measured) | Passes, mean | Passes, worst run | Passes, most | Total cost, 3 stages | 2 stages | 1 stage |
|---|---|---|---|---|---|---|---|
| 34 | 5.11 % | 2.37 | 2.46 | 4 | 1.419 | 1.560 | not measured |
| **36** | 1.28 % | 2.09 | 2.13 | 3 | **1.308** | **1.448** | **1.325** |
| 38 | 0.25 % | 2.02 | 2.03 | 3 | 1.335 | 1.467 | 1.425 |
| 40 | 0.045 % | 2.00 | 2.00 | 2 | 1.430 | 1.510 | 1.471 |
| 42 | 0.0094 % | 2.00 | 2.00 | 2 | 1.424 | 1.610 | not measured |

**Window 36, the four runs:** mean passes 2.017 and 2.018 (0.6B), 2.108 and 2.127 (1.7B).

**Was anything left undecided?** No. Of 1,366 undecided outputs with window 36, 1,241 were settled after 2 passes, 125 were still open and needed a third, and 0 were left after that. With window 38: 266, of which 261
after 2 passes and 5 after 3. An output that is still open has its rest split again, until it is settled or nothing is left to split; then the sum is exact. Over all windows and runs 7,741 outputs were settled, and 0 of the answers were wrong (measured). One recomputation with window 36 costs 2.7 times ordinary fp32 accumulation, below the break-even of 5.3.
Total cost = AT + p * passes * AT, with the worst rate and the worst mean number of passes.

**Not included:** picking products by exponent needs a small gate in front of the aligner that the unit of version 1.0 does not have. Its area, the control around it, and reading the row and column again
from memory are not counted.

## 2. On one shared full-width unit

Known for one stage only, where the full-width unit takes 10.63 times ordinary area x time: total 1.427 with window 36 and 1.444 with window 38. The difference, 1.2 %, is a tie.

## 3. In software, on chips that exist

One output computed again in fp64 with an error interval, against one output of an ordinary product on the same device. Random bf16 inputs, undecided outputs scattered at random.

| Device | Again / ordinary fp32 | Again / bf16 product | Whole product with recomputation / bf16 product |
|---|---|---|---|
| CPU, Xeon Platinum 8368, one thread, length 1,024 to 6,144 | 2.2 to 5.6 | | |
| A100, 2,048 x 4,096 outputs, length 1,024 to 6,144 | 360 to 600 | 4,000 to 7,200 | 52 to 92 (1.28 % undecided), 11 to 19 (0.25 %) |
| A100, 64 x 4,096 outputs, length 2,048 | 480 to 2,220 | 1,600 to 7,360 | 19 to 22 |

0 outputs were left unsettled by fp64, and 0 wrong among those compared with the exact sum. **This is a plain implementation that gathers one row and one column per output; nobody has tuned it.** It says that
scattered recomputation in this form is expensive on a GPU, not that it has to be. CPU times for long rows vary by up to a factor of two between runs.

The first two GPU runs stopped at their own start check: powers of two made on that GPU in fp64 with PyTorch 2.8 were not exact. They are now made on the CPU.

## Files

`passes.py` counts the passes, `total_cost.py` applies the rule, `recompute.c` and `recompute_gpu.py` measure time. Raw output: `RECOMPUTE_PASSES_2026-12-30.txt`, `RECOMPUTE_COST_2026-12-30.txt`, `RECOMPUTE_TIME_2026-12-30.txt`.

    python passes.py --model Qwen/Qwen3-1.7B --prompts prompts.jsonl --seed 0
    python total_cost.py RECOMPUTE_PASSES_2026-12-30.txt ../synth/POINTS_2026-12-30.txt ../synth/EXTRA_POINTS_2026-12-30.txt
    gcc -O3 -march=native -o recompute recompute.c -lm && ./recompute
    python recompute_gpu.py
