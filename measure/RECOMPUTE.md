# What does computing an undecided output again cost, and which window is cheapest then?

Measured December 30, 2026, after version 1.0. The rule was written down before the measurement: `RECOMPUTE_RULE.md`. Version 1.0 left this open.

**Result: window 36 stays the cheapest.** With recomputation on the same unit and 3 pipeline stages, one output costs 1.308 times ordinary fp32 accumulation (area x time) with
window 36 and 1.335 times with window 38, 2.1 % more. That is above the 1.4 % we treat as a tie. With 2 stages the difference is 1.3 %, a tie.

## 1. On the same unit

An undecided output is computed again in passes. The first pass takes only the products with the largest exponents, as many as fit without any cut; the next takes the rest. If that does not settle the
rounding, the rest is split again. Counted on the undecided outputs of Qwen3-0.6B and Qwen3-1.7B, two seeds each, with the Python model of the unit.

| Window | Undecided rate (worst case measured) | Passes, mean | Passes, worst run | Passes, most | Total cost, 3 stages | 2 stages | 1 stage |
|---|---|---|---|---|---|---|---|
| 34 | 5.11 % | 2.37 | 2.46 | 4 | 1.419 | 1.560 | not measured |
| **36** | 1.28 % | 2.09 | 2.13 | 3 | **1.308** | **1.448** | **1.325** |
| 38 | 0.25 % | 2.02 | 2.03 | 3 | 1.335 | 1.467 | 1.425 |
| 40 | 0.045 % | 2.00 | 2.00 | 2 | 1.430 | 1.510 | 1.471 |
| 42 | 0.0094 % | 2.00 | 2.00 | 2 | 1.424 | 1.610 | not measured |

All 7,741 undecided outputs (over all windows and runs) were settled this way, and 0 of the answers were wrong (measured). One recomputation with window 36 costs 2.7 times ordinary fp32 accumulation, below the break-even of 5.3.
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
