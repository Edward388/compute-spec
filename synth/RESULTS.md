# Area and time, December 30, 2026

All numbers: bf16, 8 products per clock step, Nangate45 open cell library, typical corner, estimates after placement and timing repair (no clock tree, no routing), Yosys 0.38+92 and OpenROAD.

**Added December 30, 2026.** The 1.28 % below is the worst of the inputs measured for version 1.0. In an order made hard on purpose (`pair`) window 36 leaves 8.7 to 13.6 % undecided, window 38 2.7 to 4.5 %. Wrong among decided answers: 0. See `measure/ORDERS.md`. The areas below do not contain the final rounding; with it: `UNITS_V11.md`.
"Time" is the shortest clock step at the best area x time point. The numbers compare these designs with each other. They say nothing about the clock rate of a GPU.
**The final rounding is not in these areas.** The unit ends at its register. Turning the register into a bf16 number, and testing whether the flag leaves the answer undecided, is done outside it. The same holds for the ordinary fp32 accumulator it is compared with.
Ratios are to ordinary fp32 accumulation with the same number of stages. "Whole block" has the 8 multipliers, "accumulator only" gets the products from registers.

**Undecided rate (worst case measured)**: share of outputs for which the unit says "not sure", the largest of four runs (Qwen3-0.6B and 1.7B, two seeds, 42,552 outputs each).
It is not an error. On the models we measured, 0 decided answers were wrong (measured). For the one-flag design: with a safe H, every decided answer of the circuit as defined in Lean is the correctly rounded exact result (proved).

**Two recommended settings.** Both are the one-flag design, compared with ordinary fp32 accumulation, 3 stages:

| Window | Register bits | Area x time | Undecided rate (worst case measured) | Wrong among decided answers | Good when |
|---|---|---|---|---|---|
| 36 | 48 | 1.27x | 1.28 % | 0 | computing an undecided output again costs less than about 5.3 times ordinary fp32 accumulation |
| 38 | 50 | 1.33x | 0.25 % | 0 | it costs more than that |

The break-even point is arithmetic, not a measurement. With cost counted as area x time and ordinary fp32 accumulation as 1, one output costs 1.2735 + 0.012808 R with window 36 and
1.3285 + 0.002468 R with window 38, where R is the cost of computing one undecided output again. They are equal at R = (1.3285 - 1.2735) / (0.012808 - 0.002468) = 5.3.
What a recomputation really costs has not been measured yet.

The rates come from a model of the circuit in Python, not from hardware or Verilog. It was compared step by step with the Lean definition of the unit, windows 36 and 38: 179,200 steps compared of 179,200 expected, 0 mismatches in value and flag, and 0 wrong among 4,400 final answers. The inputs were random numbers, a wide range of exponents, large terms that cancel, sums next to a rounding boundary, and real inputs and weights of both models. Four runs with a window made wrong on purpose were caught. This is a test, not a proof. The model was not compared with the Verilog directly; the Verilog has its own comparison with the reference circuit printed from Lean.

**Main design: one flag, window 36, 48 register bits.** 36 is the smallest window whose undecided rate stays below that of the fp32 software method measured on the same outputs (2.55 %).

| Part | Stages | Design | Register bits | Area um2 | Time ns | Area x time | Undecided rate (worst case measured) | Wrong among decided answers |
|---|---|---|---|---|---|---|---|---|
| whole block | 3 | ordinary fp32 accumulation, window 24 | 35 | 15,001 (1.00x) | 2.94 (1.00x) | 44.1 (1.00x) | gives no signal | not known |
| whole block | 3 | one flag, window 34 | 46 | 17,544 (1.17x) | 3.17 (1.08x) | 55.6 (1.26x) | 5.11 % | 0 |
| whole block | 3 | **one flag, window 36** | 48 | 18,212 (1.21x) | 3.09 (1.05x) | 56.2 (1.27x) | 1.28 % | 0 |
| whole block | 3 | one flag, window 38 | 50 | 18,589 (1.24x) | 3.15 (1.07x) | 58.6 (1.33x) | 0.25 % | 0 |
| whole block | 3 | one flag, window 40 | 52 | 19,135 (1.28x) | 3.30 (1.12x) | 63.1 (1.43x) | 0.045 % | 0 |
| whole block | 3 | one flag, window 42 | 54 | 19,648 (1.31x) | 3.20 (1.09x) | 62.8 (1.42x) | 0.0094 % | 0 |
| whole block | 3 | two running bounds, window 22 | 69 | 16,863 (1.12x) | 3.70 (1.26x) | 62.4 (1.41x) | 10.82 % | 0 |
| whole block | 3 | two running bounds, window 24 | 71 | 17,295 (1.15x) | 3.69 (1.26x) | 63.9 (1.45x) | 1.74 % | 0 |
| whole block | 3 | two running bounds, window 26 | 73 | 18,200 (1.21x) | 3.51 (1.19x) | 64.0 (1.45x) | 0.20 % | 0 |
| whole block | 3 | two running bounds, window 28 | 75 | 19,120 (1.27x) | 3.51 (1.19x) | 67.1 (1.52x) | 0.024 % | 0 |
| whole block | 3 | two running bounds, window 30 | 77 | 19,250 (1.28x) | 3.62 (1.23x) | 69.7 (1.58x) | 0.0024 % | 0 |
| whole block | 2 | ordinary fp32 accumulation, window 24 | 35 | 14,920 (1.00x) | 3.80 (1.00x) | 56.7 (1.00x) | gives no signal | not known |
| whole block | 2 | one flag, window 34 | 46 | 18,235 (1.22x) | 4.31 (1.13x) | 78.5 (1.39x) | 5.11 % | 0 |
| whole block | 2 | **one flag, window 36** | 48 | 18,585 (1.25x) | 4.30 (1.13x) | 79.9 (1.41x) | 1.28 % | 0 |
| whole block | 2 | one flag, window 38 | 50 | 19,195 (1.29x) | 4.31 (1.13x) | 82.7 (1.46x) | 0.25 % | 0 |
| whole block | 2 | one flag, window 40 | 52 | 19,158 (1.28x) | 4.46 (1.18x) | 85.5 (1.51x) | 0.045 % | 0 |
| whole block | 2 | one flag, window 42 | 54 | 19,814 (1.33x) | 4.61 (1.21x) | 91.2 (1.61x) | 0.0094 % | 0 |
| whole block | 2 | two running bounds, window 22 | 69 | 16,386 (1.10x) | 5.48 (1.44x) | 89.8 (1.58x) | 10.82 % | 0 |
| whole block | 2 | two running bounds, window 24 | 71 | 17,097 (1.15x) | 5.41 (1.42x) | 92.5 (1.63x) | 1.74 % | 0 |
| whole block | 2 | two running bounds, window 26 | 73 | 17,576 (1.18x) | 5.71 (1.50x) | 100.4 (1.77x) | 0.20 % | 0 |
| whole block | 2 | two running bounds, window 28 | 75 | 18,445 (1.24x) | 5.70 (1.50x) | 105.1 (1.85x) | 0.024 % | 0 |
| whole block | 2 | two running bounds, window 30 | 77 | 18,187 (1.22x) | 6.12 (1.61x) | 111.4 (1.97x) | 0.0024 % | 0 |
| whole block | 1 | ordinary fp32 accumulation, window 24 | 35 | 14,954 (1.00x) | 7.18 (1.00x) | 107.4 (1.00x) | gives no signal | not known |
| whole block | 1 | **one flag, window 36** | 48 | 17,311 (1.16x) | 8.00 (1.11x) | 138.6 (1.29x) | 1.28 % | 0 |
| whole block | 1 | one flag, window 38 | 50 | 18,102 (1.21x) | 8.41 (1.17x) | 152.2 (1.42x) | 0.25 % | 0 |
| whole block | 1 | one flag, window 40 | 52 | 18,829 (1.26x) | 8.38 (1.17x) | 157.8 (1.47x) | 0.045 % | 0 |
| whole block | 1 | two running bounds, window 24 | 71 | 16,712 (1.12x) | 9.57 (1.33x) | 159.9 (1.49x) | 1.74 % | 0 |
| whole block | 1 | two running bounds, window 28 | 75 | 18,005 (1.20x) | 10.00 (1.39x) | 180.1 (1.68x) | 0.024 % | 0 |
| whole block | 1 | full width, exact | 544 | 79,767 (5.33x) | 14.31 (1.99x) | 1141.1 (10.63x) | 0 by design | 0 |
| accumulator only | 1 | ordinary fp32 accumulation, window 24 | 35 | 9,466 (1.00x) | 6.56 (1.00x) | 62.1 (1.00x) | gives no signal | not known |
| accumulator only | 1 | **one flag, window 36** | 48 | 12,879 (1.36x) | 7.42 (1.13x) | 95.6 (1.54x) | 1.28 % | 0 |
| accumulator only | 1 | one flag, window 38 | 50 | 13,227 (1.40x) | 7.49 (1.14x) | 99.1 (1.60x) | 0.25 % | 0 |
| accumulator only | 1 | two running bounds, window 24 | 71 | 12,136 (1.28x) | 8.86 (1.35x) | 107.5 (1.73x) | 1.74 % | 0 |
| accumulator only | 1 | two running bounds, window 26 | 73 | 12,532 (1.32x) | 9.01 (1.37x) | 112.9 (1.82x) | 0.20 % | 0 |
| accumulator only | 1 | two running bounds, window 28 | 75 | 12,626 (1.33x) | 9.30 (1.42x) | 117.4 (1.89x) | 0.024 % | 0 |
| accumulator only | 1 | full width, exact | 544 | 75,840 (8.01x) | 15.25 (2.33x) | 1156.4 (18.63x) | 0 by design | 0 |

Not measured: full width with 2 or 3 stages, and accumulator only with 2 or 3 stages.

An earlier round measured ordinary accumulation with one shifter stage too many. Its best area x time came out 1.7 % too large with 3 stages, 8.6 % too large with 2 and
4.0 % too small with 1. It was corrected and measured again; so was the running-bounds design with window 30, which had one stage too few. `check_params.py` now stops such settings.

## The choice

The rule was fixed before the grid was widened (`RULE.md`). Area x time of the running-bounds design divided by that of the one-flag design, at the same undecided rate:

| Stages | Mean | Range |
|---|---|---|
| 2 | 1.190 | 1.158 to 1.212 |
| 3 | 1.095 | 1.050 to 1.140 |

Both means are outside the 5 % that would count as a tie, so the one-flag design is the main design: the other one costs 19 % more with 2 stages and 9.5 % more with 3.
The corrected points, 80 in the last round for ordinary accumulation and window 30, are all included.

**Noise of the tools.** Windows 36 (one flag) and 24 (running bounds) were placed again with five small changes of two settings (density 0.58, 0.59, 0.61; utilization 39, 41).
Best area x time moved by at most 1.4 %, a single run by at most 2.9 %. In all combinations the running-bounds design stayed behind, by 14.9 to 18.5 % with 2 stages and 12.6 to 14.9 %
with 3 (these two do not have exactly the same undecided rate). The difference that decides is larger than the noise. Raw: `NOISE_2026-12-30.txt`.

**Why the order changed on the way.** Our first table looked at area only, one stage, one run per design at a 10 ns target. There the running-bounds design with window 24 was smaller (1.22 against
1.26 times ordinary), but it missed the target and needs more time. With time counted, many targets per design, and pipeline stages, the order is the other way round.

## How the number H changes the undecided rate (one-flag design)

| Window | H | Theorem | Undecided rate, 0.6B (worst case measured) | 1.7B (worst case measured) | Wrong among decided answers |
|---|---|---|---|---|---|
| 36 | 1.02 x norm of the row x norm of the column (used for every rate published so far) | `never_wrong_fp64` | 0.43 % | 1.28 % | 0 |
| 36 | 2 x sum of the absolute products | `never_wrong_from_inputs` | 0.31 % | 0.80 % | 0 |
| 36 | 2 x largest input x sum of the absolute weights | `never_wrong_from_norms` | 5.14 % | 14.64 % | 0 |
| 38 | 1.02 x norm of the row x norm of the column (used for every rate published so far) | `never_wrong_fp64` | 0.07 % | 0.25 % | 0 |
| 38 | 2 x sum of the absolute products | `never_wrong_from_inputs` | 0.06 % | 0.15 % | 0 |
| 38 | 2 x largest input x sum of the absolute weights | `never_wrong_from_norms` | 1.01 % | 4.33 % | 0 |

Raw points: `POINTS_2026-12-30.txt` (the grid the choice rests on), `EXTRA_POINTS_2026-12-30.txt` (accumulator only and full width, not used for the choice), `../measure/`.
