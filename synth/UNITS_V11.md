# Version 1.1: units without H, and the output circuit: area and time

**Recommended design: `up38_fix`**, scale only up, window 38, fixed adder rows, 50 register bits. Inputs: no subnormal numbers, infinities or NaN; that check belongs at the entrance of the matrix unit (stage 2, not built). At most 2^20 products. For any bf16 input: `up38all_fix`.

## The figures we lead with: fixed adder rows

Added December 30, 2026. The sums are written as rows of full adders and the tool may not rearrange them. Only these circuits could be compared with their Verilog down to the gates ([`check/GATES.md`](../check/GATES.md)). All on the same grid, each at its own best point. AT is area x time in um2 x ns / 1000.

| Unit | Subnormal inputs | Infinity, NaN | Register bits | 3 stages: ns | um2 | AT placed | AT routed | 2 stages: ns | um2 | AT placed | AT routed |
|---|---|---|---|---|---|---|---|---|---|---|---|
| ordinary fp32 (`pl_fix`) | no | no | 35 | 2.74 | 15,334 | 42.1 | 43.0 | 3.94 | 15,125 | 59.6 | 61.1 |
| ordinary fp32 (`plsub_fix`) | read | no | 35 | 2.77 | 15,398 | 42.7 | 43.6 | 4.01 | 15,253 | 61.2 | 62.9 |
| **window 38 (`up38_fix`)** | no | no | 50 | 2.69 | 18,931 | **50.9** | 52.0 | 3.83 | 18,635 | **71.4** | 73.2 |
| window 38, any input (`up38all_fix`) | read | "not sure" | 51 | 2.80 | 19,627 | 54.9 | 56.1 | 3.79 | 19,051 | 72.3 | 74.1 |
| window 38 with input check (`up38chk_fix`), dropped | "not sure" | "not sure" | 51 | 2.79 | 19,485 | 54.4 | - | 3.86 | 19,311 | 74.5 | - |
| version 1.0, window 36 (`flag36_fix`) | no | no | 48 | 3.18 | 18,522 | 58.8 | - | 4.47 | 18,359 | 82.0 | - |

**Against ordinary fp32 accumulation that does the same job on the inputs, with the same fixed rows:**

| | 3 stages | 2 stages | routed, 3 stages | routed, 2 stages |
|---|---|---|---|---|
| **window 38 against `pl_fix`** | **1.21** | **1.20** | 1.21 | 1.20 |
| any input against `plsub_fix` | 1.29 | 1.18 | 1.29 | 1.18 |

With the output circuit, window 38 against `pl_fix`: one per accumulator 1.29 (3 stages) and 1.28 (2 stages); one shared by 16: 1.22 and 1.20.

**What counts against us.** Fixed rows make the ordinary unit cheaper with 3 stages (42.1; the best before was 44.1) and dearer with 2 (59.6; before 56.7). Against the cheapest ordinary unit without subnormal numbers, fixed or not, window 38 costs 1.21 with 3 stages and **1.26** with 2. An ordinary unit that reads subnormal numbers as 0 reached 54.4 with 2 stages; against that it is 1.31.
Against the better ordinary unit with 3 stages version 1.0 costs 1.34 times, not 1.27. The earlier figure was right for the ordinary unit measured then; it stays where it is.

**The two decisions.** The rule was committed before the full grid was run: [`INPUT_RULE.md`](INPUT_RULE.md).

- *Any input:* with sums left to the tool `up38all` was within the noise of `up38` (52.7 against 53.5, 1.5 % less, which counts as the same). With fixed rows it costs 7.9 % more with 3 stages and 1.2 % more with 2. With 3 stages that is not within the noise (1.4 %), so window 38 without it is the recommended design and `up38all_fix` stays as the choice for any input.
- *A check in each accumulator:* against `up38all_fix` 1.0 % less with 3 stages (the same, within the noise) and 3.1 % more with 2. Against `up38_fix` 6.8 % and 4.4 % more. Dropped. 21 points of its grid had been skipped because the same circuit was already there under another cut; they were run as well and gave the same figures, and the decision is the same.

Points: `POINTS_FIXED_2026-12-30.txt`, `CHECK_POINTS_2026-12-30.txt`, `OUT_POINTS_SELECTOR_2026-12-30.txt`.

**How often subnormal results matter in a model.** Two runs with the same outcome: 155,114,752 outputs of Qwen3-0.6B and 1.7B, none below the smallest normal bf16 number 2^-126. The smallest was about 2^-28. No input and no weight was subnormal. With rows made on purpose, 1,221 results lay below 2^-126: the output circuit without subnormal results decided 0 of them, the new one all 1,221 in the first pass, 0 wrong.

# Sums left to the tool

December 30, 2026. Same flow and library as version 1.0 (`RESULTS.md`): bf16, 8 products per clock step, Nangate45. Estimates, no chip. Above 1 means it costs **more** than ordinary fp32 accumulation. Differences below 1.4 % (best point) are within the noise of the tools.

| Unit | Register bits | 3 stages: ns | um2 | area x time, after placement | after routing | 2 stages: ns | um2 | after placement | after routing |
|---|---|---|---|---|---|---|---|---|---|
| ordinary fp32 | 35 | 2.94 | 15,001 | 1.00 | 1.00 | 3.80 | 14,920 | 1.00 | 1.00 |
| version 1.0, window 36 | 48 | 3.09 | 18,212 | 1.27 | 1.28 | 4.30 | 18,585 | 1.41 | 1.39 |
| version 1.0, window 38 | 50 | 3.15 | 18,589 | 1.33 | - | 4.31 | 19,195 | 1.46 | - |
| largest scale kept, window 32 | 54 | 3.20 | 17,237 | 1.25 | 1.26 | 4.27 | 17,295 | 1.30 | 1.28 |
| scale only up, window 30 | 42 | 2.42 | 18,513 | 1.02 | 1.01 | 3.61 | 15,868 | 1.01 | 1.00 |
| scale only up, window 32 | 44 | 2.40 | 19,073 | 1.04 | 1.05 | 3.70 | 16,479 | 1.08 | 1.06 |
| scale only up, window 36 | 48 | 2.54 | 20,424 | 1.18 | 1.18 | 3.79 | 17,287 | 1.16 | 1.13 |
| **scale only up, window 38** | 50 | 2.56 | 20,873 | **1.21** | **1.22** | 3.78 | 18,339 | **1.22** | **1.22** |

All figures of version 1.0, including its 1.27, are after placement. After routing: clock tree built, wires finished, only runs with 0 rule violations; each unit at its best point and the clock targets next to it, and its best value counts.
Wire delay is estimated from the global routes, not extracted. A first routing run failed for 5 of 60 because parallel runs shared one folder; that was our script, not congestion. It was repeated in full.
Windows 30 and 32 look cheap here, but leave more outputs undecided. With computing again included the choice is window 38: `measure/ORDERS.md`.

**Why it is faster.** The unit whose scale only moves up has no shifter that brings the sum back to the left. With 3 stages it gains in time, not in area.

## The output circuit

Version 1.0 left the last step out: turning the register into a bf16 number and deciding "sure" or "not sure". It is now a circuit in Lean (`KC/Out.lean`), proved (`KC/OutUnit.lean`). (a) one per accumulator, (b) one shared by 16. Its own registers count, the input registers do not.

| Unit | 3 stages: circuit alone, um2 | (a) area x time | (b) | 2 stages: circuit alone, um2 | (a) | (b) |
|---|---|---|---|---|---|---|
| ordinary fp32, rounds to bf16 | 410 | 1.00 | 1.00 | 410 | 1.00 | 1.00 |
| version 1.0, window 36 | 2,311 | 1.40 | 1.28 | 1,962 | 1.52 | 1.42 |
| version 1.0, window 38 | 2,331 | 1.46 | 1.34 | 2,057 | 1.57 | 1.47 |
| largest scale kept, window 32 | 2,102 | 1.37 | 1.26 | 2,039 | 1.42 | 1.31 |
| scale only up, window 32 | 1,512 | 1.09 | 1.04 | 1,345 | 1.13 | 1.08 |
| scale only up, window 36 | 1,660 | 1.24 | 1.18 | 1,481 | 1.22 | 1.16 |
| **scale only up, window 38** | 1,810 | **1.28** | **1.22** | 1,723 | **1.30** | **1.23** |

Waiting with 16 sharing one: if all finish together, the last waits 15 S clocks for a row that takes S x length / 8: 11.7 % for length 1,024, 2.9 % for 4,096, 2.0 % for 6,144. If neighbours start one clock apart nobody waits. This is arithmetic, not a measurement. The rule for all of this was committed before the circuit was built.
Not counted: how K, or the error bound of version 1.0, reaches the circuit.
