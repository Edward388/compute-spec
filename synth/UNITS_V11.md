# Units without H, and the output circuit: area and time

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
