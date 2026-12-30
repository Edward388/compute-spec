# Do the gates equal the Verilog?

December 30, 2026. Checked by tools (Yosys 0.38, ABC), not proved in Lean. Two kinds of circuit are kept apart:

- **Circuit with borders:** the same Verilog, synthesized with multipliers, adders and the rest kept as separate modules. Easier to compare, but larger and slower.
- **Circuit of the table:** synthesized without borders. Its area and time are the published ones.

A pass of one is not a pass of the other.

## Circuits with borders: passed

Three comparisons together: the Verilog with borders equals the original Verilog; every module equals its gates, and so does the wiring between them; the gates before placement equal the gates after placement.
Registers are paired by name; every register bit has a partner. Area x time (AT) in um2 x ns / 1000, next to the AT of the circuit of the table.

| Unit | Stages | Register bits compared | Longest comparison | AT with borders | AT of the circuit of the table | Result |
|---|---|---|---|---|---|---|
| version 1.0, window 36 | 2 | 594 | 178 s | 108.0 | 79.9 | equal |
| version 1.0, window 36 | 3 | 697 | 169 s | 85.3 | 56.2 | equal |
| version 1.0, window 38 | 2 | 598 | 159 s | 117.4 | 82.8 | equal |
| version 1.0, window 38 | 3 | 705 | 263 s | 95.0 | 58.6 | equal |
| ordinary fp32 | 2 | 568 | 360 s | 73.5 | 56.7 | equal |
| ordinary fp32 | 3 | 1,021 | 276 s | 68.6 | 44.1 | equal |
| largest scale kept, window 32 | 2 | 606 | 293 s | 96.1 | 73.8 | equal |
| largest scale kept, window 32 | 3 | 711 | 157 s | 78.8 | 55.2 | equal |
| scale only up, window 32 | 2 | 603 | 237 s | 87.9 | 61.0 | equal |
| scale only up, window 32 | 3 | 1,404 | 468 s | 81.2 | 45.9 | equal |
| **scale only up, window 38** | 2 | 605 | 255 s | 105.8 | 69.3 | equal |
| **scale only up, window 38** | 3 | 1,479 | 544 s | 97.3 | 53.5 | equal |
| version 1.0, window 36 | 1 | - | 918 s | - | 138.6 | **not known**, timed out |
| scale only up, window 32 | 1 | - | 908 s | - | - | **not known**, timed out |

Circuits with one wrong gate were caught.

## Circuits of the table: not known yet

Here the synthesis is cut into 13 steps. The result of each step is saved and compared with the next one. If all steps are equal, the first and the last are equal. The final netlist is the same text as the one behind the published figures.

| Step | version 1.0, window 36 (2 and 3 stages) | ordinary fp32 (2 and 3) | scale only up, window 32 (2 and 3) | scale only up, window 38 (2 and 3) |
|---|---|---|---|---|
| Verilog, flattened, optimized, narrowed | equal | equal | equal | equal |
| **sums merged** | **timed out** | **timed out** | **timed out** | **timed out** |
| resources shared | equal | equal | equal | equal |
| **optimized again** | **timed out** | **timed out** | **timed out** | **timed out** |
| **turned into simple gates** | **timed out** | **timed out** | **timed out** | **3 stages: equal in 534 s; 2 stages: not known** |
| simple gates optimized, flip-flops and gates of the library, netlist | equal | equal | equal | equal |
| after placement | equal | equal | equal | equal |
| after clock tree and routing | equal | equal | equal | equal |

Limit: 900 s per step. Runs with a limit of 9,000 s are under way. A time-out is not a pass. The three open steps are the ones where the tool rearranges the additions. That the order of additions does not matter is proved in Lean (`KC/Order.lean`), but that is a statement about sums, not about these gates.
With one wrong gate after placement the comparison said DIFFERENT, as it should.

## Mistakes on the way

- A comparison once looked like a pass although most register bits had been left out: in Yosys `[0-9]` is not a range. Not used for anything published. The scripts now count the bits on both sides.
- The unit of ordinary fp32 with 3 stages was once reported DIFFERENT. The gates were fine: we had guessed that some upper bits always equal each other, because they did in the simulation. The wrong guesses were withdrawn, the registers stayed in the comparison, and the result was "equal".
- Pairs of registers taken to be equal are used only if the tool confirms the same start and the same next value.

Version 1.0 wrote: "Six designs were tried; all timed out at 600 s, so this is not yet known." That record stands. It was about the circuits of the table compared in one piece.
