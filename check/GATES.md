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

## Circuits of the table, sums left to the tool: not known yet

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

The table shows the runs with a limit of 900 s per step. **The three open steps were run again with 9,000 s** (December 30, 2026):

| Unit | Stages | Sums merged | Optimized again | Turned into simple gates |
|---|---|---|---|---|
| version 1.0, window 36 | 2 | timed out | timed out | timed out |
| version 1.0, window 36 | 3 | timed out | timed out | equal, 8,520 s |
| ordinary fp32 | 2 | timed out | equal, 2,383 s | timed out |
| ordinary fp32 | 3 | timed out | equal, 5,369 s | timed out |
| scale only up, window 38 | 2 | timed out | timed out | timed out |
| scale only up, window 38 | 3 | timed out | equal, 6,181 s | equal, 534 s |

So for **every** circuit of the table the answer stays **not known**. For the 3-stage unit with window 38 exactly one step is missing. A time-out is not a pass.
The open steps are the ones where the tool rearranges the additions. That the order of additions does not matter is proved in Lean (`KC/Order.lean`), but that is a statement about sums, not about these gates.
With one wrong gate after placement the comparison said DIFFERENT, as it should.

## Version 1.1: circuits with fixed adder rows, compared from Lean's reference to the gates

Added December 30, 2026. The open steps above are those where the tool rearranges the additions. So the sums are now written in a fixed form, rows of full adders and one ordinary adder at the end (`synth/csa.py`), and merging and sharing are switched off in Yosys (`-noalumacc -noshare`).
**The circuits compared here are the circuits of the version 1.1 table themselves**, synthesized without borders: the netlist is the same text.

Eight circuits: four designs, each with 2 and 3 stages. AT in um2 x ns / 1000 after placement.

| Circuit | Stages | AT | A. Lean's reference to the Verilog file | B. Verilog to gates after placement, 12 steps | Longest step | C. After clock tree and routing | Register bits in the gates, without partner |
|---|---|---|---|---|---|---|---|
| **window 38 (`up38_fix`), recommended** | 2 | 71.4 | equal | equal | 211 s | equal | 590, 0 |
| **window 38 (`up38_fix`), recommended** | 3 | 50.9 | equal | equal | 485 s | equal | 794, 0 |
| window 38, any bf16 input (`up38all_fix`) | 2 | 72.3 | equal | equal | 266 s | equal | 576, 0 |
| window 38, any bf16 input (`up38all_fix`) | 3 | 54.9 | equal | equal | 746 s | equal | 1,020, 0 |
| ordinary fp32 (`pl_fix`) | 2 | 59.6 | equal | equal | 150 s | equal | 560, 0 |
| ordinary fp32 (`pl_fix`) | 3 | 42.1 | equal | equal | 79 s | equal | 683, 0 |
| ordinary fp32, reads subnormal numbers (`plsub_fix`) | 2 | 61.2 | equal | equal | 163 s | equal | 544, 0 |
| ordinary fp32, reads subnormal numbers (`plsub_fix`) | 3 | 42.7 | equal | equal | 120 s | equal | 667, 0 |

**Why 12 steps here and 13 above.** The 12 steps end at the gates after placement. The 13th goes on to the gates after clock tree and routing; it is column C.

**Column A, how it was done** (`synth/rows/rows.sh`). Comparing in one piece timed out after 900 s, so it goes row by row: reference = printed text = one row fixed = two rows fixed = ... = all seven = the file that was synthesized, with its pipeline registers as wires. Each step took at most 9 s.
The eight 8 x 8 bit multipliers were left out of these steps, and this is what replaces them:

- The two inputs of every multiplier are compared as outputs of both circuits, in every step. The products are then common inputs.
- Every multiplier by itself, as written in the reference and in the file, on all 65,536 inputs: 8 of 8 on both sides, 524,288 of 524,288 compared, 0 mismatches, for all eight circuits.
- One multiplier input wired to the wrong place, one spoiled multiplier and one spoiled sum: all caught, for all eight circuits.

One wrong gate after placement was put into window 38 with 2 stages and into the any-input unit with 2 and 3 stages: all three were reported DIFFERENT at that step and only there. For window 38 with 3 stages this was done with a neighbouring cut of the same design (0.33, 0.62), and it was caught too. The two ordinary units were not broken on purpose in this chain.

### The output circuit

The circuit that turns the register into a bf16 number, with its selector for 16 accumulators:

- Synthesized file against the reference printed from Lean, selector included, all inputs: 48 of 48 equal (six kinds, one or 16 accumulators, 1 to 3 stages), 12 of 12 broken ones caught (`synth/rows/output.sh`).
- Verilog to gates after placement, 12 steps: 7 of 7 shared circuits equal, 2 of 2 broken ones caught.
- **A fault in the selector was removed.** It was written as an indexed part of a long word. For places beyond the 16th Verilog gives "unknown" (x). Four selector bits cannot reach them, so no result was wrong, but the comparison stopped there. The selector is now a tree of two-way choices with 0 in unused places. All the figures of shared circuits were measured again: the same within 0.2 %.
- `synth/no_x.py` now checks every printed Verilog file for undefined values, in the text, in the structure and while running, and the synthesis refuses a file that fails. The old selector fails this check, as it should.

## Mistakes on the way

- For window 38 with 3 stages four steps were first reported DIFFERENT. The gates were fine: the script guesses that some register bits always equal each other and withdraws a guess that is wrong, and it stopped after 60 withdrawals. The limit is now 600, and running into it is reported as "not known".

- A comparison once looked like a pass although most register bits had been left out: in Yosys `[0-9]` is not a range. Not used for anything published. The scripts now count the bits on both sides.
- The unit of ordinary fp32 with 3 stages was once reported DIFFERENT. The gates were fine: we had guessed that some upper bits always equal each other, because they did in the simulation. The wrong guesses were withdrawn, the registers stayed in the comparison, and the result was "equal".
- Pairs of registers taken to be equal are used only if the tool confirms the same start and the same next value.

Version 1.0 wrote: "Six designs were tried; all timed out at 600 s, so this is not yet known." That record stands. It was about the circuits of the table compared in one piece.
