# v1.1: a unit that needs no number H from software. Which design?

Written December 30, 2026, before any of these was measured or synthesized. Version 1.0 is not changed by this.

- **peak**: the unit of version 1.0 plus one more exponent in the register, the largest scale used so far (w + 22 bits in all). Error bound read from the registers: T (n+2) 2^M,
  M the larger of the kept scale and the exponent in the register (`KC.Hw.never_wrong_peak`).
- **up**: the scale only moves up. No second exponent and no shifter to the left; the exponent in the register is the largest scale (w + 12 bits). Same bound with M = that exponent. After a cancellation
  the grid stays coarse, so it will be undecided more often at the same window.
- For comparison: **flag**, version 1.0, H = 1.02 |x||w| supplied by software. The cost of computing H is not counted, which favours it.

Measured: undecided rate and wrong answers on the same outputs as version 1.0 (Qwen3-0.6B, 1.7B, seeds 0 and 1), windows 34, 36, 38, 40, 42. A wrong answer or an exact sum outside the bound: the design is out.
Area and time: same flow, same grid of clock targets, recipes and pipeline positions for all, 2 and 3 stages, 8 products.

Choice between peak and up: total cost with recomputation on the same unit as in `recompute_rule.md`, 3 stages, each at its best window: AT (1 + p * R), p the worst rate, R = 2.13 passes for every design (the
worst mean measured for window 36; not measured again). Smaller wins. Within 1.4 %: a tie, then the one with fewer register bits.
Whichever wins becomes the recommended unit without H only when its theorem for the whole unit, the comparison on all inputs of small formats and the equivalence check at full size are done.

## Amendment, December 30, 2026, after the rates for windows 34 to 42 were seen, before anything narrower was measured and before any synthesis

Seen: at window 36 both designs are undecided for at most 0.0071 % of the outputs (version 1.0 with H = 1.02 |x||w|: 1.28 %), 0 wrong, 0 outside the bound. So the best window may lie below 34, outside the grid above.
- Windows are extended downwards, the same for both: 24, 26, 28, 29, 30, 31, 32, 33.
- The assumption of 2.13 passes does not carry over to narrow windows, so the passes are now counted for each design and window, on its own undecided outputs.
- Computing again must be guaranteed to end: a pass has to be able to take at least one exponent, D = w - 15 - ceil(log2(L+1)) >= 1. For rows up to L = 6,144 that is w >= 29. Narrower windows are reported but cannot be chosen.
- Unchanged: cost AT (1 + p * passes), worst p, worst mean passes, 3 stages, tie at 1.4 %, then fewer register bits. All designs, version 1.0 included, get the same grid of clock targets.

## Second amendment, December 30, 2026 (asked for by Yoonsu), before any synthesis of the two units and before any other order of the products was measured

1. **Peak against up is decided by `synth/RULE.md`, the rule of version 1.0, word for word**: 2 and 3 stages, same undecided rate, smaller area x time wins; within 5 % a tie, then the simpler design. "Simpler" here is up: fewer
   register bits, no second exponent. "Same rate" is computed as written there (worst of the four runs, straight line in log(rate), mean ratio over the range both cover). This replaces the choice by total cost above.
   If a line has a rate of 0 at some window, that window is left out of the line, because log(0) does not exist; the smallest rate the sample can show is 1 in 42,552.
2. **The window of the winner** is chosen by total cost with recomputation, 3 stages, `recompute_rule.md`: smallest AT (1 + p * passes); within 1.4 % a tie, then the larger window (fewer undecided outputs). Windows below 29 cannot be chosen.
3. Windows 29, 30, 31, 32, 33, 34, 36 for both designs; the same cut positions, clock targets and recipes for both, taken from the version 1.0 grid of `flag36`. If the best point lies on the edge of the grid, it is widened for both.
   Version 1.0 is not synthesized again with other settings; its published points are used.
4. **Orders.** The undecided rates and wrong answers of version 1.0 (window 36), peak and up are measured on the same outputs in four orders of the same products:
   `model` as in the model; `large last` sorted by magnitude, largest at the end; `cancel` small, then the large positive ones, then the large negative ones, then small again, so that the running sum grows and
   cancels in the middle; `pair` the model order with one extra pair +X, -X in the middle, X = 2^10 times the largest product (this one adds two products and leaves the exact sum as it is).
   The choices in 1 and 2 use `model`, as version 1.0 did. The others are reported next to it. A wrong answer in any order: the design is out. If 1 or 2 would come out differently with the worst of the orders, that is said.
5. One table with version 1.0, window 36: area, time, area x time, undecided rate, total cost with recomputation. Below it the assumptions that are left. The cost of computing H for version 1.0 is not in its figures; that is said too.
6. Verilog against Lean as for version 1.0: all inputs on small formats, equivalence at full size with every bit paired by name and counted, feedback test, broken circuits caught.
