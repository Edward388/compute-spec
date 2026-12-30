# Rule: units that read stored operands, subnormal numbers, infinity and NaN

Written December 30, 2026, after a first small grid (3 cuts x 3 targets x 2 recipes per number of stages) and before the grid below was run.
The small grid showed that the place of the pipeline cut matters more than the thing to be measured: with 2 stages the best points of some units lie at or beyond the last cut (.5). It is not used for the choice.

**Units**, all with 8 products per step, same flow, same grid:
`pl` ordinary fp32 accumulation; `flag36` version 1.0; `up38` scale only up, window 38: these three get the hidden bit from outside.
`plzero`, `up38zero`: operands as stored, subnormal inputs read as 0. `plsub`, `up38sub`: operands as stored, subnormal inputs read as they are. `up38all`: as `up38sub`, plus one bit that remembers infinity and NaN (51 register bits).
`_fix`: sums written as rows of full adders, no merging or sharing in the synthesis tool: `pl_fix`, `up38_fix`, `up38all_fix`.

**Grid:** 2 stages, cuts .35 .4 .43 .46 .5 .53 .56 .6 .65; 3 stages, first cut .25 .28 .3 .33 .36, second .53 .58 .62 .66. Targets 1.0, 3.20, 3.60 ns (2 stages), 1.0, 2.47, 2.80 ns (3 stages). Recipes a and b. Cuts that give the same circuit are run once.
If the best point of a unit has a cut at the edge of the grid, the grid is widened for all units.

**Measure:** the smallest area x time of each unit, per number of stages. Differences up to 1.4 % (best points) count as equal.

**Choice** (Yoonsu): if `up38all` costs at most 1.4 % more than `up38` with 3 stages, it becomes the recommended unit. Otherwise both stay in the table and `up38` stays recommended.
Next to it the same comparison against `up38zero`, which reads the same stored operands, is reported; it does not decide.

**Widened, December 30, 2026** (as the rule says, for all units): with 3 stages the best points of `plzero` and `plsub` had cuts .36,.66, the edge of the grid. Added: first cuts .4 .44, second cuts .7 .74, with all combinations.
`flag36_fix` (version 1.0 with fixed adder rows) is added on the full grid, because the ordinary unit got better with fixed rows and the comparison should give both the same chance.
"Ordinary fp32" in the ratios is the best ordinary unit of each kind of input over all points measured so far, including the points published before.
