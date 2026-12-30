# The output circuit: from the register to a bf16 number, "decided" or "not sure"

Written December 30, 2026, before any of it was built, synthesized or measured (asked for by Yoonsu). Version 1.0 does not contain it and is not changed.

**Four circuits, one job.** Input: the register of the unit (sign, significand of w bits, exponent of 10 bits, flag; for `peak` also the largest scale). Output: bf16 (16 bits) and one bit `not sure`.
| Unit | Error bound in the circuit | Other input |
|---|---|---|
| plain (fp32) | none: rounds the 24-bit register to bf16, half to even; no `not sure` bit | - |
| flag (version 1.0) | supplied by software: 8-bit significand and 10-bit exponent, rounded up; 0 if the flag is 0 | bound |
| peak | K * 2^(M), M = larger of kept scale and exponent, K = T (n+2) | K, 21 bits |
| up | K * 2^(exponent in the register) | K, 21 bits |

K and the bound depend only on the length of the row (and H), are the same for a whole row and come from the control: their cost is not counted, for any design. The cost of software computing H is not counted either; said in the table.

**How it decides.** lo = m - err, hi = m + err as exact integers; hi is brought to the top by one leading-zero count and one shifter, lo is shifted by the same amount; both are rounded to 8 bits, half to even.
Decided if the two roundings are the same number and lo > 0. When lo falls below the power of two under hi it says `not sure` although both ends might round to that power: allowed, because it can only add undecided outputs, never a wrong one; how many it adds is measured.
Range, the same for all four: rounded value too large -> infinity; exact zero (m = 0, flag 0) -> 0; result below the smallest normal bf16 number -> `not sure` for the three, 0 for plain. The inputs of the models never came near this; counted.

**Correct?** Against exact integer arithmetic in Python: all inputs at a small format, random and near-boundary inputs at full size; a circuit broken on purpose must be caught. A Lean theorem is a later step; until then this circuit is "checked by tools", not "proved".

**Area.** Same flow and library as the units, targets and recipes as there. The output circuit is pipelined (1, 2 or 3 stages, no feedback) with the smallest area whose time is not longer than that of the unit it serves, at the unit's best point for the same number of stages.
Two figures per accumulator: (a) one output circuit each: A(unit) + A(out); (b) 16 share one: A(unit) + A(out with a 16-to-1 selector in front) / 16. Time: the unit's. Both for 2 and 3 stages.
Waiting when 16 share one: each accumulator holds S sums (S stages). If all 16 finish together the last one waits 15 S clocks for a row of T S clocks (T = length / 8): share 15 / T, given for lengths 1,024, 4,096 and 6,144.
If neighbours start one clock apart, as in a systolic array, nobody waits; given as 0, that is arithmetic, not a measurement.

**Undecided rate.** From now on "worst case" = the largest over both models, both seeds and all four orders (`model`, `large last`, `cancel`, `pair`), all circuits on the same products; the rate in the model order is shown next to it. Total cost = AT (1 + p * passes) with that p and the worst mean of the passes.
This changes point 4 of the second amendment in `noH_rule.md`: the window is chosen with the worst of the orders. Everything else there stays: 3 stages, best total cost, within 1.4 % a tie, then the larger window; windows below 29 cannot be chosen; the area of the output circuit is then shown both ways and the choice is made without it, with a remark if it would change it.
**The default changes only after** the gate comparison of the chosen unit has passed for 2 and 3 stages.
