# v1.1: choosing the window by total cost, recomputation included

Written on December 30, 2026, before any recomputation was measured. Known at this time: the undecided rates and area x time of version 1.0, so the break-even
R = 5.3 between windows 36 and 38 (3 stages) is known. Version 1.0 is not changed by this.

Total cost of one output, with ordinary fp32 accumulation of the same number of stages = 1:

    cost(w) = AT(w) + p(w) * R(w)

AT: best area x time from version 1.0. p: undecided rate (worst case measured), H = 1.02 |x||w|. R: cost of computing one undecided output again.

Three ways to compute again. Each gets its own table; they are not mixed.
1. **On the same unit.** Pass 1 takes only the products with the largest exponents, as many as the window holds without any cut; pass 2 takes the rest, with an error bound of its own. If still not
   decided, the rest is split again. R(w) = mean number of passes, counted on the undecided outputs of the real models, times AT(w). Choosing products by exponent needs a small gate that is not in the
   unit today: say so.
2. **On one shared full-width unit.** R = area x time of the full-width unit, known for 1 stage only (10.63). So this table is for 1 stage only.
3. **In software** (A100, CPU). Measured time of one recomputed output divided by the time of one output of an ordinary product on the same device. This assumes that the device is as much
   slower for both; it does not describe a unit with a separate host.

Choice: way 1, 3 stages, windows 34, 36, 38, 40, 42, smallest cost. A difference of 1.4 % or less (the noise of the tools measured for version 1.0) is a tie; then both stay recommended.
Every recomputed answer is compared with the exact sum rounded once. One wrong answer and the way is out.
