# Spoilt copies of the printed code (January 1, 2027)

Caught in the model (short run, DIFFERENT): fp32 fraction (operation 0), bf16 tie (23), bf16 -> fp32 (18), mean sum place (19), rsqrt rounding (21).

Not caught at first: mean "sticky_sum" (the sticky bit of the sum dropped). Short model run 32355037: SAME 1,848 of 1,848. It changes
the answer only when the exact sum lies just above a midpoint between two fp64 numbers. Kept as it was.
Then (same day) rows built for it, generate32/tests/mean32/ties.cpp: sum = A + A 2^-24 + A 2^-53 + A 2^-k, n = 4, every order, both signs,
A = 2^(e+1) for e = -100..100 step 3, k = 60..140 step 20. On the Mac (clang): printed mean32.c 12,000 rows compared, 0 differ;
sticky_sum copy 12,000 compared, 7,728 differ: caught.

Same answer everywhere (counted neither as caught nor as not caught): rsqrt "up" (the round-up test `< 4R` made `< 4R+1`).
The two sides are never equal (One/G/SqrtInt.lean not_half: no input lies exactly halfway), so the copy gives the same output as the
printed rsqrt on all 2^32 inputs (0 differ).

Later the same day, the rows widened (generate32/tests/mean32/ties.cpp, run with gcc on a shared cluster CPU, job 32355094, log mt_32355094.out; the Mac
with clang gave the same counts). Sum = A (1 + odd 2^-23) + A 2^-24 + mid A 2^-53 + tiny, n = 4: the fp64 midpoint just above or
just below 4M, the lower fp32 neighbour of M even or odd, and the exact sum a little above (48,000 rows), exactly on (12,864) or a
little below (48,000) the fp64 midpoint. Printed mean32.c: 108,864 compared, 0 differ (so ties to even at the exact midpoints too).
sticky_sum: 7,728 differ, all in one group (midpoint above 4M, even neighbour, sum a little above). That is the only place it can
differ: the sticky bit is read only when the round bit is 1 (the sum at or above an fp64 midpoint), it is 0 on an exact midpoint,
and dropping it turns "a little above" into "on", which changes the fp64 answer only where ties to even goes down, and then the
fp32 answer only where the fp64 answer is 4M itself. A first try with five numbers (n = 5) broke the structure and caught nothing;
not kept as a result, noted here.
Also caught by these rows: count, fp32_place, sign, sumplace, third_digit, window. Not reached by these rows (caught by the random
and special rows of harness.cpp instead): divide_more, nan, nan_flag, sticky_quot, subnormal.

## All operations printed (January 1, 2027, evening): jobs 32355485-88 full SAME 14,777 each; spoilt copies, short run (1,848)
exp terms (exp_spoil.py) -> DIFFERENT at op 65 (attention); silu horner16 -> op 78 (silu); sin terms -> op 16 (sin); cos terms -> op 14 (cos);
i64 exponent -> op 0 (inv_freq); soft_w exponent bias 1894 -> 1895 -> op 65 (attention). All six caught.
