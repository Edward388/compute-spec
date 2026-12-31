# Tests of the three additions on a Colab L4, December 31, 2026
First run (commit 9b21e53): stopped by hand. Kept weights: all passed. Three things were not in order, none of them a wrong answer:
- nasty softmax rows: the test stopped at its own check (tiny filler weights it did not expect), before the card was asked
- `generate()` did not use the recorded text (0 times), and the 14,777 records did not match by operation: Colab had another version of transformers, with other operations. Scores 224 of 224 and texts 8 of 8 were the same.
The next run fixes transformers at 4.57.1, the version of the records.

Second run (commit 79ab5df): the nasty softmax rows ended as FAILED: "exact routine on the CPU against the whole numbers: 84 of 332,800 different". The routine was right, the test was wrong: it took the quotient of exact numbers rounded once, while our written rule for softmax is: exact sum rounded to fp64, quotient in fp64, then rounded to bf16. Rows made this near to a middle tell the two apart. With the rule as written: 0 of 332,800 different. The expected numbers of wrong weights changed with it (0.1 x bound: 5 -> 0, 0.03 x: 65 -> 27, 0.01 x and 0: 87 -> 37), worked out again on a machine without a card before any card was asked.
Lines with "bound times" are missing in the output of this run: our own filter against library warnings took them for warnings.

## Third run, 12:50: the three additions as the default (commit 510bca5), 0.6B
Read off the page of the notebook, not a full copy: CARD ASKED L4, RECEIVED NVIDIA L4; soft_kinds, soft_worst, keep, text0.6B EXIT 0; NEW_LONG ALL PASSED; RESULT SHA256 418c09dfe3406fc66d8658f72b9962d435f83f7715affcfa2413b7f1d387ac8d 8051.
Switched on without being asked: soft True, keep recorded, lengths 4. 254,573,568 numbers compared with everything switched off, 0 different.

## Joined kernels for whole texts (whole.py), compiled for AMD cards, job 32353691
gfx90a, gfx942, gfx1100: 13 of 13 kernels each, no mad instructions. The job ends with JOB_EXIT 1 only because `grep -c` answers 1 when it counts 0. Compiled only, not run on an AMD card.
