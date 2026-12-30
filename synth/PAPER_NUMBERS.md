# Rounded and computed numbers of paper version 1.1

Written by `synth/paper_numbers.py`, which computes every line again from the raw files and stops if one does not agree. Numbers that are only copied (counts, times, hashes) are not listed.

| In the paper | From what and how | Computed |
|---|---|---|
| 42.1 | ordinary fp32, 3 stages: 15,334 um2 x 2.743 ns / 1000 | 42.061 |
| 42.7 | ordinary fp32, reads subnormals, 3 stages: 15,398 um2 x 2.775 ns / 1000 | 42.729 |
| 50.9 | window 38, 3 stages: 18,931 um2 x 2.690 ns / 1000 | 50.924 |
| 54.9 | window 38, any input, 3 stages: 19,627 um2 x 2.799 ns / 1000 | 54.936 |
| 58.8 | version 1.0, w = 36, 3 stages: 18,522 um2 x 3.177 ns / 1000 | 58.844 |
| 59.6 | ordinary fp32, 2 stages: 15,125 um2 x 3.938 ns / 1000 | 59.562 |
| 61.2 | ordinary fp32, reads subnormals, 2 stages: 15,253 um2 x 4.012 ns / 1000 | 61.195 |
| 71.4 | window 38, 2 stages: 18,635 um2 x 3.832 ns / 1000 | 71.409 |
| 72.3 | window 38, any input, 2 stages: 19,051 um2 x 3.793 ns / 1000 | 72.26 |
| 82.0 | version 1.0, w = 36, 2 stages: 18,359 um2 x 4.466 ns / 1000 | 81.991 |
| 43.0 | ordinary fp32, 3 stages, routed: smallest value of the runs with 0 violations | 43.03 |
| 43.6 | ordinary fp32, reads subnormals, 3 stages, routed: smallest value of the runs with 0 violations | 43.62 |
| 52.0 | window 38, 3 stages, routed: smallest value of the runs with 0 violations | 51.99 |
| 56.1 | window 38, any input, 3 stages, routed: smallest value of the runs with 0 violations | 56.13 |
| 61.1 | ordinary fp32, 2 stages, routed: smallest value of the runs with 0 violations | 61.12 |
| 62.9 | ordinary fp32, reads subnormals, 2 stages, routed: smallest value of the runs with 0 violations | 62.91 |
| 73.2 | window 38, 2 stages, routed: smallest value of the runs with 0 violations | 73.18 |
| 74.1 | window 38, any input, 2 stages, routed: smallest value of the runs with 0 violations | 74.13 |
| 1.21 | window 38 to ordinary, 3 stages: 50.92 / 42.06 | 1.2107 |
| 1.29 | any input to ordinary with subnormals, 3 stages: 54.94 / 42.73 | 1.2857 |
| 1.40 | version 1.0 with fixed rows to ordinary, 3 stages: 58.84 / 42.06 | 1.399 |
| 1.21 | window 38 to ordinary, 3 stages, routed: 51.99 / 43.03 | 1.2082 |
| 1.29 | any input to ordinary with subnormals, 3 stages, routed: 56.13 / 43.62 | 1.2868 |
| 1.20 | window 38 to ordinary, 2 stages: 71.41 / 59.56 | 1.1989 |
| 1.18 | any input to ordinary with subnormals, 2 stages: 72.26 / 61.20 | 1.1808 |
| 1.38 | version 1.0 with fixed rows to ordinary, 2 stages: 81.99 / 59.56 | 1.3766 |
| 1.20 | window 38 to ordinary, 2 stages, routed: 73.18 / 61.12 | 1.1973 |
| 1.18 | any input to ordinary with subnormals, 2 stages, routed: 74.13 / 62.91 | 1.1784 |
| 1.22 | window 38 to ordinary, 3 stages, one output circuit for 16: 51.48 / 42.31 | 1.2167 |
| 1.29 | window 38 to ordinary, 3 stages, one output circuit each: 55.78 / 43.19 | 1.2916 |
| 1.20 | window 38 to ordinary, 2 stages, one output circuit for 16: 72.17 / 59.92 | 1.2044 |
| 1.28 | window 38 to ordinary, 2 stages, one output circuit each: 78.01 / 61.18 | 1.2752 |
| 44.1 | ordinary fp32 of version 1.0, 3 stages | 44.133 |
| 56.7 | ordinary fp32 of version 1.0, 2 stages | 56.681 |
| 1.26 | window 38 to that cheaper ordinary unit, 2 stages: 71.41 / 56.68 | 1.2598 |
| 7.9 | any input against window 38, 3 stages: 100 x |54.94 / 50.92 - 1| | 7.8775 |
| 1.2 | the same, 2 stages: 100 x |72.26 / 71.41 - 1| | 1.1919 |
| 1.0 | input check against any input, 3 stages: 100 x |54.38 / 54.94 - 1| | 1.0072 |
| 3.1 | the same, 2 stages: 100 x |74.52 / 72.26 - 1| | 3.1286 |
| 4.7 | ordinary unit with fixed rows against that of version 1.0, 3 stages: 100 x |42.06 / 44.13 - 1| | 4.6944 |
| 1.34 | version 1.0 to the better ordinary unit, 3 stages: 56.20 / 42.06 | 1.3362 |
| 1.27 | version 1.0 to the ordinary unit of version 1.0, 3 stages: 56.20 / 44.13 | 1.2735 |
| 2.9 | last of 16 waits 15 x S clocks, a row of 4,096 takes S x 4,096 / 8: 100 x 15 / 512 | 2.9297 |
| 0.0635 | scale only up, w = 34, order model: undecided / outputs in %, worst of 4 runs | 0.063452 |
| 0.0564 | scale only up, w = 34, order last: undecided / outputs in %, worst of 4 runs | 0.056402 |
| 0.62 | scale only up, w = 34, order cancel: undecided / outputs in %, worst of 4 runs | 0.61572 |
| 13.60 | scale only up, w = 34, order pair: undecided / outputs in %, worst of 4 runs | 13.6 |
| 50.9 | scale only up, w = 34, 3 stages, sums left to the tool | 50.936 |
| 66.5 | scale only up, w = 34: 50.94 x (1 + p x passes), largest rate and largest mean number of passes over the four orders: passes 2.25 | 66.522 |
| 0.0118 | scale only up, w = 36, order model: undecided / outputs in %, worst of 4 runs | 0.01175 |
| 0.0094 | scale only up, w = 36, order last: undecided / outputs in %, worst of 4 runs | 0.0094003 |
| 0.19 | scale only up, w = 36, order cancel: undecided / outputs in %, worst of 4 runs | 0.18566 |
| 4.66 | scale only up, w = 36, order pair: undecided / outputs in %, worst of 4 runs | 4.6555 |
| 51.9 | scale only up, w = 36, 3 stages, sums left to the tool | 51.877 |
| 56.8 | scale only up, w = 36: 51.88 x (1 + p x passes), largest rate and largest mean number of passes over the four orders: passes 2.03 | 56.768 |
| 0.0024 | scale only up, w = 38, order model: undecided / outputs in %, worst of 4 runs | 0.0023501 |
| 0.0024 | scale only up, w = 38, order last: undecided / outputs in %, worst of 4 runs | 0.0023501 |
| 0.04 | scale only up, w = 38, order cancel: undecided / outputs in %, worst of 4 runs | 0.039951 |
| 1.45 | scale only up, w = 38, order pair: undecided / outputs in %, worst of 4 runs | 1.45 |
| 53.5 | scale only up, w = 38, 3 stages, sums left to the tool | 53.477 |
| 55.0 | scale only up, w = 38: 53.48 x (1 + p x passes), largest rate and largest mean number of passes over the four orders: passes 2.00 | 55.029 |
| 0 | scale only up, w = 40, order model: undecided / outputs in %, worst of 4 runs | 0 |
| 0 | scale only up, w = 40, order last: undecided / outputs in %, worst of 4 runs | 0 |
| 0.01 | scale only up, w = 40, order cancel: undecided / outputs in %, worst of 4 runs | 0.0141 |
| 0.44 | scale only up, w = 40, order pair: undecided / outputs in %, worst of 4 runs | 0.44181 |
| 56.5 | scale only up, w = 40, 3 stages, sums left to the tool | 56.549 |
| 57.0 | scale only up, w = 40: 56.55 x (1 + p x passes), largest rate and largest mean number of passes over the four orders: passes 2.00 | 57.048 |
| 1.32 | version 1.0, w = 36, order model: undecided / outputs in %, worst of 4 runs | 1.3231 |
| 1.39 | version 1.0, w = 36, order last: undecided / outputs in %, worst of 4 runs | 1.3865 |
| 2.06 | version 1.0, w = 36, order cancel: undecided / outputs in %, worst of 4 runs | 2.0587 |
| 13.64 | version 1.0, w = 36, order pair: undecided / outputs in %, worst of 4 runs | 13.642 |
| 56.2 | version 1.0, w = 36, 3 stages, sums left to the tool | 56.202 |
| 0.24 | version 1.0, w = 38, order model: undecided / outputs in %, worst of 4 runs | 0.24441 |
| 0.27 | version 1.0, w = 38, order last: undecided / outputs in %, worst of 4 runs | 0.26556 |
| 0.49 | version 1.0, w = 38, order cancel: undecided / outputs in %, worst of 4 runs | 0.48881 |
| 4.54 | version 1.0, w = 38, order pair: undecided / outputs in %, worst of 4 runs | 4.5427 |
| 58.6 | version 1.0, w = 38, 3 stages, sums left to the tool | 58.63 |
| 75.6 | version 1.0, w = 36, total cost (measure/ORDERS.md) | 75.62 |
| 64.9 | version 1.0, w = 38, total cost (measure/ORDERS.md) | 64.89 |
| 14 | version 1.0, window 38 against 36, total cost: 100 x |64.89 / 75.62 - 1| | 14.189 |
| 2.2 | scale only up, w = 36, pair, length 1,024: 100 x 1366 / 60912 | 2.2426 |
| 11.6 | scale only up, w = 36, pair, length 6,144: 100 x 1399 / 12096 | 11.566 |
| 8.7 | version 1.0, w = 36, pair: smallest of 4 runs | 8.7305 |
| 13.6 | the same, largest of 4 runs | 13.642 |
| 1 | window 38, model: undecided, sum of 4 runs | 1 |
| 1 | window 38, last: undecided, sum of 4 runs | 1 |
| 40 | window 38, cancel: undecided, sum of 4 runs | 40 |
| 2,047 | window 38, pair: undecided, sum of 4 runs | 2047 |
| 170,208 | outputs per order: 4 runs x 42,552 | 1.7021e+05 |
| 522 | bf16: 2 x 8 + 2 x (120 + 133) | 522 |
| 5,349 | largest n with n x 229376^2 < 2^48 | 5349 |
| 10,699 | largest n with n x 229376^2 < 2^49 | 10699 |
| 21,399 | largest n with n x 229376^2 < 2^50 | 21399 |
| 4.3 | products in Qwen3-0.6B: 43,063,967,744 / 10^10 | 4.3064 |
| 6,298 | hard sums undecided at first: 28,000 - 21,702 | 6298 |
| 1,580 | of these in exact software: 6,298 - 4,718 | 1580 |
| 50 | register bits: 1 + 38 + 10 + 1 | 50 |
| 10 | K per step for 8 products: n + 2 | 10 |
