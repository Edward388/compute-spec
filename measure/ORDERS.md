# Undecided rates in four orders, and the window of the unit without H

December 30, 2026. Measured with the Python models of the units. The rule for choosing the window was committed before these figures existed.

**The four orders.** The same products each time; only the order in which they reach the unit changes. The first is how the unit would be used. The other three were made to be hard.

| Order | What it is | Kind |
|---|---|---|
| `model` | the order of the row in the model | ordinary |
| `last` | the largest product is moved to the very end | made hard on purpose |
| `cancel` | products sorted so that a large partial sum builds up and is then cancelled | made hard on purpose |
| `pair` | two products added in the middle of the row: +X and -X, with X = 2^10 times the largest product. The exact sum does not change, but everything small is cut while X is in the register | made hard on purpose |

Inputs: every linear layer of Qwen3-0.6B and Qwen3-1.7B, three prompts, two random samples of outputs, 42,552 outputs per run. Each figure is the **worst of the four runs**. Units: `flag` = version 1.0, with H = 1.02 |x| |w|; `up` = scale only moves up; `peak` = largest scale kept.
**Wrong among decided answers: 0 in every run.** Undecided rate in % (mean number of passes to settle an undecided output, most passes seen):

| Unit | Window | `model` | `last` | `cancel` | `pair` |
|---|---|---|---|---|---|
| `flag` | 36 | 1.32 (2.13, 3) | 1.39 (2.13, 3) | 2.06 (2.11, 3) | 13.64 (2.53, 4) |
| `flag` | 38 | 0.24 (2.05, 3) | 0.27 (2.04, 3) | 0.49 (2.02, 3) | 4.54 (2.35, 4) |
| `flag` | 40 | 0.04 (2.00, 2) | 0.04 (2.00, 2) | 0.12 (2.00, 2) | 1.26 (2.21, 3) |
| `up` | 30 | 0.77 (3.17, 8) | 0.72 (3.25, 8) | 6.54 (3.29, 8) | 69.78 (2.02, 9) |
| `up` | 32 | 0.24 (2.49, 4) | 0.21 (2.50, 4) | 2.13 (2.44, 4) | 34.55 (2.01, 5) |
| `up` | 34 | 0.0635 (2.20, 3) | 0.0564 (2.25, 3) | 0.62 (2.14, 3) | 13.60 (2.01, 4) |
| `up` | 36 | 0.0118 (2.00, 2) | 0.0094 (2.00, 2) | 0.19 (2.03, 3) | 4.66 (2.00, 3) |
| `up` | 38 | 0.0024 (2.00, 2) | 0.0024 (2.00, 2) | 0.0400 (2.00, 2) | 1.45 (2.00, 3) |
| `up` | 40 | 0 | 0 | 0.0141 (2.00, 2) | 0.44 (2.00, 2) |
| `peak` | 30 | 0.77 (3.15, 8) | 0.72 (3.25, 8) | 6.52 (3.29, 8) | 69.78 (2.02, 9) |
| `peak` | 32 | 0.23 (2.49, 4) | 0.21 (2.50, 4) | 2.12 (2.44, 4) | 34.53 (2.01, 5) |
| `peak` | 34 | 0.0611 (2.20, 3) | 0.0564 (2.25, 3) | 0.60 (2.15, 3) | 13.57 (2.01, 4) |
| `peak` | 36 | 0.0094 (2.00, 2) | 0.0094 (2.00, 2) | 0.17 (2.03, 3) | 4.61 (2.00, 3) |
| `peak` | 38 | 0.0024 (2.00, 2) | 0.0024 (2.00, 2) | 0.0329 (2.00, 2) | 1.41 (2.00, 3) |
| `peak` | 40 | 0 | 0 | 0.0141 (2.00, 2) | 0.39 (2.00, 2) |

Every undecided output was settled by computing again on the same unit; none was left, and none of the settled answers was wrong.

`pair` depends on the length of the row. Undecided in %, all runs together:

| Unit | 1,024 | 2,048 | 3,072 | 6,144 |
|---|---|---|---|---|
| `flag` 36 | 6.49 | 10.28 | 19.17 | 32.83 |
| `flag` 38 | 1.89 | 3.30 | 6.49 | 12.02 |
| `up` 32 | 19.68 | 29.10 | 50.02 | 69.54 |
| `up` 36 | 2.24 | 3.51 | 6.63 | 11.57 |

## Which window

Total cost = area x time x (1 + p x passes), with p and the passes from the worst of the four orders, 3 stages, after placement, the final rounding not included. Differences of 1.4 % or less are a tie.

| Unit | Window | Area x time | Total, worst of four orders | Total, `model` order only |
|---|---|---|---|---|
| `up` | 34 | 50.94 | 66.52 | 51.01 |
| `up` | 36 | 51.88 | 56.77 | 51.89 |
| **`up`** | **38** | 53.48 | **55.03** | 53.48 |
| `up` | 40 | 56.55 | 57.05 | 56.55 |
| `flag` (version 1.0) | 36 | 56.20 | 75.62 | 57.79 |
| `flag` | 38 | 58.63 | 64.89 | 58.93 |
| `flag` | 40 | 63.07 | 64.83 | 63.12 |

- **Unit without H: window 38**, 50 register bits. Windows 36 and 40 cost 3.2 % and 3.7 % more.
- With the `model` order alone narrower windows would be cheaper. The rule counts the hard orders, so it pays for them.

## What this means for version 1.0

Version 1.0 chose window 36 with the `model` order. **That choice stays right for the `model` order. With the `pair` order counted it does not: 38 costs 14 % less than 36**, and 38 and 40 are a tie. Version 1.0 is not changed.
Its figure "worst case 1.28 %" was the worst of the inputs measured then. Two things have come up since:
- In the `pair` order the rate of window 36 is 8.7 to 9.3 % (0.6B) and 12.9 to 13.6 % (1.7B). Wrong among decided answers: still 0.
- With one CPU thread instead of eight the inputs that reach the linear layers differ in their last bits, and a run in the `model` order gave 1.32 %. On identical inputs the old and the new script agree exactly (1.2808 % both, 1.1844 % both).

Not known: rates on other models, and whether anything like `pair` occurs in real rows. Raw output: `orders_2026-12-30.txt`; script: `orders.py`.
