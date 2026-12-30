# compute-spec

Machine-checked error theorems for matrix products, written in Lean 4 with Mathlib.

**This is a reference specification and a set of theorems. No kernel on any real chip has
been certified with it.**

## What is proved

The reference is the exact real matrix product. A kernel is described by how it rounds and
by the order in which it adds (any binary tree that uses every term once).

| Theorem | Statement |
|---|---|
| `KC.matmul_certified` | Each output entry is within an explicit bound of the exact real value. |
| `KC.matmul_cross_chip` | Two kernels differ by at most the sum of their two bounds. |
| `KC.DotKernel.cross_chip_eq` | If the exact value is far enough from a rounding boundary, two kernels that store with the same rounding return the same number, for the same inputs. |
| `KC.fma_error` | The bound for kernels built from fused multiply-adds, in any tree order, started from zeros or products. |
| `KC.fmaChain_certified` | The bound for the plain loop `s := fma(a_i, b_i, s)` started from 0, including a rounded store. |
| `KC.fmaChain_eq_rounded_ref` | That loop returns the rounded exact value when the exact value is far enough from a rounding boundary. |

The rounding constants are parameters: 2^-24 describes fp32, 2^-8 describes bf16.

## What is assumed, not proved

- **Relative error for every real number.** Each rounding is assumed to have relative error
  at most `u` on all of the reals. No finite format does that. It describes a format with
  unlimited exponent range and matches IEEE rounding only while nothing overflows or
  underflows. Overflow, underflow and subnormal results are therefore excluded.
- **FMA** is assumed to round `a*b + s` once.
- **The chip.** That a given instruction rounds this way, and that a given kernel adds in the
  stated order, is not proved here. GPU matrix units may align and truncate several products
  together, which this model does not describe.
- NaN, infinity and signed zero are not modelled.

## Build

Needs [elan](https://github.com/leanprover/elan) and about 8 GB of disk space.

```
git clone https://github.com/Edward388/compute-spec
cd compute-spec
lake exe cache get
lake build
```

The build prints the axioms used by the main theorems. `AXIOMS.txt` holds the expected
output: only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`.
Versions: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## License

Apache License 2.0, see `LICENSE`.
