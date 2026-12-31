# Operations opened in the whole-number model: they only move bits

Written by tpu/test_allowed.py from tpu/moves.py. bf16: all 65,536 patterns; fp32: 65,536 patterns with zeros, subnormals, infinities and NaN of several kinds. PyTorch 2.8.0+cu126, CPU.
Opened only when the type of the numbers stays the same. While the hash of a result is read, also `view.dtype` to bytes.

| operation | why the bits stay | compared | different |
|---|---|---|---|
| `view.default` | same numbers in the same order, another shape | 131,072 | 0 |
| `_unsafe_view.default` | as view | 131,072 | 0 |
| `reshape.default` | as view; copies when the order in memory asks for it | 131,072 | 0 |
| `transpose.int` | exchanges two axes | 131,072 | 0 |
| `t.default` | exchanges the two axes | 131,072 | 0 |
| `permute.default` | reorders the axes | 131,072 | 0 |
| `slice.Tensor` | takes a range | 18,572 | 0 |
| `select.int` | takes one row | 512 | 0 |
| `cat.default` | puts blocks one after the other | 262,144 | 0 |
| `unsqueeze.default` | adds an axis of length 1 | 131,072 | 0 |
| `squeeze.dim` | removes an axis of length 1 | 131,072 | 0 |
| `expand.default` | repeats without a copy | 393,216 | 0 |
| `clone.default` | a copy | 131,072 | 0 |
| `copy_.default` | a copy into given memory | 131,072 | 0 |
| `contiguous.default` | a copy in the order of the shape | 131,072 | 0 |
| `detach.default` | the same memory | 131,072 | 0 |
| `alias.default` | the same memory | 131,072 | 0 |
| `lift_fresh.default` | the same memory | 131,072 | 0 |
| `embedding.default` | takes rows by number | 358,400 | 0 |
| `to.dtype_layout` | only with the type it already has: the same memory | 131,072 | 0 |
