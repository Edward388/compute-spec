"""The operations that may touch floating-point numbers without being whole-number arithmetic: each only moves bits. Name, reason, and a call for the test.
int_model.py opens exactly this list, and only when all numbers in and out have ONE type (no conversion). test_allowed.py runs every entry over all 65,536 bf16 patterns and 65,536 fp32 patterns.
Anything not here stops the run: +, -, *, /, comparisons, maximum, sums, functions, conversions of type."""
import torch
A = torch.ops.aten; sq = lambda x: A.view.default(x, [256, 256]); IDX = (torch.arange(700) * 37) % 256
MOVES = {
    "view.default": ("same numbers in the same order, another shape", lambda x: A.view.default(x, [256, 256])),
    "_unsafe_view.default": ("as view", lambda x: A._unsafe_view.default(x, [256, 256])),
    "reshape.default": ("as view; copies when the order in memory asks for it", lambda x: A.reshape.default(sq(x).t(), [65536])),
    "transpose.int": ("exchanges two axes", lambda x: A.transpose.int(sq(x), 0, 1)),
    "t.default": ("exchanges the two axes", lambda x: A.t.default(sq(x))),
    "permute.default": ("reorders the axes", lambda x: A.permute.default(A.view.default(x, [16, 64, 64]), [2, 0, 1])),
    "slice.Tensor": ("takes a range", lambda x: A.slice.Tensor(x, 0, 3, 65001, 7)),
    "select.int": ("takes one row", lambda x: A.select.int(sq(x), 1, 200)),
    "cat.default": ("puts blocks one after the other", lambda x: A.cat.default([x, sq(x).t().reshape(-1)], 0)),
    "unsqueeze.default": ("adds an axis of length 1", lambda x: A.unsqueeze.default(x, 0)),
    "squeeze.dim": ("removes an axis of length 1", lambda x: A.squeeze.dim(x[None], 0)),
    "expand.default": ("repeats without a copy", lambda x: A.expand.default(x[None], [3, 65536])),
    "clone.default": ("a copy", lambda x: A.clone.default(sq(x).t())),
    "copy_.default": ("a copy into given memory", lambda x: A.copy_.default(torch.zeros_like(sq(x)), sq(x).t())),
    "contiguous.default": ("a copy in the order of the shape", lambda x: A.contiguous.default(sq(x).t())),
    "detach.default": ("the same memory", lambda x: A.detach.default(x)),
    "alias.default": ("the same memory", lambda x: A.alias.default(x)),
    "lift_fresh.default": ("the same memory", lambda x: A.lift_fresh.default(x)),
    "embedding.default": ("takes rows by number", lambda x: A.embedding.default(sq(x), IDX)),
    "to.dtype_layout": ("only with the type it already has: the same memory", lambda x: A.to.dtype_layout(x, dtype=x.dtype)),
}
