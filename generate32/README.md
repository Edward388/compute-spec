# generate32: every floating-point operation of Qwen3, printed from its definition

Each `.c` file here was printed by Lean from a program in the small language of [`One/Core.lean`](../One/Core.lean); the definition,
the program, the proof and the printer of each are in [`One/G/`](../One/G). The function in each file is
`uint32_t answer(const uint32_t *x, const uint32_t *y, W n)`.

| File | Operation | Definition / proof (One/G) | Proved up to the letters | Tried on every input |
|---|---|---|---|---|
| `answer32_f32.c`, `answer32_b16.c` | exact sum of fp32 products, rounded once to fp32 or bf16 (mul, add, fp32 -> bf16, bmm, the scores of attention version 2) | `Ops`, `Whole32`, `CRight32`, `Axioms32` | yes | no |
| `neg16.c`, `b16to32.c`, `argmax32.c` | neg (bf16), bf16 -> fp32, argmax (fp32) | `Moves`, `MovesC`, `AxiomsMoves` | yes | no |
| `mean32.c` | mean of a row: the exact sum rounded to fp64, divided with one rounding, then to fp32 | `MeanProg`, `MeanRight`, `AxiomsMean` | yes, for rows below 2^20 numbers | no |
| `rsqrt32.c` | 1/sqrt(x), rounded once to fp32 | `Rsqrt*`, `CRightRsqrt` | yes | yes, all 2^32 |
| `i64to32.c` | int64 -> fp32 (the position numbers) | `I64`, `I64C`, `AxiomsI64` | yes | no |
| `exp32.c` | exp, rounded once to fp32; a flag 0x7fc00001 means "not decided" | `Exp`, `ExpDone`, `AxiomsExp` | yes: every answer other than the flag | yes, all 2^32: no flag |
| `soft_thi.c`, `soft_tlo.c`, `soft_w.c` | softmax after exp: the sum rounded to fp64, each weight divided with one rounding, then bf16 | `Soft*`, `AxiomsSoft`, `AxiomsSoftNever` | yes, and softmax as a whole | no |
| `silu16.c` | silu (bf16), the exact value rounded once | `Silu*`, `AxiomsSilu` | yes, with its flag never given | yes, all 65,536 |
| `sin32.c`, `cos32.c` | sin and cos, rounded once to fp32 | `Trig*`, `AxiomsTrig`, `AxiomsTrigDone` | yes (January 1, 2027; until then: in progress) | yes, all 2^32: no flag |

Trusted, not proved: the C compiler and the chip, and [`../pytorch/gen_ops.py`](../pytorch/gen_ops.py) with
[`gen32.c`](../pytorch/gen32.c) and [`gen_moves.c`](../pytorch/gen_moves.c), which send each PyTorch operation to these
functions and loop over the numbers. Moves and the integer records of generation stay with PyTorch.

## On a GPU

[`gpu/`](gpu) holds CUDA (`.cu`) and HIP (`.hip`) printed by [`../One/G/PrintGpu32.lean`](../One/G/PrintGpu32.lean) from the same
programs: each file is the C function above, letter for letter (checked by the printer), inside a rows or dot kernel and a
launch loop. [`../One/GpuTextT.lean`](../One/GpuTextT.lean) proves that each file reads back to the same program and kernel,
that the kernel writes every place exactly once and covers all of them in any order of the threads, and that each launch
stays below 2^32 threads. `gpu/small/` is the same with a small chip card (4 threads a block, 3 blocks a launch), to test the
splitting. [`../pytorch/gen_gpu.py`](../pytorch/gen_gpu.py) sends the operations on a CUDA device to them; its moves (stacking,
broadcasting, gathering) are tested, not proved, and so are nvcc, hipcc and the card. CUDA ran on an NVIDIA A40 with the same
bits as the record; HIP is compiled only. Results: [`results/`](results).

Run the whole model with them (CPU; on a card, `--device cuda`):

```
cd pytorch
python check_chip.py full --device cpu --generated ../generate --generated32 ../generate32
```

`tests/` holds the tests of each file on its own, with the spoilt copies. The Lean build needs about 8 GB of memory for
each part of the silu check (`One/G/SiluP/`); the parts are built in four chains.
