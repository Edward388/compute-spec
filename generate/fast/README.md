# The fast kernel: fp64 first, with a bound

From the same definition as the kernel in `generate/gpu` (`One/Spec.lean`), a second CUDA and HIP kernel. It adds the products in fp64 and works out how far that sum can be off. If everything within that distance rounds to the same bf16 number, that is the answer; if not, the place is computed again exactly.

| step | how it is established |
|---|---|
| the bound holds for the additions of this kernel, with or without fused multiply-add; what it does not decide is computed exactly | proved: `fast_right`, `fast_all` |
| the letters, read back, are a kernel and a launch loop that fill every place once with the right answer, in any order of the blocks, write nothing past the end and never start 2^32 threads or more at once | proved: `fast_letters_right` in `One/FastText.lean` |
| the condition on fp64 (`Fp` in `One/Bits.lean`) can be met: a model of IEEE fp64 written in Lean meets it | proved: `fast_on_ieee` |
| a real card, with the options in `OPTIONS.txt`, computes fp64 like that | not proved; tested |
| the first lines of each file, the makers' compilers | trusted |

Conditions: at most 2^20 products for each place, rows x columns below 2^63, each input below 2^64 numbers. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

```
lake env lean --run generate/fast/PrintFast.lean OUT     # prints both files and reads them back
bash generate/fast/test_fast.sh cuda                     # or hip; needs a card and its compiler
(cd generate/fast && python speed_fast.py . ../gpu/answer.cu ../../pytorch)   # beside the kernels written by hand
```

`worst.py` makes the 40 hard inputs, `worst_expect.py` works out without a card how many of them a bound that is too small gets wrong (`expected.txt`), `choose.py` and `make_card.py` measure which kernel is the faster one at 24 sizes (`cards/`). `speed_fast.py`, `choose.py` and `model_fast.py` use the kernels written by hand in `pytorch/`.

Records in `results/`: L4, A100 SXM (rented), A100 PCIe with five ways in one job, MI300X, and the first run on a T4, which ended as FAILED because our expected number was wrong (32 written, 36 right; the kernel was right).
