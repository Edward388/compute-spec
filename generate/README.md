# From one definition to C, CUDA and HIP

`One/Spec.lean` holds the definition: the exact sum of the products of two rows of bf16 numbers, rounded once to bf16, half to even, with infinities, NaN and the sign of zero.
From it come `generate/answer.c`, `generate/gpu/answer.cu` and `generate/gpu/answer.hip`. Two more outputs are planned (whole numbers for a TPU, Verilog) and not made yet.

## C

| step | how it is established |
|---|---|
| for every input there is exactly one right answer | proved: `answer_exists_unique` in `One/Round.lean` |
| the program "whole sum", in a small language, gives that answer for up to 2^20 (1,048,576) products | proved: `wholeSum_onC` in `One/WholeRight.lean`; the same for the sizes meant for a TPU and a circuit: `wholeSum_onTPU`, `wholeSum_onCircuit`, `same_bits` |
| every program of the small language keeps its meaning when it is turned into C, and never does what C leaves undefined (a shift too far, a place outside an array) | proved: `ofProg_right` in `One/C.lean`, for the meaning of C written there |
| printing loses nothing: reading the letters gives the same function | proved: `readBack_letters` in `One/CText.lean` |
| so the letters mean the right answer | proved: `letters_right` in `One/CRight.lean` |
| the file on the disk holds these letters | `Print.lean` reads the file again and compares; its first two lines (`#include`, `typedef`) are fixed text and trusted |
| our meaning of C is that of the C standard; the compiler and the processor follow it | not proved. Tested with `test_c.sh` |

Condition of the theorems: at most 2^20 products. Every bf16 input is allowed. Axioms used: `propext`, `Classical.choice`, `Quot.sound` (`generate/AXIOMS.txt`).

```
lake exe cache get && lake build One
lake env lean generate/Axioms.lean                          # the axioms
lake env lean --run generate/Print.lean generate/answer.c   # writes the C file and reads it back
bash generate/test_c.sh generate/answer.c pytorch           # needs gcc and Python; about a minute on 16 cores
```

The test compares 80,000 cases with answers worked out in exact fractions (`cases.py`) and 20,000,000 random cases with the exact routine this project already used (`pytorch/unit.h`, written by hand), repeats 110,000 with gcc's checks for undefined behaviour, and spoils the C file in seven ways: each one must be noticed. For every program the test prints the hash of the C file that gcc really read.
The printed C is not fast: it adds in a register that is wide enough for everything. It is about 1.7 times slower than our hand-written exact routine (one core, one run).

Printing, reading back and proving that nothing is lost was done before by others, for other targets: [lean-native](https://github.com/lfglabs-dev/lean-native) (MIT) and [Sparkle](https://github.com/Verilean/sparkle) (Apache-2.0). We took the idea; the code here is our own.

## CUDA and HIP

`gpu/answer.cu` and `gpu/answer.hip` hold the same function as the C file, a kernel that computes one place of the matrix in each thread, and a loop that starts it. The two files are the same except for their first seven lines.

| step | how it is established |
|---|---|
| every place of the matrix belongs to exactly one thread: none is left out, none is written twice | proved: `plan_once` in `One/Gpu.lean` |
| the printed loop starts exactly these launches, each below 2^32 threads, and ends | proved: `starts_plan`, `plan_small` |
| in every order of the threads the matrix is right; nothing past its end is read or written | proved: `kernel_right` |
| reading the printed letters gives the same kernel and loop | proved: `readGpu_letters` in `One/GpuText.lean` |
| all of this together with the function above | proved: `gpu_letters_right` |
| the files on the disk hold these letters | `PrintGpu.lean` reads them again and compares |
| the first seven lines of each file | trusted |
| a launch runs every thread of every block exactly once; the words of the loop mean what is written beside them in Lean | assumed |
| `x`, `y` and `z` are as large as stated, and `z` overlaps neither `x` nor `y` | assumed; the sizes are in the theorem, the arrays are separate there from the start |
| the makers' compilers and the chips | tested with `gpu/test_gpu.sh` |

Conditions: at most 2^20 products for each place, and sizes that fit into 64-bit numbers.

```
lake env lean --run generate/PrintGpu.lean generate/gpu            # writes both files and reads them back
lake env lean --run generate/PrintGpu.lean generate/gpu/small 7 13 # the same for a made-up small card: launches are split far more often
bash generate/gpu/test_gpu.sh cuda                                 # or hip; needs nvcc or hipcc and a card with 9 GB
BIG=1 bash generate/gpu/test_gpu.sh hip                            # also a matrix of more than 2^32 places, with and without splitting; 18 GB
python generate/gpu/speed_gpu.py generate/gpu/answer.cu pytorch    # speed beside the kernels written by hand
```

If a rented machine shows more processors than it gives you, set `OMP_NUM_THREADS` to the number you really have; otherwise the comparison on the CPU hardly moves.

Records: [`gpu/results/`](gpu/results/). The printed kernel is simple and not fast: one exact sum for each thread.

A faster one, fp64 first with a proved bound: [`fast/`](fast/README.md).
