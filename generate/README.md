# From one definition to C

`One/Spec.lean` holds the definition: the exact sum of the products of two rows of bf16 numbers, rounded once to bf16, half to even, with infinities, NaN and the sign of zero.
From it comes `generate/answer.c`. This is the first of five outputs that are planned (C, CUDA, HIP, whole numbers for a TPU, Verilog); the other four are not made yet.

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
