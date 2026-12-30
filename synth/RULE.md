# How the main design is chosen (fixed December 30, 2026, 04:47 PST)

Set by Yoonsu before the widened grid was run. At this moment a first set of 381 points (1 to 3 stages, windows 36/38/40 and 24/28) had already
been seen; the rule was not written blind to those.

1. Compare with pipelining (2 and 3 stages), at the same "not sure" rate: smaller area x time wins.
2. Within 5 %: a tie. Then the one-flag design, which is simpler and whose circuit proofs are finished.
3. If the running-bounds design wins, it becomes the main design only after its circuit proof (one block and many blocks) and a feedback
   comparison with 0 mismatches.
4. The losing design is published too. Every table gives the ratio to ordinary fp32 accumulation, names the process (Nangate45, typical corner,
   estimates after placement) and says "results per clock step"; no comparison with GPU clock rates.
5. Times within 0.1 ns count as equal.

How "the same rate" is computed, also fixed now: rate = worst of the four runs (Qwen3-0.6B and 1.7B, two seeds, 8 products per step). For each design and
number of stages take the smallest area x time over all grid points of each window, join neighbouring windows by a straight line in
log(rate), and compare the two lines over the range of rates both cover. The figure for the rule is the mean ratio over that range; the range is reported too.

Search effort, the same for both: five windows each, two bits apart (flag 34..42, bounds 22..30), the same cut positions, the same clock targets,
the same two mapping recipes. If the best point of any design lies on the edge of the grid, the grid is widened for BOTH by the same amount, until it is inside.

---
Note for readers: this file was committed on December 30, 2026 at 04:47 PST in our private working repository (commit a7884cf) and copied here unchanged. The grid was
widened after that, and stopped when the best points were inside it.
