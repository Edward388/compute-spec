# Measurements behind version 1.0

**Undecided rates.** `same.py` and `hrate.py` take real inputs and weights of Qwen3-0.6B and Qwen3-1.7B (bf16, every linear layer), pick outputs at random with a
fixed seed, model the unit in fp64 and compare each decided answer with the exact sum, rounded once. 42,552 outputs per run, two seeds per model.
This is a model of the circuit in Python, not a run on hardware. It was compared step by step with the Lean definition of the unit, windows 36 and 38: 179,200 steps compared of 179,200 expected, 0 mismatches in value and flag, and 0 wrong among 4,400 final answers. The inputs were random numbers, a wide range of exponents, large terms that cancel, sums next to a rounding boundary, and real inputs and weights of both models. Four runs with a window made wrong on purpose were caught. This is a test, not a proof. The model was not compared with the Verilog directly; the Verilog has its own comparison with the reference circuit printed from Lean.
Script: `model_vs_lean.py`, output: `MODEL_VS_LEAN_2026-12-30.txt`.

    python same.py  --model Qwen/Qwen3-0.6B --prompts prompts.jsonl --seed 0 --out out.npz      # all designs; add --windows 42 for that window
    python hrate.py --model Qwen/Qwen3-0.6B --prompts prompts.jsonl --seed 0                    # one flag, each way of getting H

`prompts.jsonl` has one object with a `text` field per line; the first three lines are used. Ours: the first item of the GSM8K test set, "Explain how photosynthesis works to a
ten-year-old.", and the second item of the GSM8K test set.

Raw output: `RATES_2026-12-30.txt` (columns after the bar: undecided %, wrong among decided answers, exact sum outside the bound) and `RATES_BY_H_2026-12-30.txt`.

**Choice of the design and the table.** `python final_table.py ../synth/POINTS_2026-12-30.txt RATES_2026-12-30.txt ../synth/EXTRA_POINTS_2026-12-30.txt out`
prints the verdict of the rule in `../synth/RULE.md` and the table; with matplotlib it also draws the graph.
