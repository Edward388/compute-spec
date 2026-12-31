# Records

The records behind the figures on https://yoonsulee.org/compute for whole models on CPUs and GPUs. The TPU is in `../../tpu/`, the circuits in `../../synth/` and `../../stage2/`.

| Record | What it holds |
|---|---|
| `bits_2026-12-30.txt`, `speed_2026-12-30.txt` | the first comparison and speeds, Xeon and A100 |
| `a100_xeon_2026-12-30.txt` | all ways of computing on the A100 and the Xeon against the reference |
| `h100_2026-12-30/`, `rtx_pro_4500_2026-12-30/`, `rtx_5090_2026-12-30/`, `mi300x_2026-12-30/` | the whole package on each card |
| `mi300x_first_machine_2026-12-30/` | the same comparison on the machine rented before |
| `mi300x_launch_2026-12-30.txt` | launches just below, at and above 2^32 threads |
| `token_a100_sxm_2026-12-31/` | one token at a time on a rented A100: speeds by turns (`speed_*`), the runs in which the settings were chosen (`choosing_*`), an earlier version (`earlier_speed_*`), attacks, loop, bits against the 14,777 records, long texts, and two runs that ended as failed (`attack_failed_*`, `attack_stopped_*`); `rule.md`: when we say "faster" |
| `long_texts_2026-12-31/` | long texts and single tokens with joined kernels: an A100 SXM (`a100_sxm/`, `a100_sxm_three_additions/`, `a100_sxm_split_before/`) and an MI300X (`mi300x/`): speeds by turns, the 14,777 records, recorded texts, joined kernels against single operations, attacks on the bounds, a failed try of fewer multiplications (`strassen_*`), and a run on an L4 that ended as failed (`l4_colab/README.md`) |
| `quality_2026-12-30.txt` | loss per token, 102,200 predictions for each model |

Not here: the lists of hashes that each run writes (about 1 MB each). All 51 of them hold exactly what the references in `../bits/` hold (`compare_records.py`).
