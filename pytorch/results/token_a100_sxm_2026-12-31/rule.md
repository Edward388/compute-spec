# When we say "faster than ordinary PyTorch, one token at a time"

This is `notes/win_rule.md`, named in `win.py`. Written December 31, 2026, 10:58, after the runs in `earlier_speed_*` and before those in `speed_*`; the first four points are older.

1. Qwen3-0.6B and 1.7B, new tokens one at a time, on the same card, in the same process, by turns.
2. The mark is the fastest way of ordinary PyTorch measured in that same process, with the same recording and the same loop as ours.
3. All 14,777 records equal, both models, both attention versions, with exactly the code that is timed.
4. torch.compile and the cache of fixed length stand in the table as well, also when we lose to them; long texts are given too. The sentence is "one token at a time", never "faster than PyTorch" alone.
5. At least 10 rounds. Swing = the larger of the two middle halves (75 % minus 25 %) of the rounds. If the gap between the middle values is not larger than the swing: "a tie", not "faster".
6. The settings are chosen in other runs (`choosing_*`) than the last measurement.
