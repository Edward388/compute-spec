# Contributing

Anyone can take part. No affiliation or degree is needed.

## Opening an issue

Open one at https://github.com/Edward388/compute-spec/issues for a question, a mistake, an idea, or a task you want to take.
For a mistake, say which file and theorem, what it claims, and why you think it is wrong. A small example helps.
Issues labelled "good first issue" are small and do not need knowledge of the whole project. Write a comment before you start,
so that two people do not do the same work.

## Sending a proof

A pull request with Lean code is merged when:

1. `lake build` passes from a fresh clone, with the Lean and Mathlib versions in this repository.
2. There is no `sorry`, and no new axiom.
3. Each main theorem has a `#print axioms` line, and its output is added to `AXIOMS.txt`.
   Only `propext`, `Classical.choice` and `Quot.sound` are accepted.
4. The file says in plain words what is proved and what is assumed. If the result is known, the source is cited.

## Sending a circuit, a measurement or a comparison

- Give the command, the versions and the raw output, so that someone else can repeat it.
- Print how many cases were compared and how many were expected. A run that stops early does not count as passed.
- Say which word applies: *proved* (checked by Lean), *checked on all inputs*, or *tested*.

## Names and license

- Your name stays on your work: commits keep their author, and merged contributors are listed in `README.md`.
- Contributions are under the Apache License 2.0, like the rest of the repository. Send only work you have the right to share.
- We hold no patents on this work and do not plan to file any. If you know of a patent that matters for your contribution, say so.
