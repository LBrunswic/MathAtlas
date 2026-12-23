---
id: 0363
title: "Rebuilding a causality on a named precausality: what breaks in the openness clauses"
kind: pitfall
created: 2026-12-23
---
With `toPrecausality := fooPre`, the clauses on `≪` see `fooPre.lt`, not its formula.

- An empty `≪`: `by simp` makes no progress. Use `isOpen_empty`, or `simp [fooPre]`.
- `rw` with an equation on `{y | …}` finds no occurrence: put `change IsOpen {y | …}` first (`cutLine`).
- `isOpen_lt_right U _ := …` with `U` unused is refused by the linter under `warningAsError`: write `_ _`.
