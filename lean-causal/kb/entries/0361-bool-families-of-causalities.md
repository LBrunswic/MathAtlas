---
id: 0361
title: "A Bool-indexed family of causalities written with `cond` has no rfl bridge to its precausalities"
kind: pitfall
created: 2026-12-23
---
`(cond b C D).toPrecausality = cond b C.toPrecausality D.toPrecausality` is not `rfl` for a variable `b`.

- Write the family as a structure with `toPrecausality :=` the family of precausalities, and prove each clause by
  `cases b` (`Gluing.pieces`). It still equals each branch by `rfl` at `true` and at `false`.
- A later `exact C.lemma _ h` whose hole is a proof may then fail with "don't know how to synthesize
  placeholder": give the proof (`Gluing.causality_absolutelyMinimal`).
