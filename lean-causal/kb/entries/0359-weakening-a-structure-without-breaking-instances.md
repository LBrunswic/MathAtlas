---
id: 0359
title: "To weaken a structure's fields, keep the old ones in a structure extending it, the new ones as defaults"
kind: pattern
created: 2026-12-23
---
`GermGeometry extends Geometry` has the four old fields and `restart_future := …` built from them: an instance
written for the old `Geometry` compiles once its type is renamed, and `.toGeometry` gives the new one.

- In the default value give the parent's data explicitly, `⟨Str, causality, IsMor⟩`: `_` does not unify.
- State the derivation on the bare data with the laws as hypotheses (`PreGeometry.restart_future_of_germExt_of_slice`),
  since no instance of the structure exists yet when the field is filled.
