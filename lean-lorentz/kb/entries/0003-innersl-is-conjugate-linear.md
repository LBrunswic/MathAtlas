---
id: 0003
title: "`innerSL ℝ` is conjugate-linear in its type"
kind: pitfall
created: 2026-12-23
---
`innerSL ℝ : F →L⋆[ℝ] F →L[ℝ] ℝ`, and `HAdd` with an `F →L[ℝ] F →L[ℝ] ℝ` fails to synthesize, a type
ascription included. Name it once at the real type (`Lorentz.innerForm`, whose `apply` lemma is
`rfl`) and use the name.
