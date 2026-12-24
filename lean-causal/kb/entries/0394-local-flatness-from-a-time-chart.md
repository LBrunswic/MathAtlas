---
id: 0394
title: "Local flatness of a Cauchy surface from a time chart, with no straightening of the field; {τ = a} in E₀"
kind: pattern
created: 2026-12-24
---
`Causal.OrbitChart` (layer 1), `Causal.Remarks.SingularCauchySurfaces` and `.TauLevel` (`theo:geroch_sing`, unmarked).

**A time chart is enough.** `Causality.IsTimeChart C e`: a chart `e` of `M` in `ℝ × F`, `F` any topological space, whose first
coordinate increases strictly along `≤` in its domain. Each orbit then crosses the level of `p` once, at a time continuous near `p`
(`exists_crossing`: strict monotonicity and the intermediate value theorem). So `S` is locally homeomorphic to `F`
(`IsFlowSection.exists_chart_section`), and `IsFlowSection.exists_adapted_chart` gives a chart `E` of `M` with `S = {E₁ = 0}` and
vertical orbits. No derivative, no smooth structure.

**On an `E_{≥0}`-manifold** the time charts are `t` of `E^{1,2}`, `t` of `E_κ`, `τ` of `E₀` (`exists_isTimeChart`).

**An explicit Cauchy surface of `E₀` through a BTZ point**: `{τ = a}` (`isCauchySurface_tau`), because `τ` is a Cauchy time
function (`isCauchyTimeFunction_tau`). Use it for a witness instead of the time function that `E0.geroch_sing_i_imp_ii` only
says exists. The estimate is the library's `E0.Le.norm_sub_le` (`Causal.Port.E0Strong`): look there before you prove a bound on
the relation of `E₀`.
