---
id: 0092
title: "From a time orientation to a complete timelike flow, and Cauchy surfaces as graphs over it"
kind: pattern
created: 2026-12-23
---
- `TimeOrientation.exists_complete_flow` (`Lorentz/SmoothGeroch/Flow.lean`): a smooth complete future timelike field and its `Flow ℝ M`, for a continuous metric and with no causality condition. `causality_hasChronalCausalFlow` is the hypothesis `HasChronalCausalFlow` of lean-causal's splitting theorems; with it no closedness of `J^±(S)` is to be proved.
- For a statement on an arbitrary Cauchy surface `S` of a causal spacetime use `IsCausalFlow.hitTime`, the time at which an orbit meets `S`: it is continuous. In a flow chart (`exists_isFlowChart_of_smooth`) it writes `S` as a graph (`exists_chart_isCauchySurface`); from one surface to another it is a homeomorphism (`nonempty_homeomorph_isCauchySurface`).
- `S` closed, `J^±(S)` closed, `M = J⁺(S) ∪ J⁻(S)`: no flow is needed, use `Causal.Causality.IsCauchySurface.sigma_separe_of_nonemptyChronalCones` (`Causal.CauchySeparation`) with `causality_nonemptyChronalCones` and `Jplus_Jminus_ne_singleton`.
- In the proof of (i) ⇒ (ii) of `theo:geroch_mr` only the admissible measure asks a locally Lipschitz metric.
