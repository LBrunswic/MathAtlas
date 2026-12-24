---
id: 0393
title: "Two Cauchy surfaces are homeomorphic by the flow: sections of a flow; S × ℝ ≃ₜ S' × ℝ is not enough, and closed J^± are needed"
kind: pattern
created: 2026-12-24
---
`Causal.CauchySurfacesHomeo` (layer 1), `Causal.Remarks.SingularCauchySurfaces.Homeo` (`theo:geroch_sing`, unmarked).

**The topology first.** `IsFlowSection φ S`: each orbit meets `S` at exactly one time. `hitTime` and `slide : S ≃ₜ S'` need no
causality, only that each hitting time is continuous on the other section. `slide_apply_mem_iff` carries `S ∩ A` onto `S' ∩ A` for
every `A` invariant under the flow; with `apply_mem_sing` this gives the singular points and their angles. The two splittings
`S × ℝ ≃ₜ M ≃ₜ S' × ℝ` do not by themselves give `S ≃ₜ S'`.

**Then the causality.** `IsCauchySurface.isFlowSection`; and for `S` acausal the hitting time is continuous iff `J^±(S)` are closed
(`continuous_hitTime_iff`). With chronal orbits they are closed. On an `E_{≥0}`-manifold with a BTZ point no flow is chronal:
take `SingularRowsCauchy.sigma_separe_of_isCausal`, or directly `SingularCauchySurfaces.continuous_hitTime`.

**Closedness cannot be dropped.** Plane `{(t, x)}`, `p ≤_U q` when the vertical segment from `p` up to `q` lies in `U`, `≪` empty:
causal, causally arc-connected, with the vertical translation as causal flow. The graph `{t = f(x)}` of every function is a
Cauchy surface, connected or not. (Compiled by the audit, T-abs-cauchy-surfaces-homeomorphic, AUDIT-1.json, `counterexample`.)

**Statement form.** `IsCausalFlow` lives in `Causal.Splitting`, which imports Minkowski space (kb/0206), so the layer-1 statements
write out its two fields; pass `hφ.inextensible` and `hφ.nonstationary`.
