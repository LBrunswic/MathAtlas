---
id: 0081
title: Quantitative universality for state-dependent weights: change of reference measure (r, D, K), three classes at the minimal four moves
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-alpha (EGF/Quant/Alpha.lean) and its audits (AUDIT-1 minor, fixed; AUDIT-2 clean).
- Rates relative to lambda when the invariant probability is lambda-hat: lambda <= r lambda-hat turns HasQuantRate pi lambda-hat K into HasQuantRateWith pi lambda r (sqrt r) K (EGF.HasQuantRate.of_dominated); if the decay is already in L2(lambda) (near-constant weights) the norm factor is 1.
- Elaboration: never let Lean unify pushIter pi 1257 with pushIter pi (1256 + 1) (it unfolds the iterate, > 10 min); write the index as 1256 + 1. In `refine ⟨_, rfl, h⟩` for an existential F with F.policy = (M.flow A theta).policy, rfl assigns F := M.flow A theta; use ?_ and close it by rfl after h.
