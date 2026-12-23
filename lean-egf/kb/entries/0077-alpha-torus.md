---
id: 0077
title: State-dependent weights on the torus: three classes with a certified gap at the minimal four moves, and non-constant instances
kind: pattern
created: 2026-12-23
---
Found by T-egf-alpha-torus (EGF/Alpha/Torus.lean) and its audits (AUDIT-1 major, fixed; AUDIT-2 clean).
- State-dependent weights on T^2: feed a gap g at every translation (HasUniformTorusGap) to the three classes; the moves b_0, b_1 of S, S^{-1} differ by a point reflection of the preimages (S^2 = -1), which gives lambda-preserving tilts u(x) = |2x - e| at every translation, and paired translations are two free ones; class 3 is tiny (logits within 1/240; 1/107 at the gap 1807/94400, EGF.minimalMoves_nearUniform_of_logits_sharp).
- State a family-level conclusion for every parameter (forall theta, on (M.flow A theta).policy), not for every flow with an existential parameter: `∀ F ∈ family, ∃ θ, flow θ = F ∧ (P θ → Q)` lets the theorem pick θ, and says nothing at the θ known to satisfy P.
