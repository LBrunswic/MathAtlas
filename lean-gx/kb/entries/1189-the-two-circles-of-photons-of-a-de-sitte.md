---
id: 1189
title: The two circles of photons of a de Sitter region are projectively isomorphic by the leaves: EndsProjective.existsUnique_projectiveEnds; for a causally regular sphere, projective_isomorphism
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ends-projective. GX/BBS/HSEndsProjective.lean, for DeSitterSide.Hyps A T Zm false and DeSitterSide.Hyps A T Zp true. The key is isoField (−ε) (−σ) = isoField ε σ (isoField_antipode, for every σ, no hypothesis): the element that reads the past ends reads the future ends with the same D, so (E, D) is a pair of Zm if and only if (h ∘ E, D) is one of Zp. To move a statement on developing maps or holonomies from one circle to the other, use the field pair of IsProjectiveEnds; to compare arbitrary pairs, lift_proj. Every covering E of period 1 of Z belongs to a de Sitter-side pair: take a pair (E₀, D₀), lift E through E₀ to ψ, and (E, D₀ ∘ ψ) is one (compiled in lean-gx/campaign/T-bbs-ends-projective/AUDIT-1.json, probe_cover, not in the library).
