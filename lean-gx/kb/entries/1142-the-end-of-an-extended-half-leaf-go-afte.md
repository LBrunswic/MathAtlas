---
id: 1142
title: The end of an extended half-leaf: go after the last point of S₂ (LeafEndsGeneral.exists_last), then the lemmas on IsoFutLeafRel apply
kind: pattern
created: 2026-12-23
---
Found by T-bbs-leaf-ends-general. GX/BBS/HSLeafEndsGeneral.lean. Σ a compact singular HS-surface, T ∈ A.dsRegions without closed extended ε-leaf (¬ HasClosedExtLeafIn A ε T): A.sing is finite and ⇝ (ExtRel) is a strict order on T ∩ S₂, so some regular w with p ⇝ w has no point of S₂ after it, and {u | w ⇝ u} = {u | w →⁺ u}. The sink lemmas for A.IsoFutLeafRel then apply unchanged; no sink property for ExtRel is needed. For the order do not do an induction on two chains, whose leaf steps can be arbitrarily short: use head_or (from a regular b, b ⇝ c is a relation along the leaf of b, or the half-leaf of b ends at x ∈ S and x = c or x ⇝ c), then comparable. extFutureEndOn_iff: the end is the same along an extended leaf.
