---
id: 1145
title: The leaves beside a space-like point of degree 2: TachyonPassage.tachyon_passage; for chains of passages use PassBy, exists_passBy_leaf, exists_passBy and PassBy.trans
kind: pattern
created: 2026-12-23
---
Found by T-bbs-tachyon-passage. GX/BBS/HSTachyonPassage.lean. PassBy R ε s e y e′ y′ G: G sends isoField ε (e y) to isoField ε (e′ y′), and for every V ∈ 𝓝 y′ each q near y with side ε e y q = s has q′ ∈ V with R q q′, direction G • isoField ε (e q) and the same side s (1 past, −1 future). Take R = A.IsoFutLeafRel ε. Along a leaf of the regular part one G serves for every s (exists_passBy_leaf). Beside x with a link C of degree 2 over dS², from q₁ with FutureEnd A ε q₁ x to q₂ with PastEnd A ε q₂ x, there are two, G₋ for s = 1 and G₊ for s = −1 (exists_passBy), and G₋⁻¹G₊ multiplies the null vector of the leaf by c: c > 1 for C.IsPositiveGlue with C.linkType ≠ .trivialHolonomy 2, c < 1 for ¬ C.IsPositiveGlue, c = 1 and G₋ = G₊ for .trivialHolonomy 2. Type and sign do not depend on the link: SingularHSStructure.IsApexLink.linkType_eq, IsApexLink.isPositiveGlue. The factors of successive passages multiply, since each G₋ carries the null direction of the leaf to the next one; this lemma is CycleReturn.factor_mul, and the transport along a chain is CycleReturn.exists_transport (GX/BBS/HSCycleReturn.lean).
