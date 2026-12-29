---
id: 1462
title: A closed slab of a GX.ShiftQuotient.Datum glued along its two faces is the quotient: fill GX.WedgeGlue.IsSlabGlue
kind: pattern
created: 2026-12-29
---
Found by T-bbs-ads-wedge-glue-quotient. GX/BBS/AdSWedgeGlue.lean, for a datum (U, Φ_s, f) (kb 1452). IsSlabGlue 𝒟 Λ F P a ζ asks: ζ > 0, F = {w ∈ U | a ≤ f w ≤ a + ζ} ∪ Λ closed in ũAdS₃, P = {w ∈ U | f w = a}, Λ disjoint from U and fixed pointwise by Φ_ζ. Not asked, because they follow: Λ closed (isClosed_Λ), closure P ⊆ P ∪ Λ (closure_P). Then isLeafGlue (kb 1454), and glue_printed, for U not empty: the quotient less the image of Λ (reg) is homeomorphic to U/⟨Φ_ζ⟩ (homeo), its structure regStr is that of the quotient, and is the only one for which the wedge and a strip across the face embed. The homeomorphism comes from two quotient maps on the slab with the same fibres (IsQuotientMap.lift both ways); the orbit map of the slab is closed because the translates of a closed set are locally finite. Across the face use cov, the orbit map read back, not a split on the sign of f − a. Instances: isSlabGlue_line, isSlabGlue_photon, isSlabGlue_misner, isSlabGlue_static. The boosts near the space-like geodesic of record, off I⁺ ∪ I⁻: boostSheet is a formula continuous in (w, s) where x₀ ≠ 0, equal to adsBoost s w on the Misner domain (boostSheet_eq). Not there: a structure at the points of Λ.
