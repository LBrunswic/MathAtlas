---
id: 1263
title: Cylindrical neighbourhoods for any class of slices and any relation, and the corollary of BBS § 7.2 from two cylinders of one size: SurgeryCorollary
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-surgery-cor. GX/BBS/SurgeryCorollary.lean. GX.IsCylindricalWith P R T p U is the definition of l.3019–3029 for a class P of surfaces and a relation R (y ≪ z); isCylindricalFor_lt_iff gives back GX.SingularChartStructure.IsCylindrical, isSmoothCylindricalFor_lt_iff GX.SmoothSlices.IsSmoothCylindrical, mono changes the class. At the vertex of e(Σ), which has no Causality of record, take R = ownLt B. isSurgeryPair_of: a GX.SliceFlat.IsFlatCylinder and a GX.ConeSlice.IsConeSlice of the same t₀, δ, r give the corollary with slices in any classes; exists_isSurgeryPair_of, in given neighbourhoods, needs one r₀ on each side for all δ < r ≤ r₀. Trap: IsSurgeryPair forgets the chart at p and the embedding of the key lemma; for GX.SurgeryExample.IsSurgery keep the two cylinders.
