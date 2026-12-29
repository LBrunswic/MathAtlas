---
id: 1449
title: Markings of π₁ up to conjugation, carried by paths; from « realized » to a point of the deformation space (GX.DeformationSpace)
kind: pattern
created: 2026-12-29
---
Found by T-btz-deformation-core. GX/BTZ/DeformationSpace.lean. (1) « Up to conjugation » is best written μ' = w⁻¹·F_*μ·w for a path w between the base points (bc, FundamentalGroup.fundamentalGroupMulEquivOfPath): refl, symm, trans are bc_refl, bc_map_symm, bc_map_trans, and isIso_iff gives back an element of π₁. (2) Each lift of F to the universal covers is one such w (liftOf, exists_eq_liftOf), so that a lift equivariant for θ gives the equality of the markings. (3) A map to a quotient defined by a choice of a developing pair is used only through hol_mk_eq_iff: X goes to ρ if and only if ρ is a holonomy of X. (4) To show that Hol ∘ Reg is onto, prove IsRealized ρ, with no Cauchy-maximality: IsRealized.exists_isHol passes to the maximal Cauchy extension; a Cauchy embedding is bijective on π₁ of the regular parts (surjective_map_regIncl). (5) For s ≥ 1 a statement on the direct parts and the statement on all the classes are equivalent (bijective_iff_bijOn_direct), by the reflection of Γ and GX.CuspCover.same_direction; for s = 0, IsDirect is void.
