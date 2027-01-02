---
id: 1480
title: Rigidity of a germ along a sheet: lift it to ]0,ε[ × ℝ × V, read it by one isometry g, then g P ⊂ P′ (GX.Leaf.exists_lift_germ, GX.Leaf.isom_smul_mem_of_germ)
kind: pattern
created: 2027-01-02
---
Found by T-gx-sheet-type. GX/BBS/SheetType.lean. exists_lift_germ: a homeomorphism between neighbourhoods of (0, z₀) in ℂ × Z and ℂ × Z′ which keeps the axis lifts to the cylinders and turns once, n = ±1; no orientation, no dimension. exists_isom_of_germ: D′ ∘ lift = g ∘ D, and g A g⁻¹ = A′ⁿ. Then g P ⊂ P′: the points of g P are fixed by A′ⁿ if A′ ≠ 1; if A′ = 1 the lift u′ of the developing map is periodic, so bounded, and g z is a limit of points v′ + r′u′ with r′ → 0. Use SheetDev.nonempty_iso_of_germ. To get isomorphic models from isomorphic circles: SheetDev.Iso.exists_model_iso.
