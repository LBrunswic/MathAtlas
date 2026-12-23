---
id: 1151
title: Transport along a leaf continued through several points of S₂: CycleReturn.exists_transport; the two elements belong to a Chain, which carries the list of the points met, and not to the pair (y, y′)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-cycle-return. GX/BBS/HSCycleReturn.lean. Chain A ε y l y′: l is the list, in order, of the points of S₂ passed through. For ε = ±1 and y, y′ regular de Sitter points, y ⇝ y′ gives a chain (exists_chain), and y ⇝ x ⇝ y′ with x ∈ S₂ one with x ∈ l (exists_chain_through). Chain.mem and, for M locally connected and y in a de Sitter region T, Chain.mem_region put the points of l between y and y′ and in T, which turns a hypothesis on T ∩ S₂ into one on l. exists_transport: G₋ for the past side, G₊ for the future one, in PassBy form; G₋⁻¹G₊ multiplies the null vector at y by the product of one factor for each point of l (PassFactor; signs: one_le_prod, prod_le_one, prod_eq_one). On a closed leaf the list is not determined by the ends: on Parabolic.surf the lists [x₀] and [x₀, x₀] both go from y to y (closed_leaf_instance). For M Hausdorff, if x ⇝ x for no x ∈ S₂ with y ⇝ x ⇝ y′, it is, order included (Chain.unique).
