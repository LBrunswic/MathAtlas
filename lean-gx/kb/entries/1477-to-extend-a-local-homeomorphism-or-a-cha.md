---
id: 1477
title: To extend a local homeomorphism, or a chart, across a set of codimension ≥ 3: GX.exists_openPartialHomeomorph_of_leaf, GX.mem_support_of_leaf
kind: pattern
created: 2027-01-02
---
Found by T-gx-leaf-codim-three. GX/Singular/LeafCodim.lean. D : A → B continuous on the open set O, a local homeomorphism on O outside a skeletal T, injective on O ∩ T, sending O ∩ T into a skeletal P; x in O such that, if x ∈ T, D x has arbitrarily small open neighbourhoods V with V \ P simply connected: D is a homeomorphism near x. A is Hausdorff, locally compact, locally connected, second countable; B is Hausdorff and locally path-connected. Proof to copy when a fibre could accumulate: the fibre outside T is countable, so a level set {f = r} of a function to [0,1] misses it, and D is proper from a component of {f < r} ∩ D⁻¹(V) to V. For a maximal a.e. atlas: GX.exists_mem_atlas_of_leaf; to prove that a homeomorphism belongs to the atlas, test it at the regular points only, GX.IsMaximalAEAtlas.mem_of_forall_support. In codimension two it is false (cone of angle 4π). If D does not extend it is false in every codimension at least two (GX.inversion_support).
