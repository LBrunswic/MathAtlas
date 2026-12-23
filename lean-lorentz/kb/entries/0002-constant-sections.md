---
id: 0002
title: "Constant sections over a vector space"
kind: pattern
created: 2026-12-23
---
Over a vector space `E` seen as a manifold, a constant field of bilinear forms is `ContMDiff` by
`Lorentz.contMDiff_const_form`: `contMDiffAt_section`, `convert! contMDiffAt_const`, then
`simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]`, under
`set_option backward.isDefEq.respectTransparency false` (mathlib's proof for
`riemannianMetricVectorSpace`). For a constant vector field that `simp` does not close: compose with
`(tangentBundleModelSpaceHomeomorph I).symm.continuous` (`Lorentz.minkowskiTime`). To evaluate a
form on `TangentSpace` vectors, first `change` the goal to the form on `E`.
