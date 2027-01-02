---
id: 1474
title: A structure given by one formula D and one element ρ on ℂ × Z: is the axis regular? GX.cylinder_regular_iff
kind: pattern
created: 2027-01-02
---
Found by T-gx-singular-compare. GX/Singular/CylinderRegular.lean. D a local homeomorphism of ]0,+∞[ × ℝ × Z, D(r,θ+1,z) = ρ D(r,θ,z), (G,X) rigid, X locally connected and Hausdorff, Z locally connected: cylinder_existsUnique gives the maximal atlas, cylinder_regular_iff says that (0,z₀) is regular iff a homeomorphism ψ near it satisfies ψ(p(y)) = D(y), p(r,θ,z) = (r e^{2iπθ}, z). ρ acting as the identity is necessary (cylinder_smul_eq_of_regular) and not sufficient (angle 4π). For quotientBase_of_holonomy, period 1: quotientBase_regular_iff. In such a proof D is not injective: use exists_smul_eq_on_of_isLocalHomeomorphOn, not exists_smul_eq_on_of_isPreconnected, which is for a chart.
