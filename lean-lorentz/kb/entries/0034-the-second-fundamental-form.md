---
id: 0034
title: "The second fundamental form, and the data (ḡ, k̄)"
kind: pattern
created: 2026-12-23
---
- Sign: k(v, w) = g(∇_v N, dι w), N the future unit normal (secondFundamentalForm_eq_deriv_normal). k > 0 where the hypersurface expands to the future; in Gaussian coordinates ∂_s ḡ = 2k (IsNormalMap.fderiv_time).
- To compute it: secondFundamentalForm_eq_chart in any charts; secondFundamentalForm_linear for a linear hypersurface of a vector space; minkowski_secondFundamentalForm in Minkowski space. Test on a metric with distinct factors and with k ≠ 0.
- To compare two hypersurfaces: SameDataAt. FirstJetAgree gives it (FirstJetAgree.sameDataAt), and it gives a φ near the whole hypersurface with FirstJetAgree (exists_firstJetAgree_of_sameData_of_connected). The two as an iff: sameData_iff_exists_firstJetAgree.
- A named hypothesis may be stated on (ḡ, k̄): localUniqueness_iff_ofData.
- Second derivatives of a map into a manifold: covHess in charts, readIn c e f for the map read in charts. It is covariant at the target (covHess_comp_left; first jets suffice), and changes by a tangent term at the source (covHess_comp_right).
- First jets of pull-backs: pullField, pullField_jet_congr; to cancel a submersion, jet_eq_of_pullField_jet_eq.
- A map that is a local diffeomorphism near a set and an embedding on it: exists_isOpen_injOn, then exists_partialDiffeomorph_of_injOn. The metrizable neighbourhood of a connected set: exists_isOpen_metrizable (Geroch).
