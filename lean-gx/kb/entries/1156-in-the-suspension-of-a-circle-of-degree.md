---
id: 1156
title: In the suspension of a circle of degree 2 over a point of dS², both apices are in one de Sitter region T (ExtLeafProduct.apices_one_region), and the photons beside T form circles: develop the null vectors (±1, cos u, sin u)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ext-leaf-product. apices_one_region (degree ≥ 1) and instance_susp are in GX/BBS/HSExtLeafProduct.lean; there Z is not said to be a circle. The circle, for the region T of the north apex and each sign: TurnTachyon.exists_circle_of_hypotheses (GX/BBS/HSTurnTachyon.lean). Route: two null vectors of one sign never have opposite directions at p ∈ dS², so LeafSinkLight.exists_cone_lift_vec lifts u ↦ (±1, cos u, sin u) to u ↦ [E(S u), U u]; the lifted directions stay within 1 of each other, while one turn of the link moves them by more than 1 in degree ≥ 2 (IsLiftedDev.exists_of_one_le_degree, GTilde.sub_one_lt_apply_of_fixed); so the map is a function of e^{iu}, injective, and its image is a circle of photons, hence a component (HypDegreeLightlike.photonCircle_eq_component). It meets closure T at a u with B(p, v) ≥ 0, where the meridian from p̄ to the photon is in dS². Split the proof in lemmas: in one theorem it exceeds the heartbeats.
