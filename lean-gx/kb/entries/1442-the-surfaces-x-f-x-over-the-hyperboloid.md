---
id: 1442
title: The surfaces κx + f(x) over the hyperboloid: GX.KappaSurface
kind: pattern
created: 2026-12-29
---
Found by T-btz-surj-kappa-surface. GX/BTZ/KappaSurface.lean, in 𝐌ⁿ. For f with |df(v)|ₓ ≤ C|v| on the tangent vectors of ℋ, |v|ₓ² = ⟨v,v⟩ + 2⟨x,v⟩², and κ > √2C, S_κ = {κx + f(x) : x ∈ ℋ} has (CC′). (1) Prove one global lower bound along the geodesics, spread_le: ⟨ΔP,ΔP⟩ ≥ (κ − √2C)²⟨Δx,Δx⟩. Acausal, complete, proper and a closed embedding follow. (2) nullSaturated_of_isCompact: an entire acausal S whose parts at bounded space-like distance of a point are compact is null-saturated; in a null hyperplane the null lines that meet S are an open and closed part. (3) Onto ℝᵈ with no inverse function theorem: the distance to a point has a minimum on a proper image, and it is 0 when the differential is injective (surjective_kappaProj). (4) CCAction Γ S_κ from f equivariant, Γ with a discrete injective linear part and no torsion: ccAction_kappa_of_discrete. (5) The bound for an equivariant f: tangentBound_of_translates, exists_bound_of_isCompact. (6) f must be given on 𝕄, differentiable at the points of ℋ; a map of ℋ is extended as constant along the rays. (7) In lean-gx/campaign/T-btz-surj-kappa-surface/AUDIT-1.json, compiled_probe: the surface group GX.BTZAdm.SurfaceGroup g s, s ≥ 1, has no torsion; one C for an f constant at the cusps; GX.CuspTube.IsCusp for S_κ.
