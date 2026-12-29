---
id: 1448
title: The cusps of an admissible representation: stabilizers, orbits of null vectors, horoballs, covering (GX.CuspOrbits, GX.CuspCover)
kind: pattern
created: 2026-12-29
---
Found by T-btz-surj-cusp-orbits. GX/BTZ/CuspOrbits.lean, for ρ admissible, 2g − 2 + s > 0, u with IsCuspVec ρ u (exists_isCuspVec). (1) Stabilizers are algebra: γcᵢγ⁻¹ fixes the line, so it commutes with cⱼ, and Γ is free. (2) Discreteness of the orbit of a null vector without a formula for unipotent elements: −⟨o, γcγ⁻¹o⟩ = 1 + k (height of γu)², and Γ is proper on ℋ (finite_image_inter), so finitely many vectors have a bounded height (finite_cuspVecs_le). (3) The lower bound of the pairings without a sequence: a power of c brings v to height ≤ M(r − ⟨v,v⟩/r), r = −⟨v,u⟩ (exists_zpow_fst_le); on ℋ the same lemma gives a compact period of a band (exists_compact_period). (4) Horoballs from pairings: −⟨v,v'⟩ ≤ 2⟨x,v⟩⟨x,v'⟩ on ℋ (neg_minkB_le); exists_range_horoballs is in the form of GX.CuspTube.IsCusp.stab. (5) A sum over the orbits is locally finite on I⁺(0): exists_nhds_finite; an equivariant value at each vector: exists_cuspPoint. GX/BTZ/CuspCover.lean: exists_cusp_cover, the horoballs ≤ t cover ℋ, and same_direction; for a closed word in any group acting on ℋ, exists_degree_fan and sidePairing_fan. Pitfall: ∃ l > 0, v = l • u in a real module elaborates with l : ℕ; write ∃ l : ℝ, 0 < l ∧ …
