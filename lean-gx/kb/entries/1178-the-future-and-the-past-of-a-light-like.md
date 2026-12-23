---
id: 1178
title: The future and the past of a light-like geodesic of ũAdS₃ are the two sides of one graph θ = α(y): GX.mem_iplus_adsPhotonGeod and three others
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-photon-data. GX/BBS/AdSPhotonData.lean. For c̃ = GX.adsPhotonGeod, the lift of {p₀ + s (e₀ + e₁)}, and α(y) = arcsin(y₁/√(1 + |y|²)) (GX.adsPhotonHt): I⁺(c̃) = {θ > α}, I⁻(c̃) = {θ < α}, I⁺(c̃₊) = {θ > π − α}, I⁻(c̃₊) = {θ < π − α} (GX.mem_iplus_adsPhotonGeod, GX.mem_iminus_adsPhotonGeod, GX.mem_iplus_conj_adsPhotonGeod, GX.mem_iminus_conj_adsPhotonGeod). So, unlike for a space-like geodesic, ũAdS₃ is I⁺(c̃), I⁻(c̃) and one null surface. Proof: |arctan s − α| ≤ adsSphDist (GX.abs_sub_le_adsSphDist), and that distance tends to π/2 ± α as s → ∓∞. For any c, the futures and pasts of adsConjGeod c follow from those of c by GX.mem_iplus_adsConjGeod_iff' and GX.mem_iminus_adsConjGeod_iff'. For a section of ũAdS₃ → X₋₁ over a set that crosses θ = 0 or θ = π, use GX.adsPhotonSec (−π/2 < θ ≤ 3π/2, continuous where t > 0 or x₀ ≠ 0) and not adsLiftE.
