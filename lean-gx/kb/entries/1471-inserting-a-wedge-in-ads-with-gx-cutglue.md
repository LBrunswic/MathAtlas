---
id: 1471
title: Inserting a wedge in ũAdS₃ with GX.CutGlueAdS.IsConeGlue when s₁ < s₀ + 1: GX.WedgeInsert.IsInsertLine
kind: pattern
created: 2026-12-29
---
Found by T-bbs-ads-photon-cut. GX/BBS/AdSWedgeInsert.lean. The half-plane S = S_a is removed, and the period of the link goes on, after the directions of ũAdS₃ ∖ S, through those of V, so s₁ = τ a < s₀ + 1 = τ (a + ζ), ζ = a₂ − a₁. Here τ x is the parameter, after a full turn, of the direction of S_x (D⁻¹(T x + 2), by StrictMono.orderIsoOfSurjective). The sheet over the side U of c̃ is one isomorphism from the whole of U (exists_sheet): [w] below S, [B_{−ζ} w] above S_{a+ζ}, the inserted wedge between, edges included. tendsto_cls_line_iff does not apply, since it asks s₁ = s₀ + 1: use tendsto_period_iff, for any points with parameters in one closed period; tendsto_line_iff then gives the neighbourhoods of the line, on ũAdS₃ ∖ (S ∪ c̃) and on the closure of V. The factor of ρ(γ₀) is the lift with fixed points of B_ζ, so the type is .spacelike false 2, the opposite of V removed (.spacelike true 2).
