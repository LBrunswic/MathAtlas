---
id: 1350
title: The domain dual to a limit set need not be convex, and may be empty
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-domain. BBS l.3196 calls Ω convex. {x ∈ X₋₁ : B(x, λ) > 0 on Λ} is the trace on the quadric of a convex cone, but the cone may leave B(x, x) > 0: for the two null vectors of γ₀, Ω = {|y₂| < t} contains two points with B = −199, and no segment between them stays in Ω. The same holds when the surface has a boundary component. Nothing in GX/BBS/DualDomain.lean uses convexity. Ω is empty if some ρ γ = −id and Λ ≠ ∅, so a consumer of GX.DualDomainData has to prove Ω ≠ ∅.
