---
id: 0083
title: "Changing a hodograph solution far away: a profile with the same tails, and data of compact support"
kind: pattern
created: 2026-12-23
---
- The Born–Infeld solution at a point depends on the profile `φ` through `φ`, `φ'` and the two tail integrals of `φ'²` only. A profile equal to the Gaussian on `[-R, R]` with the same tails (`IsCut`, `Lorentz/BornInfeldCompact/Profile.lean`) has there the same `Ψ`, the same solution, the same point of contact, and the same bound on `T`: the equalities are exact, no estimate is needed.
- The data have compact support on `{x⁰ = -T}` when `φ'` has and `∫ φ' = 0`: far to the right `ρ` and `σ` are both large, and `f₀ = φ(ρ) + φ(σ)` tends to `2 ∫ φ'`.
- A smooth function of compact support, far away, with prescribed integral `d₁` and integral of the square `d₂`: `exists_box`; its height is at most `κ d₂/d₁`.
- `hodographSolution_ne` asks increasing profiles. For another profile, take the crossing for the increasing one, choose `R` after it, and compare the sums `Φ₁ + Φ₂` (`crossing_values`).
- Initial data `(f₀, α₀)` cannot be cut off by a product `(χ f₀, χ α₀)`: the compatibility `X(f₀) = α₀(X)` fails where `χ' f₀ ≠ 0`.
