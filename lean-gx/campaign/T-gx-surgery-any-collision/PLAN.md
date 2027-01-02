# T-gx-surgery-any-collision: plan

Text: `lectures/particles/13-anti-de-sitter.tex`, `thm:surgery`, `thm:freedom`. `o` is the vertex of `e(Σ)`, `θ` the total angle.

## What exists

| in Lean | what it gives | for which `Σ` |
|---|---|---|
| `GX.SurgeryKey.surgery_key` | `e(Σ) ∖ (I⁺(o) ∪ I⁻(o))` is isometric to `𝒫_θ ∖ (I⁺(p) ∪ I⁻(p))` | every causally regular sphere with time-like singular points |
| `GX.AcausalSlice.surgery_corollary_of_isAcausal` | the two balls which are exchanged, and their boundary discs | every such `Σ` |
| `GX.SurgeryEvery.example_every` | the converse: near a collision the spacetime comes from such an exchange | every such `Σ` |
| `GX.CollisionGlue`, `GX.CollisionCauchy.exists_two_extensions`, `GX.InteractionExists.exists_two_maximal_extensions` | the result of the exchange, a surface `S` which is still a Cauchy surface, two maximal extensions | `Σ` the double of a triangle: two particles into one |
| `GX.InteractionMaximalInstance.exists_two_extensions_before` | the same, with a Cauchy surface before the collision | the same |

## Where « two into one » is used

1. *The future disc of `Σ` is the one of a particle.* So only the past cone of `p` is replaced, and the surface `S` after `p` is not touched.
2. *The fold of the double* (`IsFoldModel.V`) gives a static time which is continuous on all of `e(Σ)` and increases along the causal curves, in the
   cone which is replaced too. It is used for the compact tubes and for « a causal curve is not trapped in the cone ».

Nothing else is special. For (2) we have a time function for every `Σ`: outside a compact part `K` of the future disc it is the static time `t` of
`𝒫_θ`; on the cone over `K` it is `arctan(λ tan s)`, `s` the proper time from `o`; between them it is the maximum of the two, `λ` a large constant.

## The exact statement

The sentence « the given initial surface before the point is still a Cauchy surface » is true as it is only when **the past disc of `Σ` is the one of
the particle** (time reversed: the future disc). If several particles arrive, the past cone of `p` has to be changed, and `S` crosses this cone: `S` is not
a subset of the result. Then only a modified surface is a Cauchy surface. So:

* **(A) One particle arrives.** `M` globally hyperbolic without collision, `S` a Cauchy surface, `p` on a particle of angle `θ`, no point of `S` after `p`;
  `Σ` any scattering whose past disc is the one of a particle of angle `θ`, with any future disc. Then `M_Σ = (M ∖ J⁺(p)) ∪ C₀`, `C₀` a neighbourhood of `o` in `e(Σ)`, is a
  singular AdS spacetime, Hausdorff, with one collision, and `S` is a Cauchy surface of it.
* **(B) Any past disc.** A spacetime `N`, a place in it which is a neighbourhood of `o` in `e(Σ)` less `J⁺(o)`, and a Cauchy surface `S` of `N`. The future cone of `o`
  is added, and `S` is still a Cauchy surface. `N` and `S` do not depend on the future disc. (A) is the case `N = M ∖ J⁺(p)`.
* **(C) Freedom.** In (A) or (B), two scatterings `Σ_h`, `Σ_h'` with the same discs and gluings `h`, `h'`: if an isometry `M_Σ → M_Σ'` is the identity near `S`, then it is the
  identity on `N`, it sends `o` to `o'`, and it gives an isomorphism `Σ_h → Σ_h'` which is the identity on `D₋`. So `h' = u ∘ h` for an isometry `u` of `D₊`; if it
  keeps the names of the particles and `D₊` is rigid, `h = h'`.

The names are needed: if the two outgoing particles have the same angle, the half-turn of `D₊` identifies `Σ_s` and `Σ_{s+Θ/2}`. The text (l.160) has them now.

## Steps, and where they stand

1. `V`, the time function of `e(Σ)` for every `Σ` (`IsModel`): done, `SurgeryAnyTime.lean`.
2. The attachment of a future cone to `N` (B): done for any `N` with a place, `SurgeryAnyAttach.lean`.
3. `Σ` with the same past disc as `Σ'`, off a compact part of the future discs: done, `SurgeryAnyReading.lean`.
4. (A): done, `SurgeryAnyCollision.lean`. 5. (C): done when one particle arrives, with its converse.
6. Existence of `N` when several particles arrive: **not done**. Plan: `M ∖ (J⁺(p) ∪ J⁻(p))` with the tube of `Σ' = (D₋, one particle)`, as `GX.InteractionMaximalInstance`, sections 3 to 7, where `IsFoldModel` can be replaced by `IsModel` with `β = {false}`; it gives a Cauchy surface
   `S₁` before the collision. Then `N` is what is not after the collision, and for `Σ = (D₋, D₊)` its place is given by `exists_half_iso` between `Σ` and `Σ'`. One needs `IsModel` for `Σ` with the function of `Σ'` in the past: `exists_height` with the same constants.
