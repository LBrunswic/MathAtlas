import Lorentz.VacuumReduced.Uniqueness
import Lorentz.SecondFundamentalForm.Calculus

/-!
# Gaussian coordinates: the metric is `-dt² + h(t, y)` for `t ≠ 0` too

Target T-loc-vacuum-reduced-system (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

`Φ : ℝ × K → E` is a normal map of `f : K → E` (`IsNormalMap`, `SecondFundamentalForm/Calculus`), `pullField B Φ` is `Φ^* B`.

* `ricciTrace_pullField_eq_zero`: the pull-back of a Ricci-flat metric by a map of class C³ with an invertible derivative is Ricci-flat.
* **`IsNormalMap.pullField_time`**: if the lines `t ↦ Φ(t, y)` are geodesics near `(0, y₀)`, then `(Φ^* B)(∂_t, v) = -v_t` near `(0, y₀)`.
  `IsNormalMap.isGaussianForm`: so `Φ^* B` is a form `-dt² + h`, when `f^* B` is positive definite.
* **`IsNormalMap.pullField_eventuallyEq`**: two Ricci-flat metrics with the same `f^* B` and the same second fundamental form near `y₀` have the same pull-back
  by their Gaussian coordinates, near `(0, y₀)`.

## Hypothesis checklist

| Gaussian coordinates | here |
|---|---|
| `Φ(t, y) = exp(t n(y))` | ⚠ weakened: `∇_t ∂_t Φ = 0` near `(0, y₀)`, and the conditions of `IsNormalMap` at `t = 0` |
| smooth | ⚠ weakened: `B` C¹ and `Φ` C² for `pullField_time`; `B` C³ and `Φ` C⁴ for the uniqueness |

## SCOPE (disclosed)

* The derivative of `Φ` is assumed invertible in `IsNormalMap.pullField_eventuallyEq`. For the normal exponential map see `VacuumReduced/NormalCoordinates`.
* `K` is of finite dimension from `IsNormalMap.pullField_time` on. The forms `B` are symmetric everywhere, not only near the point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The Ricci contraction of a pull-back -/

section Ricci

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E → E →L[ℝ] E →L[ℝ] ℝ} {Φ : G → E} {z : G}

/-- The pull-back of a nondegenerate form by an invertible derivative is nondegenerate. -/
theorem isInvertible_pullField (hB : (B (Φ z)).IsInvertible) (hΦ : (fderiv ℝ Φ z).IsInvertible) : (pullField B Φ z).IsInvertible :=
  isInvertible_frameForm hB hΦ

/-- **The pull-back of a Ricci-flat metric is Ricci-flat**: `B` of class C², `Φ` of class C³ with an invertible derivative at `z`, `Ric B = 0` at `Φ z`. -/
theorem ricciTrace_pullField_eq_zero [CompleteSpace E] [CompleteSpace G] (hB : ContDiffAt ℝ 2 B (Φ z)) (hs : ∀ y v w, B y v w = B y w v)
    (hBi : ∀ᶠ y in 𝓝 (Φ z), (B y).IsInvertible) (hΦ : ContDiffAt ℝ 3 Φ z) (hi : ∀ᶠ y in 𝓝 z, (fderiv ℝ Φ y).IsInvertible)
    (hRic : ricciTrace (curvature (christoffel B) (Φ z)) = 0) : ricciTrace (curvature (christoffel (pullField B Φ)) z) = 0 := by
  have hc := hΦ.continuousAt
  have hΦ2 : ContDiffAt ℝ 2 Φ z := hΦ.of_le (by norm_num)
  have hP : ContDiffAt ℝ 2 (pullField B Φ) z := contDiffAt_pullField hB (by norm_num; exact hΦ)
  have hPi : ∀ᶠ y in 𝓝 z, (pullField B Φ y).IsInvertible := by
    filter_upwards [hc.eventually hBi, hi] with y h1 h2 using isInvertible_pullField h1 h2
  have hΓ : ContDiffAt ℝ 1 (christoffel (pullField B Φ)) z := contDiffAt_christoffel (by norm_num) hP hPi.self_of_nhds
  have hΓ' : ContDiffAt ℝ 1 (christoffel B) (Φ z) := contDiffAt_christoffel (by norm_num) hB hBi.self_of_nhds
  have hlaw : ∀ᶠ y in 𝓝 z, ∀ v w, fderiv ℝ Φ y (christoffel (pullField B Φ) y v w) =
      fderiv ℝ (fderiv ℝ Φ) y v w + christoffel B (Φ y) (fderiv ℝ Φ y v) (fderiv ℝ Φ y w) := by
    filter_upwards [hΦ2.eventually (by simp), hc.eventually (hB.eventually (by simp)), hc.eventually hBi, hi, hPi] with y h1 h2 h3 h4 h5 v w
    have h2' := h2.differentiableAt two_ne_zero
    exact christoffel_pullback_of_differentiableAt h1 (differentiableAt_pullField h2' h1) h2' (hs _) (.of_forall fun _ _ _ ↦ rfl) h5 h3
      h4.surjective v w
  refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
  rw [← ricciTrace_pullback hi.self_of_nhds.bijective (curvature_pullback hΦ2 hΓ hΓ' hlaw) v w, hRic]
  rfl

/-- The pull-back of a metric of class C³, Ricci-flat near `Φ z`, is Ricci-flat near `z`. -/
theorem eventually_ricciTrace_pullField_eq_zero [CompleteSpace E] [CompleteSpace G] (hB : ContDiffAt ℝ 3 B (Φ z)) (hs : ∀ y v w, B y v w = B y w v)
    (hBi : ∀ᶠ y in 𝓝 (Φ z), (B y).IsInvertible) (hΦ : ContDiffAt ℝ 4 Φ z) (hi : ∀ᶠ y in 𝓝 z, (fderiv ℝ Φ y).IsInvertible)
    (hRic : ∀ᶠ y in 𝓝 (Φ z), ricciTrace (curvature (christoffel B) y) = 0) :
    ∀ᶠ y in 𝓝 z, ricciTrace (curvature (christoffel (pullField B Φ)) y) = 0 := by
  filter_upwards [hΦ.continuousAt.eventually (hB.eventually (by simp)), hΦ.continuousAt.eventually hBi.eventually_nhds, hΦ.eventually (by simp),
    hi.eventually_nhds, hΦ.continuousAt.eventually hRic] with p a1 a2 a3 a4 a5
  exact ricciTrace_pullField_eq_zero (a1.of_le (by norm_num)) hs a2 (a3.of_le (by norm_num)) a4 a5

end Ricci

/-! ### Gaussian coordinates -/

variable {B : E → E →L[ℝ] E →L[ℝ] ℝ} {Φ : ℝ × K → E} {f n : K → E} {y₀ : K}

/-- **The metric is `-dt² + h(t, y)` in Gaussian coordinates, for `t ≠ 0` too.** `Φ(t, y)` is a normal map of `f` (`IsNormalMap`: `Φ(0, ·) = f`,
`∂_t Φ(0, ·)` unit normal to `f`) and its lines `t ↦ Φ(t, y)` are geodesics near `(0, y₀)`. Then `(Φ^* B)(∂_t, v) = -v_t` near `(0, y₀)`. By hand:
`∂_t B(∂_t Φ, ∂_t Φ) = 0` and `∂_t B(∂_t Φ, ∂_v Φ) = B(∂_t Φ, ∇_v ∂_t Φ) = ½ ∂_v B(∂_t Φ, ∂_t Φ) = 0`. -/
theorem IsNormalMap.pullField_time [FiniteDimensional ℝ K] (h : IsNormalMap B f n Φ y₀) (hB : ContDiffAt ℝ 1 B (f y₀))
    (hs : ∀ y v w, B y v w = B y w v) (hi : ∀ᶠ y in 𝓝 (f y₀), (B y).IsInvertible)
    (hgeo : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), covHess B Φ p (1, 0) (1, 0) = 0) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ v, pullField B Φ p (1, 0) v = -v.1 := by
  have h0 : Φ (0, y₀) = f y₀ := h.zero.self_of_nhds
  have hc := h.contDiffAt.continuousAt
  rw [← h0] at hB hi
  have hP : ContDiffAt ℝ 1 (pullField B Φ) (0, y₀) := contDiffAt_pullField hB (by norm_num; exact h.contDiffAt)
  have hslice := h.pullField_eventually hs
  have hder : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ a v w, fderiv ℝ (pullField B Φ) p a v w =
      B (Φ p) (covHess B Φ p a v) (fderiv ℝ Φ p w) + B (Φ p) (fderiv ℝ Φ p v) (covHess B Φ p a w) := by
    filter_upwards [h.contDiffAt.eventually (by simp), hc.eventually (hB.eventually (by simp)), hc.eventually hi] with p h1 h2 h3 a v w
    exact fderiv_pullField (h2.differentiableAt one_ne_zero) hs h3 h1 a v w
  have hPd : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), DifferentiableAt ℝ (pullField B Φ) p := (hP.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt one_ne_zero
  -- the lines have constant speed
  have k1 : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), pullField B Φ p (1, 0) (1, 0) + 1 = 0 := by
    refine eventually_eq_zero_of_transport (C := 0) (((hP.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add contDiffAt_const) ?_ ?_
    · filter_upwards [hder, hgeo, hPd] with p a1 a2 a3
      rw [fderiv_add_const, ← fderiv_apply_apply a3, a1, a2]
      simp
    · exact hslice.mono fun y hy ↦ by rw [hy]; simp
  -- they are orthogonal to the slices
  have k2 : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), pullField B Φ p (1, 0) + ContinuousLinearMap.fst ℝ ℝ K = 0 := by
    refine eventually_eq_zero_of_transport (C := 0) ((hP.clm_apply contDiffAt_const).add contDiffAt_const) ?_ ?_
    · filter_upwards [hder, hgeo, hPd, k1.eventually_nhds, h.contDiffAt.eventually (by simp), hc.eventually (hB.eventually (by simp))]
        with p a1 a2 a3 a4 a5 a6
      have b1 := (a3.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : K)) p)).fderiv
      have b2 : ∀ v, fderiv ℝ (pullField B Φ) p v (1, 0) (1, 0) = 0 := fun v ↦ by
        have e : (fun q ↦ pullField B Φ q (1, 0) (1, 0)) =ᶠ[𝓝 p] fun _ ↦ -1 := a4.mono fun q hq ↦ eq_neg_of_add_eq_zero_left hq
        rw [fderiv_apply_apply a3, e.fderiv_eq]; simp
      rw [fderiv_add_const, b1, zero_mul, norm_le_zero_iff]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have b3 : fderiv ℝ (pullField B Φ) p (1, 0) (1, 0) v = 0 := by
        have b4 := b2 v
        rw [a1, hs _ (covHess B Φ p v (1, 0)), covHess_symm a5 (a6.differentiableAt one_ne_zero) hs] at b4
        rw [a1, a2, map_zero, zero_apply, zero_add]
        linarith
      simpa using b3
    · exact hslice.mono fun y hy ↦ ContinuousLinearMap.ext fun v ↦ by rw [add_apply, hy]; simp
  filter_upwards [k2] with p hp v
  have := congrArg (fun L : ℝ × K →L[ℝ] ℝ ↦ L v) hp
  exact eq_neg_of_add_eq_zero_left this

/-- **The pull-back by Gaussian coordinates is a form `-dt² + h`**, for a spacelike `f`. -/
theorem IsNormalMap.isGaussianForm [FiniteDimensional ℝ K] (h : IsNormalMap B f n Φ y₀) (hB : ContDiffAt ℝ 1 B (f y₀))
    (hs : ∀ y v w, B y v w = B y w v) (hi : ∀ᶠ y in 𝓝 (f y₀), (B y).IsInvertible)
    (hgeo : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), covHess B Φ p (1, 0) (1, 0) = 0) (hpos : ∀ w ≠ 0, 0 < pullField B f y₀ w w) :
    IsGaussianForm (pullField B Φ) y₀ :=
  ⟨.of_forall fun _ _ _ ↦ hs _ _ _, h.pullField_time hB hs hi hgeo, fun w hw ↦ by
    rw [(h.pullField_eventually hs).self_of_nhds]; simpa using hpos w hw⟩

-- without this the unifier unfolds these definitions
attribute [local irreducible] christoffel curvature pullField

/-- **Uniqueness in Gaussian coordinates.** `B` on `E` and `B'` on `E'` are metrics of class C³, Ricci-flat near `f y₀`, `f' y₀`; `Φ`, `Φ'` are normal maps
of `f`, `f'` of class C⁴, with geodesic lines and invertible derivatives; `f` and `f'` have the same induced metric, positive definite, and the same second
fundamental form near `y₀`. Then `Φ^* B = Φ'^* B'` near `(0, y₀)`. -/
theorem IsNormalMap.pullField_eventuallyEq [FiniteDimensional ℝ K] [CompleteSpace E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] {B' : E' → E' →L[ℝ] E' →L[ℝ] ℝ} {Φ' : ℝ × K → E'} {f' n' : K → E'}
    (h : ∀ᶠ y in 𝓝 y₀, IsNormalMap B f n Φ y) (h' : ∀ᶠ y in 𝓝 y₀, IsNormalMap B' f' n' Φ' y)
    (hB : ContDiffAt ℝ 3 B (f y₀)) (hB' : ContDiffAt ℝ 3 B' (f' y₀)) (hs : ∀ y v w, B y v w = B y w v) (hs' : ∀ y v w, B' y v w = B' y w v)
    (hi : ∀ᶠ y in 𝓝 (f y₀), (B y).IsInvertible) (hi' : ∀ᶠ y in 𝓝 (f' y₀), (B' y).IsInvertible)
    (hΦ : ContDiffAt ℝ 4 Φ (0, y₀)) (hΦ' : ContDiffAt ℝ 4 Φ' (0, y₀))
    (hD : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), (fderiv ℝ Φ p).IsInvertible) (hD' : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), (fderiv ℝ Φ' p).IsInvertible)
    (hgeo : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), covHess B Φ p (1, 0) (1, 0) = 0) (hgeo' : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), covHess B' Φ' p (1, 0) (1, 0) = 0)
    (hRic : ∀ᶠ y in 𝓝 (f y₀), ricciTrace (curvature (christoffel B) y) = 0)
    (hRic' : ∀ᶠ y in 𝓝 (f' y₀), ricciTrace (curvature (christoffel B') y) = 0) (hpos : ∀ w ≠ 0, 0 < pullField B f y₀ w w)
    (hfst : pullField B f =ᶠ[𝓝 y₀] pullField B' f')
    (hsnd : ∀ᶠ y in 𝓝 y₀, ∀ v w, B (f y) (n y) (covHess B f y v w) = B' (f' y) (n' y) (covHess B' f' y v w)) :
    pullField B Φ =ᶠ[𝓝 ((0 : ℝ), y₀)] pullField B' Φ' := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  have h0 : Φ (0, y₀) = f y₀ := h.self_of_nhds.zero.self_of_nhds
  have h0' : Φ' (0, y₀) = f' y₀ := h'.self_of_nhds.zero.self_of_nhds
  have hf := h.self_of_nhds.contDiffAt_base.continuousAt
  have hf' := h'.self_of_nhds.contDiffAt_base.continuousAt
  have jet : ∀ᶠ y in 𝓝 y₀, pullField B Φ (0, y) = pullField B' Φ' (0, y) ∧ fderiv ℝ (pullField B Φ) (0, y) = fderiv ℝ (pullField B' Φ') (0, y) := by
    filter_upwards [h, h', hf.eventually (hB.eventually (by simp)), hf'.eventually (hB'.eventually (by simp)), hf.eventually hi, hf'.eventually hi',
      hfst.eventuallyEq_nhds, hsnd] with y a1 a2 a3 a4 a5 a6 a7 a8
    exact a1.jet_eq a2 (a3.differentiableAt three_ne_zero) hs a5 (a4.differentiableAt three_ne_zero) hs' a6 a7 a8
  have hB0 := hB
  have hB0' := hB'
  have hi0 := hi
  have hi0' := hi'
  rw [← h0] at hB hi hRic
  rw [← h0'] at hB' hi' hRic'
  refine (h.self_of_nhds.isGaussianForm (hB0.of_le (by norm_num)) hs hi0 hgeo hpos).eventuallyEq_of_slice
    (h'.self_of_nhds.isGaussianForm (hB0'.of_le (by norm_num)) hs' hi0' hgeo' fun w hw ↦ by rw [← hfst.self_of_nhds]; exact hpos w hw)
    (contDiffAt_pullField hB (by norm_num; exact hΦ)) (contDiffAt_pullField hB' (by norm_num; exact hΦ'))
    (eventually_ricciTrace_pullField_eq_zero hB hs hi hΦ hD hRic) (eventually_ricciTrace_pullField_eq_zero hB' hs' hi' hΦ' hD' hRic')
    (jet.mono fun y hy ↦ hy.1) (jet.mono fun y hy ↦ by rw [hy.2])

end Lorentz
