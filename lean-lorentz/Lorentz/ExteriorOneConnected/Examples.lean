import Lorentz.ExteriorOneConnected.Theorem

/-!
# An instance: a full turn around the black hole is timelike homotopic to rest

Programme target T-loc-schw-exterior-one-connected (`programme/roadmap.toml`; layer 3, model `schwarzschild`), part 4. **No label is marked.**

`exterior_turn_homotopic_rest`: at any radius `r > r₊`, for some time `T > 0`, a curve that makes one full turn along a great circle through `θ` and the observer at rest at `θ` are future-directed
timelike curves with the same ends; they are different, and timelike homotopic. Every `d ≥ 3` and `m > 0`.

## Hypothesis checklist

| hypothesis tested | here |
|---|---|
| two future-directed timelike curves with the same ends | ✓ the turn and the observer at rest |

## SCOPE (disclosed)

* The proof takes `T = 2π r D(r)^{-1/2} + 1`; the statement only says that there is a `T`. The two curves are smooth, without corners.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Module Function
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {k : ℕ∞}

/-- The curve `s ↦ (T s, r, φ = w s)` is future timelike in the time `T > |w| r D^{-1/2}`. -/
theorem isFutureDirectedCurve_turn (hk : k ≠ 0) (ρ T w : ℝ) (hT0 : 0 < T) (hT : (optRadius d m ρ * w) ^ 2 < T ^ 2) :
    (planeLineTime d m).IsFutureDirectedCurve k (Icc 0 1) fun s ↦ ofTort d m (T * s) ρ (w * s) := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have hd : ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, derivWithin (fun s : ℝ ↦ x * s) (Icc 0 1) s = x := fun x s hs ↦
    (((hasDerivAt_id s).const_mul x).congr_deriv (mul_one x)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one s hs)
  refine (TimeOrientation.isFutureDirectedCurve_iff hk').2 ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, TimeOrientation.IsTimelikeSegment.isPiecewiseTimelike hk'
    ((isTimelikeSegment_ofTort_iff hk zero_lt_one (T := fun s ↦ T * s) (P := fun _ ↦ ρ) (Φ := fun s ↦ w * s)).2
      ⟨⟨by fun_prop, contDiffOn_const, by fun_prop⟩, fun s hs ↦ ?_⟩)⟩
  rw [hd T s hs, hd w s hs, derivWithin_fun_const]
  exact ⟨hT0, by simpa using hT⟩

/-- **One full turn along a great circle, at the radius `r`, is timelike homotopic to rest**: there are a time `T > 0` and two different future-directed timelike curves of `M_ext` from `((0, r), θ)` to
`((T, r), θ)`, one at rest, the other through `-θ` at the time `T / 2`; they are timelike homotopic with fixed ends. -/
theorem exterior_turn_homotopic_rest (hk : k ≠ 0) {r : ℝ} (hr : rPlus d m < r) (θ : Sph d) : ∃ (T : ℝ) (_ : 0 < T) (c₀ c₁ : ℝ → Exterior d m),
    (∀ s, c₀ s = (⟨(T * s, r), hr⟩, θ)) ∧ (∀ s, (c₁ s).1 = ⟨(T * s, r), hr⟩) ∧ ((c₁ (1 / 2)).2 : EuclideanSpace ℝ (Fin d)) = -θ ∧ c₁ 0 = c₀ 0 ∧ c₁ 1 = c₀ 1 ∧
      (extTime d m).TimelikeHomotopic k c₀ c₁ := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  set f := optRadius d m (tort d m r)
  have hf : 0 < f := optRadius_pos _
  have hpi := Real.pi_pos
  obtain ⟨e, he, hθe⟩ := exists_unit_orthogonal (V := EuclideanSpace ℝ (Fin d)) (by rw [finrank_euclideanSpace_fin]; have := hd.out; omega) (θ : EuclideanSpace ℝ (Fin d))
  have hT : 0 < f * (2 * Real.pi) + 1 := by positivity
  set T := f * (2 * Real.pi) + 1 with hTdef
  have k0 := isFutureDirectedCurve_turn (d := d) (m := m) hk (tort d m r) T 0 hT (by simpa using pow_pos hT 2)
  have k1 := isFutureDirectedCurve_turn (d := d) (m := m) hk (tort d m r) T (2 * Real.pi) hT (pow_lt_pow_left₀ (lt_add_one _) (by positivity) two_ne_zero)
  have hb : ∀ s, (⟨(T * s, radius d m (tort d m r)), lt_radius _⟩ : extPlane d m) = ⟨(T * s, r), hr⟩ := fun s ↦ Subtype.ext (Prod.ext rfl (radius_tort hr))
  have key : ∀ w : ℝ, (planeLineTime d m).IsFutureDirectedCurve k (Icc 0 1) (fun s ↦ ofTort d m (T * s) (tort d m r) (w * s)) →
      (extTime d m).IsFutureDirectedCurve k (Icc 0 1) fun s ↦ ((⟨(T * s, r), hr⟩ : extPlane d m), WarpedProduct.circlePoint θ he hθe (w * s)) := fun w hw ↦ by
    have h1 := (WarpedProduct.isFutureDirectedCurve_circle_iff (n := d - 1) θ he hθe hk' (θ := fun s ↦ w * s) (β := fun s ↦ (⟨(T * s, radius d m (tort d m r)), lt_radius _⟩ : extPlane d m))
      (isPiecewiseContMDiff_Icc_of_contMDiffOn (contMDiffOn_iff_contDiffOn.2 (by fun_prop)))).2 hw
    simp only [hb] at h1
    exact h1
  have e0 : ∀ x, x = 0 → WarpedProduct.circlePoint θ he hθe x = θ := fun x hx ↦ by rw [hx, WarpedProduct.circlePoint_zero]
  have e1 : WarpedProduct.circlePoint θ he hθe (2 * Real.pi * 1) = θ := Subtype.ext (by simp [WarpedProduct.coe_circlePoint])
  have k0' := key 0 k0
  have k1' := key _ k1
  have h0 : (fun s : ℝ ↦ ((⟨(T * s, r), hr⟩ : extPlane d m), WarpedProduct.circlePoint θ he hθe (0 * s))) = fun s ↦ ((⟨(T * s, r), hr⟩ : extPlane d m), θ) := funext fun s ↦ by
    rw [e0 _ (zero_mul s)]
  rw [h0] at k0'
  have a0 : ((⟨(T * 0, r), hr⟩ : extPlane d m), WarpedProduct.circlePoint θ he hθe (2 * Real.pi * 0)) = (⟨(T * 0, r), hr⟩, θ) := by rw [e0 _ (mul_zero _)]
  have a1 : ((⟨(T * 1, r), hr⟩ : extPlane d m), WarpedProduct.circlePoint θ he hθe (2 * Real.pi * 1)) = (⟨(T * 1, r), hr⟩, θ) := by rw [e1]
  refine ⟨T, hT, _, _, fun _ ↦ rfl, fun _ ↦ rfl, ?_, a0, a1, exterior_isFutureOneConnected hk _ _ _ _ k0' rfl rfl k1' a0 a1⟩
  dsimp only
  rw [WarpedProduct.coe_circlePoint, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  simp

end Schwarzschild

end Lorentz
