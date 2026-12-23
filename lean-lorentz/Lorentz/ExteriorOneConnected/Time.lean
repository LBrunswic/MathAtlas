import Lorentz.SphereHomotopy

/-!
# A change of time is a timelike homotopy

Programme target T-loc-schw-exterior-one-connected (`programme/roadmap.toml`; layer 3, model `schwarzschild`), part 1: any time-oriented Lorentzian manifold with a continuous metric.
**No label is marked.**

A change of time is a function `h`, piecewise of class C^n, with `h(t) - h(s) ≥ κ (t - s)` for `s ≤ t`, `κ > 0`: so its one-sided derivatives are `≥ κ`.

* `TimeOrientation.IsPiecewiseTimelike.comp_time`: `c ∘ h` is a future timelike curve if `c` is.
* **`TimeOrientation.timelikeHomotopic_comp_time`**: if `h(0) = 0` and `h(1) = 1`, `c` and `c ∘ h` are timelike homotopic with fixed ends (Sbierski 1507.00601, Definition 2.13), by the changes of time
  `(1 - u) t + u h(t)`.
* **`exists_inverse_time`**: a change of time of `[0, 1]` has an inverse, which is one; class C^k, `k` a natural number or `∞`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the metric continuous, the spacetime time-oriented | ✓ carried; no separation axiom, no dimension |
| the curve over `[0, 1]`, piecewise of class C^n, `n ≠ 0` | ✓ carried |
| the change of time piecewise smooth, with positive one-sided derivatives | ✓ carried as a lower bound on its rate, the same for the whole segment |

## SCOPE (disclosed)

* Changes of time of `[0, 1]` onto itself only. That positive one-sided derivatives give such a lower bound is `exists_rate_of_deriv_pos` (`Lorentz.CommonClock`).
* The inverse is not treated for the analytic class.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {n : ℕ∞ω} {κ x y : ℝ} {h θ : ℝ → ℝ}

/-- A function that increases at the rate `κ` at least has a derivative `≥ κ`. -/
theorem le_deriv_of_rate {I : Set ℝ} {t h' : ℝ} (hd : HasDerivWithinAt h h' I t) (hI : UniqueDiffWithinAt ℝ I t) (ht : t ∈ I)
    (hκ : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → κ * (t - s) ≤ h t - h s) : κ ≤ h' := by
  haveI : (𝓝[I \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.1 (uniqueDiffWithinAt_iff_accPt.1 hI)
  refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hd) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hst : s ≠ t := hs.2
  rw [slope_def_field]
  rcases hst.lt_or_gt with h1 | h1
  · rw [← neg_sub (h t), ← neg_sub t s, neg_div_neg_eq, le_div_iff₀ (sub_pos.2 h1)]
    exact hκ s hs.1 t ht h1.le
  · rw [le_div_iff₀ (sub_pos.2 h1)]
    exact hκ t ht s hs.1 h1.le

namespace TimeOrientation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}
  {τ : TimeOrientation g} {c : ℝ → M}

theorem IsTimelikeSegment.comp_time (hn : n ≠ 0) (hxy : x < y) (hc : τ.IsTimelikeSegment n c (h x) (h y)) (hh : ContDiffOn ℝ n h (Icc x y)) (hκ0 : 0 < κ)
    (hκ : ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t → κ * (t - s) ≤ h t - h s) : τ.IsTimelikeSegment n (fun s ↦ c (h s)) x y := by
  have hm : MapsTo h (Icc x y) (Icc (h x) (h y)) := fun s hs ↦ by
    have h1 := hκ x (left_mem_Icc.2 hxy.le) s hs hs.1
    have h2 := hκ s hs y (right_mem_Icc.2 hxy.le) hs.2
    constructor <;> nlinarith [mul_nonneg hκ0.le (sub_nonneg.2 hs.1), mul_nonneg hκ0.le (sub_nonneg.2 hs.2)]
  refine ⟨hc.1.comp (contMDiffOn_iff_contDiffOn.2 hh) hm, fun t ht ↦ ?_⟩
  have hu := uniqueDiffOn_Icc hxy t ht
  have hd := (hh.differentiableOn hn t ht).hasDerivWithinAt
  have h1 := velocityOn_comp_of_hasDerivWithinAt (E := E) ((hc.1 _ (hm ht)).mdifferentiableWithinAt hn) hd hm hu
  exact (iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike (x := c (h t)) q) h1)).2 ((hc.2 _ (hm ht)).smul (hκ0.trans_le (le_deriv_of_rate hd hu ht hκ)))

/-- **A future timelike curve after a change of time** is a future timelike curve. -/
theorem IsPiecewiseTimelike.comp_time (hn : n ≠ 0) (hc : τ.IsPiecewiseTimelike n (Icc 0 1) c) (hh : IsPiecewiseContMDiff ℝ n (Icc 0 1) h) (hκ0 : 0 < κ)
    (hκ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → κ * (t - s) ≤ h t - h s) (hm : MapsTo h (Icc 0 1) (Icc 0 1)) :
    τ.IsPiecewiseTimelike n (Icc 0 1) fun s ↦ c (h s) := by
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → h s < h t := fun s hs t ht hst ↦ by
    have := hκ s hs t ht hst.le; nlinarith [mul_pos hκ0 (sub_pos.2 hst)]
  refine ⟨ordConnected_Icc, fun t ht r hr hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩
  · obtain ⟨x, hx, h1⟩ := hh.left t ht r hr hrt
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hr.1.trans hx.1, hx.2.le.trans ht.2⟩
    obtain ⟨y, hy, h2⟩ := hc.left (h t) (hm ht) (h x) (hm hxI) (hlt x hxI t ht hx.2)
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc hx.2.le (contMDiffOn_iff_contDiffOn.1 h1).continuousOn ⟨hy.1, hy.2.le⟩
    have hzt : z < t := lt_of_le_of_ne hz.2 (by rintro rfl; exact lt_irrefl _ hy.2)
    have hsub : Icc z t ⊆ Icc 0 1 := Icc_subset_Icc (hxI.1.trans hz.1) ht.2
    exact ⟨z, ⟨hx.1.trans hz.1, hzt⟩, h2.comp_time hn hzt ((contMDiffOn_iff_contDiffOn.1 h1).mono (Icc_subset_Icc hz.1 le_rfl)) hκ0
      fun s hs t ht ↦ hκ s (hsub hs) t (hsub ht)⟩
  · obtain ⟨x, hx, h1⟩ := hh.right t ht r hr hrt
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hx.1.le, hx.2.trans hr.2⟩
    obtain ⟨y, hy, h2⟩ := hc.right (h t) (hm ht) (h x) (hm hxI) (hlt t ht x hxI hx.1)
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc hx.1.le (contMDiffOn_iff_contDiffOn.1 h1).continuousOn ⟨hy.1.le, hy.2⟩
    have hzt : t < z := lt_of_le_of_ne hz.1 (by rintro rfl; exact lt_irrefl _ hy.1)
    have hsub : Icc t z ⊆ Icc 0 1 := Icc_subset_Icc ht.1 (hz.2.trans hxI.2)
    exact ⟨z, ⟨hzt, hz.2.trans hx.2⟩, h2.comp_time hn hzt ((contMDiffOn_iff_contDiffOn.1 h1).mono (Icc_subset_Icc le_rfl hz.2)) hκ0
      fun s hs t ht ↦ hκ s (hsub hs) t (hsub ht)⟩

/-- **A change of time is a timelike homotopy with fixed ends** (Definition 2.13): `c` is a future-directed timelike curve over `[0, 1]`, `h` is piecewise of class C^n with `h(0) = 0`, `h(1) = 1` and
`h(t) - h(s) ≥ κ (t - s)` for `s ≤ t`, `κ > 0`. The homotopy is `c((1 - u) t + u h(t))`. -/
theorem timelikeHomotopic_comp_time (hn : n ≠ 0) (hc : τ.IsFutureDirectedCurve n (Icc 0 1) c) (hh : IsPiecewiseContMDiff ℝ n (Icc 0 1) h) (hκ0 : 0 < κ)
    (hκ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → κ * (t - s) ≤ h t - h s) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    τ.TimelikeHomotopic n c fun s ↦ c (h s) := by
  have hc' := (isFutureDirectedCurve_iff hn).1 hc
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  let G : ℝ → ℝ → ℝ := fun u t ↦ (1 - u) * t + u * h t
  have hmh : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    have k1 := hκ 0 i0 t ht ht.1
    have k2 := hκ t ht 1 i1 ht.2
    rw [h0] at k1; rw [h1] at k2
    constructor <;> nlinarith [mul_nonneg hκ0.le ht.1, mul_nonneg hκ0.le (sub_nonneg.2 ht.2)]
  have hmG : ∀ u ∈ Icc (0 : ℝ) 1, MapsTo (G u) (Icc 0 1) (Icc 0 1) := fun u hu t ht ↦ by
    have k := hmh t ht
    simp only [G]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) ht.1, mul_nonneg hu.1 k.1]
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 ht.2), mul_nonneg hu.1 (sub_nonneg.2 k.2)]
  have hcurve : ∀ u ∈ Icc (0 : ℝ) 1, τ.IsFutureDirectedCurve n (Icc 0 1) fun t ↦ c (G u t) := fun u hu ↦ by
    refine (isFutureDirectedCurve_iff hn).2 ⟨hc'.1, hc'.2.comp_time (κ := min 1 κ) hn ?_ (lt_min one_pos hκ0) (fun s hs t ht hst ↦ ?_) (hmG u hu)⟩
    · have k1 : IsPiecewiseContMDiff ℝ n (Icc 0 1) fun t : ℝ ↦ t := isPiecewiseContMDiff_Icc_of_contMDiffOn (contMDiffOn_iff_contDiffOn.2 contDiffOn_id)
      exact (k1.prodMk hh).map_contMDiffOn (U := univ) (ψ := fun z : ℝ × ℝ ↦ (1 - u) * z.1 + u * z.2) (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) (mapsTo_univ _ _)
    · have k1 := hκ s hs t ht hst
      have k2 := sub_nonneg.2 hst
      have k3 := mul_le_mul_of_nonneg_right (min_le_left 1 κ) k2
      have k4 := mul_le_mul_of_nonneg_right (min_le_right 1 κ) k2
      simp only [G]
      nlinarith [mul_le_mul_of_nonneg_left (k4.trans k1) hu.1, mul_le_mul_of_nonneg_left k3 (sub_nonneg.2 hu.2)]
  have hG0 : ∀ u, G u 0 = 0 := fun u ↦ by simp [G, h0]
  have hG1 : ∀ u, G u 1 = 1 := fun u ↦ by simp [G, h1]
  refine ⟨hc, by simpa [G] using hcurve 1 i1, by simp only [h0], by simp only [h1], fun u t ↦ c (G u t), ?_, hcurve, fun u _ ↦ by rw [hG0], fun u _ ↦ by rw [hG1],
    fun t _ ↦ by simp [G], fun t _ ↦ by simp [G]⟩
  refine (hc'.2.continuousOn hn).comp (f := fun z : ℝ × ℝ ↦ G z.1 z.2) ?_ fun z hz ↦ hmG z.1 hz.1 hz.2
  have hhc := hh.continuousOn hn ordConnected_Icc
  exact ((continuousOn_const.sub continuousOn_fst).mul continuousOn_snd).add (continuousOn_fst.mul (hhc.comp continuousOn_snd fun z hz ↦ hz.2))

end TimeOrientation

/-! ### The inverse of a change of time -/

/-- On a piece, the inverse is of class C^k. -/
theorem contDiffOn_inverse_time {k : ℕ∞} (hk : k ≠ 0) (hxy : x < y) (hθ : ContDiffOn ℝ k θ (Icc x y)) (hκ0 : 0 < κ)
    (hκ : ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t → κ * (t - s) ≤ θ t - θ s) (hinv : ∀ t ∈ Icc x y, h (θ t) = t) : ContDiffOn ℝ k h (Icc (θ x) (θ y)) := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have hθxy : θ x < θ y := by have := hκ x (left_mem_Icc.2 hxy.le) y (right_mem_Icc.2 hxy.le) hxy.le; nlinarith [mul_pos hκ0 (sub_pos.2 hxy)]
  have hsurj : ∀ s ∈ Icc (θ x) (θ y), ∃ t ∈ Icc x y, θ t = s := fun s hs ↦ intermediate_value_Icc hxy.le hθ.continuousOn hs
  have hmaps : MapsTo h (Icc (θ x) (θ y)) (Icc x y) := fun s hs ↦ by obtain ⟨t, ht, rfl⟩ := hsurj s hs; rwa [hinv t ht]
  have hright : ∀ s ∈ Icc (θ x) (θ y), θ (h s) = s := fun s hs ↦ by obtain ⟨t, ht, rfl⟩ := hsurj s hs; rw [hinv t ht]
  have hcont : ContinuousOn h (Icc (θ x) (θ y)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := (κ⁻¹).toNNReal) fun s hs t ht ↦ ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_pos.2 hκ0).le, inv_mul_eq_div, le_div_iff₀ hκ0]
    rcases le_total (h s) (h t) with h1 | h1
    · have := hκ _ (hmaps hs) _ (hmaps ht) h1
      rw [hright s hs, hright t ht] at this
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1), abs_sub_comm]
      linarith [le_abs_self (t - s)]
    · have := hκ _ (hmaps ht) _ (hmaps hs) h1
      rw [hright s hs, hright t ht] at this
      rw [abs_of_nonneg (sub_nonneg.2 h1)]
      linarith [le_abs_self (s - t)]
  have hpos : ∀ t ∈ Icc x y, 0 < derivWithin θ (Icc x y) t := fun t ht ↦
    hκ0.trans_le (le_deriv_of_rate (hθ.differentiableOn hk' t ht).hasDerivWithinAt (uniqueDiffOn_Icc hxy t ht) ht hκ)
  have hd : ∀ s ∈ Icc (θ x) (θ y), HasDerivWithinAt h (derivWithin θ (Icc x y) (h s))⁻¹ (Icc (θ x) (θ y)) s := fun s hs ↦ by
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hpos _ (hmaps hs)).ne')
    have h1 : HasFDerivWithinAt θ (e : ℝ →L[ℝ] ℝ) (Icc x y) (h s) :=
      (hθ.differentiableOn hk' _ (hmaps hs)).hasDerivWithinAt.hasFDerivWithinAt.congr_fderiv (by ext; simp [e])
    exact (h1.of_local_left_inverse (tendsto_nhdsWithin_iff.2 ⟨hcont s hs, eventually_mem_nhdsWithin.mono fun _ h ↦ hmaps h⟩) hs
      (eventually_mem_nhdsWithin.mono fun _ h ↦ hright _ h)).hasDerivWithinAt.congr_deriv (by simp [e])
  have hud := uniqueDiffOn_Icc hθxy
  refine contDiffOn_iff_forall_nat_le.2 fun j ↦ ?_
  induction j with
  | zero => exact fun _ ↦ contDiffOn_zero.2 hcont
  | succ j ih =>
    intro hj
    rw [show ((j + 1 : ℕ) : ℕ∞ω) = j + 1 from rfl]
    refine (contDiffOn_succ_iff_derivWithin hud).2 ⟨fun s hs ↦ (hd s hs).differentiableWithinAt, by simp, ?_⟩
    have h2 := ih (le_trans (by exact_mod_cast Nat.le_succ j) hj)
    have h3 : ContDiffOn ℝ j (derivWithin θ (Icc x y)) (Icc x y) := hθ.derivWithin (uniqueDiffOn_Icc hxy) (by exact_mod_cast hj)
    exact ((h3.comp h2 hmaps).inv fun s hs ↦ (hpos _ (hmaps hs)).ne').congr fun s hs ↦ (hd s hs).derivWithin (hud s hs)

/-- A function piecewise of class C^n, `n ≠ 0`, on a segment increases at a bounded rate. -/
theorem IsPiecewiseContMDiff.exists_rate_le (hn : n ≠ 0) (hxy : x < y) (hθ : IsPiecewiseContMDiff ℝ n (Icc x y) θ) :
    ∃ C : ℝ, ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t → θ t - θ s ≤ C * (t - s) := by
  have key : ∀ x y, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n θ (Icc x y) → ∃ C : ℝ, ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t → θ t - θ s ≤ C * (t - s) := fun x y h1 ↦ by
    obtain ⟨K, hK⟩ := (contMDiffOn_iff_contDiffOn.1 h1).exists_lipschitzOnWith hn (convex_Icc x y) isCompact_Icc
    refine ⟨K, fun s hs t ht hst ↦ ?_⟩
    have := hK.dist_le_mul t ht s hs
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)] at this
    exact (le_abs_self _).trans this
  refine interval_induction (Q := fun x y ↦ ∃ C : ℝ, ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t → θ t - θ s ≤ C * (t - s)) hxy ?_ (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rintro x y z - hxy hyz - ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨max C D, fun s hs t ht hst ↦ ?_⟩
    have e1 := fun {w : ℝ} (hw : 0 ≤ w) ↦ mul_le_mul_of_nonneg_right (le_max_left C D) hw
    have e2 := fun {w : ℝ} (hw : 0 ≤ w) ↦ mul_le_mul_of_nonneg_right (le_max_right C D) hw
    rcases le_total t y with h | h
    · exact (hC s ⟨hs.1, hst.trans h⟩ t ⟨ht.1, h⟩ hst).trans (e1 (sub_nonneg.2 hst))
    · rcases le_total y s with h' | h'
      · exact (hD s ⟨h', hs.2⟩ t ⟨h, ht.2⟩ hst).trans (e2 (sub_nonneg.2 hst))
      · linarith [hC s ⟨hs.1, h'⟩ y ⟨hxy.le, le_rfl⟩ h', hD y ⟨le_rfl, hyz.le⟩ t ⟨h, ht.2⟩ h, e1 (sub_nonneg.2 h'), e2 (sub_nonneg.2 h)]
  · obtain ⟨z, hz, h1⟩ := hθ.left t (Ioc_subset_Icc_self ht) x (left_mem_Icc.2 hxy.le) ht.1
    exact ⟨z, hz, fun w hw ↦ key _ _ (h1.mono (Icc_subset_Icc hw.1 le_rfl))⟩
  · obtain ⟨z, hz, h1⟩ := hθ.right t (Ico_subset_Icc_self ht) y (right_mem_Icc.2 hxy.le) ht.2
    exact ⟨z, hz, fun w hw ↦ key _ _ (h1.mono (Icc_subset_Icc le_rfl hw.2))⟩

/-- **The inverse of a change of time of `[0, 1]`** is a change of time: `θ` is piecewise of class C^k, `k` a natural number or `∞`, `k ≠ 0`, with `θ(0) = 0`, `θ(1) = 1` and
`θ(t) - θ(s) ≥ κ (t - s)`, `κ > 0`. -/
theorem exists_inverse_time {k : ℕ∞} (hk : k ≠ 0) (hθ : IsPiecewiseContMDiff ℝ k (Icc 0 1) θ) (hκ0 : 0 < κ)
    (hκ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → κ * (t - s) ≤ θ t - θ s) (h0 : θ 0 = 0) (h1 : θ 1 = 1) :
    ∃ h : ℝ → ℝ, IsPiecewiseContMDiff ℝ k (Icc 0 1) h ∧ h 0 = 0 ∧ h 1 = 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, h s ∈ Icc (0 : ℝ) 1 ∧ θ (h s) = s) ∧
      ∃ κ' > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → κ' * (t - s) ≤ h t - h s := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → θ s < θ t := fun s hs t ht hst ↦ by
    have := hκ s hs t ht hst.le; nlinarith [mul_pos hκ0 (sub_pos.2 hst)]
  have hmono : StrictMonoOn θ (Icc 0 1) := fun s hs t ht hst ↦ hlt s hs t ht hst
  have hsurj : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t, t ∈ Icc (0 : ℝ) 1 ∧ θ t = s := fun s hs ↦
    intermediate_value_Icc zero_le_one (hθ.continuousOn hk' ordConnected_Icc) (by rwa [h0, h1])
  have hmθ : ∀ t ∈ Icc (0 : ℝ) 1, θ t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    have k1 := hmono.monotoneOn i0 ht ht.1
    have k2 := hmono.monotoneOn ht i1 ht.2
    rw [h0] at k1; rw [h1] at k2; exact ⟨k1, k2⟩
  choose! h hh using hsurj
  have hinv : ∀ t ∈ Icc (0 : ℝ) 1, h (θ t) = t := fun t ht ↦ hmono.injOn (hh _ (hmθ t ht)).1 ht (hh _ (hmθ t ht)).2
  have hhm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → h s < h t := fun s hs t ht hst ↦ by
    rw [← hmono.lt_iff_lt (hh s hs).1 (hh t ht).1, (hh s hs).2, (hh t ht).2]; exact hst
  refine ⟨h, ⟨fun s hs r hr hrs ↦ ?_, fun s hs r hr hrs ↦ ?_⟩, ?_, ?_, hh, ?_⟩
  · obtain ⟨x, hx, k1⟩ := hθ.left (h s) (hh s hs).1 (h r) (hh r hr).1 (hhm r hr s hs hrs)
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨(hh r hr).1.1.trans hx.1, hx.2.le.trans (hh s hs).1.2⟩
    have hsub : Icc x (h s) ⊆ Icc 0 1 := Icc_subset_Icc hxI.1 (hh s hs).1.2
    have k2 := contDiffOn_inverse_time hk hx.2 (contMDiffOn_iff_contDiffOn.1 k1) hκ0 (fun s hs t ht ↦ hκ s (hsub hs) t (hsub ht)) fun t ht ↦ hinv t (hsub ht)
    rw [(hh s hs).2] at k2
    refine ⟨θ x, ⟨?_, ?_⟩, contMDiffOn_iff_contDiffOn.2 k2⟩
    · have := hmono.monotoneOn (hh r hr).1 hxI hx.1; rwa [(hh r hr).2] at this
    · have := hlt x hxI _ (hh s hs).1 hx.2; rwa [(hh s hs).2] at this
  · obtain ⟨x, hx, k1⟩ := hθ.right (h s) (hh s hs).1 (h r) (hh r hr).1 (hhm s hs r hr hrs)
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨(hh s hs).1.1.trans hx.1.le, hx.2.trans (hh r hr).1.2⟩
    have hsub : Icc (h s) x ⊆ Icc 0 1 := Icc_subset_Icc (hh s hs).1.1 hxI.2
    have k2 := contDiffOn_inverse_time hk hx.1 (contMDiffOn_iff_contDiffOn.1 k1) hκ0 (fun s hs t ht ↦ hκ s (hsub hs) t (hsub ht)) fun t ht ↦ hinv t (hsub ht)
    rw [(hh s hs).2] at k2
    refine ⟨θ x, ⟨?_, ?_⟩, contMDiffOn_iff_contDiffOn.2 k2⟩
    · have := hlt _ (hh s hs).1 x hxI hx.1; rwa [(hh s hs).2] at this
    · have := hmono.monotoneOn hxI (hh r hr).1 hx.2; rwa [(hh r hr).2] at this
  · have := hinv 0 i0; rwa [h0] at this
  · have := hinv 1 i1; rwa [h1] at this
  · obtain ⟨C, hC⟩ := hθ.exists_rate_le hk' zero_lt_one
    have hC0 : 0 < C := by have := hC 0 i0 1 i1 zero_le_one; rw [h0, h1] at this; linarith
    refine ⟨C⁻¹, inv_pos.2 hC0, fun s hs t ht hst ↦ ?_⟩
    have k1 : h s ≤ h t := by rcases hst.eq_or_lt with rfl | h2; exacts [le_rfl, (hhm s hs t ht h2).le]
    have k2 := hC _ (hh s hs).1 _ (hh t ht).1 k1
    rw [(hh s hs).2, (hh t ht).2] at k2
    rwa [inv_mul_eq_div, div_le_iff₀ hC0, mul_comm]

end Lorentz
