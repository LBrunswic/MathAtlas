import Lorentz.CausalBubble
import Lorentz.MetricCone.Lipschitz
import Lorentz.Osgood.Modulus

/-!
# When Osgood's condition fails: a causal bubble

Programme target `T-lor-osgood-bubble`, step 3 (`programme/pde/atlas.toml`, result R5, second half). No label is marked. The plane is `ℝ × ℝ` with the point
`p = (u, x)`. The metric is that of Chruściel and Grant (1111.0400, (1.19); `Lorentz.CausalBubble`), with `ω(|u|)` in place of `|u|^a`:

> `-(du + (1 - φ(u)) dx)² + dx²`, with `φ(u) = min (ω(|u|), 1)`.

* `modulusMetric h`, `modulusTime h`: the metric for a modulus `ω`, with the time orientation `∂_u`. It is Lorentzian with any function `φ`; the bound `1` keeps
  the modulus of the metric global.
* `modulusMetric_form_sub_le`: **for a concave `ω` the metric is of modulus `C ω` on the whole plane.**
* `slideOf ω u = ∫₀^u ds/φ(s)`, finite if and only if Osgood's condition fails, and its inverse `climbOf`, which solves `y' = φ(y)` and leaves the solution `0`.
* **`isCausalBubble`**: if `∫₀ ds/ω < ∞`, the non-empty open set `{0 < u, slideOf ω u < x}` is a causal bubble of `J⁺(0)`: it is in `J⁺(0)` and does not meet
  `I⁺(0)`. So the spacetime is not causally plain and has no push-up (`not_causallyPlain`, `not_pushUp`). All this for the piecewise C¹
  causal curves and for the locally Lipschitz ones.
* `modulusMetric_not_isLocallyLipschitz`: if `ω(s)/s → ∞` at `0`, the metric is not locally Lipschitz.
* `modulusMetric_rpow_form`: for `ω(s) = s^a` it is `holderMetric` where `|u| ≤ 1`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Relation MeasureTheory
open scoped Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodBubble

open CausalBubble

variable {ω : ℝ → ℝ}

/-! ### The metric -/

/-- `φ(u) = min (ω(|u|), 1)`. -/
def profile (ω : ℝ → ℝ) (u : ℝ) : ℝ := min (ω |u|) 1

theorem profile_nonneg (h : IsModulus ω) (u : ℝ) : 0 ≤ profile ω u := le_min (h.nonneg (abs_nonneg u)) zero_le_one

theorem profile_le_one (ω : ℝ → ℝ) (u : ℝ) : profile ω u ≤ 1 := min_le_right _ _

theorem profile_pos (h : IsModulus ω) {u : ℝ} (hu : u ≠ 0) : 0 < profile ω u := lt_min (h.pos _ (abs_pos.2 hu)) one_pos

theorem profile_zero (h : IsModulus ω) : profile ω 0 = 0 := by simp [profile, h.zero]

theorem continuous_profile (h : IsModulus ω) : Continuous (profile ω) := h.continuous_abs.min continuous_const

/-- **The metric `-(du + (1 - φ(u)) dx)² + dx²`.** -/
def modulusMetric (h : IsModulus ω) : Metric (ℝ × ℝ) (ℝ × ℝ) :=
  Metric.ofFormSpace (fun p ↦ bubbleForm (profile ω p.1)) (fun _ ↦ isLorentzForm_bubbleForm _)
    (contDiff_bubbleForm.continuous.comp ((continuous_profile h).comp continuous_fst))

theorem modulusMetric_form (h : IsModulus ω) (p : ℝ × ℝ) : (modulusMetric h).form p = bubbleForm (profile ω p.1) := rfl

/-- The printed form, with `φ` in place of `|u|^a`. -/
theorem modulusMetric_form_apply (h : IsModulus ω) (p v w : ℝ × ℝ) : (modulusMetric h).form p v w =
    -((v.1 + (1 - profile ω p.1) * v.2) * (w.1 + (1 - profile ω p.1) * w.2)) + v.2 * w.2 := bubbleForm_apply _ v w

/-- The future is the side of `∂_u`. -/
def modulusTime (h : IsModulus ω) : TimeOrientation (modulusMetric h) :=
  TimeOrientation.ofFieldSpace (fun _ ↦ ((1, 0) : ℝ × ℝ)) continuous_const fun x ↦ by
    rw [modulusMetric_form_apply]; simp

/-- **The metric is of modulus `C ω` on the whole plane**, for a concave modulus `ω`. -/
theorem modulusMetric_form_sub_le (h : IsConcaveModulus ω) :
    ∃ C : ℝ, ∀ p q : ℝ × ℝ, ‖(modulusMetric h.isModulus).form p - (modulusMetric h.isModulus).form q‖ ≤ C * ω ‖p - q‖ := by
  obtain ⟨K, hK⟩ := ((contDiff_bubbleForm.of_le (m := 1) (by norm_num)).locallyLipschitz.locallyLipschitzOn
    (s := Icc (0 : ℝ) 1)).exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨K, fun p q ↦ ?_⟩
  have h1 := hK.dist_le_mul _ ⟨profile_nonneg h.isModulus p.1, profile_le_one ω p.1⟩ _ ⟨profile_nonneg h.isModulus q.1, profile_le_one ω q.1⟩
  rw [dist_eq_norm, Real.dist_eq] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
  have h2 : |profile ω p.1 - profile ω q.1| ≤ |ω (|p.1|) - ω (|q.1|)| := by
    have := abs_min_sub_min_le_max (ω |p.1|) 1 (ω |q.1|) 1
    rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at this
  refine h2.trans ((h.abs_sub_le _ _).trans (h.monotoneOn (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 (norm_nonneg _)) ?_))
  exact norm_fst_le (p - q)

/-! ### The cones -/

theorem isFutureCausal_iff (h : IsModulus ω) {p : ℝ × ℝ} (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (modulusTime h).IsFutureCausal v ↔ (v : ℝ × ℝ) ≠ 0 ∧
      |(v : ℝ × ℝ).2| ≤ (v : ℝ × ℝ).1 + (1 - profile ω p.1) * (v : ℝ × ℝ).2 := by
  change ((v : ℝ × ℝ) ≠ 0 ∧ bubbleForm (profile ω p.1) (v : ℝ × ℝ) (v : ℝ × ℝ) ≤ 0) ∧
    bubbleForm (profile ω p.1) (1, 0) (v : ℝ × ℝ) < 0 ↔ _
  obtain ⟨u, x⟩ := (v : ℝ × ℝ)
  simp only [bubbleForm_apply, mul_zero, add_zero, one_mul, zero_mul]
  generalize h : u + (1 - profile ω p.1) * x = A
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨h0, abs_le_of_sq_le_sq (by nlinarith) (by linarith)⟩
  · rintro ⟨h0, h1⟩
    have h3 : 0 ≤ A := (abs_nonneg x).trans h1
    have h4 : A ≠ 0 := by
      rintro rfl
      have hx : x = 0 := abs_nonpos_iff.1 h1
      subst hx
      have hu : u = 0 := by simpa using h
      exact h0 (by rw [hu]; rfl)
    have h5 := mul_self_le_mul_self (abs_nonneg x) h1
    rw [abs_mul_abs_self] at h5
    exact ⟨⟨h0, by linarith⟩, by have := lt_of_le_of_ne h3 h4.symm; linarith⟩

theorem isFutureTimelike_iff (h : IsModulus ω) {p : ℝ × ℝ} (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (modulusTime h).IsFutureTimelike v ↔
      |(v : ℝ × ℝ).2| < (v : ℝ × ℝ).1 + (1 - profile ω p.1) * (v : ℝ × ℝ).2 := by
  change bubbleForm (profile ω p.1) (v : ℝ × ℝ) (v : ℝ × ℝ) < 0 ∧
    bubbleForm (profile ω p.1) (1, 0) (v : ℝ × ℝ) < 0 ↔ _
  obtain ⟨u, x⟩ := (v : ℝ × ℝ)
  simp only [bubbleForm_apply, mul_zero, add_zero, one_mul, zero_mul]
  generalize u + (1 - profile ω p.1) * x = A
  constructor
  · rintro ⟨h1, h2⟩
    exact abs_lt_of_sq_lt_sq (by nlinarith) (by linarith)
  · intro h1
    have h5 := mul_self_lt_mul_self (abs_nonneg x) h1
    rw [abs_mul_abs_self] at h5
    exact ⟨by linarith, by linarith [(abs_nonneg x).trans_lt h1]⟩

/-! ### The solutions of `y' = φ(y)` which leave `0` -/

/-- `∫₀^u ds/φ(s)`. -/
def slideOf (ω : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, (profile ω s)⁻¹

section Slide

variable (h : IsModulus ω) (hO : ¬ Osgood ω)
include h hO

theorem intervalIntegrable_inv_profile (a b : ℝ) : IntervalIntegrable (fun s ↦ (profile ω s)⁻¹) volume a b := by
  refine intervalIntegrable_of_even (fun s ↦ by simp [profile]) (fun r hr ↦ ?_)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
  have h1 : IntegrableOn (fun s ↦ (ω s)⁻¹) (Ioc 0 r) := by
    by_contra hc; exact hO ((h.osgood_iff_of_pos hr).2 hc)
  have h2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 r) := integrableOn_const (by simp)
  refine Integrable.mono' (h1.add h2) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioc
    exact ((continuous_profile h).continuousWithinAt).inv₀ (profile_pos h hs.1.ne').ne'
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦ ?_)
    have h3 := h.pos s hs.1
    rw [Real.norm_of_nonneg (inv_nonneg.2 (profile_nonneg h s)), profile, abs_of_pos hs.1, Pi.add_apply]
    rcases le_total (ω s) 1 with h4 | h4
    · rw [min_eq_left h4]; linarith
    · rw [min_eq_right h4, inv_one]; linarith [inv_pos.2 h3]

theorem continuous_slideOf : Continuous (slideOf ω) := intervalIntegral.continuous_primitive (intervalIntegrable_inv_profile h hO) 0

theorem sub_le_slideOf_sub {u v : ℝ} (huv : u ≤ v) : v - u ≤ slideOf ω v - slideOf ω u := by
  have hi := intervalIntegrable_inv_profile h hO
  have h1 : slideOf ω v - slideOf ω u = ∫ s in u..v, (profile ω s)⁻¹ := intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
  have h2 : v - u = ∫ _ in u..v, (1 : ℝ) := by simp
  rw [h1, h2]
  refine intervalIntegral.integral_mono_ae huv (by simp) (hi _ _) ?_
  have hne : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hs
  exact (one_le_inv₀ (profile_pos h hs)).2 (profile_le_one ω s)

theorem strictMono_slideOf : StrictMono (slideOf ω) := fun u v huv ↦ by
  have := sub_le_slideOf_sub h hO huv.le; linarith

omit h hO in
@[simp] theorem slideOf_zero (ω : ℝ → ℝ) : slideOf ω 0 = 0 := by simp [slideOf]

theorem surjective_slideOf : Function.Surjective (slideOf ω) := by
  refine (continuous_slideOf h hO).surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with u hu
    have := sub_le_slideOf_sub h hO hu
    simpa using this
  · refine tendsto_atBot_mono' _ ?_ tendsto_id
    filter_upwards [eventually_le_atBot 0] with u hu
    have := sub_le_slideOf_sub h hO hu
    simp only [slideOf_zero, id] at this ⊢; linarith

theorem hasDerivAt_slideOf {u : ℝ} (hu : u ≠ 0) : HasDerivAt (slideOf ω) (profile ω u)⁻¹ u := by
  have hc : ContinuousOn (fun s ↦ (profile ω s)⁻¹) {0}ᶜ := fun s hs ↦
    ((continuous_profile h).continuousWithinAt).inv₀ (profile_pos h hs).ne'
  have ho : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_inv_profile h hO _ _)
    (hc.stronglyMeasurableAtFilter ho u hu) (hc.continuousAt (ho.mem_nhds hu))

/-- The inverse of `slideOf`. -/
def climbOf : ℝ ≃o ℝ := ((strictMono_slideOf h hO).orderIsoOfSurjective _ (surjective_slideOf h hO)).symm

theorem slideOf_climbOf (s : ℝ) : slideOf ω (climbOf h hO s) = s :=
  ((strictMono_slideOf h hO).orderIsoOfSurjective _ (surjective_slideOf h hO)).apply_symm_apply s

theorem climbOf_slideOf (u : ℝ) : climbOf h hO (slideOf ω u) = u :=
  ((strictMono_slideOf h hO).orderIsoOfSurjective _ (surjective_slideOf h hO)).symm_apply_apply u

theorem climbOf_zero : climbOf h hO 0 = 0 := by
  have := climbOf_slideOf h hO 0; rwa [slideOf_zero] at this

/-- **`climbOf` solves `y' = φ(y)`**, at `0` too; `y = 0` is another solution. -/
theorem hasDerivAt_climbOf (s : ℝ) : HasDerivAt (climbOf h hO) (profile ω (climbOf h hO s)) s := by
  have hc : Continuous (climbOf h hO) := (climbOf h hO).continuous
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (g := fun s ↦ profile ω (climbOf h hO s)) (fun s hs ↦ ?_) hc.continuousAt
    ((continuous_profile h).comp hc).continuousAt s
  have h0 : climbOf h hO s ≠ 0 := fun h1 ↦ hs (by rw [← slideOf_climbOf h hO s, h1, slideOf_zero])
  have := HasDerivAt.of_local_left_inverse hc.continuousAt (hasDerivAt_slideOf h hO h0) (inv_pos.2 (profile_pos h h0)).ne'
    (Eventually.of_forall (slideOf_climbOf h hO))
  rwa [inv_inv] at this

/-! ### Two families of null curves -/

omit hO in
/-- The axis `u = 0` is a null curve. -/
theorem le_axis {s t : ℝ} (hst : s ≤ t) : (modulusTime h).causality.le ⊤ (0, s) (0, t) := by
  rcases hst.eq_or_lt with rfl | hst
  · exact (modulusTime h).causality.le_refl trivial
  refine Or.inr (TransGen.single ⟨_, isArc_of_hasDerivAt (c := fun t ↦ (0, t)) (c' := fun _ ↦ (0, 1)) hst
    continuous_const (fun t ↦ (hasDerivAt_const t 0).prodMk (hasDerivAt_id t)) (fun _ _ ↦ trivial) fun y _ ↦ ?_⟩)
  refine (isFutureCausal_iff h _).2 ?_
  have h1 : 0 < t - s := sub_pos.2 hst
  change (t - s) • ((0, 1) : ℝ × ℝ) ≠ 0 ∧ |((t - s) • ((0, 1) : ℝ × ℝ)).2| ≤
    ((t - s) • ((0, 1) : ℝ × ℝ)).1 + (1 - profile ω 0) * ((t - s) • ((0, 1) : ℝ × ℝ)).2
  refine ⟨smul_ne_zero h1.ne' (by simp), ?_⟩
  simp [abs_of_pos h1, profile_zero h]

/-- **The curves `u = climbOf (x - b)` are null.** -/
theorem le_climb (b : ℝ) {s t : ℝ} (hst : s ≤ t) :
    (modulusTime h).causality.le ⊤ (climbOf h hO (s - b), s) (climbOf h hO (t - b), t) := by
  rcases hst.eq_or_lt with rfl | hst
  · exact (modulusTime h).causality.le_refl trivial
  refine Or.inr (TransGen.single ⟨_, isArc_of_hasDerivAt (c := fun y ↦ (climbOf h hO (y - b), y))
    (c' := fun y ↦ (profile ω (climbOf h hO (y - b)), 1)) hst ?_ (fun y ↦ ?_) (fun _ _ ↦ trivial) fun y _ ↦ ?_⟩)
  · exact ((continuous_profile h).comp ((climbOf h hO).continuous.comp (continuous_id.sub continuous_const))).prodMk continuous_const
  · have h1 := (hasDerivAt_climbOf h hO (y - b)).comp y ((hasDerivAt_id y).sub_const b)
    rw [mul_one] at h1
    exact h1.prodMk (hasDerivAt_id y)
  refine (isFutureCausal_iff h _).2 ?_
  have h1 : 0 < t - s := sub_pos.2 hst
  change (t - s) • ((profile ω (climbOf h hO (y - b)), 1) : ℝ × ℝ) ≠ 0 ∧
    |((t - s) • ((profile ω (climbOf h hO (y - b)), 1) : ℝ × ℝ)).2| ≤
    ((t - s) • ((profile ω (climbOf h hO (y - b)), 1) : ℝ × ℝ)).1 + (1 - profile ω (climbOf h hO (y - b))) *
      ((t - s) • ((profile ω (climbOf h hO (y - b)), 1) : ℝ × ℝ)).2
  refine ⟨smul_ne_zero h1.ne' (by simp), ?_⟩
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, abs_of_pos h1]
  linarith

/-! ### The function which increases along the timelike curves -/

/-- **`slideOf ω u - x` increases strictly along `≪`.** -/
theorem wave_lt_of_lt {p q : ℝ × ℝ} (hpq : (modulusTime h).causality.lt ⊤ p q) :
    slideOf ω p.1 - p.2 < slideOf ω q.1 - q.2 := by
  have hs : ∀ {p q}, (modulusTime h).TimelikeStep ⊤ p q → slideOf ω p.1 - p.2 < slideOf ω q.1 - q.2 := by
    rintro p q ⟨γ, hγ⟩
    set v : ℝ → ℝ × ℝ := fun t ↦ (velocity (E := ℝ × ℝ) γ t : ℝ × ℝ) with hv
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (v t) (Icc 0 1) t := fun t ht ↦ hasDerivWithinAt_of_contMDiffOn hγ.contMDiffOn ht
    have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ (γ t).1) (v t).1 (Icc 0 1) t := fun t ht ↦ (hd t ht).fst
    have hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ (γ t).2) (v t).2 (Icc 0 1) t := fun t ht ↦ (hd t ht).snd
    have hcone : ∀ t ∈ Icc (0 : ℝ) 1, |(v t).2| < (v t).1 + (1 - profile ω (γ t).1) * (v t).2 := fun t ht ↦
      (isFutureTimelike_iff h _).1 (hγ.velocity t ht)
    -- `u' > φ x'` and `u' > 0`
    have hu : ∀ t ∈ Icc (0 : ℝ) 1, profile ω (γ t).1 * (v t).2 < (v t).1 ∧ 0 < (v t).1 := fun t ht ↦ by
      have h1 := hcone t ht
      have h2 := profile_nonneg h (γ t).1
      have h3 := profile_le_one ω (γ t).1
      have h4 := le_abs_self (v t).2
      have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h3)
      have h6 := mul_nonneg h2 (abs_nonneg (v t).2)
      exact ⟨by linarith, by linarith⟩
    have hcu : ContinuousOn (fun t ↦ (γ t).1) (Icc 0 1) := fun t ht ↦ (hd1 t ht).continuousWithinAt
    have hcx : ContinuousOn (fun t ↦ (γ t).2) (Icc 0 1) := fun t ht ↦ (hd2 t ht).continuousWithinAt
    have hmono : StrictMonoOn (fun t ↦ (γ t).1) (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcu fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [((hd1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
      exact (hu t (Ioo_subset_Icc_self ht)).2
    -- on an interval where `u ≠ 0`
    have key : ∀ l r, 0 ≤ l → l < r → r ≤ 1 → (∀ t ∈ Ioo l r, (γ t).1 ≠ 0) →
        slideOf ω (γ l).1 - (γ l).2 < slideOf ω (γ r).1 - (γ r).2 := fun l r hl hlr hr hne ↦ by
      have hsub : Icc l r ⊆ Icc 0 1 := Icc_subset_Icc hl hr
      refine strictMonoOn_of_deriv_pos (f := fun t ↦ slideOf ω (γ t).1 - (γ t).2) (convex_Icc l r)
        (((continuous_slideOf h hO).comp_continuousOn (hcu.mono hsub)).sub (hcx.mono hsub)) (fun t ht ↦ ?_) ⟨le_rfl, hlr.le⟩ ⟨hlr.le, le_rfl⟩ hlr
      rw [interior_Icc] at ht
      have ht' := hsub (Ioo_subset_Icc_self ht)
      have hn : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds (hl.trans_lt ht.1) (ht.2.trans_le hr)
      have h1 : HasDerivAt (fun t ↦ slideOf ω (γ t).1 - (γ t).2) ((profile ω (γ t).1)⁻¹ * (v t).1 - (v t).2) t :=
        (HasDerivAt.comp (h₂ := slideOf ω) (h := fun t ↦ (γ t).1) t (hasDerivAt_slideOf h hO (hne t ht)) ((hd1 t ht').hasDerivAt hn)).sub ((hd2 t ht').hasDerivAt hn)
      rw [h1.deriv]
      have h2 := profile_pos h (hne t ht)
      have h3 : (v t).2 < (profile ω (γ t).1)⁻¹ * (v t).1 := by
        rw [inv_mul_eq_div, lt_div_iff₀ h2]; linarith [(hu t ht').1]
      linarith
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rw [← hγ.source, ← hγ.target]
    by_cases hz : ∃ t ∈ Ioo (0 : ℝ) 1, (γ t).1 = 0
    · obtain ⟨t, ht, htz⟩ := hz
      have ht' := Ioo_subset_Icc_self ht
      refine (key 0 t le_rfl ht.1 ht.2.le fun s hs ↦ ?_).trans (key t 1 ht.1.le ht.2 le_rfl fun s hs ↦ ?_)
      · have : (γ s).1 < (γ t).1 := hmono ⟨hs.1.le, hs.2.le.trans ht.2.le⟩ ht' hs.2
        rw [htz] at this; exact this.ne
      · have : (γ t).1 < (γ s).1 := hmono ht' ⟨ht.1.le.trans hs.1.le, hs.2.le⟩ hs.1
        rw [htz] at this; exact this.ne'
    · push Not at hz
      exact key 0 1 le_rfl one_pos le_rfl hz
  change TransGen ((modulusTime h).TimelikeStep ⊤) p q at hpq
  induction hpq with
  | single h => exact hs h
  | tail _ h ih => exact ih.trans (hs h)

/-! ### The bubble -/

omit h hO in
/-- **The bubble** of the origin: above the axis, and strictly below the first curve which leaves it, `x = ∫₀^u ds/φ(s)`. -/
def bubbleSet (ω : ℝ → ℝ) : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ slideOf ω q.1 < q.2}

theorem le_of_mem_bubbleSet {q : ℝ × ℝ} (hq : q ∈ bubbleSet ω) : (modulusTime h).causality.le ⊤ 0 q := by
  have h1 : 0 < slideOf ω q.1 := by have := strictMono_slideOf h hO hq.1; rwa [slideOf_zero] at this
  have h2 := le_axis h (sub_nonneg.2 hq.2.le)
  have h3 := le_climb h hO (q.2 - slideOf ω q.1) (s := q.2 - slideOf ω q.1) (t := q.2) (by linarith)
  rw [sub_self, climbOf_zero, sub_sub_cancel, climbOf_slideOf] at h3
  exact (modulusTime h).causality.le_trans h2 h3

/-- **Osgood's condition fails ⇒ a causal bubble**, for the piecewise C¹ causal curves. -/
theorem isCausalBubble : (modulusTime h).causality.IsCausalBubble ⊤ {0} (bubbleSet ω) := by
  refine ⟨(isOpen_lt continuous_const continuous_fst).inter (isOpen_lt ((continuous_slideOf h hO).comp continuous_fst) continuous_snd),
    ⟨(1, slideOf ω 1 + 1), one_pos, by simp⟩, fun q hq ↦ ?_, disjoint_left.2 fun q hq hI ↦ ?_⟩
  · simpa using le_of_mem_bubbleSet h hO hq
  · have h1 : (modulusTime h).causality.lt ⊤ 0 q := by simpa using hI
    have h2 := wave_lt_of_lt h hO h1
    simp only [Prod.fst_zero, Prod.snd_zero, slideOf_zero, sub_zero] at h2
    linarith [hq.2]

/-- **The same bubble for the locally Lipschitz causal curves.** -/
theorem isCausalBubble_cone : (modulusTime h).coneCausality.IsCausalBubble ⊤ {0} (bubbleSet ω) := by
  obtain ⟨h1, h2, h3, h4⟩ := isCausalBubble h hO
  refine ⟨h1, h2, fun q hq ↦ ?_, disjoint_left.2 fun q hq hI ↦ disjoint_left.1 h4 hq ?_⟩
  · simpa using TimeOrientation.le_coneCausality (le_of_mem_bubbleSet h hO hq)
  · have h5 : (modulusTime h).coneCausality.lt ⊤ 0 q := by simpa using hI
    have h6 : (modulusTime h).causality.lt ⊤ 0 q := TimeOrientation.coneCausality_lt_iff.1 h5
    simpa using h6

/-- **Not causally plain**, for both notions of causal curves. -/
theorem not_causallyPlain : ¬ (modulusTime h).causality.CausallyPlain ∧ ¬ (modulusTime h).coneCausality.CausallyPlain :=
  ⟨(isCausalBubble h hO).not_causallyPlain, (isCausalBubble_cone h hO).not_causallyPlain⟩

/-- **No push-up**, for both notions of causal curves. -/
theorem not_pushUp : ¬ (modulusTime h).causality.PushUp ∧ ¬ (modulusTime h).coneCausality.PushUp :=
  ⟨fun hP ↦ (not_causallyPlain h hO).1 (hP.causallyPlain_of_chronalNeighbours (modulusTime h).causality_chronalNeighbours),
    fun hP ↦ (not_causallyPlain h hO).2 (hP.causallyPlain_of_chronalNeighbours (TimeOrientation.coneCausality_chronalNeighbours (modulusTime h)))⟩

end Slide

/-! ### Regularity -/

/-- **The metric is not locally Lipschitz** if `ω(s)/s → ∞` when `s → 0`. -/
theorem modulusMetric_not_isLocallyLipschitz (h : IsModulus ω) (hω : Tendsto (fun s ↦ ω s / s) (𝓝[>] 0) atTop) :
    ¬ (modulusMetric h).IsLocallyLipschitz := by
  intro hL
  obtain ⟨K, s, hs, hK⟩ := (Metric.ofFormSpace_isLocallyLipschitz_iff _ _ _).1 hL (0 : ℝ × ℝ)
  have hc : ContinuousAt (fun u : ℝ ↦ ((u, 0) : ℝ × ℝ)) 0 := by fun_prop
  have h1 : ∀ᶠ u : ℝ in 𝓝[>] 0, profile ω u < 1 := by
    have := ((continuous_profile h).tendsto 0).eventually (gt_mem_nhds (by rw [profile_zero h]; exact one_pos : profile ω 0 < 1))
    exact nhdsWithin_le_nhds this
  obtain ⟨u, ⟨⟨h2, h3⟩, h4⟩, hu⟩ := (((hω.eventually_gt_atTop (K : ℝ)).and h1).and
    (nhdsWithin_le_nhds (hc.preimage_mem_nhds hs)) |>.and self_mem_nhdsWithin).exists
  have hu : 0 < u := hu
  have h5 := hK.dist_le_mul _ h4 _ (mem_of_mem_nhds hs)
  have h6 : dist ((u, 0) : ℝ × ℝ) 0 = u := by
    rw [dist_zero_right, Prod.norm_def]; simp [abs_of_pos hu, hu.le]
  rw [h6, dist_eq_norm] at h5
  have h7 := (bubbleForm (profile ω u) - bubbleForm (profile ω 0)).le_opNorm₂ (1, 0) (0, 1)
  have h8 : (bubbleForm (profile ω u) - bubbleForm (profile ω 0)) (1, 0) (0, 1) = profile ω u := by
    simp [bubbleForm_apply, profile_zero h]
  rw [h8, Real.norm_of_nonneg (profile_nonneg h u)] at h7
  have h9 : profile ω u ≤ K * u := by
    refine h7.trans (le_trans (le_of_eq ?_) h5)
    simp [Prod.norm_def]
  have h10 : profile ω u = ω u := by
    rw [profile, abs_of_pos hu] at h3 ⊢
    exact min_eq_left (not_lt.1 fun hc ↦ by rw [min_eq_right hc.le] at h3; exact lt_irrefl _ h3)
  rw [h10] at h9
  rw [lt_div_iff₀ hu] at h2
  linarith

/-- **For `ω(s) = s^a` this is the metric of Example 1.11 where `|u| ≤ 1`.** -/
theorem modulusMetric_rpow_form {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {p : ℝ × ℝ} (hp : |p.1| ≤ 1) :
    (modulusMetric (isConcaveModulus_rpow ha ha1).isModulus).form p = (holderMetric ha).form p := by
  change bubbleForm (min (|p.1| ^ a) 1) = bubbleForm (|p.1| ^ a)
  rw [min_eq_left (Real.rpow_le_one (abs_nonneg _) hp ha.le)]

end Lorentz.OsgoodBubble
