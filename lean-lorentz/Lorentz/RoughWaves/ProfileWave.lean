import Lorentz.RoughWaves.WeakWave
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The functions `h(t - Ψ(x))`, and their weak derivative

Programme target `T-lor-waves-below-osgood`, a tool. **No label is marked.**

* `integral_eq_zero_of_hasDerivAt_off`: `∫ g' = 0` for `g` continuous with compact support, differentiable off a countable set, with `g'` integrable.
* **`isWeakDeriv_profileWave`**: for `h` of class `C¹` and `Ψ` continuous, differentiable off a countable set, with a derivative which is locally integrable, `h'(t - Ψ(x)) (dt - Ψ'(x) dx)` is the weak
  derivative of `h(t - Ψ(x))` on each bounded set: Fubini's theorem, and an integration by parts on each line.
* `memLp_profileDiff`: it is in `L^q` on the bounded sets if `Ψ'` is locally in `L^q`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped ContDiff NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.RoughWaves

local notation "ℝ²" => ℝ × ℝ

/-- The integral on the line of the derivative of a function with compact support, which is continuous, and differentiable off a countable set. -/
theorem integral_eq_zero_of_hasDerivAt_off {g g' : ℝ → ℝ} {N : Set ℝ} (hN : N.Countable) (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : ∀ x ∉ N, HasDerivAt g (g' x) x) (hi : Integrable g') : ∫ x, g' x = 0 := by
  have h1 := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot (tendsto_id (α := ℝ))
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  have h2 : g =ᶠ[cocompact ℝ] 0 := by
    rw [← coclosedCompact_eq_cocompact]; exact hasCompactSupport_iff_eventuallyEq.1 hc
  rw [cocompact_eq_atBot_atTop, EventuallyEq, eventually_sup] at h2
  filter_upwards [h2.2, tendsto_neg_atTop_atBot.eventually h2.1] with b hb hb'
  rw [MeasureTheory.integral_eq_of_hasDerivAt_off_countable g g' hN hg.continuousOn (fun x hx ↦ hd x hx.2) hi.intervalIntegrable]
  change _ = g b - g (-b)
  rw [hb, hb']; simp

/-- The function `(t, x) ↦ h(t - Ψ(x))`. -/
def profileWave (h Ψ : ℝ → ℝ) (p : ℝ²) : ℝ := h (p.1 - Ψ p.2)

/-- Its differential, `h'(t - Ψ(x)) (dt - Ψ'(x) dx)`. -/
def profileDiff (h Ψ Ψ' : ℝ → ℝ) (p : ℝ²) : ℝ² →L[ℝ] ℝ :=
  deriv h (p.1 - Ψ p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ - Ψ' p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem profileDiff_apply (h Ψ Ψ' : ℝ → ℝ) (p v : ℝ²) : profileDiff h Ψ Ψ' p v = deriv h (p.1 - Ψ p.2) * (v.1 - Ψ' p.2 * v.2) := by
  simp [profileDiff]

section

variable {h Ψ Ψ' : ℝ → ℝ} {N : Set ℝ} (hh : ContDiff ℝ 1 h) (hΨ : Continuous Ψ)
include hh hΨ

theorem continuous_profileWave : Continuous (profileWave h Ψ) := hh.continuous.comp (continuous_fst.sub (hΨ.comp continuous_snd))

theorem memLp_profileDiff {q : ENNReal} (hi : ∀ r, MemLp Ψ' q (volume.restrict (Icc (-r) r))) {W : Set ℝ²} (hW : Bornology.IsBounded W) :
    MemLp (profileDiff h Ψ Ψ') q (volume.restrict W) := by
  obtain ⟨r, hr⟩ := hW.subset_closedBall 0
  set Q : Set ℝ² := Icc (-r) r ×ˢ Icc (-r) r with hQ
  have hWQ : W ⊆ Q := fun p hp ↦ by
    have h1 := hr hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at h1
    exact h1
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hμ : (volume.restrict Q : Measure ℝ²) = (volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (-r) r)) := by
    rw [Measure.prod_restrict]; rfl
  refine MemLp.mono_measure (Measure.restrict_mono hWQ le_rfl) ?_
  have hc : Continuous fun p : ℝ² ↦ deriv h (p.1 - Ψ p.2) := (hh.continuous_deriv le_rfl).comp (continuous_fst.sub (hΨ.comp continuous_snd))
  obtain ⟨C, hC⟩ := hQc.exists_bound_of_continuousOn hc.continuousOn
  have hP : MemLp (fun p : ℝ² ↦ Ψ' p.2) q (volume.restrict Q) := by
    rw [hμ]; exact (hi r).comp_snd _
  haveI : IsFiniteMeasure (volume.restrict Q : Measure ℝ²) := ⟨by rw [Measure.restrict_apply_univ]; exact hQc.measure_lt_top⟩
  have hg : MemLp (fun p : ℝ² ↦ C * (1 + ‖Ψ' p.2‖)) q (volume.restrict Q) := ((memLp_const (1 : ℝ)).add hP.norm).const_mul C
  refine hg.mono' ?_ ?_
  · exact hc.aestronglyMeasurable.smul (aestronglyMeasurable_const.sub (hP.1.smul aestronglyMeasurable_const))
  · refine (ae_restrict_iff' hQc.measurableSet).2 (Eventually.of_forall fun p hp ↦ ?_)
    rw [profileDiff, norm_smul]
    have h1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ - Ψ' p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 + ‖Ψ' p.2‖ := by
      refine (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) ?_)
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
    exact mul_le_mul (hC p hp) h1 (norm_nonneg _) ((norm_nonneg _).trans (hC p hp))

/-- **The weak derivative of `h(t - Ψ(x))`**: `Ψ` is continuous, differentiable off a countable set, and its derivative is locally integrable. -/
theorem isWeakDeriv_profileWave (hN : N.Countable) (hd : ∀ x ∉ N, HasDerivAt Ψ (Ψ' x) x) (hi : ∀ r, IntegrableOn Ψ' (Icc (-r) r)) {W : Set ℝ²}
    (hW : Bornology.IsBounded W) : IsWeakDeriv (profileWave h Ψ) (profileDiff h Ψ Ψ') W := by
  have hD : IntegrableOn (profileDiff h Ψ Ψ') W :=
    memLp_one_iff_integrable.1 (memLp_profileDiff hh hΨ (fun r ↦ memLp_one_iff_integrable.2 (hi r)) hW)
  refine ⟨hD, fun ψ hψ v ↦ ?_⟩
  have huc := continuous_profileWave hh hΨ
  set u := profileWave h Ψ with hu
  have i1 : ∀ v : ℝ², Integrable fun p ↦ ψ p * profileDiff h Ψ Ψ' p v := fun v ↦
    (integrable_mul_of_compact hψ.compact ((hD.mono_set hψ.subset).apply_continuousLinearMap v) hψ.contDiff.continuous
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx).congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  have i2 : ∀ v : ℝ², Integrable fun p ↦ u p * fderiv ℝ ψ p v := fun v ↦ integrable_mul_fderiv huc.continuousOn hψ v
  have hψd : ∀ p, HasFDerivAt ψ (fderiv ℝ ψ p) p := fun p ↦ ((hψ.contDiff.differentiable (by simp)) p).hasFDerivAt
  have hhd : ∀ s, HasDerivAt h (deriv h s) s := fun s ↦ ((hh.differentiable one_ne_zero) s).hasDerivAt
  have hc : HasCompactSupport fun p ↦ ψ p * u p := hψ.compact.mul_right
  have hcont : Continuous fun p ↦ ψ p * u p := hψ.contDiff.continuous.mul huc
  -- on each line `x = const`
  have a1 : ∫ p, (ψ p * profileDiff h Ψ Ψ' p (1, 0) + u p * fderiv ℝ ψ p (1, 0)) = 0 := by
    have hi1 := (i1 (1, 0)).add (i2 (1, 0))
    refine (integral_prod_symm _ hi1).trans (integral_eq_zero_of_ae ?_)
    filter_upwards [hi1.prod_left_ae] with x hx
    have e : IsClosedEmbedding fun t : ℝ ↦ ((t, x) : ℝ²) :=
      (isometry_iff_dist_eq.2 fun a b ↦ by simp [Prod.dist_eq]).isClosedEmbedding
    refine integral_eq_zero_of_hasDerivAt_off (g := fun t ↦ ψ (t, x) * u (t, x)) countable_empty (hcont.comp e.continuous) (hc.comp_isClosedEmbedding e) (fun t _ ↦ ?_) hx
    have h1 : HasDerivAt (fun t : ℝ ↦ ((t, x) : ℝ²)) (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have h2 := (hψd (t, x)).comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t ↦ u (t, x)) (deriv h (t - Ψ x) * 1) t := (hhd (t - Ψ x)).comp t ((hasDerivAt_id t).sub_const (Ψ x))
    refine (h2.mul h3).congr_deriv ?_
    simp only [Pi.add_apply, profileDiff_apply, Function.comp_apply]
    ring
  -- on each line `t = const`, off the exceptional set
  have a2 : ∫ p, (ψ p * profileDiff h Ψ Ψ' p (0, 1) + u p * fderiv ℝ ψ p (0, 1)) = 0 := by
    have hi1 := (i1 (0, 1)).add (i2 (0, 1))
    refine (integral_prod _ hi1).trans (integral_eq_zero_of_ae ?_)
    filter_upwards [hi1.prod_right_ae] with t ht
    have e : IsClosedEmbedding fun x : ℝ ↦ ((t, x) : ℝ²) :=
      (isometry_iff_dist_eq.2 fun a b ↦ by simp [Prod.dist_eq]).isClosedEmbedding
    refine integral_eq_zero_of_hasDerivAt_off (g := fun x ↦ ψ (t, x) * u (t, x)) hN (hcont.comp e.continuous) (hc.comp_isClosedEmbedding e) (fun x hx ↦ ?_) ht
    have h1 : HasDerivAt (fun x : ℝ ↦ ((t, x) : ℝ²)) (0, 1) x := (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    have h2 := (hψd (t, x)).comp_hasDerivAt x h1
    have h3 : HasDerivAt (fun x ↦ u (t, x)) (deriv h (t - Ψ x) * -Ψ' x) x := (hhd (t - Ψ x)).comp x ((hd x hx).const_sub t)
    refine (h2.mul h3).congr_deriv ?_
    simp only [Pi.add_apply, profileDiff_apply, Function.comp_apply]
    ring
  rw [integral_add (i1 _) (i2 _)] at a1 a2
  have e1 : ∀ L : ℝ² →L[ℝ] ℝ, L v = v.1 * L (1, 0) + v.2 * L (0, 1) := fun L ↦ by
    conv_lhs => rw [eq_smul_add v, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have e2 : ∫ p, ψ p * profileDiff h Ψ Ψ' p v = v.1 * (∫ p, ψ p * profileDiff h Ψ Ψ' p (1, 0)) + v.2 * ∫ p, ψ p * profileDiff h Ψ Ψ' p (0, 1) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((i1 _).const_mul _) ((i1 _).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [e1 (profileDiff h Ψ Ψ' p)]; ring
  have e3 : ∫ p, u p * fderiv ℝ ψ p v = v.1 * (∫ p, u p * fderiv ℝ ψ p (1, 0)) + v.2 * ∫ p, u p * fderiv ℝ ψ p (0, 1) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((i2 _).const_mul _) ((i2 _).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [e1 (fderiv ℝ ψ p)]; ring
  rw [e2, e3]
  linear_combination v.1 * a1 + v.2 * a2

end

end Lorentz.RoughWaves
