import Causal.Cone.Time.Cauchy
import Causal.Model.ConeFieldStep

/-!
# Smooth Cauchy time functions for Minkowski's cones

Target `T-cone-smooth-cauchy-time`, an instance: the hypotheses hold together. No label of ETT is certified.

On `ℝ × F`, `F` of finite dimension.

* `slopePair_isHyperbolic`: the cones `‖dx‖ ≤ a dt` are hyperbolic, `a > 0`.
* `slope_one_cauchyTimeFunction`: for a cone pair `P` whose closed cones are those of Minkowski, `‖dx‖ ≤ dt`, and any proper `ρ` of class `C¹`: a `C^∞` Cauchy time
  function steep for `ρ`, whose levels are Cauchy surfaces. The wider field is `‖dx‖ < 2 dt`. The open cones of `P` are free:
  `slope_one_cauchyTimeFunction_minkowski` has Minkowski's, `slope_one_cauchyTimeFunction_ofClosed` has none.

## SCOPE (disclosed)

* `t` itself is such a function for some proper `ρ`; the point is that the general theorem applies, for every `ρ`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- The global `≤` of the pair of slope `a`. -/
theorem slope_le_iff {a : ℝ} (ha : 0 < a) {x y : ℝ × F} :
    ConeLe (slopePair F a a ha le_rfl).causal.withZero univ x y ↔ ‖y.2 - x.2‖ ≤ a * (y.1 - x.1) := by
  refine (constPair_le_iff_of_convex (U := ⊤) convex_univ).trans ?_
  rw [slopeClosed_union_zero]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨trivial, trivial, h⟩⟩

/-- **The cones of slope `a` are hyperbolic.** -/
theorem slopePair_isHyperbolic {a : ℝ} (ha : 0 < a) : (slopePair F a a ha le_rfl).causal.IsHyperbolic := by
  refine ClosedConeField.isHyperbolic_iff.2 ⟨fun x ↦ slopeClosed_isRegular ha, fun x y h h' ↦ ?_, ?_, fun K hK ↦ ?_⟩
  · have h1 := (slope_le_iff ha).1 h
    have h2 := (slope_le_iff ha).1 h'
    have h3 : 0 ≤ y.1 - x.1 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h1) ha
    have h4 : 0 ≤ x.1 - y.1 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h2) ha
    have h5 : y.1 - x.1 = 0 := by linarith
    rw [h5, mul_zero] at h1
    exact Prod.ext (by linarith) (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm
  · simp only [slope_le_iff]
    exact isClosed_le (by fun_prop) (by fun_prop)
  · obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    refine ⟨Metric.closedBall 0 (r + 2 * a * r), isCompact_closedBall _ _, ?_⟩
    rintro z ⟨⟨x, hx, hxz⟩, y, hy, hzy⟩
    have h1 := (slope_le_iff ha).1 hxz
    have h2 := (slope_le_iff ha).1 hzy
    have h3 : 0 ≤ z.1 - x.1 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h1) ha
    have h4 : 0 ≤ y.1 - z.1 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h2) ha
    have h5 := abs_le.1 ((norm_fst_le x).trans (hr x hx))
    have h6 := abs_le.1 ((norm_fst_le y).trans (hr y hy))
    have h7 := (norm_snd_le x).trans (hr x hx)
    have h8 : 0 ≤ r := (norm_nonneg _).trans h7
    have h9 : a * (z.1 - x.1) ≤ a * (2 * r) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    have h10 : 0 ≤ a * r := mul_nonneg ha.le h8
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    constructor
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · have h11 : ‖z.2‖ ≤ ‖z.2 - x.2‖ + ‖x.2‖ := by simpa using norm_add_le (z.2 - x.2) x.2
      linarith

/-- **A `C^∞` Cauchy time function for Minkowski's closed cones**, whatever the open cones. -/
theorem slope_one_cauchyTimeFunction (P : ConePair (ℝ × F) (ℝ × F)) (hP : P.causal = (slopePair F 1 1 one_pos le_rfl).causal)
    {ρ : ℝ × F → ℝ} (hρ : ContDiff ℝ 1 ρ) (hprop : IsProperMap ρ) :
    ∃ T : ℝ × F → ℝ, ContDiff ℝ ∞ T ∧ IsSteep P.causal ρ T ∧ P.causality.IsCauchyTimeFunction T ∧
      ∀ s, P.causality.IsCauchySurface (T ⁻¹' {s}) := by
  have hh : (ClosedConeField.hull (slopePair F 2 2 two_pos le_rfl).timelike.carrier).IsHyperbolic := by
    have h1 := congrArg ConePair.causal (slopePair_self_eq_ofOpen (F := F) two_pos)
    exact (show (slopePair F 2 2 two_pos le_rfl).causal = ClosedConeField.hull _ from h1) ▸ slopePair_isHyperbolic two_pos
  obtain ⟨T, h1, h2, -, -, h3, h4⟩ := exists_smooth_cauchyTimeFunction (n := ∞) (by exact_mod_cast le_top) le_rfl P
    (fun x ↦ ⟨((1 : ℝ), (0 : F)), by
      rw [hP]
      exact (show ((1 : ℝ), (0 : F)) ∈ slopeClosed F 1 from ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), by simp⟩)⟩)
    (Ω := (slopePair F 2 2 two_pos le_rfl).timelike) (by rw [hP]; exact slope_one_subset) hh hρ.contMDiff hprop
  exact ⟨T, h1.contDiff, h2, h3, h4⟩

/-- Minkowski's cones, open and closed. -/
theorem slope_one_cauchyTimeFunction_minkowski :
    ∃ T : ℝ × F → ℝ, ContDiff ℝ ∞ T ∧ (slopePair F 1 1 one_pos le_rfl).causality.IsCauchyTimeFunction T ∧
      ∀ s, (slopePair F 1 1 one_pos le_rfl).causality.IsCauchySurface (T ⁻¹' {s}) := by
  obtain ⟨ρ, h1, -, h2⟩ := exists_contMDiff_isProperMap (ℝ × F) (ℝ × F) (n := 1) le_rfl (by exact_mod_cast le_top)
  obtain ⟨T, h3, -, h4⟩ := slope_one_cauchyTimeFunction (slopePair F 1 1 one_pos le_rfl) rfl h1.contDiff h2
  exact ⟨T, h3, h4⟩

/-- Minkowski's closed cones without any timelike vector. -/
theorem slope_one_cauchyTimeFunction_ofClosed :
    ∃ T : ℝ × F → ℝ, ContDiff ℝ ∞ T ∧
      (ConePair.ofClosed (slopePair F 1 1 one_pos le_rfl).causal).causality.IsCauchyTimeFunction T := by
  obtain ⟨ρ, h1, -, h2⟩ := exists_contMDiff_isProperMap (ℝ × F) (ℝ × F) (n := 1) le_rfl (by exact_mod_cast le_top)
  obtain ⟨T, h3, -, h4, -⟩ := slope_one_cauchyTimeFunction (.ofClosed (slopePair F 1 1 one_pos le_rfl).causal) rfl h1.contDiff h2
  exact ⟨T, h3, h4⟩

end Causal
