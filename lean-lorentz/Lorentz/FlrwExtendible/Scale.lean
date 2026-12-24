import Lorentz.FlrwExtendible.Curve

/-!
# A smooth scale factor near a given one, for `K = -1`

Programme target T-loc-flrw-milne-extendible (`programme/roadmap.toml`; layer 3, model `flrw`), part 2. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`, a text extraction.

An extension is by a **smooth** embedding, and the map to the light cone built on `a` is of class C³ only for `a` of class C². So the map is built on a smooth `b` near `a`. This is a matter of this proof, not a gap in the print: the paper takes the manifolds smooth
with a reference to Remark 2.2 of its [14] (`:124–125`), by which the smooth structure of an extension can be chosen so that such an embedding is smooth. That theorem is not in Lean here.

* `growth_eq`: `a(t) e^{∫_t^1 dt'/a} = a/ρ_a`, `ρ_a = e^{-∫_t^1 dt'/a}` the radius in the light cone.
* `hasNoHorizon_of_growth_nhds`: if `a → 0` and this quantity has a positive limit, there are no particle horizons.
* `exists_limit_conformalTime_sub`: if `|1/b - 1/a| ≤ 1` the conformal times differ by a function with a limit at `0`.
* **`exists_smooth_scale`**: if `a/ρ_a → c > 0`, there is a smooth `b > 0` without particle horizons with `a/ρ_b → c' > 0` and `(a² - b²)/ρ_b⁴ → 0`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `a > 0` on `]0, ∞[` | ✓, continuous |

## SCOPE (disclosed)

* `c'` is not `c` in general: the coordinates change by a factor.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module Function Filter MeasureTheory
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace WarpedProduct

variable {a b : ℝ → ℝ}

/-- `ρ(t) = e^{-∫_t^1 dt'/a}`. -/
theorem flrwRadius_eq_exp_neg (a : ℝ → ℝ) (t : ℝ) : flrwRadius a 1 t = Real.exp (-flrwConformalTime a t 1) := by
  rw [flrwRadius, flrwConformalTime, flrwConformalTime, intervalIntegral.integral_symm]

/-- The growth quantity `a(t) e^{∫_t^1 dt'/a}` is `a/ρ`. -/
theorem growth_eq (a : ℝ → ℝ) (t : ℝ) : a t * Real.exp (flrwConformalTime a t 1) = a t / flrwRadius a 1 t := by
  rw [flrwRadius_eq_exp_neg, Real.exp_neg, div_inv_eq_mul]

/-- **« Without particle horizons » follows from `a → 0` when the growth quantity has a positive limit.** -/
theorem hasNoHorizon_of_growth_nhds (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) (hz : Tendsto a (𝓝[>] 0) (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hgrow : Tendsto (fun t ↦ a t * Real.exp (flrwConformalTime a t 1)) (𝓝[>] 0) (𝓝 c)) : HasNoHorizon posLine a := fun s hs L ↦ by
  have hs : 0 < s := hs
  set K := Real.exp (L - flrwConformalTime a 1 s) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), a t < c / 2 / K := hz.eventually (gt_mem_nhds (by positivity))
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), c / 2 < a t * Real.exp (flrwConformalTime a t 1) := hgrow.eventually (lt_mem_nhds (half_lt_self hc))
  obtain ⟨t, h3, h4, h5⟩ := (h1.and (h2.and (Ioo_mem_nhdsGT hs))).exists
  refine ⟨t, h5.1, h5.2, ?_⟩
  have h6 : K < Real.exp (flrwConformalTime a t 1) := by
    have h7 : c / 2 < c / 2 / K * Real.exp (flrwConformalTime a t 1) := h4.trans (mul_lt_mul_of_pos_right h3 (Real.exp_pos _))
    rw [div_mul_eq_mul_div, lt_div_iff₀ hK0] at h7
    exact lt_of_mul_lt_mul_left h7 (by positivity)
  have h7 := flrwConformalTime_sub ordConnected_posLine ha ha0 (t₀ := t) h5.1 (s := 1) one_mem_posLine (t := s) hs
  linarith [Real.exp_lt_exp.1 h6]

/-! ### Two scale factors -/

section Two

variable (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) (hb : ContinuousOn b posLine) (hb0 : ∀ t ∈ posLine, 0 < b t)
  (hab : ∀ t ∈ posLine, |(b t)⁻¹ - (a t)⁻¹| ≤ 1)
include ha ha0 hb hb0 hab

/-- The conformal times differ by a function bounded by `1` on `]0, 1]`, with a limit at `0`. -/
theorem exists_limit_conformalTime_sub : (∀ t ∈ Ioc (0 : ℝ) 1, |flrwConformalTime b t 1 - flrwConformalTime a t 1| ≤ 1) ∧
    ∃ D : ℝ, Tendsto (fun t ↦ flrwConformalTime b t 1 - flrwConformalTime a t 1) (𝓝[>] 0) (𝓝 D) := by
  set f : ℝ → ℝ := fun t ↦ (b t)⁻¹ - (a t)⁻¹ with hf
  have hca : ContinuousOn (fun t ↦ (a t)⁻¹) (Ioi 0) := ha.inv₀ fun u hu ↦ (ha0 u hu).ne'
  have hcb : ContinuousOn (fun t ↦ (b t)⁻¹) (Ioi 0) := hb.inv₀ fun u hu ↦ (hb0 u hu).ne'
  have hfc : ContinuousOn f (Ioi 0) := hcb.sub hca
  have e : ∀ t ∈ Ioc (0 : ℝ) 1, flrwConformalTime b t 1 - flrwConformalTime a t 1 = ∫ u in t..1, f u := fun t ht ↦
    (intervalIntegral.integral_sub (continuousOn_inv_scale ordConnected_posLine hb hb0 (show t ∈ posLine from ht.1) one_mem_posLine).intervalIntegrable
      (continuousOn_inv_scale ordConnected_posLine ha ha0 (show t ∈ posLine from ht.1) one_mem_posLine).intervalIntegrable).symm
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [e t ht]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := 1) (f := f) (C := 1) fun u hu ↦ by
      rw [uIoc_of_le ht.2] at hu; exact hab u (ht.1.trans hu.1)
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.2 ht.2)] at h1
    linarith [ht.1]
  · have hint : IntegrableOn f (Icc 0 1) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrable_const _) ((hfc.mono fun u hu ↦ hu.1).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hab u hu.1
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) (f := f) (μ := volume) (by rwa [uIcc_of_le zero_le_one])
    rw [uIcc_of_le zero_le_one] at h1
    have h2 := (h1 0 (by simp)).mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT one_pos : Icc (0 : ℝ) 1 ∈ 𝓝[>] 0))
    simp only [intervalIntegral.integral_same] at h2
    refine ⟨(∫ u in (0 : ℝ)..1, f u) - 0, (tendsto_const_nhds.sub h2).congr' ?_⟩
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    rw [e t ht]
    have hI : IntervalIntegrable f volume 0 1 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hint
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hI.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2))
      (hI.mono_set (c := t) (d := 1) (by rw [uIcc_of_le zero_le_one, uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1.le))
    linarith

end Two

/-- **The smooth scale factor.** Let `a > 0` be continuous on `]0, ∞[`, without particle horizons, with `a/ρ → c > 0`. There is a smooth `b > 0`, without particle horizons, with `a/ρ_b → c' > 0` and `(a² - b²)/ρ_b⁴ → 0`,
`ρ_b = e^{-∫_t^1 dt'/b}`. -/
theorem exists_smooth_scale (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) (hH : HasNoHorizon posLine a) {c : ℝ} (hc : 0 < c)
    (hgrow : Tendsto (fun t ↦ a t * Real.exp (flrwConformalTime a t 1)) (𝓝[>] 0) (𝓝 c)) :
    ∃ b : ℝ → ℝ, ContDiffOn ℝ ∞ b posLine ∧ (∀ t ∈ posLine, 0 < b t) ∧ HasNoHorizon posLine b ∧ (∃ c' > 0, Tendsto (fun t ↦ a t / flrwRadius b 1 t) (𝓝[>] 0) (𝓝 c')) ∧
      Tendsto (fun t ↦ (a t ^ 2 - b t ^ 2) / flrwRadius b 1 t ^ 4) (𝓝[>] 0) (𝓝 0) := by
  have hρc : ContinuousOn (flrwRadius a 1) posLine := fun t ht ↦ (hasDerivAt_flrwRadius ordConnected_posLine ha ha0 one_mem_posLine ht).continuousAt.continuousWithinAt
  set ε : ℝ → ℝ := fun t ↦ min (a t / 2) (min (a t ^ 2 / 2) (t * flrwRadius a 1 t ^ 4 / (3 * a t))) with hε
  have hεc : ContinuousOn ε posLine := by
    have h1 : ContinuousOn (fun t ↦ t * flrwRadius a 1 t ^ 4 / (3 * a t)) posLine :=
      (continuousOn_id.mul (hρc.pow 4)).div (continuousOn_const.mul ha) fun t ht ↦ (mul_pos three_pos (ha0 t ht)).ne'
    exact continuous_min.comp_continuousOn ((ha.div_const 2).prodMk (continuous_min.comp_continuousOn (((ha.pow 2).div_const 2).prodMk h1)))
  have hε0 : ∀ t ∈ posLine, 0 < ε t := fun t ht ↦ by
    have h1 := ha0 t ht
    have h2 := flrwRadius_pos (a := a) (t₀ := 1) t
    have h3 : 0 < t := ht
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨b, hb, hbε⟩ := exists_smooth_near ha hεc hε0
  have k1 : ∀ t ∈ posLine, |b t - a t| < a t / 2 := fun t ht ↦ (hbε t ht).trans_le (min_le_left _ _)
  have k2 : ∀ t ∈ posLine, |b t - a t| < a t ^ 2 / 2 := fun t ht ↦ (hbε t ht).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have k3 : ∀ t ∈ posLine, |b t - a t| < t * flrwRadius a 1 t ^ 4 / (3 * a t) := fun t ht ↦ (hbε t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hb2 : ∀ t ∈ posLine, a t / 2 < b t ∧ b t < 2 * a t := fun t ht ↦ by
    have h1 := abs_lt.1 (k1 t ht); have h2 := ha0 t ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hb0 : ∀ t ∈ posLine, 0 < b t := fun t ht ↦ (half_pos (ha0 t ht)).trans (hb2 t ht).1
  have hab : ∀ t ∈ posLine, |(b t)⁻¹ - (a t)⁻¹| ≤ 1 := fun t ht ↦ by
    have h1 := ha0 t ht
    have h2 := hb0 t ht
    have h3 : (b t)⁻¹ - (a t)⁻¹ = (a t - b t) / (b t * a t) := by field_simp
    rw [h3, abs_div, abs_sub_comm, abs_of_pos (mul_pos h2 h1), div_le_one (mul_pos h2 h1)]
    nlinarith [k2 t ht, (hb2 t ht).1]
  obtain ⟨d1, D, d2⟩ := exists_limit_conformalTime_sub ha ha0 hb.continuousOn hb0 hab
  have hρ : ∀ t, flrwRadius a 1 t = flrwRadius b 1 t * Real.exp (flrwConformalTime b t 1 - flrwConformalTime a t 1) := fun t ↦ by
    rw [flrwRadius_eq_exp_neg, flrwRadius_eq_exp_neg, ← Real.exp_add]; congr 1; ring
  refine ⟨b, hb, hb0, fun s hs L ↦ ?_, ⟨c * Real.exp D, mul_pos hc (Real.exp_pos _), ?_⟩, ?_⟩
  · have hs : 0 < s := hs
    have hm : (0 : ℝ) < min s 1 := lt_min hs one_pos
    obtain ⟨t, ht, hts, h1⟩ := hH (min s 1) hm (L + 1 + |flrwConformalTime b 1 s| + |flrwConformalTime a (min s 1) 1|)
    have ht : 0 < t := ht
    have ht1 : t ≤ 1 := hts.le.trans (min_le_right _ _)
    refine ⟨t, ht, hts.trans_le (min_le_left _ _), ?_⟩
    have h2 := flrwConformalTime_sub ordConnected_posLine hb.continuousOn hb0 (t₀ := t) ht (s := 1) one_mem_posLine (t := s) hs
    have h3 := flrwConformalTime_sub ordConnected_posLine ha ha0 (t₀ := t) ht (s := min s 1) hm (t := 1) one_mem_posLine
    have h4 := abs_le.1 (d1 t ⟨ht, ht1⟩)
    linarith [h4.1, neg_abs_le (flrwConformalTime b 1 s), neg_abs_le (flrwConformalTime a (min s 1) 1)]
  · refine (hgrow.mul ((Real.continuous_exp.tendsto D).comp d2)).congr fun t ↦ ?_
    have := (flrwRadius_pos (a := b) (t₀ := 1) t).ne'
    have h5 := (Real.exp_pos (flrwConformalTime b t 1 - flrwConformalTime a t 1)).ne'
    rw [growth_eq, comp_apply, hρ t]
    field_simp
  · have h6 : Tendsto (fun t : ℝ ↦ t * Real.exp 1 ^ 4) (𝓝[>] 0) (𝓝 0) := by
      have := (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp 1 ^ 4).tendsto 0
      rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h6
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    have ht' : t ∈ posLine := ht.1
    have h1 := ha0 t ht'
    have h2 := hb0 t ht'
    have hr := flrwRadius_pos (a := b) (t₀ := 1) t
    have h3 : |a t ^ 2 - b t ^ 2| ≤ t * flrwRadius a 1 t ^ 4 := by
      have h4 := k3 t ht'
      rw [lt_div_iff₀ (by positivity)] at h4
      rw [show a t ^ 2 - b t ^ 2 = (a t - b t) * (a t + b t) by ring, abs_mul, abs_sub_comm, abs_of_pos (add_pos h1 h2)]
      nlinarith [abs_nonneg (b t - a t), (hb2 t ht').2]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hr 4), div_le_iff₀ (pow_pos hr 4)]
    refine h3.trans ?_
    have h4 : flrwRadius a 1 t ≤ flrwRadius b 1 t * Real.exp 1 := by
      rw [hρ t]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (d1 t ht)).2) hr.le
    calc t * flrwRadius a 1 t ^ 4 ≤ t * (flrwRadius b 1 t * Real.exp 1) ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (flrwRadius_pos t).le h4 4) ht.1.le
      _ = t * Real.exp 1 ^ 4 * flrwRadius b 1 t ^ 4 := by ring

end WarpedProduct

end Lorentz
