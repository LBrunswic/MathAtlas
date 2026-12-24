import Lorentz.FlrwExtendible.Curve

/-!
# Changes of the time that lengthen timelike curves, when `∫^∞ a/√(1 + a²) dt = ∞`

Programme target T-loc-flrw-future-divergence (`programme/roadmap.toml`; layer 3, model `flrw`), part 1. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, `:226–236` of
`references/sbierski/text/sbierski2023c.txt`, a text extraction, where the condition is quoted from another paper; the proof here is not the paper's.

**`exists_delay`**: `a > 0` continuous on `]0, ∞[` with `∫^∞ a/√(1 + a²) dt = ∞`; `0 < t₀ < t₁` and `C`. For every large `t₂` there is a smooth `F` on `[t₁, t₂]` with `F(t₂) = t₂` and `F(t₁) > t₀`, such that for every fibre
`(t, q) ↦ (F(t), q)` keeps the light cones of `-dt² + a² h` and makes the timelike curves from `{t₁}` to `{t₂}` of length at least `C`.

The idea: start a little earlier, by `t₁ - t₀`, and spend the gain in conformal time at the best place. If the speed in the conformal time is `1 - u`, the cost is `∫ u/a dt` and the length at least `∫ √u dt`. With `m = a/√(1 + a²)`,
`u = l m²` costs at most `l ∫ m` and gives `√l ∫ m`; the cost is fixed, so `l` is of the order of `1/∫ m` and the length of the order of `√(∫ m)`.

`F` is smooth and `a` is not: `F` is defined by `∫ dt/B` at `F(t)` `= ∫ dt/A` at `t`, for two smooth functions, `A` a little smaller than `a` and `B = A/(1 - u)` (`exists_smooth_near`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `a > 0` of class C² | ⚠ weakened: continuous |
| the integral | ✓ in the form `∫_1^T → ∞` |

## SCOPE (disclosed)

* `G`, the function that bounds the length, is not related to a supremum.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module Function Filter MeasureTheory
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace WarpedProduct

variable {a : ℝ → ℝ}

/-- The function `x/√(1 + x²)`. -/
def satur (x : ℝ) : ℝ := x / √(1 + x ^ 2)

theorem contDiff_satur {n : ℕ∞ω} : ContDiff ℝ n satur :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ by positivity) fun x ↦ (Real.sqrt_pos.2 (by positivity)).ne'

theorem satur_pos {x : ℝ} (hx : 0 < x) : 0 < satur x := div_pos hx (Real.sqrt_pos.2 (by positivity))

theorem satur_lt_one {x : ℝ} (hx : 0 < x) : satur x < 1 := by
  rw [satur, div_lt_one (Real.sqrt_pos.2 (by positivity))]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- `m(x)² ≤ x m(x)`. -/
theorem satur_sq_le {x : ℝ} (hx : 0 < x) : satur x ^ 2 ≤ x * satur x := by
  have h1 : satur x ≤ x := div_le_self hx.le (Real.one_le_sqrt.2 (by nlinarith))
  rw [sq]; exact mul_le_mul_of_nonneg_right h1 (satur_pos hx).le

/-- `m(x)/2 ≤ m(y)` for `x/2 ≤ y`. -/
theorem half_satur_le {x y : ℝ} (hx : 0 < x) (h : x / 2 ≤ y) (hyx : y ≤ x) : satur x / 2 ≤ satur y := by
  have hy : 0 < y := (half_pos hx).trans_le h
  have h1 : √(1 + y ^ 2) ≤ √(1 + x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h2 := Real.sqrt_pos.2 (by positivity : 0 < 1 + y ^ 2)
  rw [satur, satur, div_div, mul_comm, ← div_div]
  exact div_le_div₀ hy.le h h2 h1

/-- The integral of a positive continuous function on `]0, ∞[` between two of its points. -/
theorem integrable_posLine {f : ℝ → ℝ} (hf : ContinuousOn f posLine) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : IntervalIntegrable f volume s t :=
  (hf.mono fun _ hu ↦ (lt_min hs ht).trans_le hu.1).intervalIntegrable

/-- **Delaying the time.** `a > 0` is continuous on `]0, ∞[` and `∫^∞ a/√(1 + a²) = ∞`. Let `0 < t₀ < t₁` and `C > 0`. For every `t₂` large enough there is a smooth change of time `F` on `[t₁, t₂]` with `F(t₂) = t₂`,
`t₀ < F(t₁)`, such that `(t, q) ↦ (F(t), q)` keeps the light cones of `-dt² + a² h`, whatever `h` is, and makes the timelike curves from `{t₁}` to `{t₂}` of length at least `C`: that is the function `G`. -/
theorem exists_delay (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) (hD : Tendsto (fun T ↦ ∫ t in (1 : ℝ)..T, a t / √(1 + a t ^ 2)) atTop atTop) {t₀ t₁ : ℝ} (h0 : 0 < t₀) (h01 : t₀ < t₁) (C : ℝ) :
    ∃ T : ℝ, ∀ t₂, T ≤ t₂ → t₁ < t₂ ∧ ∃ F F' G G' : ℝ → ℝ, F t₂ = t₂ ∧ t₀ < F t₁ ∧ C ≤ G t₂ - G t₁ ∧ ∀ t ∈ Icc t₁ t₂, 0 < F t ∧ ContDiffAt ℝ ∞ F t ∧ HasDerivAt F (F' t) t ∧ HasDerivAt G (G' t) t ∧
      0 < F' t ∧ 0 ≤ G' t ∧ a (F t) ≤ F' t * a t ∧ G' t ^ 2 * a t ^ 2 ≤ F' t ^ 2 * a t ^ 2 - a (F t) ^ 2 := by
  have h1 : 0 < t₁ := h0.trans h01
  have hhalf : ContinuousOn (fun t ↦ a t / 4) posLine := ha.div_const 4
  -- a smooth `α` with `a/2 ≤ α ≤ a`
  obtain ⟨α, hαs, hα⟩ := exists_smooth_near (a := fun t ↦ 3 / 4 * a t) (ε := fun t ↦ a t / 4) (continuousOn_const.mul ha) hhalf fun t ht ↦ by have := ha0 t ht; positivity
  have hα1 : ∀ t ∈ posLine, a t / 2 ≤ α t ∧ α t ≤ a t := fun t ht ↦ by have := abs_lt.1 (hα t ht); constructor <;> linarith [this.1, this.2]
  have hα0 : ∀ t ∈ posLine, 0 < α t := fun t ht ↦ (half_pos (ha0 t ht)).trans_le (hα1 t ht).1
  set m : ℝ → ℝ := fun t ↦ satur (α t) with hm
  have hms : ContDiffOn ℝ ∞ m posLine := contDiff_satur.comp_contDiffOn hαs
  have hm0 : ∀ t ∈ posLine, 0 < m t := fun t ht ↦ satur_pos (hα0 t ht)
  have hm1 : ∀ t ∈ posLine, m t < 1 := fun t ht ↦ satur_lt_one (hα0 t ht)
  -- the slack
  have hca : ContinuousOn (fun t ↦ (2 * a t)⁻¹) posLine := (continuousOn_const.mul ha).inv₀ fun t ht ↦ (mul_pos two_pos (ha0 t ht)).ne'
  set c := ∫ t in t₀..t₁, (2 * a t)⁻¹ with hc
  have hc0 : 0 < c := intervalIntegral.intervalIntegral_pos_of_pos_on (integrable_posLine hca h0 h1) (fun t ht ↦ inv_pos.2 (mul_pos two_pos (ha0 t (h0.trans ht.1)))) h01
  -- the integral of `m` tends to `∞`
  have hI : Tendsto (fun T ↦ ∫ t in t₁..T, m t) atTop atTop := by
    have k0 : ContinuousOn (fun t ↦ a t / √(1 + a t ^ 2)) posLine := (contDiff_satur (n := 0)).continuous.comp_continuousOn ha
    have k1 : Tendsto (fun T ↦ (∫ t in (1 : ℝ)..T, a t / √(1 + a t ^ 2)) - ∫ t in (1 : ℝ)..t₁, a t / √(1 + a t ^ 2)) atTop atTop := tendsto_atTop_add_const_right _ _ hD
    refine tendsto_atTop_mono' _ ?_ (k1.atTop_div_const two_pos)
    filter_upwards [eventually_ge_atTop t₁] with T hT
    rw [intervalIntegral.integral_interval_sub_left (integrable_posLine k0 one_pos (h1.trans_le hT)) (integrable_posLine k0 one_pos h1), ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on hT ((integrable_posLine k0 h1 (h1.trans_le hT)).div_const 2) (integrable_posLine hms.continuousOn h1 (h1.trans_le hT)) fun t ht ↦ ?_
    have ht' : t ∈ posLine := h1.trans_le ht.1
    exact half_satur_le (ha0 t ht') (hα1 t ht').1 (hα1 t ht').2
  obtain ⟨T, hT⟩ := (hI.eventually_ge_atTop (max (c / 2) (8 * C ^ 2 / c))).exists_forall_of_atTop
  refine ⟨max T (t₁ + 1), fun t₂ ht₂ ↦ ?_⟩
  have h12 : t₁ < t₂ := (lt_add_one t₁).trans_le ((le_max_right _ _).trans ht₂)
  have h2 : 0 < t₂ := h1.trans h12
  refine ⟨h12, ?_⟩
  set I := ∫ t in t₁..t₂, m t with hIdef
  have hI1 : c / 2 ≤ I := (le_max_left _ _).trans (hT t₂ ((le_max_left _ _).trans ht₂))
  have hI2 : 8 * C ^ 2 / c ≤ I := (le_max_right _ _).trans (hT t₂ ((le_max_left _ _).trans ht₂))
  have hI0 : 0 < I := (half_pos hc0).trans_le hI1
  -- the small parameter
  set l := c / (4 * I) with hl
  have hl0 : 0 < l := by positivity
  have hl2 : l ≤ 1 / 2 := by rw [hl, div_le_iff₀ (by positivity)]; linarith
  set u : ℝ → ℝ := fun t ↦ l * m t ^ 2 with hu
  have hus : ContDiffOn ℝ ∞ u posLine := contDiffOn_const.mul (hms.pow 2)
  have hu0 : ∀ t ∈ posLine, 0 < u t := fun t ht ↦ mul_pos hl0 (pow_pos (hm0 t ht) 2)
  have hu1 : ∀ t ∈ posLine, u t ≤ 1 / 2 := fun t ht ↦ by
    have := hm0 t ht; have := hm1 t ht
    have : m t ^ 2 ≤ 1 := by nlinarith
    simp only [hu]; nlinarith
  -- the two smooth scale factors
  obtain ⟨A, hAs, hA⟩ := exists_smooth_near (a := fun t ↦ a t * (1 - u t / 4)) (ε := fun t ↦ a t * (u t / 4)) (ha.mul (continuousOn_const.sub (hus.continuousOn.div_const 4))) (ha.mul (hus.continuousOn.div_const 4))
    fun t ht ↦ mul_pos (ha0 t ht) (by have := hu0 t ht; positivity)
  have hA1 : ∀ t ∈ posLine, a t * (1 - u t / 2) ≤ A t ∧ A t ≤ a t := fun t ht ↦ by have := abs_lt.1 (hA t ht); constructor <;> nlinarith [this.1, this.2]
  have hA0 : ∀ t ∈ posLine, 0 < A t := fun t ht ↦ (mul_pos (ha0 t ht) (by linarith [hu1 t ht])).trans_le (hA1 t ht).1
  set B : ℝ → ℝ := fun t ↦ A t / (1 - u t) with hB
  have hBs : ContDiffOn ℝ ∞ B posLine := hAs.div (contDiffOn_const.sub hus) fun t ht ↦ by have := hu1 t ht; linarith
  have hB0 : ∀ t ∈ posLine, 0 < B t := fun t ht ↦ div_pos (hA0 t ht) (by linarith [hu1 t ht])
  have hBinv : ∀ t ∈ posLine, (B t)⁻¹ = (A t)⁻¹ - u t / A t := fun t ht ↦ by simp only [hB]; rw [inv_div]; ring
  have hB2 : ∀ t ∈ posLine, B t ≤ 2 * a t := fun t ht ↦ by
    have k1 := hu1 t ht
    simp only [hB]; rw [div_le_iff₀ (by linarith)]
    nlinarith [(hA1 t ht).2, ha0 t ht]
  -- `a ≤ (1 - u/2) B`
  have haB : ∀ t ∈ posLine, a t ≤ (1 - u t / 2) * B t := fun t ht ↦ by
    have k1 := hu1 t ht
    have k2 := hu0 t ht
    simp only [hB]; rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    have k3 := mul_le_mul_of_nonneg_left (hA1 t ht).1 (show 0 ≤ 1 - u t / 2 by linarith)
    nlinarith [mul_nonneg (ha0 t ht).le (sq_nonneg (u t))]
  have hJ := ordConnected_posLine
  have hcA := hAs.continuousOn
  have hcB := hBs.continuousOn
  have iA : ContinuousOn (fun t ↦ (A t)⁻¹) posLine := hcA.inv₀ fun t ht ↦ (hA0 t ht).ne'
  have iB : ContinuousOn (fun t ↦ (B t)⁻¹) posLine := hcB.inv₀ fun t ht ↦ (hB0 t ht).ne'
  -- the slack is not used up
  have hslack : ∫ t in t₁..t₂, ((A t)⁻¹ - (B t)⁻¹) ≤ c / 2 := by
    have k1 : ∫ t in t₁..t₂, ((A t)⁻¹ - (B t)⁻¹) ≤ ∫ t in t₁..t₂, 2 * l * m t := by
      refine intervalIntegral.integral_mono_on h12.le (integrable_posLine (iA.sub iB) h1 h2) (integrable_posLine (continuousOn_const.mul hms.continuousOn) h1 h2) fun t ht ↦ ?_
      have ht' : t ∈ posLine := h1.trans_le ht.1
      rw [hBinv t ht', sub_sub_cancel, div_le_iff₀ (hA0 t ht')]
      have k2 := satur_sq_le (hα0 t ht')
      have k3 := (hA1 t ht').1
      have k4 := hu1 t ht'
      have k5 := (hα1 t ht').2
      have k6 := hm0 t ht'
      have k7 : α t ≤ 2 * A t := by nlinarith [ha0 t ht']
      have k8 : m t ^ 2 ≤ 2 * A t * m t := k2.trans (mul_le_mul_of_nonneg_right k7 k6.le)
      calc u t = l * m t ^ 2 := rfl
        _ ≤ l * (2 * A t * m t) := mul_le_mul_of_nonneg_left k8 hl0.le
        _ = 2 * l * m t * A t := by ring
    rw [intervalIntegral.integral_const_mul] at k1
    refine k1.trans (le_of_eq ?_)
    change 2 * l * I = c / 2
    rw [hl]; field_simp; ring
  have hτ : ∀ t ∈ Icc t₁ t₂, flrwConformalTime B t₂ t₀ < flrwConformalTime A t₂ t ∧ flrwConformalTime A t₂ t ≤ 0 := fun t ht ↦ by
    have ht' : t ∈ posLine := h1.trans_le ht.1
    have e0 : flrwConformalTime A t₂ t₂ = 0 := intervalIntegral.integral_same
    have k1 : ∀ x y, 0 < x → x ≤ y → flrwConformalTime A t₂ x ≤ flrwConformalTime A t₂ y := fun x y hx hxy ↦ by
      rcases hxy.eq_or_lt with rfl | hxy
      · exact le_rfl
      · have := flrwConformalTime_sub hJ hcA hA0 (t₀ := t₂) h2 (s := x) hx (t := y) (hx.trans hxy)
        linarith [flrwConformalTime_pos hJ hcA hA0 (show x ∈ posLine from hx) (show y ∈ posLine from hx.trans hxy) hxy]
    refine ⟨lt_of_lt_of_le ?_ (k1 t₁ t h1 ht.1), e0 ▸ k1 t t₂ ht' ht.2⟩
    have k2 : flrwConformalTime B t₂ t₀ = -(∫ t in t₀..t₁, (B t)⁻¹) - ∫ t in t₁..t₂, (B t)⁻¹ := by
      rw [flrwConformalTime, intervalIntegral.integral_symm, ← intervalIntegral.integral_add_adjacent_intervals (integrable_posLine iB h0 h1) (integrable_posLine iB h1 h2)]; ring
    have k3 : flrwConformalTime A t₂ t₁ = -∫ t in t₁..t₂, (A t)⁻¹ := by rw [flrwConformalTime, intervalIntegral.integral_symm]
    have k4 : c ≤ ∫ t in t₀..t₁, (B t)⁻¹ := intervalIntegral.integral_mono_on h01.le (integrable_posLine hca h0 h1) (integrable_posLine iB h0 h1) fun t ht ↦
      inv_anti₀ (hB0 t (h0.trans_le ht.1)) (hB2 t (h0.trans_le ht.1))
    rw [intervalIntegral.integral_sub (integrable_posLine iA h1 h2) (integrable_posLine iB h1 h2)] at hslack
    rw [k2, k3]; linarith
  -- the change of time
  let H := flrwRadiusHomeo hJ hcB hB0 (show t₂ ∈ posLine from h2)
  let F : ℝ → ℝ := fun t ↦ H.symm (flrwRadius A t₂ t)
  have hmem : ∀ t ∈ Icc t₁ t₂, flrwRadius A t₂ t ∈ H.target := fun t ht ↦ by
    have k1 := hτ t ht
    refine (ordConnected_radiusInterval (hJ := hJ) (ha := hcB) (ha0 := hB0) (h₀ := show t₂ ∈ posLine from h2)).out ⟨t₀, h0, rfl⟩ one_mem_radiusInterval ⟨Real.exp_le_exp.2 k1.1.le, ?_⟩
    exact Real.exp_le_one_iff.2 k1.2
  have hFpos : ∀ t ∈ Icc t₁ t₂, F t ∈ posLine := fun t ht ↦ H.map_target (hmem t ht)
  have hFρ : ∀ t ∈ Icc t₁ t₂, flrwRadius B t₂ (F t) = flrwRadius A t₂ t := fun t ht ↦ H.right_inv (hmem t ht)
  have hmonoB := flrwRadius_strictMonoOn hJ hcB hB0 (show t₂ ∈ posLine from h2)
  have hFt : ∀ t ∈ Icc t₁ t₂, HasDerivAt F (B (F t) / A t) t := fun t ht ↦ by
    have ht' : t ∈ posLine := h1.trans_le ht.1
    have k1 := hasDerivAt_flrwRadius hJ hcB hB0 (show t₂ ∈ posLine from h2) (hFpos t ht)
    have k0 : flrwRadius B t₂ (F t) * (B (F t))⁻¹ ≠ 0 := (mul_pos (flrwRadius_pos _) (inv_pos.2 (hB0 _ (hFpos t ht)))).ne'
    have k2 := (H.hasDerivAt_symm (hmem t ht) k0 k1).comp t (hasDerivAt_flrwRadius hJ hcA hA0 (show t₂ ∈ posLine from h2) ht')
    refine k2.congr_deriv ?_
    rw [hFρ t ht]
    have := (flrwRadius_pos (a := A) (t₀ := t₂) t).ne'
    have := (hB0 _ (hFpos t ht)).ne'
    field_simp
  have hFs : ∀ t ∈ Icc t₁ t₂, ContDiffAt ℝ ∞ F t := fun t ht ↦ by
    have ht' : t ∈ posLine := h1.trans_le ht.1
    have k0 : flrwRadius B t₂ (F t) * (B (F t))⁻¹ ≠ 0 := (mul_pos (flrwRadius_pos _) (inv_pos.2 (hB0 _ (hFpos t ht)))).ne'
    have k1 : ContDiffAt ℝ ∞ H.symm (flrwRadius A t₂ t) := H.contDiffAt_symm_deriv k0 (hmem t ht) (hasDerivAt_flrwRadius hJ hcB hB0 (show t₂ ∈ posLine from h2) (hFpos t ht))
      (((contDiffOn_flrwRadius hJ hcB hB0 (show t₂ ∈ posLine from h2) (m := ⊤) hBs).of_le le_self_add).contDiffAt (posLine.isOpen.mem_nhds (hFpos t ht)))
    exact k1.comp t (((contDiffOn_flrwRadius hJ hcA hA0 (show t₂ ∈ posLine from h2) (m := ⊤) hAs).of_le le_self_add).contDiffAt (posLine.isOpen.mem_nhds ht'))
  have i1 : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.2 h12.le
  have i2 : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.2 h12.le
  have e2 : F t₂ = t₂ := hmonoB.injOn (hFpos t₂ i2) h2 (by rw [hFρ t₂ i2, flrwRadius_self, flrwRadius_self])
  have e1 : t₀ < F t₁ := (hmonoB.lt_iff_lt (show t₀ ∈ posLine from h0) (hFpos t₁ i1)).1 (by rw [hFρ t₁ i1]; exact Real.exp_lt_exp.2 (hτ t₁ i1).1)
  have e3 : F t₁ ≤ t₁ := (hmonoB.le_iff_le (hFpos t₁ i1) (show t₁ ∈ posLine from h1)).1 (by
    rw [hFρ t₁ i1]
    refine Real.exp_le_exp.2 ?_
    rw [flrwConformalTime, flrwConformalTime, intervalIntegral.integral_symm, intervalIntegral.integral_symm t₁ t₂]
    refine neg_le_neg (intervalIntegral.integral_mono_on h12.le (integrable_posLine iB h1 h2) (integrable_posLine iA h1 h2) fun t ht ↦ ?_)
    have ht' : t ∈ posLine := h1.trans_le ht.1
    rw [hBinv t ht']; linarith [div_pos (hu0 t ht') (hA0 t ht')])
  -- the length
  set q := √(l / 2) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = l / 2 := Real.sq_sqrt (by positivity)
  let M : ℝ → ℝ := fun t ↦ ∫ s in t₂..t, q * m s
  have hMd : ∀ t ∈ posLine, HasDerivAt M (q * m t) t := fun t ht ↦ by
    have k1 : ContinuousOn (fun s ↦ q * m s) posLine := continuousOn_const.mul hms.continuousOn
    exact intervalIntegral.integral_hasDerivAt_right (integrable_posLine k1 h2 ht) (k1.stronglyMeasurableAtFilter posLine.isOpen t ht) (k1.continuousAt (posLine.isOpen.mem_nhds ht))
  refine ⟨F, fun t ↦ B (F t) / A t, fun t ↦ M (F t), fun t ↦ q * m (F t) * (B (F t) / A t), e2, e1, ?_, fun t ht ↦ ?_⟩
  · have k1 : M (F t₂) = 0 := by rw [e2]; exact intervalIntegral.integral_same
    have k2 : M (F t₁) ≤ -(q * I) := by
      have iM : ContinuousOn (fun s ↦ q * m s) posLine := continuousOn_const.mul hms.continuousOn
      change ∫ s in t₂..F t₁, q * m s ≤ _
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_add_adjacent_intervals (integrable_posLine iM (hFpos t₁ i1) h1) (integrable_posLine iM h1 h2), intervalIntegral.integral_const_mul _ (b := t₂)]
      have : 0 ≤ ∫ s in F t₁..t₁, q * m s := intervalIntegral.integral_nonneg e3 fun s hs ↦ mul_nonneg hq0 (hm0 s (lt_of_lt_of_le (hFpos t₁ i1) hs.1)).le
      linarith
    have k3 : C ≤ q * I := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hq0 hI0.le)
      rw [mul_pow, hq2, hl]
      rw [div_le_iff₀ hc0] at hI2
      have : c / (4 * I) / 2 * I ^ 2 = c * I / 8 := by field_simp; ring
      rw [this]; linarith
    change C ≤ M (F t₂) - M (F t₁)
    linarith
  · have ht' : t ∈ posLine := h1.trans_le ht.1
    have hF := hFpos t ht
    have k1 := hA0 t ht'
    have k2 := hB0 _ hF
    have k3 := (hA1 t ht').2
    have k4 := ha0 t ht'
    have k5 := haB _ hF
    have k6 := ha0 _ hF
    have k7 := hu0 _ hF
    have k8 := hu1 _ hF
    have k9 : B (F t) ≤ B (F t) / A t * a t := by rw [div_mul_eq_mul_div, le_div_iff₀ k1]; exact mul_le_mul_of_nonneg_left k3 k2.le
    refine ⟨hF, hFs t ht, hFt t ht, (hMd _ hF).comp t (hFt t ht), div_pos k2 k1, mul_nonneg (mul_nonneg hq0 (hm0 _ hF).le) (div_pos k2 k1).le, ?_, ?_⟩
    · nlinarith
    · set f := B (F t) / A t * a t with hf
      have e : (q * m (F t) * (B (F t) / A t)) ^ 2 * a t ^ 2 = u (F t) / 2 * f ^ 2 := by simp only [hu, hf]; rw [mul_pow, mul_pow, hq2]; ring
      have e' : (B (F t) / A t) ^ 2 * a t ^ 2 = f ^ 2 := by rw [hf, mul_pow]
      rw [e, e']
      have hf0 : 0 < f := k2.trans_le k9
      have k10 : a (F t) ≤ (1 - u (F t) / 2) * f := k5.trans (mul_le_mul_of_nonneg_left k9 (by linarith))
      have k11 := pow_le_pow_left₀ k6.le k10 2
      rw [mul_pow] at k11
      nlinarith [mul_nonneg (mul_nonneg k7.le (by linarith : 0 ≤ 1 - u (F t) / 2)) (sq_nonneg f)]

end WarpedProduct

end Lorentz
