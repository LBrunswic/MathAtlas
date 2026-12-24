import Lorentz.FlrwExtendible.Cone

/-!
# The criterion for `K = -1`, and instances

Programme target T-loc-flrw-milne-extendible (`programme/roadmap.toml`; layer 3, model `flrw`), part 4. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`, a text extraction.

* **`flrwHyp_isPastCkInextendible_iff`**: `d ≥ 2`, `a > 0` of class C², `a → 0`, and `a(t) e^{∫_t^1 dt'/a} → L ∈ ]0, ∞]`. The spacetime is past `C⁰`-inextendible if and only if `L = ∞`. With Theorem 1.6
  (`Lorentz.FlrwHyperbolicInextendible`).
* `milneLike_not_isPastCkInextendible`: the extendible half in the setting of the paper, `d ≥ 1`.
* `quadratic_milneLike`: `a(t) = t + t²`, an example of the paper (`:220–222`): the limit is `1/2`.
* **`wavyScale_milneLike`**: `a(t) = t + (t²/2) sin(1/t)`: the limit is in `]0, ∞[` and `ȧ` does not tend to `1`: the first half of (1.7) is not needed.
* `double_growth_zero`: `a(t) = 2t`: the limit is `0`, which neither theorem covers. Whether this spacetime is past `C⁰`-extendible is not decided.

## Hypothesis checklist

| paper | here |
|---|---|
| `a` of class C², `a → 0` | ✓ |
| no particle horizons | ⚠ weakened: follows |

## SCOPE (disclosed)

* The criterion says nothing when `a(t) e^{∫_t^1 dt'/a}` has no limit, or the limit `0`.
* `IsPastCkInextendible` is taken here with extensions in the universe of the spacetime.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module Function Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace WarpedProduct

/-! ### The spacetimes of the paper -/

/-- **Milne-like spacetimes are past `C⁰`-extendible, in the setting of the paper** (`:203–215`), `d ≥ 1`: `a > 0` of class C², `a → 0`, `a(t) e^{∫_t^1 dt'/a} → c ∈ ]0, ∞[`. The other half of (1.7), `ȧ → 1`, is not asked. The type
and the time orientation are those of Theorem 1.6. -/
theorem milneLike_not_isPastCkInextendible {d : ℕ} (hd : 1 ≤ d) {a : ℝ → ℝ} (haC : ContDiffOn ℝ 2 a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) (hz : Tendsto a (𝓝[>] 0) (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hgrow : Tendsto (fun t ↦ a t * Real.exp (∫ s in t..1, (a s)⁻¹)) (𝓝[>] 0) (𝓝 c)) :
    ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := a) haC.continuousOn ha0) 2 0 :=
  flrwHyp_not_isPastCkInextendible (by rwa [finrank_euclideanSpace_fin]) haC.continuousOn ha0 (l := 2) haC
    ((hasNoHorizon_iff haC.continuousOn ha0).1 (hasNoHorizon_of_growth_nhds haC.continuousOn ha0 hz hc hgrow)) hc hgrow

/-- **The criterion**: `d ≥ 2`, `a > 0` of class C², `a → 0`, and `a(t) e^{∫_t^1 dt'/a}` has a limit `L ∈ ]0, ∞]` for `t → 0`. The spacetime `(]0, ∞[ × ℍ^d, -dt² + a(t)² g_{-1})` is past `C⁰`-inextendible if and only if `L = ∞`. -/
theorem flrwHyp_isPastCkInextendible_iff {d : ℕ} (hd : 2 ≤ d) {a : ℝ → ℝ} (haC : ContDiffOn ℝ 2 a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) (hz : Tendsto a (𝓝[>] 0) (𝓝 0)) {L : ℝ≥0∞} (hL : L ≠ 0)
    (hgrow : Tendsto (fun t ↦ ENNReal.ofReal (a t * Real.exp (∫ s in t..1, (a s)⁻¹))) (𝓝[>] 0) (𝓝 L)) :
    TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := a) haC.continuousOn ha0) 2 0 ↔ L = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have h1 := (ENNReal.tendsto_toReal hne).comp hgrow
    refine milneLike_not_isPastCkInextendible (by omega) haC ha0 hz (ENNReal.toReal_pos hL hne) (h1.congr' ?_) h
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ENNReal.toReal_ofReal (mul_pos (ha0 t ht) (Real.exp_pos _)).le
  · rw [h] at hgrow
    exact (sbierski_theorem_1_6_of_tendsto_zero hd haC ha0 hz (ENNReal.tendsto_ofReal_nhds_top.1 hgrow)).2.2.2

/-! ### Instances -/

/-- **`a(t) = t + t²`**, an example of the paper (`:220–222`, `ε = 1`): `a(t) e^{∫_t^1 dt'/a} = (1 + t)²/2 → 1/2`, so `]0, ∞[ × ℍ³` is past `C⁰`-extendible. -/
theorem quadratic_milneLike : Tendsto (fun t : ℝ ↦ (t + t ^ 2) * Real.exp (∫ s in t..1, (s + s ^ 2)⁻¹)) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    ∀ (ha : ContinuousOn (fun t : ℝ ↦ t + t ^ 2) (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < t + t ^ 2),
      ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwHyp (EuclideanSpace ℝ (Fin 3)) (a := fun t ↦ t + t ^ 2) ha ha0) 2 0 := by
  have h1 : ∀ t > 0, (t + t ^ 2) * Real.exp (∫ s in t..1, (s + s ^ 2)⁻¹) = (1 + t) ^ 2 / 2 := fun t ht ↦ by
    have hpos : ∀ u ∈ uIcc t 1, 0 < u := fun u hu ↦ (lt_min ht one_pos).trans_le hu.1
    have h2 : ∫ s in t..1, (s + s ^ 2)⁻¹ = (Real.log 1 - Real.log (1 + 1)) - (Real.log t - Real.log (1 + t)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.log s - Real.log (1 + s)) (fun s hs ↦ ?_) (ContinuousOn.intervalIntegrable ?_)
      · have h3 := hpos s hs
        refine ((Real.hasDerivAt_log h3.ne').sub (((hasDerivAt_id s).const_add 1).log (by simp only [id]; positivity))).congr_deriv ?_
        simp only [id]
        field_simp
        ring
      · exact (by fun_prop : Continuous fun s : ℝ ↦ s + s ^ 2).continuousOn.inv₀ fun s hs ↦ by have := hpos s hs; positivity
    rw [h2, Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log one_pos, Real.exp_log (by norm_num), Real.exp_log ht, Real.exp_log (by positivity)]
    field_simp
    ring
  have h2 : Tendsto (fun t : ℝ ↦ (t + t ^ 2) * Real.exp (∫ s in t..1, (s + s ^ 2)⁻¹)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have h3 := (by fun_prop : Continuous fun t : ℝ ↦ (1 + t) ^ 2 / 2).tendsto 0
    rw [show ((1 : ℝ) + 0) ^ 2 / 2 = 1 / 2 by norm_num] at h3
    refine (h3.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (h1 t ht).symm
  refine ⟨h2, fun _ ha0 ↦ ?_⟩
  have h3 := (by fun_prop : Continuous fun t : ℝ ↦ t + t ^ 2).tendsto 0
  rw [show (0 : ℝ) + 0 ^ 2 = 0 by norm_num] at h3
  exact milneLike_not_isPastCkInextendible (by norm_num) (a := fun t ↦ t + t ^ 2) (by fun_prop) ha0 (h3.mono_left nhdsWithin_le_nhds) (by norm_num) h2

/-- The scale factor `t + (t²/2) sin(1/t)`. -/
def wavyScale (t : ℝ) : ℝ := t + t ^ 2 / 2 * Real.sin t⁻¹

theorem wavyScale_bounds {t : ℝ} (ht : 0 < t) : t / 2 ≤ wavyScale t := by
  have h1 : |Real.sin t⁻¹| ≤ t⁻¹ := by simpa [abs_of_pos ht] using Real.abs_sin_le_abs (x := t⁻¹)
  have h2 : t * |Real.sin t⁻¹| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 ht.le; rwa [mul_inv_cancel₀ ht.ne'] at this
  have h3 := neg_abs_le (Real.sin t⁻¹)
  rw [wavyScale]
  nlinarith

/-- **`ȧ → 1` is not needed in the criterion of Galloway and Ling, as (1.7) quotes it** (the paper does not say that it is): `a(t) = t + (t²/2) sin(1/t)` is smooth and positive on `]0, ∞[`, tends to `0`, and `a(t) e^{∫_t^1 dt'/a}` has a limit in `]0, ∞[`; `ȧ` does not tend to `1`;
the spacetime `]0, ∞[ × ℍ³` is past `C⁰`-extendible. -/
theorem wavyScale_milneLike : ContDiffOn ℝ ∞ wavyScale (Ioi 0) ∧ (∀ t ∈ Ioi (0 : ℝ), 0 < wavyScale t) ∧ Tendsto wavyScale (𝓝[>] 0) (𝓝 0) ∧
    (∃ c > 0, Tendsto (fun t ↦ wavyScale t * Real.exp (∫ s in t..1, (wavyScale s)⁻¹)) (𝓝[>] 0) (𝓝 c)) ∧ ¬ Tendsto (deriv wavyScale) (𝓝[>] 0) (𝓝 1) ∧
    ∀ (ha : ContinuousOn wavyScale (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < wavyScale t),
      ¬ TimeOrientation.IsPastCkInextendible.{0, 0, 0, 0} (flrwHyp (EuclideanSpace ℝ (Fin 3)) (a := wavyScale) ha ha0) 2 0 := by
  have hs : ContDiffOn ℝ ∞ wavyScale (Ioi 0) := by
    have h1 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t⁻¹) (Ioi 0) := contDiffOn_id.inv fun t ht ↦ ne_of_gt ht
    exact contDiffOn_id.add (((contDiffOn_id.pow 2).div_const 2).mul (Real.contDiff_sin.comp_contDiffOn h1))
  have h0 : ∀ t ∈ Ioi (0 : ℝ), 0 < wavyScale t := fun t ht ↦ (half_pos ht).trans_le (wavyScale_bounds ht)
  have hq : Tendsto (fun t : ℝ ↦ t / 2 * Real.sin t⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (by fun_prop : Continuous fun t : ℝ ↦ |t|).tendsto 0
    rw [abs_zero] at h1
    refine squeeze_zero_norm (fun t ↦ ?_) (h1.mono_left nhdsWithin_le_nhds)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two]
    nlinarith [Real.abs_sin_le_one t⁻¹, abs_nonneg t, abs_nonneg (Real.sin t⁻¹)]
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hz : Tendsto wavyScale (𝓝[>] 0) (𝓝 0) := by
    have h1 := hid.mul (hq.const_add 1)
    rw [add_zero, zero_mul] at h1
    exact h1.congr fun t ↦ by rw [wavyScale]; ring
  have hab : ∀ t ∈ posLine, |(wavyScale t)⁻¹ - (id t)⁻¹| ≤ 1 := fun t ht ↦ by
    have ht : 0 < t := ht
    have h1 := wavyScale_bounds ht
    have h2 : 0 < wavyScale t := h0 t ht
    have h3 : (wavyScale t)⁻¹ - (id t)⁻¹ = -(t ^ 2 / 2 * Real.sin t⁻¹) / (wavyScale t * t) := by
      have : t ^ 2 / 2 * Real.sin t⁻¹ = wavyScale t - t := by rw [wavyScale]; ring
      rw [this]; simp only [id]; field_simp; ring
    rw [h3, abs_div, abs_neg, abs_of_pos (mul_pos h2 ht), div_le_one (mul_pos h2 ht), abs_mul, abs_of_pos (by positivity : 0 < t ^ 2 / 2)]
    nlinarith [Real.abs_sin_le_one t⁻¹, pow_pos ht 2]
  obtain ⟨-, D, hD⟩ := exists_limit_conformalTime_sub (a := id) (b := wavyScale) continuousOn_id (fun _ ht ↦ ht) hs.continuousOn h0 hab
  have hg : Tendsto (fun t ↦ wavyScale t * Real.exp (∫ s in t..1, (wavyScale s)⁻¹)) (𝓝[>] 0) (𝓝 (Real.exp D)) := by
    have h1 := (hq.const_add 1).mul ((Real.continuous_exp.tendsto D).comp hD)
    rw [add_zero, one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    have h2 := milne_growth.1 t ht
    simp only [id] at h2
    change (1 + t / 2 * Real.sin t⁻¹) * Real.exp (flrwConformalTime wavyScale t 1 - flrwConformalTime id t 1) = wavyScale t * Real.exp (flrwConformalTime wavyScale t 1)
    have h3 : wavyScale t = t * (1 + t / 2 * Real.sin t⁻¹) := by rw [wavyScale]; ring
    have h4 : Real.exp (flrwConformalTime id t 1) = t⁻¹ := eq_inv_of_mul_eq_one_right h2
    rw [Real.exp_sub, h4, h3]
    field_simp
  refine ⟨hs, h0, hz, ⟨_, Real.exp_pos D, hg⟩, fun h ↦ ?_, fun _ ha0 ↦ milneLike_not_isPastCkInextendible (by norm_num) (hs.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) ha0 hz (Real.exp_pos D) hg⟩
  -- at `t = 1/(2πn)` the derivative is `1/2`
  have hd : ∀ n : ℕ, deriv wavyScale (((n : ℝ) + 1) * (2 * Real.pi))⁻¹ = 1 / 2 := fun n ↦ by
    set t := (((n : ℝ) + 1) * (2 * Real.pi))⁻¹ with ht
    have h1 : 0 < t := by have := Real.pi_pos; positivity
    have h2 : t⁻¹ = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by rw [ht, inv_inv]; push_cast; ring
    have h3 := (hasDerivAt_id t).add (((hasDerivAt_pow 2 t).div_const 2).mul ((Real.hasDerivAt_sin t⁻¹).comp t (hasDerivAt_inv h1.ne')))
    have h4 : HasDerivAt wavyScale _ t := h3
    rw [h4.deriv]
    simp only [comp_apply]
    rw [show Real.sin t⁻¹ = 0 by rw [h2, show ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi], show Real.cos t⁻¹ = 1 by rw [h2, Real.cos_nat_mul_two_pi]]
    field_simp
    norm_num
  have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) * (2 * Real.pi))⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)), .of_forall fun n ↦ ?_⟩
    have := Real.pi_pos
    exact (by positivity : 0 < (((n : ℝ) + 1) * (2 * Real.pi))⁻¹)
  have h1 := h.comp ht
  have h2 : (deriv wavyScale ∘ fun n : ℕ ↦ (((n : ℝ) + 1) * (2 * Real.pi))⁻¹) = fun _ ↦ 1 / 2 := funext hd
  rw [h2] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this

/-- **The limit `0` occurs**, and neither theorem covers it: `a(t) = 2t` has no particle horizons, `a → 0`, and `a(t) e^{∫_t^1 dt'/a} = 2√t → 0`. The paper leaves open the scale factors for which this quantity « is bounded but does
not converge » (`:223–226`), and does not say that these are the only ones; this one converges, to a value that (1.7) excludes. -/
theorem double_growth_zero : ContDiffOn ℝ ∞ (fun t : ℝ ↦ 2 * t) (Ioi 0) ∧ Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝 0) ∧ NoParticleHorizons (fun t ↦ 2 * t) ∧
    Tendsto (fun t : ℝ ↦ 2 * t * Real.exp (∫ s in t..1, (2 * s)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : ∀ t ∈ posLine, 0 < 2 * t := fun t ht ↦ mul_pos two_pos ht
  have hc : ContinuousOn (fun t : ℝ ↦ 2 * t) posLine := by fun_prop
  have hI : ∀ {s t : ℝ}, 0 < s → 0 < t → flrwConformalTime (fun t ↦ 2 * t) s t = (Real.log t - Real.log s) / 2 := fun {s t} hs ht ↦ by
    simp only [flrwConformalTime, mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs ht, Real.log_div ht.ne' hs.ne']; ring
  refine ⟨by fun_prop, ?_, (hasNoHorizon_iff hc h0).1 fun s hs L ↦ ?_, ?_⟩
  · have h1 := (by fun_prop : Continuous fun t : ℝ ↦ 2 * t).tendsto 0
    rw [mul_zero] at h1; exact h1.mono_left nhdsWithin_le_nhds
  · have hs : 0 < s := hs
    refine ⟨s * Real.exp (-(2 * |L| + 1)), mul_pos hs (Real.exp_pos _), mul_lt_of_lt_one_right hs (by simpa using Real.exp_lt_exp.2 (show -(2 * |L| + 1) < 0 by linarith [abs_nonneg L])), ?_⟩
    rw [hI (mul_pos hs (Real.exp_pos _)) hs, Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith [le_abs_self L]
  · have h1 : Tendsto (fun t : ℝ ↦ 2 * √t) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (by fun_prop : Continuous fun t : ℝ ↦ 2 * √t).tendsto 0
      rw [Real.sqrt_zero, mul_zero] at h2; exact h2.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    have h2 : ∫ s in t..1, (2 * s)⁻¹ = -(Real.log t / 2) := by
      have := hI ht one_pos; rw [Real.log_one] at this; exact this.trans (by ring)
    have h3 : Real.exp (Real.log t / 2) = √t := by rw [Real.exp_half, Real.exp_log ht]
    have h4 := Real.sqrt_pos.2 ht
    have h5 := Real.sq_sqrt ht.le
    rw [h2, Real.exp_neg, h3, eq_mul_inv_iff_mul_eq₀ h4.ne']
    nlinarith

end WarpedProduct

end Lorentz
