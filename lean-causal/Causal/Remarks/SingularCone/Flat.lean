import Causal.Cone.Chart
import Causal.Remarks.SingularCone.Model

/-!
# The cones of the models are the cones of their flat charts

Target `T-loc-singular-cone-hull`. No label of ETT is certified; cited: `defi:causal_Ealpha`, `defi:causal_E0` — `ETT.tex:1336–1347`.

* `flatClosed`, `flatOpen`: the constant cones `|dx| ≤ dt` (without `0`), `|dx| < dt` of `E^{1,2}`.
* **`mem_modelCone_iff_flat`**: at a point `(t, z)`, `z ≠ 0`, of a model, a vector is in `modelCone` (`modelOpen`) if and only if the derivative of a flat
  chart of the model, read in the coordinates `(t, z)`, sends it to a future causal (timelike) vector of `E^{1,2}`. So the formulas of
  `SingularCone.Model` are those of the flat metric of the regular part.
* **`modelLocal`**: near a point off the line, `≤` and `≪` by the curves of these cones are the `≤` and `≪` of the model.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Complex
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Causal

namespace SingularCone

open SingularSmooth MassAModelsInstance

/-- The plane `ℝ²`. -/
local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- The causal vectors of `E^{1,2}`. -/
def flatClosed : Set (TangentBundle 𝓘(ℝ, Minkowski 2) (Minkowski 2)) := {p | (p.2 : Minkowski 2) ∈ slopeClosed E² 1}

/-- The timelike vectors of `E^{1,2}`. -/
def flatOpen : Set (TangentBundle 𝓘(ℝ, Minkowski 2) (Minkowski 2)) := {p | (p.2 : Minkowski 2) ∈ slopeOpen E² 1}

theorem mem_slopeClosed_one_iff {w : Minkowski 2} : w ∈ slopeClosed E² 1 ↔ Flat.IsFutureCausal w ∧ w ≠ 0 := by
  rw [Flat.isFutureCausal_iff_norm_le, slopeClosed, mem_setOf_eq, one_mul, and_comm]

theorem mem_slopeOpen_one_iff {w : Minkowski 2} : w ∈ slopeOpen E² 1 ↔ Flat.IsFutureTimelike w := by
  rw [Flat.FlowField.isFutureTimelike_iff, slopeOpen, mem_setOf_eq, one_mul]

/-- **The timelike vectors at `(t, z)`, `z ≠ 0`.** At `z = 0` the set is empty. -/
def modelOpen (o : Option {κ : ℝ // 0 < κ}) (z : ℂ) : Set V := {v | ‖coneForm o z v‖ < v.1 * ‖z‖}

/-! ### Derivatives of the modulus and of the argument -/

theorem hasDerivAt_arg_real {c : ℝ → ℂ} {w : ℂ} (hc : HasDerivAt c w 0) (h0 : c 0 ∈ slitPlane) :
    HasDerivAt (fun s ↦ arg (c s)) (w / c 0).im 0 := by
  have h1 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc.clog_real h0)
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (log_im _).symm)

theorem hasDerivAt_norm_real {c : ℝ → ℂ} {w : ℂ} (hc : HasDerivAt c w 0) (h0 : c 0 ≠ 0) :
    HasDerivAt (fun s ↦ ‖c s‖) (‖c 0‖ * (w / c 0).re) 0 := by
  have h1 : HasDerivAt (fun s ↦ c s / c 0) (w / c 0) 0 := hc.div_const _
  have h2 := h1.clog_real (by rw [div_self h0]; exact one_mem_slitPlane)
  rw [div_self h0, div_one] at h2
  have h3 := (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).exp.const_mul ‖c 0‖
  have h4 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖c s‖ = ‖c 0‖ * Real.exp ((reCLM ∘ fun s ↦ log (c s / c 0)) s) := by
    filter_upwards [hc.continuousAt.eventually_ne h0] with s hs
    simp only [Function.comp_apply, reCLM_apply, log_re]
    rw [Real.exp_log (norm_pos_iff.2 (div_ne_zero hs h0)), norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h0)]
  refine (h3.congr_of_eventuallyEq h4).congr_deriv ?_
  simp [div_self h0]

theorem hasDerivAt_line (p v : V) : HasDerivAt (fun s : ℝ ↦ p + s • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p

theorem hasDerivAt_snd_line (p v : V) : HasDerivAt (fun s : ℝ ↦ (p + s • v).2) v.2 0 :=
  (hasDerivAt_line p v).snd

theorem div_eq_conj (w : ℂ) {z : ℂ} : w / z = (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (w * conj z) := by
  rw [div_eq_mul_inv, inv_def, normSq_eq_norm_sq]; ring

theorem div_re_im (w z : ℂ) : (w / z).re = (w * conj z).re / ‖z‖ ^ 2 ∧ (w / z).im = (w * conj z).im / ‖z‖ ^ 2 := by
  rw [div_eq_conj, re_ofReal_mul, im_ofReal_mul]
  constructor <;> ring

/-! ### The derivative of a flat chart -/

/-- **On `E₀`**: the derivative at `y` of the sector chart at `y`. -/
theorem flat_e0 (y : V) (hy : y.2 ≠ 0) {L : V →L[ℝ] Minkowski 2} (hL : HasFDerivAt (E0.chartMap y) L y) (v : V) :
    (v ∈ modelCone none y.2 ↔ L v ∈ slopeClosed E² 1) ∧ (v ∈ modelOpen none y.2 ↔ L v ∈ slopeOpen E² 1) := by
  have hn : 0 < ‖y.2‖ := norm_pos_iff.2 hy
  set ρ := ‖y.2‖ with hρ
  set θ := arg y.2 with hθ
  set A := (v.2 / y.2).re with hA
  set B := (v.2 / y.2).im with hB
  -- the derivative along `v`
  have h1 : HasDerivAt (fun s : ℝ ↦ E0.chartMap y (y + s • v)) (L v) 0 := by
    have h0 : HasFDerivAt (E0.chartMap y) L (y + (0 : ℝ) • v) := by simpa using hL
    exact h0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line y v)
  have hr : HasDerivAt (fun s : ℝ ↦ ‖(y + s • v).2‖) (ρ * A) 0 := by
    have := hasDerivAt_norm_real (hasDerivAt_snd_line y v) (by simpa using hy)
    simpa using this
  have ha : HasDerivAt (fun s : ℝ ↦ θ + arg ((y + s • v).2 / y.2)) B 0 := by
    have := hasDerivAt_arg_real ((hasDerivAt_snd_line y v).div_const y.2) (by
      simp [div_self hy, one_mem_slitPlane])
    simpa [div_self hy] using this.const_add θ
  have ht : HasDerivAt (fun s : ℝ ↦ (y + s • v).1) v.1 0 := (hasDerivAt_line y v).fst
  set W : ℝ × ℝ × ℝ := (2 * v.1 + (ρ * A * θ ^ 2 + ρ * (2 * θ * B)) - ρ * A, ρ * A, -(ρ * A * θ + ρ * B)) with hW
  have h2 : HasDerivAt (fun s : ℝ ↦ E0.chartMap y (y + s • v)) (E0.nullToMink W) 0 := by
    have h3 : HasDerivAt (fun s : ℝ ↦ ((2 * (y + s • v).1 + ‖(y + s • v).2‖ * (θ + arg ((y + s • v).2 / y.2)) ^ 2 -
        ‖(y + s • v).2‖, ‖(y + s • v).2‖, -(‖(y + s • v).2‖ * (θ + arg ((y + s • v).2 / y.2)))) : ℝ × ℝ × ℝ)) W 0 := by
      refine (((ht.const_mul 2).add (hr.mul (ha.pow 2))).sub hr).prodMk (hr.prodMk (hr.mul ha).neg) |>.congr_deriv ?_
      simp [hW, div_self hy, hρ, hθ]
    exact (E0.nullToMink.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3)
  rw [h1.unique h2]
  -- the quadratic form
  obtain ⟨e1, e2⟩ := div_re_im v.2 y.2
  have hre : (v.2 * conj y.2).re / ‖y.2‖ = ρ * A := by rw [hA, e1, ← hρ]; field_simp
  have hsq : ‖v.2‖ ^ 2 = (ρ * A) ^ 2 + (ρ * B) ^ 2 := by
    have h5 := re_im_sq y.2 v.2
    rw [hA, hB, e1, e2, ← hρ]
    rw [← hρ] at h5
    field_simp
    linarith
  have hdet : W.2.2 ^ 2 - W.1 * W.2.1 = ‖v.2‖ ^ 2 - 2 * v.1 * (ρ * A) := by rw [hsq, hW]; ring
  have hv0 : v = 0 ↔ W = 0 := by
    constructor
    · intro h
      have hA0 : A = 0 := by simp [hA, h]
      have hB0 : B = 0 := by simp [hB, h]
      rw [hW, hA0, hB0, h]; simp
    · intro h
      have w1 : W.1 = 0 := by rw [h]; rfl
      have w2 : ρ * A = 0 := by have : W.2.1 = 0 := by rw [h]; rfl
                                exact this
      have w3 : W.2.2 = 0 := by rw [h]; rfl
      rw [hW] at w1 w3
      simp only [w2, zero_mul, zero_add, neg_eq_zero, sub_zero] at w1 w3
      have w4 : ‖v.2‖ ^ 2 = 0 := by rw [hsq, w2, w3]; ring
      refine Prod.ext ?_ (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 w4))
      change v.1 = 0
      have : ρ * (2 * θ * B) = 0 := by linear_combination (2 * θ) * w3
      linarith
  constructor
  · rw [mem_modelCone_e0_iff hy, hre, mem_slopeClosed_one_iff, ← E0.nullCone_iff_isFutureCausal, E0.NullCone, ne_eq, ne_eq,
      map_eq_zero_iff _ E0.nullToMink.injective, ← hv0]
    have hW2 : W.2.1 = ρ * A := rfl
    have hW1 : W.1 = 2 * v.1 + (ρ * A * θ ^ 2 + ρ * (2 * θ * B)) - ρ * A := rfl
    constructor
    · rintro ⟨h0, h3, h4⟩
      have h5 : W.2.2 ^ 2 ≤ W.1 * W.2.1 := by linarith
      have h6 : 0 ≤ ρ * A := by
        by_contra hneg
        push Not at hneg
        have h8 : ‖v.2‖ ^ 2 ≤ 0 := h4.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le)
        have h9 : (ρ * A) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (ρ * B)]
        nlinarith
      refine ⟨⟨?_, hW2 ▸ h6, h5⟩, h0⟩
      rcases h6.eq_or_lt with h7 | h7
      · have h8 : (ρ * B) ^ 2 ≤ 0 := by rw [hsq, ← h7] at h4; linarith
        have h9 : ρ * B = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h8 (sq_nonneg _))
        rw [hW1, ← h7]
        have : ρ * (2 * θ * B) = 0 := by linear_combination (2 * θ) * h9
        linarith
      · rw [hW2] at h5
        by_contra hneg
        push Not at hneg
        nlinarith [sq_nonneg W.2.2, mul_neg_of_neg_of_pos hneg h7]
    · rintro ⟨⟨h1, h2, h3⟩, h0⟩
      rw [hW2] at h2
      have h4 : ‖v.2‖ ^ 2 ≤ 2 * v.1 * (ρ * A) := by linarith
      refine ⟨h0, ?_, h4⟩
      rcases h2.eq_or_lt with h7 | h7
      · have h8 : (ρ * B) ^ 2 ≤ 0 := by rw [hsq, ← h7] at h4; linarith
        have h9 : ρ * B = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h8 (sq_nonneg _))
        rw [hW1, ← h7] at h1
        have : ρ * (2 * θ * B) = 0 := by linear_combination (2 * θ) * h9
        linarith
      · by_contra hneg
        push Not at hneg
        nlinarith [sq_nonneg ‖v.2‖, mul_neg_of_neg_of_pos hneg h7]
  · rw [mem_slopeOpen_one_iff, ← E0.nullConeLt_iff_isFutureTimelike, E0.NullConeLt]
    have hW2 : W.2.1 = ρ * A := rfl
    have hform : ‖coneForm none y.2 v‖ ^ 2 = ρ ^ 2 * (‖v.2‖ ^ 2 - 2 * v.1 * (ρ * A)) + (v.1 * ρ) ^ 2 := by
      rw [← hre]; exact norm_sq_coneForm_none hy
    have key : ‖coneForm none y.2 v‖ < v.1 * ρ ↔ 0 < v.1 ∧ ‖v.2‖ ^ 2 < 2 * v.1 * (ρ * A) := by
      constructor
      · intro h
        have h3 : 0 < v.1 := pos_of_mul_pos_left ((norm_nonneg _).trans_lt h) hn.le
        have h4 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
        rw [hform] at h4
        have : ρ ^ 2 * (‖v.2‖ ^ 2 - 2 * v.1 * (ρ * A)) < 0 := by linarith
        exact ⟨h3, by linarith [neg_of_mul_neg_right this (by positivity)]⟩
      · rintro ⟨h3, h4⟩
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [hform]
        have : ρ ^ 2 * (‖v.2‖ ^ 2 - 2 * v.1 * (ρ * A)) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
        linarith
    rw [modelOpen, mem_setOf_eq, ← hρ, key, hW2]
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨pos_of_mul_pos_right ((sq_nonneg _).trans_lt h4) (by linarith), by linarith⟩
    · rintro ⟨h3, h4⟩
      have h5 : ‖v.2‖ ^ 2 < 2 * v.1 * (ρ * A) := by linarith
      have h6 := pos_of_mul_pos_left ((sq_nonneg _).trans_lt h5) h3.le
      exact ⟨by linarith, h5⟩

/-- **On `E_κ`**: the derivative of a sector chart. -/
theorem flat_massive {κ : {κ : ℝ // 0 < κ}} (k : haveI : Fact (0 < κ.1) := ⟨κ.2⟩; EAlphaSector.Index κ.1) (y : V)
    (hyk : haveI : Fact (0 < κ.1) := ⟨κ.2⟩; (massiveCoord κ.1).symm y ∈ (EAlphaSector.chart k).source)
    (hy : y.2 ≠ 0) {L : V →L[ℝ] Minkowski 2}
    (hL : haveI : Fact (0 < κ.1) := ⟨κ.2⟩;
      HasFDerivAt (fun q ↦ EAlphaSector.chart k ((massiveCoord κ.1).symm q)) L y) (v : V) :
    (v ∈ modelCone (some κ) y.2 ↔ L v ∈ slopeClosed E² 1) ∧ (v ∈ modelOpen (some κ) y.2 ↔ L v ∈ slopeOpen E² 1) := by
  haveI : Fact (0 < κ.1) := ⟨κ.2⟩
  have hn : 0 < ‖y.2‖ := norm_pos_iff.2 hy
  have hκ := κ.2
  have hπ := Real.pi_pos
  set l := κ.1 / (2 * Real.pi) with hl
  have hl0 : 0 < l := by positivity
  set m := 2 * Real.pi / κ.1 with hm
  have hlm : l * m = 1 := by rw [hl, hm]; field_simp
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective k.1.θ
  rw [EAlphaSector.chart_source] at hyk
  -- the plane coordinate along the line
  set c : ℝ → ℂ := fun s ↦ (EAlphaSector.planeChart k).symm ((coneHomeo κ.1).symm (y + s • v).2) with hc
  have hchart : ∀ s : ℝ, EAlphaSector.chart k ((massiveCoord κ.1).symm (y + s • v)) =
      ((y + s • v).1, orthonormalBasisOneI.repr (c s)) := fun s ↦ rfl
  have h1 : HasDerivAt (fun s : ℝ ↦ EAlphaSector.chart k ((massiveCoord κ.1).symm (y + s • v))) (L v) 0 := by
    have h0 : HasFDerivAt (fun q ↦ EAlphaSector.chart k ((massiveCoord κ.1).symm q)) L (y + (0 : ℝ) • v) := by
      simpa using hL
    exact h0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line y v)
  have h11 : HasDerivAt (fun s : ℝ ↦ (y + s • v).1) (L v).1 0 := h1.fst
  have h12 : HasDerivAt (fun s : ℝ ↦ orthonormalBasisOneI.repr (c s)) (L v).2 0 := h1.snd
  have h13 : HasDerivAt (fun s : ℝ ↦ (y + s • v).1) v.1 0 := (hasDerivAt_line y v).fst
  have hfst : (L v).1 = v.1 := h11.unique h13
  set u := orthonormalBasisOneI.repr.symm (L v).2 with hu
  have hcd : HasDerivAt c u 0 := by
    have h2 := orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h12
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    exact (orthonormalBasisOneI.repr.symm_apply_apply (c s)).symm
  have hnu : ‖(L v).2‖ = ‖u‖ := (LinearIsometryEquiv.norm_map _ _).symm
  -- `z = |u| e^{i m (φ + arg u)}`
  have hy0 : (coneHomeo κ.1).symm (y + (0 : ℝ) • v).2 ∈ EAlphaSector.coneDisc k.1 := by
    rw [zero_smul, add_zero]; exact hyk.2
  have hline : Continuous fun s : ℝ ↦ (coneHomeo κ.1).symm (y + s • v).2 :=
    (coneHomeo κ.1).symm.continuous.comp (by fun_prop)
  have hz : ∀ᶠ s : ℝ in 𝓝 0, (y + s • v).2 = (‖c s‖ : ℂ) * cexp ((m * (φ + arg (c s)) : ℝ) * I) := by
    filter_upwards [hline.continuousAt.eventually_mem ((Metric.isOpen_ball).mem_nhds hy0)] with s hs
    have h3 := coneCoord_eq_of_mem k hφ hs
    rw [← coneHomeo_apply, Homeomorph.apply_symm_apply] at h3
    exact h3
  have hslit : c 0 ∈ slitPlane := planeCoord_mem_slitPlane k hy0
  have hc0 : c 0 ≠ 0 := slitPlane_ne_zero hslit
  set A := (u / c 0).re with hA
  set B := (u / c 0).im with hB
  have hnorm := hasDerivAt_norm_real hcd hc0
  have harg := hasDerivAt_arg_real hcd hslit
  rw [← hA] at hnorm; rw [← hB] at harg
  have hz0 := hz.self_of_nhds
  rw [zero_smul, add_zero] at hz0
  have hρ : ‖y.2‖ = ‖c 0‖ := by
    conv_lhs => rw [hz0]
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm]
  have hw : v.2 = y.2 * ((A : ℂ) + ((m * B : ℝ) : ℂ) * I) := by
    have h4 : HasDerivAt (fun s : ℝ ↦ (((m * (φ + arg (c s)) : ℝ) : ℂ) * I)) (((m * B : ℝ) : ℂ) * I) 0 :=
      (((harg.const_add φ).const_mul m).ofReal_comp).mul_const I
    have h5 := (hnorm.ofReal_comp.mul h4.cexp).congr_of_eventuallyEq hz
    have h6 := (hasDerivAt_snd_line y v).unique h5
    rw [h6]
    conv_rhs => rw [hz0]
    push_cast; ring
  have hdiv : v.2 / y.2 = (A : ℂ) + ((m * B : ℝ) : ℂ) * I := by rw [hw, mul_div_cancel_left₀ _ hy]
  have hAe : (v.2 * conj y.2).re = ‖y.2‖ ^ 2 * A := by
    have := (div_re_im v.2 y.2).1
    rw [hdiv] at this
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero] at this
    rw [this]; field_simp
  have hBe : l * (v.2 * conj y.2).im = ‖y.2‖ ^ 2 * B := by
    have := (div_re_im v.2 y.2).2
    rw [hdiv] at this
    simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add] at this
    have h7 : (v.2 * conj y.2).im = ‖y.2‖ ^ 2 * (m * B) := by rw [this]; field_simp
    rw [h7]; linear_combination (‖y.2‖ ^ 2 * B) * hlm
  have hform : ‖coneForm (some κ) y.2 v‖ = ‖(L v).2‖ * ‖y.2‖ := by
    have h8 : ‖u‖ ^ 2 = ‖y.2‖ ^ 2 * (A ^ 2 + B ^ 2) := by
      have h9 : u = c 0 * (u / c 0) := (mul_div_cancel₀ _ hc0).symm
      have h10 : ‖u / c 0‖ ^ 2 = A ^ 2 + B ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
      rw [h9, norm_mul, mul_pow, h10, hρ]
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    change ‖stretch l (v.2 * conj y.2)‖ ^ 2 = _
    rw [norm_sq_stretch, hBe, hAe, hnu, mul_pow ‖u‖, h8]; ring
  constructor
  · rw [mem_modelCone_iff_of_ne hy, hform, mul_le_mul_iff_left₀ hn, ← hfst, slopeClosed, mem_setOf_eq, one_mul]
    constructor
    · rintro ⟨h0, h2, h3⟩
      refine ⟨fun h ↦ h0 (Prod.ext (by rw [← hfst, h]; rfl) ?_), h3⟩
      have h4 : ‖coneForm (some κ) y.2 v‖ ≤ (0 : ℝ) := by rw [hform, h]; simp
      have h5 : v ∈ modelCone (some κ) y.2 ∨ v = 0 := by
        by_cases hv : v = 0
        · exact Or.inr hv
        · refine Or.inl ((mem_modelCone_iff_of_ne hy).2 ⟨hv, hfst ▸ h2, h4.trans ?_⟩)
          rw [← hfst]; exact mul_nonneg h2 hn.le
      rcases h5 with h5 | h5
      · have := fst_pos_of_mem_modelCone h5
        rw [← hfst, h] at this
        exact absurd this (lt_irrefl _)
      · rw [h5]
    · rintro ⟨h0, h3⟩
      exact ⟨fun h ↦ h0 (by rw [h, map_zero]), (norm_nonneg _).trans h3, h3⟩
  · rw [modelOpen, mem_setOf_eq, hform, mul_lt_mul_iff_left₀ hn, ← hfst, slopeOpen, mem_setOf_eq, one_mul]

/-! ### Every flat chart -/

/-- The flat chart `c` of the model `o`, read in the coordinates `(t, z)`. -/
def flatRead (o : Option {κ : ℝ // 0 < κ}) (c : OpenPartialHomeomorph (MassAModel o) (Minkowski 2)) :
    OpenPartialHomeomorph V (Minkowski 2) :=
  (modelCoord o).symm.toOpenPartialHomeomorph.trans c

variable {o : Option {κ : ℝ // 0 < κ}} {c : OpenPartialHomeomorph (MassAModel o) (Minkowski 2)}

theorem mem_flatRead_source {q : V} : q ∈ (flatRead o c).source ↔ (modelCoord o).symm q ∈ c.source := by
  simp [flatRead]

theorem flatRead_apply (q : V) : flatRead o c q = c ((modelCoord o).symm q) := rfl

/-- **A flat chart is `C¹` in `(t, z)`, with a `C¹` inverse.** -/
theorem isC1Chart_flatRead (hc : c ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o)) :
    IsC1Chart V (Minkowski 2) (flatRead o c) := by
  constructor
  · intro q hq
    have hq' := mem_flatRead_source.1 hq
    obtain ⟨-, Ψ, hΨ, hΨe⟩ := compatAt_model o hc hq'
    rw [Homeomorph.apply_symm_apply] at hΨ
    refine contMDiffAt_iff_contDiffAt.2 ((hΨ.of_le le_top).congr_of_eventuallyEq ?_)
    filter_upwards [(modelCoord o).symm.continuous.continuousAt.eventually hΨe] with r hr
    rw [flatRead_apply, hr, Homeomorph.apply_symm_apply]
  · intro m hm
    have hm' : m ∈ c.target := by simpa [flatRead] using hm
    obtain ⟨⟨Φ, hΦ, hΦe⟩, -⟩ := compatAt_model o hc (c.map_target hm')
    rw [c.right_inv hm'] at hΦ
    refine contMDiffAt_iff_contDiffAt.2 ((hΦ.of_le le_top).congr_of_eventuallyEq ?_)
    filter_upwards [(c.continuousAt_symm hm').eventually hΦe, c.open_target.mem_nhds hm'] with r hr hr'
    change modelCoord o (c.symm r) = Φ r
    rw [hr, c.right_inv hr']

/-- The timelike vectors under a Lorentz transformation. -/
theorem linear_flat_iff (g : Flat.isom 2) (w : Minkowski 2) :
    ((g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).linear w ∈ slopeClosed E² 1 ↔ w ∈ slopeClosed E² 1) ∧
      ((g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).linear w ∈ slopeOpen E² 1 ↔ w ∈ slopeOpen E² 1) := by
  constructor
  · rw [mem_slopeClosed_one_iff, mem_slopeClosed_one_iff]
    exact and_congr (Flat.lorentz.isFutureCausal_apply_iff g.2) (not_congr (by simp))
  · rw [mem_slopeOpen_one_iff, mem_slopeOpen_one_iff]
    refine ⟨fun h ↦ ?_, Flat.lorentz.isFutureTimelike_apply g.2⟩
    have := Flat.lorentz.isFutureTimelike_apply ((Flat.lorentz 2).inv_mem g.2) h
    simpa using this

set_option synthInstance.maxHeartbeats 200000 in
/-- The derivative of `g • e`. -/
theorem hasFDerivAt_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {e : G → Minkowski 2} {L : G →L[ℝ] Minkowski 2}
    {q : G} (h : HasFDerivAt e L q) (g : Flat.isom 2) : ∃ L' : G →L[ℝ] Minkowski 2,
      HasFDerivAt (fun r ↦ g • e r) L' q ∧ ∀ w, L' w = (g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).linear (L w) := by
  set f : Minkowski 2 →ᵃ[ℝ] Minkowski 2 := (g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).toAffineMap with hf
  have h1 : (fun r : G => g • e r) = fun r => LinearMap.toContinuousLinearMap f.linear (e r) + f 0 :=
    funext fun r => congrFun f.decomp (e r)
  refine ⟨(LinearMap.toContinuousLinearMap f.linear).comp L, ?_, fun _ ↦ rfl⟩
  rw [h1]
  exact ((LinearMap.toContinuousLinearMap f.linear).hasFDerivAt.comp q h).add_const _

/-- **The cones of the model are those of its flat charts**, at every point off the line. -/
theorem mem_modelCone_iff_flat (hc : c ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o)) {q : V}
    (hq : (modelCoord o).symm q ∈ c.source) (hq0 : q.2 ≠ 0) {L : V →L[ℝ] Minkowski 2}
    (hL : HasFDerivAt (flatRead o c) L q) (v : V) :
    (v ∈ modelCone o q.2 ↔ L v ∈ slopeClosed E² 1) ∧ (v ∈ modelOpen o q.2 ↔ L v ∈ slopeOpen E² 1) := by
  -- one chart at `q` with the property
  obtain ⟨c', hc', hq', L', hL', h'⟩ : ∃ c' ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o),
      (modelCoord o).symm q ∈ c'.source ∧ ∃ L' : V →L[ℝ] Minkowski 2, HasFDerivAt (flatRead o c') L' q ∧ ∀ v : V,
        (v ∈ modelCone o q.2 ↔ L' v ∈ slopeClosed E² 1) ∧ (v ∈ modelOpen o q.2 ↔ L' v ∈ slopeOpen E² 1) := by
    have hd : ∀ c' ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o), (modelCoord o).symm q ∈ c'.source →
        HasFDerivAt (flatRead o c') (fderiv ℝ (flatRead o c') q) q := fun c' hc' hq' ↦
      ((contMDiffAt_iff_contDiffAt.1 ((isC1Chart_flatRead hc').contMDiffAt q
        (mem_flatRead_source.2 hq'))).differentiableAt one_ne_zero).hasFDerivAt
    rcases o with _ | κ
    · have hm := E0GX.sectorAtlas_subset_aeAtlas (E0GX.sectorChart_mem_sectorAtlas (y := q) hq0)
      have hs : (modelCoord none).symm q ∈ (E0.sectorChart q hq0).source := E0.mem_sector_self hq0
      exact ⟨_, hm, hs, _, hd _ hm hs, fun v ↦ flat_e0 q hq0 (hd _ hm hs) v⟩
    · haveI : Fact (0 < κ.1) := ⟨κ.2⟩
      have hr : (massiveCoord κ.1).symm q ∈ regPart κ.1 := fun h ↦ hq0 (by
        have := massiveCoord_snd_eq_zero.2 h
        rwa [Homeomorph.apply_symm_apply] at this)
      obtain ⟨k, hk⟩ := EAlphaSector.exists_mem_chart_source hr
      have hm := EAlphaGX.sectorAtlas_subset_aeAtlas (EAlphaGX.chart_mem_sectorAtlas k)
      exact ⟨_, hm, hk, _, hd _ hm hk, fun v ↦ flat_massive k q hk hq0 (hd _ hm hk) v⟩
  -- the charts differ by an isometry
  obtain ⟨g, hg⟩ := (isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o)).1.1.eventually_smul_eq hc' hc hq' hq
  obtain ⟨L₁, hL₁, hv⟩ := hasFDerivAt_smul hL' g
  have hLe : L = L₁ := hL.unique (hL₁.congr_of_eventuallyEq
    ((modelCoord o).symm.continuous.continuousAt.eventually hg))
  rw [hLe, hv]
  exact ⟨(h' v).1.trans (linear_flat_iff g _).1.symm, (h' v).2.trans (linear_flat_iff g _).2.symm⟩

variable (o) in
/-- The timelike vectors over the regular part. -/
def modelTimeVec : Set (TangentBundle 𝓘(ℝ, V) V) := {p | (p.2 : V) ∈ modelOpen o (p.1 : V).2}

theorem matches_flatRead (hc : c ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o)) (hs : ∀ q ∈ (flatRead o c).source, q.2 ≠ 0) :
    Matches (flatRead o c) (modelField o).carrier flatClosed ∧ Matches (flatRead o c) (modelTimeVec o) flatOpen := by
  have key : ∀ p : TangentBundle 𝓘(ℝ, V) V, p.1 ∈ (flatRead o c).source → _ := fun p hp ↦
    mem_modelCone_iff_flat hc (mem_flatRead_source.1 hp) (hs _ hp)
      ((contMDiffAt_iff_contDiffAt.1 ((isC1Chart_flatRead hc).contMDiffAt p.1 hp)).differentiableAt one_ne_zero).hasFDerivAt p.2
  have hfd : ∀ p : TangentBundle 𝓘(ℝ, V) V, ((tangentMap 𝓘(ℝ, V) 𝓘(ℝ, Minkowski 2) (flatRead o c) p).2 : Minkowski 2) =
      fderiv ℝ (flatRead o c) (p.1 : V) (p.2 : V) := fun p ↦ by
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Minkowski 2) (flatRead o c) p.1 p.2 = _
    rw [mfderiv_eq_fderiv]
    rfl
  constructor
  · intro p hp
    have h := (key p hp).1
    rw [← hfd] at h
    exact h
  · intro p hp
    have h := (key p hp).2
    rw [← hfd] at h
    exact h

/-! ### The relations near a regular point -/

variable (o) in
/-- **The causality of the model `o` in `(t, z)`** (`defi:causal_Ealpha`, `defi:causal_E0`). -/
def modelCausality : Causality V := (massAModelCausality o).transport (modelCoord o)

theorem flatClosed_withZero : flatClosed ∪ zeroVec (Minkowski 2) (Minkowski 2) = (slopePair E² 1 1 one_pos le_rfl).causal.withZero :=
  rfl

/-- **Off the singular line the curves of the cones give the causality of the model**, on every small open set. -/
theorem modelLocal {p : V} (hp : p.2 ≠ 0) : ∃ W : Opens V, p ∈ W ∧ (∀ q ∈ W, q.2 ≠ 0) ∧ ∀ U ≤ W, ∀ x y : V,
    (ConeLe (modelField o).withZero (U : Set V) x y ↔ (modelCausality o).le U x y) ∧
      (ConeLt (modelTimeVec o) (U : Set V) x y ↔ (modelCausality o).lt U x y) := by
  -- a flat chart at `p` with regular source
  obtain ⟨c, hc, hpc, hiso⟩ : ∃ c ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o), (modelCoord o).symm p ∈ c.source ∧
      ChartIso (massAModelCausality o) (minkowski 2) c := by
    rcases o with _ | κ
    · exact ⟨_, E0GX.sectorAtlas_subset_aeAtlas (E0GX.sectorChart_mem_sectorAtlas (y := p) hp), E0.mem_sector_self hp,
        E0.chartIso_sectorChart hp⟩
    · haveI : Fact (0 < κ.1) := ⟨κ.2⟩
      have hr : (massiveCoord κ.1).symm p ∈ regPart κ.1 := fun h ↦ hp (by
        have := massiveCoord_snd_eq_zero.2 h
        rwa [Homeomorph.apply_symm_apply] at this)
      obtain ⟨k, hk⟩ := EAlphaSector.exists_mem_chart_source hr
      exact ⟨_, EAlphaGX.sectorAtlas_subset_aeAtlas (EAlphaGX.chart_mem_sectorAtlas k), hk, EAlphaSector.chartIso_chart k⟩
  -- restrict it to `z ≠ 0`
  have hopen : IsOpen {x : MassAModel o | (modelCoord o x).2 ≠ 0} :=
    isOpen_ne_fun (continuous_snd.comp (modelCoord o).continuous) continuous_const
  set c' := c.restrOpen _ hopen with hc'
  have hcA : c' ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o) :=
    (isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o)).restrOpen_mem hc hopen
  have hsrc : ∀ q : V, q ∈ (flatRead o c').source ↔ (modelCoord o).symm q ∈ c.source ∧ q.2 ≠ 0 := by
    intro q
    rw [mem_flatRead_source, hc', OpenPartialHomeomorph.restrOpen_source]
    simp
  obtain ⟨m1, m2⟩ := matches_flatRead hcA fun q hq ↦ ((hsrc q).1 hq).2
  have hC1 := isC1Chart_flatRead hcA
  refine ⟨⟨(flatRead o c').source, (flatRead o c').open_source⟩, (hsrc p).2 ⟨hpc, hp⟩, fun q hq ↦ ((hsrc q).1 hq).2,
    fun U hU x y ↦ ?_⟩
  have hU' : (U : Set V) ⊆ (flatRead o c').source := hU
  -- the image of `U`
  let U₀ : Opens (MassAModel o) := (modelCoord o).symm.opensCongr U
  have hU₀ : ∀ q : V, (modelCoord o).symm q ∈ U₀ ↔ q ∈ U := fun q ↦ mem_opensCongr (modelCoord o).symm
  have hU₀c : U₀ ≤ chartSource c := fun a ha ↦ by
    have h1 := (hU₀ (modelCoord o a)).1 (by rwa [Homeomorph.symm_apply_apply])
    have h2 := ((hsrc _).1 (hU' h1)).1
    rwa [Homeomorph.symm_apply_apply] at h2
  have himg : (chartImage c U₀ : Set (Minkowski 2)) = flatRead o c' '' U := by
    ext m
    constructor
    · rintro ⟨a, ⟨-, ha⟩, rfl⟩
      refine ⟨modelCoord o a, (hU₀ _).1 (by rwa [Homeomorph.symm_apply_apply]), ?_⟩
      change c ((modelCoord o).symm (modelCoord o a)) = c a
      rw [Homeomorph.symm_apply_apply]
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(modelCoord o).symm q, ⟨((hsrc _).1 (hU' hq)).1, (hU₀ q).2 hq⟩, rfl⟩
  have hmink := slopePair_one_one_causality 2
  have hle : ∀ a b : Minkowski 2, (minkowski 2).le (chartImage c U₀) a b ↔
      ConeLe (flatClosed ∪ zeroVec (Minkowski 2) (Minkowski 2)) (flatRead o c' '' U) a b := fun a b ↦ by
    rw [← hmink, ← himg]; rfl
  have hlt : ∀ a b : Minkowski 2, (minkowski 2).lt (chartImage c U₀) a b ↔ ConeLt flatOpen (flatRead o c' '' U) a b :=
    fun a b ↦ by rw [← hmink, ← himg]; rfl
  constructor
  · constructor
    · intro h
      have hx := h.mem_left
      have hy := h.mem_right
      exact (hiso U₀ hU₀c _ ((hU₀ x).2 hx) _ ((hU₀ y).2 hy)).1.2 ((hle _ _).2
        ((coneLe_iff_of_matches hC1 (m1.withZero hC1) hU' hx hy).1 h))
    · intro h
      have hx := (modelCausality o).le_mem_left h
      have hy := (modelCausality o).le_mem_right h
      exact (coneLe_iff_of_matches hC1 (m1.withZero hC1) hU' hx hy).2 ((hle _ _).1
        ((hiso U₀ hU₀c _ ((hU₀ x).2 hx) _ ((hU₀ y).2 hy)).1.1 h))
  · constructor
    · intro h
      have hx := h.mem_left
      have hy := h.mem_right
      exact (hiso U₀ hU₀c _ ((hU₀ x).2 hx) _ ((hU₀ y).2 hy)).2.2 ((hlt _ _).2
        ((coneLt_iff_of_matches hC1 m2 hU' hx hy).1 h))
    · intro h
      have hx := (modelCausality o).lt_mem_left h
      have hy := (modelCausality o).lt_mem_right h
      exact (coneLt_iff_of_matches hC1 m2 hU' hx hy).2 ((hlt _ _).1
        ((hiso U₀ hU₀c _ ((hU₀ x).2 hx) _ ((hU₀ y).2 hy)).2.1 h))

end SingularCone

end Causal
