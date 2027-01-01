import Lorentz.QuasilinearCones.Metric
import Lorentz.QuasilinearEquation.Examples
import Lorentz.TimelikeLines.Instance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Instances: metrics which are not constant, and two solutions which are not equal

Target `T-lor-metric-own-causality` (`programme/roadmap.toml`, DEC-387). **No label is marked**: no label of `ETT.tex`. The space is `ℝ × X`, `X` Euclidean of finite dimension, and `m`
is the Minkowski form `-dt² + |dx|²`.

1. **Plane waves**, `waveMetric a b H = m + H(t + ⟨a, x⟩) ⟨b, dx⟩²`, with `|a| = 1`, `a ⟂ b`, `H ≥ 0`. They are solutions of `∑ g^{αβ} ∂_α ∂_β g_{μν} = 0`, because `t + ⟨a, x⟩` is null for
   `g` (`waveMetric_isSolution`), and their light cones dominate the equation (`waveMetric_dominates`).
   * **`waveMetric_pair`**: on the whole space, `m` and a plane wave are two solutions, equal near the points with `t + ⟨a, x⟩ < 0` and near no other point, and the light cones
     of each dominate the equation there.
2. **An equation with a right side, on an open set**: on `{t > 0}`, `(2/t) m` is a solution of `∑ g^{αβ} ∂_α ∂_β g_{μν} = ∂_t g_{μν}` (`conformal_isSolution`), and its light cones dominate the
   equation (**`conformal_dominates`**). The constant metric `m` is another solution (`const_isSolution`).
3. **The scalar equation**: `u = t` for `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²` (`exU_dominates`), on the band `{r < t < s}`.
4. **The statement of the text** (`dominates_of_contDiffOn_values`), for `G(z) = (-dt² + (1 + z²) |dx|²)⁻¹` and `u = t`, on any open set (`exU_dominates_values`).

## Hypothesis checklist

| the theorem | here |
|---|---|
| `metric_dominates` (1) | `O` the whole space, `F = 0`, `k = ∞`; the data are `|a| = 1`, `b ≠ 0`, `a ⟂ b` |
| `metric_dominates` (2) | `O = {t > 0}`, `F(x, g, ∂g) = ∂_t g` |
| `Quasilinear.dominates` (3) | `g(u, du)` of class `C^∞`, `F = 0`, `u = t` on a band |
| `dominates_of_contDiffOn_values` (4) | values in `ℝ`, `G(z) = (-dt² + (1 + z²) |dx|²)⁻¹`, `F = 0` |

## SCOPE (disclosed)

* `waveMetric_pair` needs `dim X ≥ 2`: `a` and `b` are orthogonal and not zero. In dimension 1+1 it says nothing.
* The metrics of 1 and 2 are solutions of these equations. They are not claimed to be solutions of Einstein's equation.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module WaveUniqueness
open scoped Manifold ContDiff
open Lorentz.Quasilinear (band bandTime exG exU contDiff_exG fderiv_fderiv_exU isLorentzForm_stretchForm phase phase_apply stretchForm stretchForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.WaveSystem

universe u v

/-! ### Functions of one linear form -/

section Phase

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- `∑ G^{αβ} ℓ_α ℓ_β z = ℓ(G ℓ) z`. -/
theorem contract_rankOne [FiniteDimensional ℝ V] (G : (V →L[ℝ] ℝ) →L[ℝ] V) (ℓ : V →L[ℝ] ℝ) (z : Z) :
    contract G (ℓ.smulRight (ℓ.smulRight z)) = ℓ (G ℓ) • z := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun l ↦ ?_
  have h1 : G ∘L (ContinuousLinearMap.compL ℝ V Z ℝ l ∘L ℓ.smulRight (ℓ.smulRight z)) = ℓ.smulRight (l z • G ℓ) := by
    ext v
    have h2 : (ContinuousLinearMap.compL ℝ V Z ℝ l ∘L ℓ.smulRight (ℓ.smulRight z)) v = (ℓ v * l z) • ℓ := by
      ext w
      change l (ℓ v • ℓ w • z) = ℓ v * l z * ℓ w
      rw [map_smul, map_smul]; simp only [smul_eq_mul]; ring
    rw [ContinuousLinearMap.comp_apply, h2, map_smul, ContinuousLinearMap.smulRight_apply, mul_smul]
  rw [apply_contract, h1, traceL_smulRight, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The derivatives of `z₀ + H(ℓ(x)) z`. -/
theorem fderiv_phase {ℓ : V →L[ℝ] ℝ} {H H' : ℝ → ℝ} {r : ℝ} {x : V} (h1 : ∀ᶠ s in 𝓝 (ℓ x), HasDerivAt H (H' s) s) (h2 : HasDerivAt H' r (ℓ x)) (z₀ z : Z) :
    fderiv ℝ (fun y ↦ z₀ + H (ℓ y) • z) x = ℓ.smulRight (H' (ℓ x) • z) ∧
      fderiv ℝ (fderiv ℝ fun y ↦ z₀ + H (ℓ y) • z) x = ℓ.smulRight (ℓ.smulRight (r • z)) := by
  have key : ∀ y, HasDerivAt H (H' (ℓ y)) (ℓ y) → fderiv ℝ (fun y ↦ z₀ + H (ℓ y) • z) y = H' (ℓ y) • ℓ.smulRight z := fun y hy ↦ by
    refine (((hy.comp_hasFDerivAt y ℓ.hasFDerivAt).smul_const z).const_add z₀).fderiv.trans ?_
    ext v
    simp [mul_smul]
  have e : ∀ c : ℝ, c • ℓ.smulRight z = ℓ.smulRight (c • z) := fun c ↦ by ext v; exact smul_comm _ _ _
  refine ⟨(key x h1.self_of_nhds).trans (e _), ?_⟩
  have h3 : fderiv ℝ (fun y ↦ z₀ + H (ℓ y) • z) =ᶠ[𝓝 x] fun y ↦ H' (ℓ y) • ℓ.smulRight z :=
    (ℓ.continuous.continuousAt.eventually h1).mono key
  rw [h3.fderiv_eq]
  refine ((h2.comp_hasFDerivAt x ℓ.hasFDerivAt).smul_const (ℓ.smulRight z)).fderiv.trans ?_
  ext v w
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_smul, smul_eq_mul]
  congr 1; ring

end Phase

variable (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-! ### Plane waves -/

/-- `m`, as a value of the unknown. -/
def minkForm : symForms (ℝ × X) := ⟨minkowskiForm X, (Quasilinear.waveG_isLorentzForm X 0 0).symm⟩

variable {X}

/-- `⟨b, dx⟩²`, as a value of the unknown. -/
def squareForm (b : X) : symForms (ℝ × X) :=
  ⟨(innerForm X b ∘L .snd ℝ ℝ X).smulRight (innerForm X b ∘L .snd ℝ ℝ X), fun _ _ ↦ mul_comm _ _⟩

theorem squareForm_apply (b : X) (v w : ℝ × X) : (squareForm b).1 v w = inner ℝ b v.2 * inner ℝ b w.2 := rfl

/-- **The plane wave** `m + H(t + ⟨a, x⟩) ⟨b, dx⟩²`, as a map with values in the symmetric forms. -/
def planeWave (a b : X) (H : ℝ → ℝ) (x : ℝ × X) : symForms (ℝ × X) := minkForm X + H (phase X a x) • squareForm b

theorem planeWave_apply (a b : X) (H : ℝ → ℝ) (x v w : ℝ × X) :
    (planeWave a b H x).1 v w = -(v.1 * w.1) + inner ℝ v.2 w.2 + H (x.1 + inner ℝ a x.2) * (inner ℝ b v.2 * inner ℝ b w.2) := by
  rw [← minkowskiForm_apply]; rfl

theorem planeWave_isLorentzForm (a b : X) {H : ℝ → ℝ} (hH : ∀ s, 0 ≤ H s) (x : ℝ × X) : IsLorentzForm (planeWave a b H x).1 := by
  refine ⟨(planeWave a b H x).2, (1, 0), by rw [planeWave_apply]; simp, fun v hv hv0 ↦ ?_⟩
  have h1 : v.1 = 0 := by rw [planeWave_apply] at hv; simpa using hv
  have h2 : v.2 ≠ 0 := fun h ↦ hv0 (Prod.ext h1 h)
  rw [planeWave_apply, h1]
  have h3 : 0 < inner ℝ v.2 v.2 := real_inner_self_pos.2 h2
  have h4 := mul_nonneg (hH (x.1 + inner ℝ a x.2)) (mul_self_nonneg (inner ℝ b v.2))
  linarith

/-- **The metric of a plane wave**, on any open set. -/
def waveMetric (a b : X) {H : ℝ → ℝ} (hH : ∀ s, 0 ≤ H s) (hc : Continuous H) (O : Opens (ℝ × X)) : Metric (ℝ × X) O :=
  Metric.ofFormOn O (fun x ↦ (planeWave a b H x).1) (fun x _ ↦ planeWave_isLorentzForm a b hH x) (by
    have h : Continuous fun x ↦ formL (ℝ × X) (planeWave a b H x) :=
      (formL (ℝ × X)).continuous.comp (continuous_const.add ((hc.comp (phase X a).continuous).smul continuous_const))
    exact h.continuousOn)

/-- Its time orientation, by `∂_t`. -/
def waveTime (a b : X) {H : ℝ → ℝ} (hH : ∀ s, 0 ≤ H s) (hc : Continuous H) (O : Opens (ℝ × X)) : TimeOrientation (waveMetric a b hH hc O) :=
  TimeOrientation.ofFieldOn (fun _ ↦ ((1, 0) : ℝ × X)) continuousOn_const fun x ↦ by
    change (planeWave a b H x).1 (1, 0) (1, 0) < 0
    rw [planeWave_apply]; simp

variable [FiniteDimensional ℝ X]

/-- **The plane waves are solutions of `∑ g^{αβ} ∂_α ∂_β g_{μν} = 0`**, `|a| = 1`, `a ⟂ b`, `H ≥ 0` smooth. -/
theorem waveMetric_isSolution {a b : X} (ha : ‖a‖ = 1) (hab : inner ℝ b a = 0) {H : ℝ → ℝ} (hH : ∀ s, 0 ≤ H s) (hs : ContDiff ℝ ∞ H) (O : Opens (ℝ × X)) :
    (metricEquation (fun _ _ ↦ 0) ∞ O).IsSolution (unknown (waveMetric a b hH hs.continuous O)) := by
  refine (isSolution_restrict_iff (G := inverseCoeff (ℝ × X)) (F := fun _ _ ↦ 0) (f := planeWave a b H)).2 fun x hx ↦ ⟨?_, ?_⟩
  · exact (contDiff_const.add ((hs.comp (phase X a).contDiff).smul contDiff_const)).contDiffAt
  have h1 : ContDiff ℝ ∞ (deriv H) := (contDiff_infty_iff_deriv.1 hs).2
  have hD := (fderiv_phase (ℓ := phase X a) (x := x) (Eventually.of_forall fun s ↦ (hs.differentiable (by simp) s).hasDerivAt)
    (h1.differentiable (by simp) (phase X a x)).hasDerivAt (minkForm X) (squareForm b)).2
  have hn : (planeWave a b H x).1 (-1, a) = phase X a := by
    ext w
    · simp [planeWave_apply]
    · simp [planeWave_apply, hab]
  have hG : (planeWave a b H x).1.inverse (phase X a) = (-1, a) :=
    (planeWave_isLorentzForm a b hH x).isInvertible.inverse_apply_eq.2 hn.symm
  refine (congrArg (contract _) hD).trans ((contract_rankOne _ _ _).trans ?_)
  change phase X a ((planeWave a b H x).1.inverse (phase X a)) • _ = _
  rw [hG, phase_apply, real_inner_self_eq_norm_sq, ha]
  norm_num

/-- **The light cones of a plane wave dominate the equation at this solution.** -/
theorem waveMetric_dominates {a b : X} (ha : ‖a‖ = 1) (hab : inner ℝ b a = 0) {H : ℝ → ℝ} (hH : ∀ s, 0 ≤ H s) (hs : ContDiff ℝ ∞ H) (O : Opens (ℝ × X)) :
    (waveTime a b hH hs.continuous O).coneCausality.Dominates (metricEquation (fun _ _ ↦ 0) ∞ O) (unknown (waveMetric a b hH hs.continuous O)) :=
  metric_dominates (by norm_cast) (waveMetric_isSolution ha hab hH hs O) (fun _ ↦ lipschitzNear_of_contDiffAt contDiffAt_const) _

/-- **Two solutions which are not equal**: `m` and the plane wave with the profile `H(s) = e^{-1/s}` for `s > 0`, `H(s) = 0` for `s ≤ 0`. Both are solutions on `ℝ × X`, the light cones of each
dominate the equation there, and they are equal near `x` if and only if `t + ⟨a, x⟩ < 0`. The hypotheses ask that `dim X ≥ 2`. -/
theorem waveMetric_pair {a b : X} (ha : ‖a‖ = 1) (hb : b ≠ 0) (hab : inner ℝ b a = 0) :
    ∃ (g g' : Metric (ℝ × X) (⊤ : Opens (ℝ × X))) (τ : TimeOrientation g) (τ' : TimeOrientation g'), (∀ x, g.form x = minkowskiForm X) ∧
      (metricEquation (fun _ _ ↦ 0) ∞ ⊤).IsSolution (unknown g) ∧ (metricEquation (fun _ _ ↦ 0) ∞ ⊤).IsSolution (unknown g') ∧
      τ.coneCausality.Dominates (metricEquation (fun _ _ ↦ 0) ∞ ⊤) (unknown g) ∧ τ'.coneCausality.Dominates (metricEquation (fun _ _ ↦ 0) ∞ ⊤) (unknown g') ∧
      ∀ x : (⊤ : Opens (ℝ × X)), g'.form =ᶠ[𝓝 x] g.form ↔ x.1.1 + inner ℝ a x.1.2 < 0 := by
  have h0 : ∀ s : ℝ, 0 ≤ (fun _ ↦ 0 : ℝ → ℝ) s := fun _ ↦ le_rfl
  have hs0 : ContDiff ℝ ∞ (fun _ ↦ 0 : ℝ → ℝ) := contDiff_const
  have hE : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hm : ∀ x, (waveMetric a b h0 hs0.continuous ⊤).form x = minkowskiForm X := fun x ↦ by
    change (planeWave a b (fun _ ↦ 0) x).1 = _
    rw [planeWave, zero_smul, add_zero]; rfl
  refine ⟨waveMetric a b h0 hs0.continuous ⊤, waveMetric a b expNegInvGlue.nonneg hE.continuous ⊤, waveTime a b h0 hs0.continuous ⊤,
    waveTime a b expNegInvGlue.nonneg hE.continuous ⊤, hm, waveMetric_isSolution ha hab h0 hs0 ⊤, waveMetric_isSolution ha hab expNegInvGlue.nonneg hE ⊤,
    waveMetric_dominates ha hab h0 hs0 ⊤, waveMetric_dominates ha hab expNegInvGlue.nonneg hE ⊤, fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · by_contra hx
    rw [not_lt] at hx
    have h1 : ∀ᶠ y in 𝓝 x.1, (planeWave a b expNegInvGlue y).1 = minkowskiForm X :=
      eventually_opens_iff.2 (h.mono fun y hy ↦ hy.trans (hm y))
    have h2 : Tendsto (fun s : ℝ ↦ x.1 + s • ((1, 0) : ℝ × X)) (𝓝[>] 0) (𝓝 x.1) := by
      have : ContinuousAt (fun s : ℝ ↦ x.1 + s • ((1, 0) : ℝ × X)) 0 := by fun_prop
      simpa [ContinuousAt] using this.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨s, h3, h4⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
    have h5 := congrArg (fun B : ℝ × X →L[ℝ] ℝ × X →L[ℝ] ℝ ↦ B (0, b) (0, b)) h3
    simp only [planeWave_apply, minkowskiForm_apply, add_eq_left] at h5
    have h6 : 0 < inner ℝ b b := real_inner_self_pos.2 hb
    have h7 : 0 < expNegInvGlue ((x.1 + s • ((1, 0) : ℝ × X)).1 + inner ℝ a (x.1 + s • ((1, 0) : ℝ × X)).2) := by
      refine expNegInvGlue.pos_of_pos ?_
      have : 0 < s := h4
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, smul_eq_mul, mul_one]
      linarith
    exact (mul_pos h7 (mul_pos h6 h6)).ne' h5
  · have h1 : ∀ᶠ y : (⊤ : Opens (ℝ × X)) in 𝓝 x, phase X a y.1 < 0 :=
      ((phase X a).continuous.comp continuous_subtype_val).continuousAt.eventually_lt_const h
    filter_upwards [h1] with y hy
    refine Eq.trans ?_ (hm y).symm
    change (planeWave a b expNegInvGlue y).1 = _
    rw [planeWave, expNegInvGlue.zero_of_nonpos hy.le, zero_smul, add_zero]; rfl

/-! ### An equation with a right side, on an open set -/

variable (X) in
/-- `{t > 0}`. -/
def posTime : Opens (ℝ × X) := ⟨{x | 0 < x.1}, isOpen_lt continuous_const continuous_fst⟩

variable (X) in
/-- The right side `∂_t g_{μν}`. -/
def timeDeriv (_ : ℝ × X) (j : symForms (ℝ × X) × (ℝ × X →L[ℝ] symForms (ℝ × X))) : symForms (ℝ × X) := j.2 (1, 0)

variable (X) in
/-- `(2/t) m`, as a map with values in the symmetric forms. -/
def conformalForm (x : ℝ × X) : symForms (ℝ × X) := (2 / x.1) • minkForm X

omit [FiniteDimensional ℝ X] in
theorem conformalForm_isLorentzForm {x : ℝ × X} (hx : 0 < x.1) : IsLorentzForm (conformalForm X x).1 := by
  have h2 : 0 < 2 / x.1 := by positivity
  have e : ∀ v w, (conformalForm X x).1 v w = 2 / x.1 * minkowskiForm X v w := fun _ _ ↦ rfl
  have hm := Quasilinear.waveG_isLorentzForm X 0 0
  obtain ⟨t, h3, h4⟩ := hm.signature
  refine ⟨(conformalForm X x).2, t, by rw [e]; exact mul_neg_of_pos_of_neg h2 h3, fun v hv hv0 ↦ ?_⟩
  rw [e] at hv ⊢
  exact mul_pos h2 (h4 v ((mul_eq_zero.1 hv).resolve_left h2.ne') hv0)

variable (X) in
/-- **The metric `(2/t) m` on `{t > 0}`.** -/
def conformalMetric : Metric (ℝ × X) (posTime X) :=
  Metric.ofFormOn (posTime X) (fun x ↦ (conformalForm X x).1) (fun _ hx ↦ conformalForm_isLorentzForm hx) (by
    have h : ContinuousOn (fun x ↦ formL (ℝ × X) (conformalForm X x)) (posTime X) := (formL (ℝ × X)).continuous.comp_continuousOn
      (((continuousOn_const (c := (2 : ℝ))).div (f := fun _ : ℝ × X ↦ (2 : ℝ)) (g := fun x : ℝ × X ↦ x.1) continuous_fst.continuousOn
        fun x hx ↦ (show 0 < x.1 from hx).ne').smul continuousOn_const)
    exact h)

variable (X) in
/-- Its time orientation, by `∂_t`. -/
def conformalTime : TimeOrientation (conformalMetric X) :=
  TimeOrientation.ofFieldOn (fun _ ↦ ((1, 0) : ℝ × X)) continuousOn_const fun x ↦ by
    have hx : 0 < x.1.1 := x.2
    change (2 / x.1.1) * minkowskiForm X (1, 0) (1, 0) < 0
    rw [minkowskiForm_apply]
    have : 0 < 2 / x.1.1 := by positivity
    simpa using this

variable (X) in
/-- **`(2/t) m` is a solution of `∑ g^{αβ} ∂_α ∂_β g_{μν} = ∂_t g_{μν}` on `{t > 0}`.** -/
theorem conformal_isSolution : (metricEquation (timeDeriv X) ∞ (posTime X)).IsSolution (unknown (conformalMetric X)) := by
  refine (isSolution_restrict_iff (G := inverseCoeff (ℝ × X)) (F := timeDeriv X) (f := conformalForm X)).2 fun x hx ↦ ⟨?_, ?_⟩
  · have hx' : x.1 ≠ 0 := (show 0 < x.1 from hx).ne'
    exact (contDiffAt_const.div contDiffAt_fst hx').smul contDiffAt_const
  have hx0 : 0 < x.1 := hx
  have hx' : x.1 ≠ 0 := hx0.ne'
  have d1 : ∀ s : ℝ, s ≠ 0 → HasDerivAt (fun s : ℝ ↦ 2 / s) (-2 / s ^ 2) s := fun s hs ↦ by
    exact ((hasDerivAt_const s (2 : ℝ)).div (hasDerivAt_id s) hs).congr_deriv (by simp)
  have d2 : HasDerivAt (fun s : ℝ ↦ -2 / s ^ 2) (4 / x.1 ^ 3) x.1 := by
    refine ((hasDerivAt_const x.1 (-2 : ℝ)).div (hasDerivAt_pow 2 x.1) (by positivity)).congr_deriv ?_
    field_simp
    ring
  have e : conformalForm X = fun y ↦ 0 + (2 / ContinuousLinearMap.fst ℝ ℝ X y : ℝ) • minkForm X := funext fun y ↦ (zero_add _).symm
  have D := fderiv_phase (ℓ := ContinuousLinearMap.fst ℝ ℝ X) (x := x) (H := fun s ↦ 2 / s) (H' := fun s ↦ -2 / s ^ 2)
    ((eventually_ne_nhds hx').mono d1) d2 0 (minkForm X)
  have D1 : fderiv ℝ (conformalForm X) x = (ContinuousLinearMap.fst ℝ ℝ X).smulRight ((-2 / x.1 ^ 2) • minkForm X) := by rw [e]; exact D.1
  have D2 : fderiv ℝ (fderiv ℝ (conformalForm X)) x =
      (ContinuousLinearMap.fst ℝ ℝ X).smulRight ((ContinuousLinearMap.fst ℝ ℝ X).smulRight ((4 / x.1 ^ 3) • minkForm X)) := by rw [e]; exact D.2
  have hn : (conformalForm X x).1 (-x.1 / 2, 0) = ContinuousLinearMap.fst ℝ ℝ X := by
    have e1 : ∀ v w, (conformalForm X x).1 v w = 2 / x.1 * minkowskiForm X v w := fun _ _ ↦ rfl
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [e1, minkowskiForm_apply, inner_zero_left]
    change _ = w.1
    field_simp
    ring
  have hG : (conformalForm X x).1.inverse (ContinuousLinearMap.fst ℝ ℝ X) = (-x.1 / 2, 0) :=
    (conformalForm_isLorentzForm hx).isInvertible.inverse_apply_eq.2 hn.symm
  refine (congrArg (contract _) D2).trans ((contract_rankOne _ _ _).trans ?_)
  change ContinuousLinearMap.fst ℝ ℝ X ((conformalForm X x).1.inverse (ContinuousLinearMap.fst ℝ ℝ X)) • _ = fderiv ℝ (conformalForm X) x (1, 0)
  rw [hG, D1]
  change (-x.1 / 2) • (4 / x.1 ^ 3) • minkForm X = (1 : ℝ) • (-2 / x.1 ^ 2) • minkForm X
  rw [smul_smul, one_smul]
  congr 1
  field_simp
  norm_num

variable (X) in
/-- So is the constant metric `m`. -/
theorem const_isSolution : (metricEquation (timeDeriv X) ∞ (posTime X)).IsSolution (fun _ ↦ minkForm X) := by
  refine (isSolution_restrict_iff (G := inverseCoeff (ℝ × X)) (F := timeDeriv X) (f := fun _ ↦ minkForm X)).2 fun x _ ↦ ⟨contDiffAt_const, ?_⟩
  have h1 : fderiv ℝ (fun _ : ℝ × X ↦ minkForm X) = fun _ ↦ 0 := funext fun y ↦ fderiv_const_apply _
  have h2 : ∀ G : (ℝ × X →L[ℝ] ℝ) →L[ℝ] ℝ × X, contract G (0 : ℝ × X →L[ℝ] ℝ × X →L[ℝ] symForms (ℝ × X)) = 0 := fun G ↦ by simp [contract]
  simp only [timeDeriv, jet, h1, fderiv_fun_const]
  exact h2 _

variable (X) in
/-- **The light cones of `(2/t) m` dominate the equation at this solution**, for `≤` by locally Lipschitz or by piecewise `C¹` curves. -/
theorem conformal_dominates : (conformalTime X).coneCausality.Dominates (metricEquation (timeDeriv X) ∞ (posTime X)) (unknown (conformalMetric X)) ∧
    (conformalTime X).causality.Dominates (metricEquation (timeDeriv X) ∞ (posTime X)) (unknown (conformalMetric X)) := by
  have h : ContDiff ℝ 1 fun q : (ℝ × X) × (symForms (ℝ × X) × (ℝ × X →L[ℝ] symForms (ℝ × X))) ↦ timeDeriv X q.1 q.2 :=
    (contDiff_snd.comp contDiff_snd).clm_apply contDiff_const
  exact ⟨metric_dominates (by norm_cast) (conformal_isSolution X) (fun _ ↦ lipschitzNear_of_contDiffAt h.contDiffAt) _,
    metric_dominates_causality (by norm_cast) (conformal_isSolution X) (fun _ ↦ lipschitzNear_of_contDiffAt h.contDiffAt) _⟩

/-! ### The scalar equation -/

variable (X) in
/-- **The scalar equation, with a metric which depends on `u` and on `du`**: `u = t` is a solution of `g^{μν}(u, du) ∂_μ ∂_ν u = 0` on the band `{r < t < s}`, for
`g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`, and the light cones of `g(u, du)` dominate the equation at `u`. -/
theorem exU_dominates (r s : ℝ) : (bandTime X r s).coneCausality.Dominates (scalarEquation (exG X) (fun _ _ ↦ 0) 2 (band X r s))
    (fun x : band X r s ↦ exU X x) :=
  Quasilinear.dominates le_rfl _ (contDiff_exG X 1) (LipschitzWith.const 0).locallyLipschitz
    (isSolution_scalarEquation (by norm_cast) (Quasilinear.exU_isSolution X _)) _

variable (X) in
/-- **An instance of `dominates_of_contDiffOn_values`**, the statement of the text: `G(z)` is the inverse of `-dt² + (1 + z²) |dx|²`, for all `z ∈ ℝ`, `F = 0`, and `u = t`, on any open
set `O` of `ℝ × X`. The metric is `g = -dt² + (1 + t²) |dx|²`. -/
theorem exU_dominates_values (O : Opens (ℝ × X)) : ∃ (g : Metric (ℝ × X) O) (τ : TimeOrientation g), (∀ x, g.form x = stretchForm X (x.1.1 ^ 2)) ∧
    τ.coneCausality.Dominates (equationOn (fun _ j ↦ (stretchForm X (j.1 ^ 2)).inverse) (fun _ _ ↦ (0 : ℝ)) 2 O ((O : Set (ℝ × X)) ×ˢ ((univ : Set ℝ) ×ˢ univ)))
      (fun x : O ↦ exU X x) := by
  have hL : ∀ z : ℝ, IsLorentzForm (stretchForm X (z ^ 2)) := fun z ↦ isLorentzForm_stretchForm X (sq_nonneg z)
  have hs : ContDiff ℝ 1 fun z : ℝ ↦ stretchForm X (z ^ 2) := contDiff_const.add ((contDiff_id.pow 2).smul contDiff_const)
  have hG : ContDiffOn ℝ 1 (fun z : ℝ ↦ (stretchForm X (z ^ 2)).inverse) univ := fun z _ ↦
    (ContDiffAt.comp z (g := ContinuousLinearMap.inverse) (f := fun z : ℝ ↦ stretchForm X (z ^ 2))
      ((hL z).isInvertible.contDiffAt_map_inverse (n := 1)) hs.contDiffAt).contDiffWithinAt
  have hu : (equationOn (fun _ j ↦ (stretchForm X (j.1 ^ 2)).inverse) (fun _ _ ↦ (0 : ℝ)) 2 O ((O : Set (ℝ × X)) ×ˢ ((univ : Set ℝ) ×ˢ univ))).IsSolution
      (fun x : O ↦ exU X x) := by
    refine isSolutionOn_iff.2 ⟨isSolution_restrict_iff.2 fun x _ ↦ ⟨contDiff_fst.contDiffAt, ?_⟩, fun x ↦ ⟨x.2, trivial, trivial⟩⟩
    rw [fderiv_fderiv_exU, contract_real, ContinuousLinearMap.comp_zero, map_zero]
  obtain ⟨g, h1, h2⟩ := dominates_of_contDiffOn_values (O := O) isOpen_univ hG (fun z _ ↦ isLorentzTensor_inverse (hL z)) contDiffOn_const le_rfl hu
  have h3 : ∀ x, g.form x = stretchForm X (x.1.1 ^ 2) := fun x ↦ by
    rw [← (g.isLorentzForm_form x).isInvertible.inverse_inverse, h1]
    exact (hL x.1.1).isInvertible.inverse_inverse
  exact ⟨g, TimeOrientation.ofFieldOn (fun _ ↦ ((1, 0) : ℝ × X)) continuousOn_const fun x ↦ by rw [h3, stretchForm_apply]; simp, h3, h2 _⟩

end Lorentz.WaveSystem
