import Causal.OdeDependence.Nemytskii
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The problem of Goursat in the plane, for coefficients of class `C^m`

Target `T-lor-waves-slowest` (`programme/roadmap.toml`). **No label is marked**: no label of `ETT.tex`. Pure analysis in `ℝ × ℝ`.

* **`exists_goursat`**: near `0`, `∂₁∂₂U = α ∂₁U + β ∂₂U + γ U`, `U(x, 0) = f(x)`, `U = 0` for `x ≤ 0`, for `f` of class `C^∞` with `f = 0` on `]-∞, 0]`. If `α, β, γ` are of class `C^m`,
  `1 ≤ m ≤ ∞`, `U` is of class `C^{m+1}`.
* `exists_integral_equation`: the unknown is `V = ∂₁∂₂U`, and `U = f + ∫_0^x ∫_0^y V` (`doublePrim`).

## The proof

No iteration, and no norm of a space `C^m`. For `z = (x, y)` small the function `w_z(s, t) = V(s x, t y)` on the unit square is the solution of a linear equation `w = op z w + src z` in the
Banach space `C([0,1]², ℝ)`, with `‖op z‖ < 1`. `op z` and `src z` are of class `C^m` in `z`, since composition with a map of class `C^m` is (`Causal.ContinuousMap.contDiffOn_nemytskii`), and so
is the inverse of `1 - op z`. So `V(z) = w_z(1, 1)` is of class `C^m`. By uniqueness `w_z(s, t)` depends on `(s x, t y)` only (`sol_scale`), which gives the equation for `V`.

## SCOPE (disclosed)

* One solution is given, not its uniqueness; the data on `{x = 0}` are `U = 0`. `f` is of class `C^∞`; class `C^{m+1}` would do. The analytic class is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Goursat

open Causal.ContinuousMap (nemytskii nemytskii_apply contDiffOn_nemytskii)

/-! ### Primitives on the unit square -/

/-- A continuous function on the unit square, extended to the plane by the projection. -/
def ext (w : C(I × I, ℝ)) (z : ℝ × ℝ) : ℝ := w (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one z.2)

theorem continuous_ext (w : C(I × I, ℝ)) : Continuous (ext w) := by
  unfold ext
  exact w.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))

theorem ext_coe (w : C(I × I, ℝ)) (q : I × I) : ext w (q.1, q.2) = w q := by
  simp [ext]

theorem ext_of_mem (w : C(I × I, ℝ)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) : ext w (s, t) = w (⟨s, hs⟩, ⟨t, ht⟩) := by
  simp [ext, projIcc_of_mem _ hs, projIcc_of_mem _ ht]

theorem abs_ext_le (w : C(I × I, ℝ)) (z : ℝ × ℝ) : |ext w z| ≤ ‖w‖ := w.norm_coe_le_norm _

/-- `(s, t) ↦ ∫_0^s w(x, t) dx`. -/
def primFst : C(I × I, ℝ) →L[ℝ] C(I × I, ℝ) :=
  LinearMap.mkContinuous
    { toFun w := ⟨fun q ↦ ∫ x in (0 : ℝ)..q.1, ext w (x, q.2), by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (q : I × I) x ↦ ext w (x, q.2)) ?_ (by fun_prop)
        exact (continuous_ext w).comp (by fun_prop)⟩
      map_add' w w' := by
        ext q
        have h : ∀ w : C(I × I, ℝ), IntervalIntegrable (fun x ↦ ext w (x, q.2)) volume 0 q.1 := fun w ↦
          ((continuous_ext w).comp (by fun_prop)).intervalIntegrable _ _
        exact intervalIntegral.integral_add (h w) (h w')
      map_smul' c w := by
        ext q
        exact intervalIntegral.integral_const_mul c _ } 1 fun w ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro q
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ abs_ext_le w _).trans ?_
    have h1 := q.1.2
    rw [sub_zero, abs_of_nonneg h1.1]
    exact mul_le_of_le_one_right (norm_nonneg _) h1.2

/-- `(s, t) ↦ ∫_0^t w(s, y) dy`. -/
def primSnd : C(I × I, ℝ) →L[ℝ] C(I × I, ℝ) :=
  LinearMap.mkContinuous
    { toFun w := ⟨fun q ↦ ∫ y in (0 : ℝ)..q.2, ext w (q.1, y), by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (q : I × I) y ↦ ext w (q.1, y)) ?_ (by fun_prop)
        exact (continuous_ext w).comp (by fun_prop)⟩
      map_add' w w' := by
        ext q
        have h : ∀ w : C(I × I, ℝ), IntervalIntegrable (fun y ↦ ext w (q.1, y)) volume 0 q.2 := fun w ↦
          ((continuous_ext w).comp (by fun_prop)).intervalIntegrable _ _
        exact intervalIntegral.integral_add (h w) (h w')
      map_smul' c w := by
        ext q
        exact intervalIntegral.integral_const_mul c _ } 1 fun w ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro q
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ abs_ext_le w _).trans ?_
    have h1 := q.2.2
    rw [sub_zero, abs_of_nonneg h1.1]
    exact mul_le_of_le_one_right (norm_nonneg _) h1.2

theorem primFst_apply (w : C(I × I, ℝ)) (q : I × I) : primFst w q = ∫ x in (0 : ℝ)..q.1, ext w (x, q.2) := rfl
theorem primSnd_apply (w : C(I × I, ℝ)) (q : I × I) : primSnd w q = ∫ y in (0 : ℝ)..q.2, ext w (q.1, y) := rfl

/-! ### The change of scale -/

/-- `z ↦ ((s, t) ↦ (s z₁, t z₂))`. -/
def scale : ℝ × ℝ →L[ℝ] C(I × I, ℝ × ℝ) :=
  LinearMap.mkContinuous
    { toFun z := ⟨fun q ↦ ((q.1 : ℝ) * z.1, (q.2 : ℝ) * z.2), by fun_prop⟩
      map_add' z z' := by ext q <;> simp [mul_add]
      map_smul' c z := by ext q <;> simp <;> ring } 1 fun z ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro q
    refine max_le ?_ ?_
    · refine le_trans ?_ (norm_fst_le z)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, norm_mul, Real.norm_eq_abs, abs_of_nonneg q.1.2.1]
      exact mul_le_of_le_one_left (abs_nonneg _) q.1.2.2
    · refine le_trans ?_ (norm_snd_le z)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, norm_mul, Real.norm_eq_abs, abs_of_nonneg q.2.2.1]
      exact mul_le_of_le_one_left (abs_nonneg _) q.2.2.2

theorem scale_apply (z : ℝ × ℝ) (q : I × I) : scale z q = ((q.1 : ℝ) * z.1, (q.2 : ℝ) * z.2) := rfl

theorem scale_mem_ball {r : ℝ} {z : ℝ × ℝ} (hz : z ∈ Metric.ball (0 : ℝ × ℝ) r) (q : I × I) : scale z q ∈ Metric.ball (0 : ℝ × ℝ) r := by
  rw [mem_ball_zero_iff] at hz ⊢
  have h1 : ‖scale z q‖ ≤ ‖z‖ := by
    refine ((scale z).norm_coe_le_norm q).trans ?_
    have h2 : ‖scale‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    exact (scale.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) h2)
  exact h1.trans_lt hz

/-- The restriction to a rectangle, read on the unit square. -/
def shrink (q : I × I) (w : C(I × I, ℝ)) : C(I × I, ℝ) := w.comp ⟨fun q' ↦ (q'.1 * q.1, q'.2 * q.2), by fun_prop⟩

theorem shrink_apply (q q' : I × I) (w : C(I × I, ℝ)) : shrink q w q' = w (q'.1 * q.1, q'.2 * q.2) := rfl

theorem ext_shrink (q : I × I) (w : C(I × I, ℝ)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ext (shrink q w) (s, t) = ext w (s * q.1, t * q.2) := by
  have h1 : s * q.1 ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 q.1.2.1, mul_le_one₀ hs.2 q.1.2.1 q.1.2.2⟩
  have h2 : t * q.2 ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 q.2.2.1, mul_le_one₀ ht.2 q.2.2.1 q.2.2.2⟩
  rw [ext_of_mem _ hs ht, ext_of_mem _ h1 h2]
  rfl

theorem primFst_shrink (q : I × I) (w : C(I × I, ℝ)) : (q.1 : ℝ) • primFst (shrink q w) = shrink q (primFst w) := by
  ext q'
  rw [ContinuousMap.smul_apply, smul_eq_mul, primFst_apply, shrink_apply, primFst_apply]
  have h1 : ∫ x in (0 : ℝ)..q'.1, ext (shrink q w) (x, q'.2) = ∫ x in (0 : ℝ)..q'.1, ext w (q.1 * x, q'.2 * q.2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le q'.1.2.1] at hx
    rw [ext_shrink q w ⟨hx.1, hx.2.trans q'.1.2.2⟩ q'.2.2, mul_comm x]
  rw [h1, intervalIntegral.mul_integral_comp_mul_left (f := fun x ↦ ext w (x, q'.2 * q.2)), mul_zero, mul_comm (q.1 : ℝ)]
  rfl

theorem primSnd_shrink (q : I × I) (w : C(I × I, ℝ)) : (q.2 : ℝ) • primSnd (shrink q w) = shrink q (primSnd w) := by
  ext q'
  rw [ContinuousMap.smul_apply, smul_eq_mul, primSnd_apply, shrink_apply, primSnd_apply]
  have h1 : ∫ x in (0 : ℝ)..q'.2, ext (shrink q w) (q'.1, x) = ∫ x in (0 : ℝ)..q'.2, ext w (q'.1 * q.1, q.2 * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le q'.2.2.1] at hx
    rw [ext_shrink q w q'.1.2 ⟨hx.1, hx.2.trans q'.2.2.2⟩, mul_comm x]
  rw [h1, intervalIntegral.mul_integral_comp_mul_left (f := fun x ↦ ext w (q'.1 * q.1, x)), mul_zero, mul_comm (q.2 : ℝ)]
  rfl

/-! ### The integral equation on the unit square -/

section Equation

variable (α β γ : ℝ × ℝ → ℝ) (f f' : ℝ → ℝ)

/-- The operator `w ↦ α z₂ ∫_0^t w + β z₁ ∫_0^s w + γ z₁ z₂ ∫_0^s ∫_0^t w`, the coefficients taken at `(s z₁, t z₂)`. -/
def op (z : ℝ × ℝ) : C(I × I, ℝ) →L[ℝ] C(I × I, ℝ) :=
  z.2 • (ContinuousLinearMap.mul ℝ C(I × I, ℝ) (nemytskii α (scale z))).comp primSnd +
    z.1 • (ContinuousLinearMap.mul ℝ C(I × I, ℝ) (nemytskii β (scale z))).comp primFst +
      (z.1 * z.2) • (ContinuousLinearMap.mul ℝ C(I × I, ℝ) (nemytskii γ (scale z))).comp (primFst.comp primSnd)

/-- The source `α f' + γ f`. -/
def src (z : ℝ × ℝ) : C(I × I, ℝ) :=
  nemytskii α (scale z) * nemytskii (fun z ↦ f' z.1) (scale z) + nemytskii γ (scale z) * nemytskii (fun z ↦ f z.1) (scale z)

/-- The solution of `w = op z w + src z`, for `z` small. -/
def sol (z : ℝ × ℝ) : C(I × I, ℝ) := Ring.inverse (1 - op α β γ z) (src α γ f f' z)

variable {α β γ f f'} {m : ℕ∞} {r ρ : ℝ}

theorem contDiffOn_coeff (hα : ContDiffOn ℝ m α (Metric.ball 0 r)) : ContDiffOn ℝ m (fun z ↦ nemytskii (K := I × I) α (scale z)) (Metric.ball 0 r) :=
  (contDiffOn_nemytskii Metric.isOpen_ball hα).comp scale.contDiff.contDiffOn fun _ hz ↦ scale_mem_ball hz

theorem contDiffOn_op (hα : ContDiffOn ℝ m α (Metric.ball 0 r)) (hβ : ContDiffOn ℝ m β (Metric.ball 0 r)) (hγ : ContDiffOn ℝ m γ (Metric.ball 0 r)) :
    ContDiffOn ℝ m (op α β γ) (Metric.ball 0 r) := by
  have h : ∀ {δ : ℝ × ℝ → ℝ}, ContDiffOn ℝ m δ (Metric.ball 0 r) → ContDiffOn ℝ m
      (fun z ↦ ContinuousLinearMap.mul ℝ C(I × I, ℝ) (nemytskii δ (scale z))) (Metric.ball 0 r) := fun hδ ↦
    (ContinuousLinearMap.mul ℝ C(I × I, ℝ)).contDiff.comp_contDiffOn (contDiffOn_coeff hδ)
  exact ((contDiff_snd.contDiffOn.smul ((h hα).clm_comp contDiffOn_const)).add (contDiff_fst.contDiffOn.smul ((h hβ).clm_comp contDiffOn_const))).add
    ((contDiff_fst.mul contDiff_snd).contDiffOn.smul ((h hγ).clm_comp contDiffOn_const))

theorem contDiffOn_src (hα : ContDiffOn ℝ m α (Metric.ball 0 r)) (hγ : ContDiffOn ℝ m γ (Metric.ball 0 r)) (hf : ContDiff ℝ m f)
    (hf' : ContDiff ℝ m f') : ContDiffOn ℝ m (src α γ f f') (Metric.ball 0 r) :=
  ((contDiffOn_coeff hα).mul (contDiffOn_coeff (hf'.comp contDiff_fst).contDiffOn)).add
    ((contDiffOn_coeff hγ).mul (contDiffOn_coeff (hf.comp contDiff_fst).contDiffOn))

theorem op_zero : op α β γ 0 = 0 := by simp [op]

theorem sol_eq {z : ℝ × ℝ} (hz : ‖op α β γ z‖ < 1) : sol α β γ f f' z = op α β γ z (sol α β γ f f' z) + src α γ f f' z := by
  have h1 := Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one hz)
  have h2 := congrArg (fun L : C(I × I, ℝ) →L[ℝ] C(I × I, ℝ) ↦ L (src α γ f f' z)) h1
  have h3 : sol α β γ f f' z - op α β γ z (sol α β γ f f' z) = src α γ f f' z := h2
  rw [← h3]; abel

theorem eq_sol {z : ℝ × ℝ} (hz : ‖op α β γ z‖ < 1) {w : C(I × I, ℝ)} (hw : w = op α β γ z w + src α γ f f' z) : w = sol α β γ f f' z := by
  have h1 := Ring.inverse_mul_cancel _ (isUnit_one_sub_of_norm_lt_one hz)
  have h2 := congrArg (fun L : C(I × I, ℝ) →L[ℝ] C(I × I, ℝ) ↦ L w) h1
  have h3 : (1 - op α β γ z) w = src α γ f f' z := by
    change w - op α β γ z w = _
    nth_rewrite 1 [hw]; abel
  have h4 : Ring.inverse (1 - op α β γ z) ((1 - op α β γ z) w) = w := h2
  rw [h3] at h4
  exact h4.symm

theorem contDiffOn_sol (hα : ContDiffOn ℝ m α (Metric.ball 0 r)) (hβ : ContDiffOn ℝ m β (Metric.ball 0 r)) (hγ : ContDiffOn ℝ m γ (Metric.ball 0 r))
    (hf : ContDiff ℝ m f) (hf' : ContDiff ℝ m f') (hρ : ρ ≤ r) (hop : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ, ‖op α β γ z‖ < 1) :
    ContDiffOn ℝ m (sol α β γ f f') (Metric.ball 0 ρ) := by
  have hs := Metric.ball_subset_ball (x := (0 : ℝ × ℝ)) hρ
  refine ContDiffOn.clm_apply (fun z hz ↦ ?_) ((contDiffOn_src hα hγ hf hf').mono hs)
  obtain ⟨U, hU⟩ := isUnit_one_sub_of_norm_lt_one (hop z hz)
  have h1 := contDiffAt_ringInverse ℝ (n := m) U
  rw [hU] at h1
  have h2 : ContDiffAt ℝ m (fun z ↦ 1 - op α β γ z) z :=
    contDiffAt_const.sub ((contDiffOn_op hα hβ hγ).contDiffAt (Metric.isOpen_ball.mem_nhds (hs hz)))
  exact (h1.comp z h2).contDiffWithinAt

/-! ### The equation at different scales -/

theorem nemytskii_scale {δ : ℝ × ℝ → ℝ} (hδ : ContinuousOn δ (Metric.ball 0 r)) {z : ℝ × ℝ} (hz : z ∈ Metric.ball (0 : ℝ × ℝ) r) (q : I × I) :
    nemytskii δ (scale z) q = δ (q.1 * z.1, q.2 * z.2) := nemytskii_apply hδ (scale_mem_ball hz) q

theorem nemytskii_shrink {δ : ℝ × ℝ → ℝ} (hδ : ContinuousOn δ (Metric.ball 0 r)) {z : ℝ × ℝ} (hz : z ∈ Metric.ball (0 : ℝ × ℝ) r) (q : I × I) :
    nemytskii δ (scale (scale z q)) = shrink q (nemytskii δ (scale z)) := by
  ext q'
  rw [nemytskii_scale hδ (scale_mem_ball hz q), shrink_apply, nemytskii_scale hδ hz, scale_apply]
  simp only [Icc.coe_mul, mul_assoc]

theorem shrink_add (q : I × I) (w w' : C(I × I, ℝ)) : shrink q (w + w') = shrink q w + shrink q w' := rfl
theorem shrink_mul (q : I × I) (w w' : C(I × I, ℝ)) : shrink q (w * w') = shrink q w * shrink q w' := rfl
theorem shrink_smul (q : I × I) (c : ℝ) (w : C(I × I, ℝ)) : shrink q (c • w) = c • shrink q w := rfl

theorem op_apply (z : ℝ × ℝ) (w : C(I × I, ℝ)) : op α β γ z w = nemytskii α (scale z) * (z.2 • primSnd w) + nemytskii β (scale z) * (z.1 • primFst w) +
    nemytskii γ (scale z) * (z.1 • primFst (z.2 • primSnd w)) := by
  ext q
  simp [op]
  ring

/-- **`w_z(s, t)` depends on `(s z₁, t z₂)` only.** -/
theorem sol_scale (hα : ContinuousOn α (Metric.ball 0 r)) (hβ : ContinuousOn β (Metric.ball 0 r)) (hγ : ContinuousOn γ (Metric.ball 0 r))
    (hf : Continuous f) (hf' : Continuous f') (hρ : ρ ≤ r) (hop : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ, ‖op α β γ z‖ < 1) {z : ℝ × ℝ}
    (hz : z ∈ Metric.ball (0 : ℝ × ℝ) ρ) (q : I × I) : sol α β γ f f' (scale z q) = shrink q (sol α β γ f f' z) := by
  have hzr := Metric.ball_subset_ball (x := (0 : ℝ × ℝ)) hρ hz
  refine (eq_sol (hop _ (scale_mem_ball hz q)) ?_).symm
  have h1 := congrArg (shrink q) (sol_eq (f := f) (f' := f') (hop z hz))
  refine h1.trans ?_
  have hF : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1) (Metric.ball 0 r) := (hf.comp continuous_fst).continuousOn
  have hF' : ContinuousOn (fun z : ℝ × ℝ ↦ f' z.1) (Metric.ball 0 r) := (hf'.comp continuous_fst).continuousOn
  have e1 : ∀ w : C(I × I, ℝ), (scale z q).1 • primFst (shrink q w) = shrink q (z.1 • primFst w) := fun w ↦ by
    rw [shrink_smul, ← primFst_shrink, scale_apply, smul_smul, mul_comm (q.1 : ℝ)]
  have e2 : ∀ w : C(I × I, ℝ), (scale z q).2 • primSnd (shrink q w) = shrink q (z.2 • primSnd w) := fun w ↦ by
    rw [shrink_smul, ← primSnd_shrink, scale_apply, smul_smul, mul_comm (q.2 : ℝ)]
  rw [op_apply, op_apply, e2, e1, e1, src, src, nemytskii_shrink hα hzr, nemytskii_shrink hβ hzr, nemytskii_shrink hγ hzr, nemytskii_shrink hF hzr,
    nemytskii_shrink hF' hzr]
  rfl

end Equation

/-! ### From the unit square to the plane -/

section Primitive

variable {v : ℝ × ℝ → ℝ} {f f' : ℝ → ℝ}

/-- `f(x) + ∫_0^x ∫_0^y v`. -/
def doublePrim (v : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := f z.1 + ∫ x in (0 : ℝ)..z.1, ∫ y in (0 : ℝ)..z.2, v (x, y)

theorem continuous_primSnd (hv : Continuous v) : Continuous fun z : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..z.2, v (z.1, y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (z : ℝ × ℝ) y ↦ v (z.1, y)) (by fun_prop) (by fun_prop)

theorem continuous_primFst (hv : Continuous v) : Continuous fun z : ℝ × ℝ ↦ ∫ x in (0 : ℝ)..z.1, v (x, z.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (z : ℝ × ℝ) x ↦ v (x, z.2)) (by fun_prop) (by fun_prop)

theorem doublePrim_swap (hv : Continuous v) (z : ℝ × ℝ) : doublePrim v f z = f z.1 + ∫ y in (0 : ℝ)..z.2, ∫ x in (0 : ℝ)..z.1, v (x, y) := by
  rw [doublePrim]
  congr 1
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc (b := z.2), intervalIntegral.integral_smul]
  congr 1
  refine MeasureTheory.intervalIntegral_integral_swap ?_
  rw [MeasureTheory.Measure.prod_restrict]
  exact (hv.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- **The derivatives of the double primitive.** -/
theorem hasFDerivAt_doublePrim (hv : Continuous v) (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (z : ℝ × ℝ) : HasFDerivAt (doublePrim v f)
    ((f' z.1 + ∫ y in (0 : ℝ)..z.2, v (z.1, y)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (∫ x in (0 : ℝ)..z.1, v (x, z.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h1 : ∀ z : ℝ × ℝ, HasDerivAt (fun x ↦ doublePrim v f (x, z.2)) (f' z.1 + ∫ y in (0 : ℝ)..z.2, v (z.1, y)) z.1 := fun z ↦ by
    have hc : Continuous fun x : ℝ ↦ ∫ y in (0 : ℝ)..z.2, v (x, y) := (continuous_primSnd hv).comp (by fun_prop : Continuous fun x : ℝ ↦ (x, z.2))
    exact (hf z.1).add (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)
  have h2 : ∀ z : ℝ × ℝ, HasDerivAt (fun y ↦ doublePrim v f (z.1, y)) (∫ x in (0 : ℝ)..z.1, v (x, z.2)) z.2 := fun z ↦ by
    have hc : Continuous fun y : ℝ ↦ ∫ x in (0 : ℝ)..z.1, v (x, y) := (continuous_primFst hv).comp (by fun_prop : Continuous fun y : ℝ ↦ (z.1, y))
    simp only [doublePrim_swap hv]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (f z.1)
  have h3 := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := z) (f := fun x y ↦ doublePrim v f (x, y))
    (f₁ := fun x y ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' x + ∫ y' in (0 : ℝ)..y, v (x, y')))
    (f₂ := fun x y ↦ ContinuousLinearMap.toSpanSingleton ℝ (∫ x' in (0 : ℝ)..x, v (x', y)))
    (Eventually.of_forall fun z ↦ (h1 z).hasFDerivAt) (Eventually.of_forall fun z ↦ (h2 z).hasFDerivAt) ?_ ?_
  · refine h3.hasFDerivAt.congr_fderiv ?_
    ext <;> simp [Function.HasUncurry.uncurry]
  · have hc : Continuous fun z : ℝ × ℝ ↦ f' z.1 + ∫ y in (0 : ℝ)..z.2, v (z.1, y) := (hf'.comp continuous_fst).add (continuous_primSnd hv)
    exact (continuous_clm_apply.2 fun e ↦ by simpa [Function.HasUncurry.uncurry] using hc.const_mul e : Continuous _).continuousAt
  · exact (continuous_clm_apply.2 fun e ↦ by simpa [Function.HasUncurry.uncurry] using (continuous_primFst hv).const_mul e : Continuous _).continuousAt

end Primitive

/-- **The integral equation in the plane**: a continuous function `V` which is `∂₁∂₂` of the solution. -/
theorem exists_integral_equation {α β γ : ℝ × ℝ → ℝ} {m : ℕ∞} {r : ℝ} (hr : 0 < r) (hα : ContDiffOn ℝ m α (Metric.ball 0 r))
    (hβ : ContDiffOn ℝ m β (Metric.ball 0 r)) (hγ : ContDiffOn ℝ m γ (Metric.ball 0 r)) {f f' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x ≤ 0, f x = 0)
    (hf' : ContDiff ℝ ∞ f') (hf'0 : ∀ x ≤ 0, f' x = 0) :
    ∃ (δ : ℝ) (V : ℝ × ℝ → ℝ), 0 < δ ∧ δ ≤ r ∧ Continuous V ∧ (∀ z : ℝ × ℝ, z.1 ≤ 0 → V z = 0) ∧
      ContDiffOn ℝ m (fun z : ℝ × ℝ ↦ f' z.1 + ∫ y in (0 : ℝ)..z.2, V (z.1, y)) (Metric.ball 0 δ) ∧
      ContDiffOn ℝ m (fun z : ℝ × ℝ ↦ ∫ x in (0 : ℝ)..z.1, V (x, z.2)) (Metric.ball 0 δ) ∧
      ∀ z ∈ Metric.ball (0 : ℝ × ℝ) δ, V z = α z * (f' z.1 + ∫ y in (0 : ℝ)..z.2, V (z.1, y)) + β z * (∫ x in (0 : ℝ)..z.1, V (x, z.2)) +
        γ z * doublePrim V f z := by
  have hr0 : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) r := Metric.mem_ball_self hr
  -- the domain
  obtain ⟨ρ, hρ, hρr, hop⟩ : ∃ ρ > 0, ρ ≤ r ∧ ∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ, ‖op α β γ z‖ < 1 := by
    have h1 : ContinuousAt (fun z ↦ ‖op α β γ z‖) 0 :=
      ((contDiffOn_op hα hβ hγ).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hr0)).norm
    have h2 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ‖op α β γ z‖ < 1 := h1.eventually_lt_const (by simp only [op_zero, norm_zero]; exact one_pos)
    obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    exact ⟨min ρ r, lt_min hρ hr, min_le_right _ _, fun z hz ↦ h3 z (Metric.ball_subset_ball (min_le_left _ _) hz)⟩
  set w := sol α β γ f f' with hw
  have hwC : ContDiffOn ℝ m w (Metric.ball 0 ρ) :=
    contDiffOn_sol hα hβ hγ (hf.of_le (by exact_mod_cast le_top)) (hf'.of_le (by exact_mod_cast le_top)) hρr hop
  set o : I × I := (1, 1) with ho
  set v : ℝ × ℝ → ℝ := fun z ↦ w z o with hv
  have hvC : ContinuousOn v (Metric.ball 0 ρ) := (ContinuousMap.evalCLM ℝ o).continuous.comp_continuousOn hwC.continuousOn
  have hscale : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ, ∀ q, w z q = v (scale z q) := fun z hz q ↦ by
    have h1 := sol_scale hα.continuousOn hβ.continuousOn hγ.continuousOn hf.continuous hf'.continuous hρr hop hz q
    have h2 := congrArg (fun L : C(I × I, ℝ) ↦ L o) h1
    simp only [shrink_apply, ho, one_mul] at h2
    exact h2.symm
  -- `v`, extended to the plane
  set δ := ρ / 2 with hδ
  have hδ0 : 0 < δ := half_pos hρ
  have hδρ : δ < ρ := half_lt_self hρ
  set cl : ℝ → ℝ := fun t ↦ max (-δ) (min δ t) with hcl
  have hclc : Continuous cl := by fun_prop
  have hcl1 : ∀ t, |cl t| ≤ δ := fun t ↦ abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl2 : ∀ t, |t| ≤ δ → cl t = t := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    simp only [hcl, min_eq_right h2, max_eq_right h1]
  set V : ℝ × ℝ → ℝ := fun z ↦ v (cl z.1, cl z.2) with hVdef
  have hV : Continuous V := hvC.comp_continuous (by fun_prop) fun z ↦ by
    rw [mem_ball_zero_iff]
    exact (max_le (hcl1 _) (hcl1 _)).trans_lt hδρ
  have hVv : ∀ x y, |x| ≤ δ → |y| ≤ δ → V (x, y) = v (x, y) := fun x y hx hy ↦ by simp only [hVdef, hcl2 x hx, hcl2 y hy]
  have hbd : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) δ, |z.1| ≤ δ ∧ |z.2| ≤ δ := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    exact ⟨(norm_fst_le z).trans hz.le, (norm_snd_le z).trans hz.le⟩
  have hsub : Metric.ball (0 : ℝ × ℝ) δ ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball hδρ.le
  have hext : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) δ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ext (w z) (s, t) = V (z.1 * s, z.2 * t) := by
    intro z hz s hs t ht
    have h1 := hbd z hz
    have h2 : ∀ a s : ℝ, |a| ≤ δ → s ∈ Icc (0 : ℝ) 1 → |a * s| ≤ δ := fun a s ha hs ↦ by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans ha
    rw [ext_of_mem _ hs ht, hscale z (hsub hz), scale_apply, hVv _ _ (h2 _ _ h1.1 hs) (h2 _ _ h1.2 ht), mul_comm z.1, mul_comm z.2]
  -- the integrals
  have i1 : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) δ, z.1 * primFst (w z) o = ∫ x in (0 : ℝ)..z.1, V (x, z.2) := fun z hz ↦ by
    have h1 : primFst (w z) o = ∫ x in (0 : ℝ)..1, V (z.1 * x, z.2) := by
      rw [primFst_apply]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      have hx : x ∈ Icc (0 : ℝ) 1 := by rw [← uIcc_of_le zero_le_one]; exact hx
      have := hext z hz x hx 1 (right_mem_Icc.2 zero_le_one)
      rwa [mul_one] at this
    rw [h1, intervalIntegral.mul_integral_comp_mul_left (f := fun x ↦ V (x, z.2)), mul_zero, mul_one]
  have i2 : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) δ, ∀ s : I, z.2 * primSnd (w z) (s, 1) = ∫ y in (0 : ℝ)..z.2, V (z.1 * s, y) := fun z hz s ↦ by
    have h1 : primSnd (w z) (s, 1) = ∫ y in (0 : ℝ)..1, V (z.1 * s, z.2 * y) := by
      rw [primSnd_apply]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hy : y ∈ Icc (0 : ℝ) 1 := by rw [← uIcc_of_le zero_le_one]; exact hy
      exact hext z hz s s.2 y hy
    rw [h1, intervalIntegral.mul_integral_comp_mul_left (f := fun y ↦ V (z.1 * s, y)), mul_zero, mul_one]
  have i3 : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) δ, z.1 * primFst (z.2 • primSnd (w z)) o = ∫ x in (0 : ℝ)..z.1, ∫ y in (0 : ℝ)..z.2, V (x, y) := fun z hz ↦ by
    have h1 : primFst (z.2 • primSnd (w z)) o = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..z.2, V (z.1 * x, y) := by
      rw [primFst_apply]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      have hx : x ∈ Icc (0 : ℝ) 1 := by rw [← uIcc_of_le zero_le_one]; exact hx
      rw [ho, ext_of_mem _ hx (1 : I).2, ← i2 z hz ⟨x, hx⟩]
      rfl
    rw [h1, intervalIntegral.mul_integral_comp_mul_left (f := fun x ↦ ∫ y in (0 : ℝ)..z.2, V (x, y)), mul_zero, mul_one]
  have hz1 : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) δ, z ∈ Metric.ball (0 : ℝ × ℝ) r := fun z hz ↦ Metric.ball_subset_ball hρr (hsub hz)
  have hF : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1) (Metric.ball 0 r) := (hf.continuous.comp continuous_fst).continuousOn
  have hF' : ContinuousOn (fun z : ℝ × ℝ ↦ f' z.1) (Metric.ball 0 r) := (hf'.continuous.comp continuous_fst).continuousOn
  set U1 : ℝ × ℝ → ℝ := fun z ↦ f' z.1 + ∫ y in (0 : ℝ)..z.2, V (z.1, y) with hU1
  set U2 : ℝ × ℝ → ℝ := fun z ↦ ∫ x in (0 : ℝ)..z.1, V (x, z.2) with hU2
  -- the integral equation
  have hveq : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) δ, V z = α z * U1 z + β z * U2 z + γ z * doublePrim V f z := fun z hz ↦ by
    have h1 := congrArg (fun L : C(I × I, ℝ) ↦ L o) (sol_eq (f := f) (f' := f') (hop z (hsub hz)))
    have hq : ∀ {ε : ℝ × ℝ → ℝ}, ContinuousOn ε (Metric.ball 0 r) → nemytskii ε (scale z) o = ε z := fun hε ↦ by
      rw [nemytskii_scale hε (hz1 z hz)]; simp [ho]
    rw [op_apply] at h1
    simp only [src, ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul, hq hα.continuousOn, hq hβ.continuousOn,
      hq hγ.continuousOn, hq hF, hq hF', ← hw, i1 z hz, i3 z hz] at h1
    have h2 := i2 z hz 1
    rw [Icc.coe_one, mul_one] at h2
    have h3 : V z = w z o := hVv _ _ (hbd z hz).1 (hbd z hz).2
    rw [h3, h1, ho, h2, doublePrim]
    simp only [hU1, hU2]
    ring
  have hU1C : ContDiffOn ℝ m U1 (Metric.ball 0 δ) := by
    have h1 : ContDiffOn ℝ m (fun z : ℝ × ℝ ↦ f' z.1 + z.2 * (ContinuousMap.evalCLM ℝ o) (primSnd (w z))) (Metric.ball 0 δ) :=
      (((hf'.of_le (by exact_mod_cast le_top)).comp contDiff_fst).contDiffOn).add
        (contDiff_snd.contDiffOn.mul (((ContinuousMap.evalCLM ℝ o).comp primSnd).contDiff.comp_contDiffOn (hwC.mono hsub)))
    refine h1.congr fun z hz ↦ ?_
    have h2 := i2 z hz 1
    rw [Icc.coe_one, mul_one] at h2
    simp only [hU1, ← h2]
    rfl
  have hU2C : ContDiffOn ℝ m U2 (Metric.ball 0 δ) := by
    have h1 : ContDiffOn ℝ m (fun z : ℝ × ℝ ↦ z.1 * (ContinuousMap.evalCLM ℝ o) (primFst (w z))) (Metric.ball 0 δ) :=
      contDiff_fst.contDiffOn.mul (((ContinuousMap.evalCLM ℝ o).comp primFst).contDiff.comp_contDiffOn (hwC.mono hsub))
    refine h1.congr fun z hz ↦ ?_
    simp only [hU2, ← i1 z hz]
    rfl
  have hv0 : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) ρ, z.1 ≤ 0 → v z = 0 := fun z hz hz0 ↦ by
    have h1 : src α γ f f' z = 0 := by
      ext q
      have h2 : (q.1 : ℝ) * z.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos q.1.2.1 hz0
      have hzr := Metric.ball_subset_ball hρr hz
      simp only [src, ContinuousMap.add_apply, ContinuousMap.mul_apply, nemytskii_scale hF hzr, nemytskii_scale hF' hzr, hf0 _ h2, hf'0 _ h2, mul_zero,
        add_zero, ContinuousMap.zero_apply]
    simp only [hv, hw, sol, h1, map_zero, ContinuousMap.zero_apply]
  refine ⟨δ, V, hδ0, hδρ.le.trans hρr, hV, fun z hz ↦ hv0 _ ?_ ?_, hU1C, hU2C, hveq⟩
  · rw [mem_ball_zero_iff]
    exact (max_le (hcl1 _) (hcl1 _)).trans_lt hδρ
  · exact max_le (by linarith) ((min_le_right _ _).trans hz)

/-- **The problem of Goursat**, near `0` in the plane. Let `α, β, γ` be of class `C^m`, `1 ≤ m ≤ ∞`, on a ball around `0`, and `f` of class `C^∞` on the line, `f = 0` on
`]-∞, 0]`. There is a function `U` of class `C^{m+1}` on a ball around `0` with `∂₁∂₂U = α ∂₁U + β ∂₂U + γ U`, `U(x, 0) = f(x)`, and `U = 0` for `x ≤ 0`. -/
theorem exists_goursat {α β γ : ℝ × ℝ → ℝ} {m : ℕ∞} (hm : m ≠ 0) {r : ℝ} (hr : 0 < r) (hα : ContDiffOn ℝ m α (Metric.ball 0 r))
    (hβ : ContDiffOn ℝ m β (Metric.ball 0 r)) (hγ : ContDiffOn ℝ m γ (Metric.ball 0 r)) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x ≤ 0, f x = 0) :
    ∃ (δ : ℝ) (U : ℝ × ℝ → ℝ), 0 < δ ∧ δ ≤ r ∧ ContDiffOn ℝ (m + 1) U (Metric.ball 0 δ) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ) δ, fderiv ℝ (fderiv ℝ U) z (1, 0) (0, 1) = α z * fderiv ℝ U z (1, 0) + β z * fderiv ℝ U z (0, 1) + γ z * U z) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ) δ, z.1 ≤ 0 → U z = 0) ∧ ∀ x, (x, 0) ∈ Metric.ball (0 : ℝ × ℝ) δ → U (x, 0) = f x := by
  -- the derivative of `f`
  set f' := deriv f with hf'def
  have hf' : ContDiff ℝ ∞ f' := (contDiff_infty_iff_deriv.1 hf).2
  have hfd : ∀ x, HasDerivAt f (f' x) x := fun x ↦ (hf.differentiable (by simp) x).hasDerivAt
  have hf'0 : ∀ x ≤ 0, f' x = 0 := by
    have h1 : EqOn f' 0 (Iio 0) := fun x hx ↦ by
      have : f =ᶠ[𝓝 x] fun _ ↦ 0 := by filter_upwards [Iio_mem_nhds hx] with y hy using hf0 y (le_of_lt hy)
      rw [hf'def, this.deriv_eq]; simp
    have h2 := h1.closure hf'.continuous continuous_const
    rw [closure_Iio] at h2
    exact fun x hx ↦ h2 hx
  obtain ⟨δ, V, hδ0, hδr, hV, hV0, hU1C, hU2C, hveq⟩ := exists_integral_equation hr hα hβ hγ hf hf0 hf' hf'0
  set U1 : ℝ × ℝ → ℝ := fun z ↦ f' z.1 + ∫ y in (0 : ℝ)..z.2, V (z.1, y) with hU1
  set U2 : ℝ × ℝ → ℝ := fun z ↦ ∫ x in (0 : ℝ)..z.1, V (x, z.2) with hU2
  have hUd := hasFDerivAt_doublePrim (f := f) hV hfd hf'.continuous
  have hfd2 : fderiv ℝ (doublePrim V f) = fun z ↦ U1 z • ContinuousLinearMap.fst ℝ ℝ ℝ + U2 z • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun z ↦ (hUd z).fderiv
  have hD : ContDiffOn ℝ m (fderiv ℝ (doublePrim V f)) (Metric.ball 0 δ) := by
    rw [hfd2]
    exact (hU1C.smul contDiffOn_const).add (hU2C.smul contDiffOn_const)
  refine ⟨δ, doublePrim V f, hδ0, hδr, ?_, fun z hz ↦ ?_, fun z _ hz0 ↦ ?_, fun x _ ↦ ?_⟩
  · rw [contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    exact ⟨fun z _ ↦ (hUd z).differentiableAt.differentiableWithinAt, by simp, hD⟩
  · have h1 : HasFDerivAt (fderiv ℝ (doublePrim V f)) (fderiv ℝ (fderiv ℝ (doublePrim V f)) z) z :=
      ((hD.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by exact_mod_cast hm)).hasFDerivAt
    have h2 : HasDerivAt (fun x : ℝ ↦ (x, z.2)) ((1, 0) : ℝ × ℝ) z.1 := (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    have h3 := (HasFDerivAt.comp_hasDerivAt z.1 h1 h2).clm_apply (hasDerivAt_const z.1 ((0, 1) : ℝ × ℝ))
    simp only [map_zero, add_zero] at h3
    have h4 : HasDerivAt (fun x : ℝ ↦ U2 (x, z.2)) (V z) z.1 := by
      have hc : Continuous fun x : ℝ ↦ V (x, z.2) := by fun_prop
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    have h6 : ∀ z, fderiv ℝ (doublePrim V f) z (0, 1) = U2 z := fun z ↦ by rw [congrFun hfd2 z]; simp only [add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one, zero_add]
    have h7 : ∀ z, fderiv ℝ (doublePrim V f) z (1, 0) = U1 z := fun z ↦ by rw [congrFun hfd2 z]; simp only [add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one, add_zero]
    have h5 : (fun x : ℝ ↦ (fderiv ℝ (doublePrim V f) ∘ fun x ↦ (x, z.2)) x (0, 1)) = fun x ↦ U2 (x, z.2) := funext fun x ↦ h6 _
    rw [h5] at h3
    rw [h6, h7, ← hveq z hz]
    exact h3.unique h4
  · have h1 : ∫ x in (0 : ℝ)..z.1, ∫ y in (0 : ℝ)..z.2, V (x, y) = ∫ x in (0 : ℝ)..z.1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_ge hz0] at hx
      have h2 : ∫ y in (0 : ℝ)..z.2, V (x, y) = ∫ y in (0 : ℝ)..z.2, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun y _ ↦ hV0 _ hx.2
      simp only [h2, intervalIntegral.integral_zero]
    rw [doublePrim, h1, hf0 _ hz0]; simp
  · simp [doublePrim]

end Lorentz.Goursat
