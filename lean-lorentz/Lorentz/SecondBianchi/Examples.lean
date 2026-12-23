import Lorentz.SecondBianchi.Manifold
import Lorentz.SecondBianchi.Frame
import Lorentz.Ricci.Kasner

/-!
# The second Bianchi identity on Kasner's metrics

Target T-lor-second-bianchi (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). No label is marked.

The metric is `-e^{2s} ds² + e^{2ps} dx² + e^{2qs} dy² + e^{2rs} dz²` (`Ricci/Kasner`), of dimension four with distinct factors.

* `kasner_divCurvature`, `kasner_covDerivForm_ricciForm`: for all exponents, **the two sides of the contracted identity, computed apart**, the left one from the
  definition of `∇R` and of the divergence, the right one from the Ricci tensor. Neither uses a Bianchi identity, and they are equal.
  `kasner_divCurvature_ne_zero`: they are not `0` for the exponents `(2, 3, 5)`.
* `kasner_divRiemann`: the divergence is `0` for the Ricci-flat exponents; `kasner_covCurvature_sxs`: `∇R` is not, if `p ∉ {0, 1}`.
* `kasner_fderiv_frameCurvature`: the orthonormal frame `e^{-s} ∂_s, e^{-ps} ∂_x, …` satisfies all the hypotheses of the equations of evolution of
  `SecondBianchi/Frame`; `kasner_fderiv_frameCurvature_apply`: their sides are not `0`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| none printed: these are instances | any real exponents where `Ric = 0` is not used |

## SCOPE (disclosed)

* One component of the contracted identity is computed: `j = c = ∂_x`, `d = ∂_s`.
* The components of `𝓡` in this frame depend on `s` only, so the derivatives along the `A e_i` in the equation of evolution are `0` on this instance: it tests
  the hypotheses and the products of `ω` and `𝓡`, not the terms of first order.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

open Kasner

variable (p q r : ℝ)

/-! ### Kasner's metric in its chart -/

theorem kasner_coordIn : (kasner p q r).coordIn (OpenPartialHomeomorph.refl Kasner.Space) = Kasner.form p q r := by
  funext y
  have h : Metric.dsymm (OpenPartialHomeomorph.refl Kasner.Space) y = .id ℝ Kasner.Space := mfderiv_id
  rw [Metric.coordIn, h]
  rfl

theorem christoffel_kasnerForm : christoffel (Kasner.form p q r) = Kasner.christoffelMap p q r := by
  rw [← kasner_christoffelIn, Metric.christoffelIn, kasner_coordIn]

theorem isInvertible_kasnerForm (a : Kasner.Space) : (Kasner.form p q r a).IsInvertible := by
  haveI : (kasner p q r).IsStrong := Metric.isStrong_of_finiteDimensional _
  exact Metric.IsStrong.isInvertible (g := kasner p q r) a

theorem kasnerForm_symm (a v w : Kasner.Space) : Kasner.form p q r a v w = Kasner.form p q r a w v := by
  rw [Kasner.form_apply, Kasner.form_apply]; ring

/-- Kasner's metric satisfies the hypotheses of the theorems in charts, for all exponents. -/
theorem kasnerForm_data (a : Kasner.Space) : ContDiffAt ℝ 3 (Kasner.form p q r) a ∧
    (∀ᶠ z in 𝓝 a, ∀ v w, Kasner.form p q r z v w = Kasner.form p q r z w v) ∧ ∀ᶠ z in 𝓝 a, (Kasner.form p q r z).IsInvertible :=
  ⟨(contDiff_form p q r 3).contDiffAt, .of_forall fun z ↦ kasnerForm_symm p q r z, .of_forall (isInvertible_kasnerForm p q r)⟩

/-- The basis `∂_s; ∂_x, ∂_y, ∂_z`. -/
def Kasner.basis : Module.Basis (Option (Fin 3)) ℝ Kasner.Space :=
  .ofEquivFun
    { toFun := fun v o ↦ o.elim v.1 ![v.2.1, v.2.2.1, v.2.2.2]
      invFun := fun f ↦ (f none, f (some 0), f (some 1), f (some 2))
      map_add' := fun v w ↦ by
        funext o; rcases o with _ | i
        · rfl
        · fin_cases i <;> rfl
      map_smul' := fun c w ↦ by
        funext o; rcases o with _ | i
        · rfl
        · fin_cases i <;> rfl
      left_inv := fun v ↦ rfl
      right_inv := fun f ↦ by
        funext o; rcases o with _ | i
        · rfl
        · fin_cases i <;> rfl }

theorem Kasner.basis_none : Kasner.basis none = (1, 0, 0, 0) := by simp [Kasner.basis]
theorem Kasner.basis_zero : Kasner.basis (some 0) = (0, 1, 0, 0) := by simp [Kasner.basis]
theorem Kasner.basis_one : Kasner.basis (some 1) = (0, 0, 1, 0) := by simp [Kasner.basis]
theorem Kasner.basis_two : Kasner.basis (some 2) = (0, 0, 0, 1) := by simp [Kasner.basis]

/-- The trace for Kasner's form: `-e^{-2s} S_ss + e^{-2ps} S_xx + e^{-2qs} S_yy + e^{-2rs} S_zz`. -/
theorem kasner_metricTrace {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (a : Kasner.Space)
    (S : Kasner.Space →L[ℝ] Kasner.Space →L[ℝ] Z) : metricTrace (Kasner.form p q r a) S =
      -(Real.exp (2 * a.1))⁻¹ • S (1, 0, 0, 0) (1, 0, 0, 0) + ((Real.exp (2 * p * a.1))⁻¹ • S (0, 1, 0, 0) (0, 1, 0, 0) +
        (Real.exp (2 * q * a.1))⁻¹ • S (0, 0, 1, 0) (0, 0, 1, 0) + (Real.exp (2 * r * a.1))⁻¹ • S (0, 0, 0, 1) (0, 0, 0, 1)) := by
  have e1 := Real.exp_ne_zero (2 * a.1)
  have e2 := Real.exp_ne_zero (2 * p * a.1)
  have e3 := Real.exp_ne_zero (2 * q * a.1)
  have e4 := Real.exp_ne_zero (2 * r * a.1)
  let d : Option (Fin 3) → ℝ := fun o ↦
    o.elim (-(Real.exp (2 * a.1))⁻¹) ![(Real.exp (2 * p * a.1))⁻¹, (Real.exp (2 * q * a.1))⁻¹, (Real.exp (2 * r * a.1))⁻¹]
  rw [metricTrace_eq_sum_gram (isInvertible_kasnerForm p q r a) Kasner.basis (h := fun i j ↦ if i = j then d i else 0) ?_ S]
  · simp [Fintype.sum_option, Fin.sum_univ_three, d, Kasner.basis_none, Kasner.basis_zero, Kasner.basis_one, Kasner.basis_two]
  · intro i j
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rcases i with _ | i <;> rcases j with _ | j
    · simp [d, Kasner.basis_none, Kasner.form_apply, e1]
    · fin_cases j <;> simp [d, Kasner.basis_none, Kasner.basis_zero, Kasner.basis_one, Kasner.basis_two, Kasner.form_apply]
    · fin_cases i <;> simp [d, Kasner.basis_none, Kasner.basis_zero, Kasner.basis_one, Kasner.basis_two, Kasner.form_apply]
    · fin_cases i <;> fin_cases j <;>
        simp [d, Kasner.basis_zero, Kasner.basis_one, Kasner.basis_two, Kasner.form_apply, e2, e3, e4]

/-! ### A metric that is not Ricci-flat: both sides of the contracted identity, computed apart -/

theorem kasner_curvature_differentiableAt (a : Kasner.Space) : DifferentiableAt ℝ (curvature (Kasner.christoffelMap p q r)) a := by
  obtain ⟨h1, h2, h3⟩ := kasnerForm_data p q r a
  have h := (christoffel_data h1 h2 h3.self_of_nhds).1
  rw [christoffel_kasnerForm] at h
  exact (contDiffAt_curvature (m := 1) (by norm_num) h).differentiableAt one_ne_zero

/-- `R(v, ∂_x)∂_x = p e^{2(p-1)s} ((p - 1) v_s ∂_s + q v_y ∂_y + r v_z ∂_z)`. -/
theorem kasner_curvature_xx (z v : Kasner.Space) : curvature (Kasner.christoffelMap p q r) z v (0, 1, 0, 0) (0, 1, 0, 0) =
    (p * Real.exp (2 * (p - 1) * z.1)) • ((p - 1) * v.1, 0, q * v.2.2.1, r * v.2.2.2) := by
  rw [curvature_apply, Kasner.fderiv_christoffelMap]
  ext <;> simp [Kasner.christoffelMap, Kasner.christoffelConst, tensorVec_apply, ds_apply, dx_apply, dy_apply, dz_apply] <;> ring

/-- `(∇_u R)(v, ∂_x)∂_x`, from the definition of `∇R`. -/
theorem kasner_covCurvature_xx (a u v : Kasner.Space) :
    covCurvature (Kasner.christoffelMap p q r) a u v (0, 1, 0, 0) (0, 1, 0, 0) =
      (2 * (p - 1) * u.1 * (p * Real.exp (2 * (p - 1) * a.1))) • ((p - 1) * v.1, 0, q * v.2.2.1, r * v.2.2.2) +
        (Kasner.christoffelMap p q r a u (curvature (Kasner.christoffelMap p q r) a v (0, 1, 0, 0) (0, 1, 0, 0)) -
          curvature (Kasner.christoffelMap p q r) a (Kasner.christoffelMap p q r a u v) (0, 1, 0, 0) (0, 1, 0, 0) -
          curvature (Kasner.christoffelMap p q r) a v (Kasner.christoffelMap p q r a u (0, 1, 0, 0)) (0, 1, 0, 0) -
          curvature (Kasner.christoffelMap p q r) a v (0, 1, 0, 0) (Kasner.christoffelMap p q r a u (0, 1, 0, 0))) := by
  rw [covCurvature_apply, fderiv_end_apply (kasner_curvature_differentiableAt p q r a)]
  congr 1
  have h : (fun z ↦ curvature (Kasner.christoffelMap p q r) z v (0, 1, 0, 0) (0, 1, 0, 0)) =
      fun z ↦ (p * Real.exp (2 * (p - 1) * z.1)) • ((p - 1) * v.1, 0, q * v.2.2.1, r * v.2.2.2) :=
    funext fun z ↦ kasner_curvature_xx p q r z v
  have h1 := ((hasFDerivAt_exp (2 * (p - 1)) a).const_mul p).smul_const
    (((p - 1) * v.1, 0, q * v.2.2.1, r * v.2.2.2) : Kasner.Space)
  rw [h, h1.fderiv, smulRight_apply]
  congr 1
  simp [ds_apply]
  ring

/-- **The left side of the contracted identity, for all exponents, from the definition of the divergence**:
`g((div R)(∂_x)∂_x, ∂_s) = p e^{2(p-1)s} (2 (1 - p) + q (p - q - 1) + r (p - r - 1))`. No Bianchi identity is used. -/
theorem kasner_divCurvature (a : Kasner.Space) :
    Kasner.form p q r a (divCurvature (Kasner.form p q r) a (0, 1, 0, 0) (0, 1, 0, 0)) (1, 0, 0, 0) =
      p * Real.exp (2 * (p - 1) * a.1) * (2 * (1 - p) + q * (p - q - 1) + r * (p - r - 1)) := by
  have e : ∀ c : ℝ, Real.exp (2 * c * a.1) = Real.exp (2 * a.1) * Real.exp (2 * (c - 1) * a.1) := fun c ↦ by
    rw [← Real.exp_add]; ring_nf
  have e1 := Real.exp_ne_zero (2 * a.1)
  have e2 := Real.exp_ne_zero (2 * (p - 1) * a.1)
  have e3 := Real.exp_ne_zero (2 * (q - 1) * a.1)
  have e4 := Real.exp_ne_zero (2 * (r - 1) * a.1)
  rw [divCurvature, kasner_metricTrace, christoffel_kasnerForm]
  simp only [add_apply, smul_apply, fixThird_apply, kasner_covCurvature_xx, curvature_apply, Kasner.fderiv_christoffelMap]
  simp [Kasner.form_apply, Kasner.christoffelMap, Kasner.christoffelConst, tensorVec_apply, ds_apply, dx_apply, dy_apply, dz_apply]
  rw [e p, e q, e r]
  field_simp
  ring

/-- The Ricci form of Kasner's metric in its chart (`kasner_ricci`). -/
theorem kasner_ricciForm (a v w : Kasner.Space) : ricciForm (Kasner.christoffelMap p q r) a v w =
      (p + q + r - (p ^ 2 + q ^ 2 + r ^ 2)) * (v.1 * w.1) +
        (p + q + r - 1) * (p * Real.exp (2 * (p - 1) * a.1) * (v.2.1 * w.2.1) +
          q * Real.exp (2 * (q - 1) * a.1) * (v.2.2.1 * w.2.2.1) + r * Real.exp (2 * (r - 1) * a.1) * (v.2.2.2 * w.2.2.2)) := by
  rw [← kasner_ricci, ricciForm_apply, ← kasner_riemann]
  rfl

/-- **The right side, from the Ricci tensor alone**: `(∇_s Ric)(∂_x, ∂_x) - (∇_x Ric)(∂_s, ∂_x)` has the value of `kasner_divCurvature`. -/
theorem kasner_covDerivForm_ricciForm (a : Kasner.Space) :
    covDerivForm (Kasner.christoffelMap p q r) (ricciForm (Kasner.christoffelMap p q r)) a (1, 0, 0, 0) (0, 1, 0, 0) (0, 1, 0, 0) -
      covDerivForm (Kasner.christoffelMap p q r) (ricciForm (Kasner.christoffelMap p q r)) a (0, 1, 0, 0) (1, 0, 0, 0) (0, 1, 0, 0) =
      p * Real.exp (2 * (p - 1) * a.1) * (2 * (1 - p) + q * (p - q - 1) + r * (p - r - 1)) := by
  have hd := differentiableAt_ricciForm (kasner_curvature_differentiableAt p q r a)
  have h1 : (fun z ↦ ricciForm (Kasner.christoffelMap p q r) z (0, 1, 0, 0) (0, 1, 0, 0)) =
      fun z ↦ ((p + q + r - 1) * p) * Real.exp (2 * (p - 1) * z.1) := funext fun z ↦ by rw [kasner_ricciForm]; simp; ring
  have h2 : (fun z ↦ ricciForm (Kasner.christoffelMap p q r) z (1, 0, 0, 0) (0, 1, 0, 0)) = fun _ ↦ 0 :=
    funext fun z ↦ by rw [kasner_ricciForm]; simp
  rw [covDerivForm_apply, covDerivForm_apply, fderiv_apply_apply hd, fderiv_apply_apply hd, h1, h2,
    ((hasFDerivAt_exp (2 * (p - 1)) a).const_mul ((p + q + r - 1) * p)).fderiv]
  simp only [kasner_ricciForm]
  simp [Kasner.christoffelMap, Kasner.christoffelConst, tensorVec_apply, ds_apply, dx_apply, dy_apply, dz_apply]
  ring

/-- For the exponents `(2, 3, 5)`, distinct, the two sides are equal and not `0`: they are `-56 e^{2s}`. -/
theorem kasner_divCurvature_ne_zero (a : Kasner.Space) :
    Kasner.form 2 3 5 a (divCurvature (Kasner.form 2 3 5) a (0, 1, 0, 0) (0, 1, 0, 0)) (1, 0, 0, 0) = -56 * Real.exp (2 * a.1) ∧
      divCurvature (Kasner.form 2 3 5) a (0, 1, 0, 0) ≠ 0 := by
  have h : Kasner.form 2 3 5 a (divCurvature (Kasner.form 2 3 5) a (0, 1, 0, 0) (0, 1, 0, 0)) (1, 0, 0, 0) = -56 * Real.exp (2 * a.1) := by
    rw [kasner_divCurvature]; norm_num; ring
  refine ⟨h, fun h0 ↦ ?_⟩
  rw [h0] at h
  have := Real.exp_pos (2 * a.1)
  simp at h

/-! ### A Ricci-flat metric that is not flat -/

variable {p q r}

/-- **Kasner's Ricci-flat metrics have a Riemann tensor without divergence**, on the manifold. -/
theorem kasner_divRiemann (h1 : p + q + r = 1) (h2 : p ^ 2 + q ^ 2 + r ^ 2 = 1) (a j : Kasner.Space) : (kasner p q r).divRiemann a j = 0 :=
  Metric.divRiemann_eq_zero_of_isRicciFlat (kasner_isCkMetric p q r 3) (isRicciFlat_kasner h1 h2) j

theorem kasner_ricciTrace_eq_zero (h1 : p + q + r = 1) (h2 : p ^ 2 + q ^ 2 + r ^ 2 = 1) (a : Kasner.Space) :
    ricciTrace (curvature (christoffel (Kasner.form p q r)) a) = 0 := by
  rw [christoffel_kasnerForm]
  refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
  refine (kasner_ricciForm p q r a v w).trans ?_
  rw [h1, h2]; simp

/-- **`∇R` is not `0`**: `(∇_s R)(∂_s, ∂_x)∂_s = -2 p (p - 1) ∂_x`. So for the exponents `(2/3, 2/3, -1/3)` the divergence vanishes and `∇R` does
not. -/
theorem kasner_covCurvature_sxs (a : Kasner.Space) :
    covCurvature (Kasner.christoffelMap p q r) a (1, 0, 0, 0) (1, 0, 0, 0) (0, 1, 0, 0) (1, 0, 0, 0) = (0, -2 * p * (p - 1), 0, 0) := by
  have h : ∀ z, curvature (Kasner.christoffelMap p q r) z (1, 0, 0, 0) (0, 1, 0, 0) (1, 0, 0, 0) = (0, p * (p - 1), 0, 0) := fun z ↦ by
    rw [curvature_apply, Kasner.fderiv_christoffelMap]
    ext <;> simp [Kasner.christoffelMap, Kasner.christoffelConst, tensorVec_apply, ds_apply, dx_apply, dy_apply, dz_apply]
    ring
  have g1 : Kasner.christoffelMap p q r a (1, 0, 0, 0) (1, 0, 0, 0) = (1, 0, 0, 0) := by
    simp [Kasner.christoffelMap, Kasner.christoffelConst, tensorVec_apply, ds_apply, dx_apply, dy_apply, dz_apply]
  have g2 : Kasner.christoffelMap p q r a (1, 0, 0, 0) (0, 1, 0, 0) = p • ((0, 1, 0, 0) : Kasner.Space) := by
    simp [Kasner.christoffelMap, Kasner.christoffelConst, tensorVec_apply, ds_apply, dx_apply, dy_apply, dz_apply]
  have g3 : ((0, p * (p - 1), 0, 0) : Kasner.Space) = (p * (p - 1)) • ((0, 1, 0, 0) : Kasner.Space) := by simp
  rw [covCurvature_apply, fderiv_end_apply (kasner_curvature_differentiableAt p q r a), funext h, h, g1, g2, map_smul, smul_apply, h, g3,
    map_smul, g2]
  ext <;> simp
  ring

/-! ### An instance of the equations of evolution -/

/-- The orthonormal frame `e^{-s} ∂_s, e^{-ps} ∂_x, e^{-qs} ∂_y, e^{-rs} ∂_z` of Kasner's metric. -/
def Kasner.frame (p q r : ℝ) (a : Kasner.Space) : Kasner.Space →L[ℝ] Kasner.Space :=
  Real.exp (-1 * a.1) • ds.smulRight (1, 0, 0, 0) + Real.exp (-p * a.1) • dx.smulRight (0, 1, 0, 0) +
    Real.exp (-q * a.1) • dy.smulRight (0, 0, 1, 0) + Real.exp (-r * a.1) • dz.smulRight (0, 0, 0, 1)

theorem Kasner.frame_apply (a v : Kasner.Space) : Kasner.frame p q r a v =
    (Real.exp (-1 * a.1) * v.1, Real.exp (-p * a.1) * v.2.1, Real.exp (-q * a.1) * v.2.2.1, Real.exp (-r * a.1) * v.2.2.2) := by
  ext <;> simp [Kasner.frame, ds_apply, dx_apply, dy_apply, dz_apply]

theorem Kasner.contDiff_frame (n : ℕ∞ω) : ContDiff ℝ n (Kasner.frame p q r) := by
  have h : ∀ (c : ℝ), ContDiff ℝ n fun a : Space ↦ Real.exp (c * a.1) := fun c ↦ (contDiff_const.mul contDiff_fst).exp
  exact ((((h (-1)).smul contDiff_const).add ((h (-p)).smul contDiff_const)).add
    ((h (-q)).smul contDiff_const)).add ((h (-r)).smul contDiff_const)

theorem Kasner.isInvertible_frame (a : Kasner.Space) : (Kasner.frame p q r a).IsInvertible := by
  have h : ∀ c : ℝ, Real.exp (-(c * a.1)) * Real.exp (c * a.1) = 1 := fun c ↦ by rw [← Real.exp_add]; simp
  have h' : ∀ c x : ℝ, Real.exp (-(c * a.1)) * (Real.exp (c * a.1) * x) = x := fun c x ↦ by rw [← mul_assoc, h, one_mul]
  have h'' : ∀ c x : ℝ, Real.exp (c * a.1) * (Real.exp (-(c * a.1)) * x) = x := fun c x ↦ by rw [← mul_assoc, mul_comm (Real.exp _), h, one_mul]
  refine .of_inverse (g := Real.exp (1 * a.1) • ds.smulRight (1, 0, 0, 0) + Real.exp (p * a.1) • dx.smulRight (0, 1, 0, 0) +
    Real.exp (q * a.1) • dy.smulRight (0, 0, 1, 0) + Real.exp (r * a.1) • dz.smulRight (0, 0, 0, 1))
    (ContinuousLinearMap.ext fun v ↦ ?_) (ContinuousLinearMap.ext fun v ↦ ?_)
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [Kasner.frame, ds_apply, dx_apply, dy_apply, dz_apply, h'', -one_mul]
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [Kasner.frame, ds_apply, dx_apply, dy_apply, dz_apply, h', -one_mul]

/-- `ω(e₀) = 0`: the frame is parallel along `∂_s`. -/
theorem Kasner.frameConn_frame (a : Kasner.Space) : frameConn (christoffel (Kasner.form p q r)) (Kasner.frame p q r) a (Kasner.basis none) = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ (Kasner.isInvertible_frame (p := p) (q := q) (r := r) a).injective ?_
  have h : HasFDerivAt (Kasner.frame p q r) _ a :=
    ((((hasFDerivAt_exp (-1) a).smul_const (ds.smulRight (1, 0, 0, 0))).add ((hasFDerivAt_exp (-p) a).smul_const (dx.smulRight (0, 1, 0, 0)))).add
      ((hasFDerivAt_exp (-q) a).smul_const (dy.smulRight (0, 0, 1, 0)))).add ((hasFDerivAt_exp (-r) a).smul_const (dz.smulRight (0, 0, 0, 1)))
  rw [frame_conn_spec (Kasner.isInvertible_frame a), h.fderiv, christoffel_kasnerForm, Kasner.basis_none, zero_apply, map_zero]
  ext <;> simp [Kasner.frame_apply, Kasner.christoffelMap, Kasner.christoffelConst, tensorVec_apply, ds_apply, dx_apply, dy_apply, dz_apply] <;> ring

-- without this the unifier unfolds these definitions to the instances on `ℝ × ℝ × ℝ × ℝ`
attribute [local irreducible] Kasner.basis Kasner.frame Kasner.form frameConn frameCurvature christoffel

/-- **The equation of evolution of `𝓡(e₀, j)` holds on Kasner's Ricci-flat metrics**, all its hypotheses being satisfied, with `h` the identity matrix. -/
theorem kasner_fderiv_frameCurvature (h1 : p + q + r = 1) (h2 : p ^ 2 + q ^ 2 + r ^ 2 = 1) (a j : Kasner.Space) :
    fderiv ℝ (frameCurvature (christoffel (Kasner.form p q r)) (Kasner.frame p q r)) a (Kasner.frame p q r a (Kasner.basis none))
        (Kasner.basis none) j =
      ∑ i, ∑ k, (if i = k then (1 : ℝ) else 0) • fderiv ℝ (frameCurvature (christoffel (Kasner.form p q r)) (Kasner.frame p q r)) a
          (Kasner.frame p q r a (Kasner.basis (some i))) (Kasner.basis (some k)) j +
        ∑ i, ∑ k, (if i = k then (1 : ℝ) else 0) • connAct (frameCurvature (christoffel (Kasner.form p q r)) (Kasner.frame p q r) a)
          (frameConn (christoffel (Kasner.form p q r)) (Kasner.frame p q r) a (Kasner.basis (some i))) (Kasner.basis (some k)) j := by
  obtain ⟨d1, d2, d3⟩ := kasnerForm_data p q r a
  have e : ∀ c : ℝ, Real.exp (2 * c * a.1) * (Real.exp (-(c * a.1)) * Real.exp (-(c * a.1))) = 1 := fun c ↦ by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; ring_nf
  have e' := e 1
  simp only [mul_one, one_mul] at e'
  have d4 : ContDiffAt ℝ 1 (Kasner.frame p q r) a := (Kasner.contDiff_frame 1).contDiffAt
  have d5 : ∀ᶠ z in 𝓝 a, (Kasner.frame p q r z).IsInvertible := .of_forall Kasner.isInvertible_frame
  have d6 : ∀ᶠ z in 𝓝 a, ricciTrace (curvature (christoffel (Kasner.form p q r)) z) = 0 := .of_forall (kasner_ricciTrace_eq_zero h1 h2)
  have d7 := Kasner.frameConn_frame (p := p) (q := q) (r := r) a
  refine fderiv_frameCurvature_eq_div (h := fun i k ↦ if i = k then (1 : ℝ) else 0) d1 d2 d3 d4 d5 d6 Kasner.basis d7 ?_ (fun i ↦ ?_)
    (fun i k ↦ ?_) j
  · simp [Kasner.basis_none, Kasner.frame_apply, Kasner.form_apply, e']
  · fin_cases i <;> simp [Kasner.basis_none, Kasner.basis_zero, Kasner.basis_one, Kasner.basis_two, Kasner.frame_apply, Kasner.form_apply]
  · fin_cases i <;> fin_cases k <;>
      simp [Kasner.basis_zero, Kasner.basis_one, Kasner.basis_two, Kasner.frame_apply, Kasner.form_apply, e]

/-- **Its two sides are not `0`** for `p ∉ {0, 1}`: `∂_{e₀} 𝓡(e₀, e₁)e₀ = -2 p (p - 1) e^{-3s} e₁`. -/
theorem kasner_fderiv_frameCurvature_apply (a : Kasner.Space) :
    fderiv ℝ (frameCurvature (christoffel (Kasner.form p q r)) (Kasner.frame p q r)) a (Kasner.frame p q r a (Kasner.basis none))
        (Kasner.basis none) (Kasner.basis (some 0)) (Kasner.basis none) = (0, -2 * p * (p - 1) * Real.exp (-3 * a.1), 0, 0) := by
  obtain ⟨d1, d2, d3⟩ := kasnerForm_data p q r a
  have h := frame_covCurvature_spec (christoffel_data d1 d2 d3.self_of_nhds).1 (Kasner.contDiff_frame (p := p) (q := q) (r := r) 1).contDiffAt
    (.of_forall Kasner.isInvertible_frame) (Kasner.basis none) (Kasner.basis none) (Kasner.basis (some 0)) (Kasner.basis none)
  have d7 := Kasner.frameConn_frame (p := p) (q := q) (r := r) a
  rw [frameCovCurvature_apply, d7, map_zero, add_zero] at h
  refine (Kasner.isInvertible_frame (p := p) (q := q) (r := r) a).injective (h.trans ?_)
  have k1 : Kasner.frame p q r a (Kasner.basis none) = Real.exp (-1 * a.1) • ((1, 0, 0, 0) : Kasner.Space) := by
    ext <;> simp [Kasner.basis_none, Kasner.frame_apply]
  have k2 : Kasner.frame p q r a (Kasner.basis (some 0)) = Real.exp (-p * a.1) • ((0, 1, 0, 0) : Kasner.Space) := by
    ext <;> simp [Kasner.basis_zero, Kasner.frame_apply]
  have k3 : Real.exp (-3 * a.1) = Real.exp (-1 * a.1) * Real.exp (-1 * a.1) * Real.exp (-1 * a.1) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [k1, k2, christoffel_kasnerForm]
  simp only [map_smul, smul_apply, kasner_covCurvature_sxs, Kasner.frame_apply, k3]
  ext <;> simp
  ring

end Lorentz
