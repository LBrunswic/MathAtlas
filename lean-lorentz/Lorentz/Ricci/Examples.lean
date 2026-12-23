import Lorentz.Ricci.Class
import Lorentz.Geodesic.Conformal
import Lorentz.VacuumRestart.Flat

/-!
# Metrics that are Ricci-flat and a metric that is not

Target T-lor-ricci (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* `minkowski_riemann`, `isRicciFlat_minkowski`: Minkowski space `ℝ × F` has no curvature.
* `IsFlatMetric.isRicciFlat`: **the flat metrics are Ricci-flat.**
* `conformalMinkowski_snd_riemann`: `e^{2x} (-dt² + dx²)` has no curvature, though its Christoffel map is not `0`. It tests the
  quadratic terms of the curvature.
* `curvedPlane_ricci`, `curvedPlane_ricci_eq`: **for `g = e^{x²} (-dt² + dx²)` on `ℝ × ℝ`, `Ric = dt² - dx² = -e^{-x²} g` at every point**. So the
  metric is not Ricci-flat (`not_isRicciFlat_curvedPlane`), and its restriction to a nonempty open set never is
  (`not_isRicciFlat_curvedPlane_restrict`). It is analytic, so it is the equation `Ric = 0` that fails, not the class C².
* `exists_not_isRicciFlat`: the class is not that of all smooth metrics.

The value agrees with the textbook one in dimension two (from memory): `Ric(e^{2f} η) = -(□_η f) η`, here with `f = x²/2` and `□_η f = 1`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| none printed: these are instances | Minkowski space over any inner product space for `minkowski_riemann`; `F` finite-dimensional for the flat metrics |

## SCOPE (disclosed)

A metric that is Ricci-flat and not flat is in `Ricci/Kasner`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

/-! ### Minkowski space and the flat metrics -/

section Flat

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Minkowski space has no curvature.** -/
theorem minkowski_riemann (x : ℝ × F) : (minkowski F).riemann x = 0 := by
  have h1 : (minkowski F).coordIn (OpenPartialHomeomorph.refl (ℝ × F)) = fun _ ↦ minkowskiForm F := by
    funext y
    have h : Metric.dsymm (OpenPartialHomeomorph.refl (ℝ × F)) y = .id ℝ (ℝ × F) := mfderiv_id
    rw [Metric.coordIn, h]
    rfl
  have h2 : (minkowski F).christoffelIn (OpenPartialHomeomorph.refl (ℝ × F)) = fun _ ↦ 0 := by
    funext y
    rw [Metric.christoffelIn, h1]
    exact christoffel_of_eventuallyEq_const (B₀ := minkowskiForm F) .rfl
  change (minkowski F).curvatureIn (chartAt (ℝ × F) x) (chartAt (ℝ × F) x x) = 0
  rw [chartAt_self_eq, Metric.curvatureIn, h2]
  exact curvature_of_eventuallyEq_zero .rfl

/-- **Minkowski space is Ricci-flat.** -/
theorem isRicciFlat_minkowski : IsRicciFlat (ℝ × F) (minkowski F) := by
  refine ⟨minkowski_isCkMetric F 2, fun x ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_⟩
  rw [Metric.ricci_apply, minkowski_riemann]
  exact map_zero _

variable {F}

/-- **The flat metrics are Ricci-flat.** -/
theorem IsFlatMetric.isRicciFlat [FiniteDimensional ℝ F] {M : Type v} [TopologicalSpace M] [ChartedSpace (ℝ × F) M]
    [IsManifold 𝓘(ℝ, ℝ × F) 1 M] [IsManifold 𝓘(ℝ, ℝ × F) 3 M] {g : Metric (ℝ × F) M} (hg : g.IsCkMetric 2)
    (h : IsFlatMetric F M g) : IsRicciFlat M g :=
  isRicciFlat_of_isLocallyIsometricTo rfl (isRicciFlat_minkowski F)
    (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) hg h

end Flat

/-! ### Two conformal metrics on the plane -/

section Plane

/-- `(v, w) ↦ w_x v + v_x w - η(v, w) ∂_x`, the Christoffel map of `e^{2x} (-dt² + dx²)`. -/
def planeChristoffel : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((snd ℝ ℝ ℝ).smulRight (.id ℝ (ℝ × ℝ))).flip + (snd ℝ ℝ ℝ).smulRight (.id ℝ (ℝ × ℝ)) -
    ((smulRightL ℝ (ℝ × ℝ) (ℝ × ℝ)).flip (0, 1)) ∘L minkowskiForm ℝ

theorem planeChristoffel_apply (v w : ℝ × ℝ) :
    planeChristoffel v w = w.2 • v + v.2 • w - minkowskiForm ℝ v w • (0, 1) := rfl

theorem minkowskiForm_inverse_snd : (minkowskiForm ℝ).inverse (snd ℝ ℝ ℝ) = ((0, 1) : ℝ × ℝ) := by
  have hinv : (minkowskiForm ℝ).IsInvertible := (minkowski_isStrong ℝ).isInvertible (0 : ℝ × ℝ)
  refine hinv.injective ?_
  rw [hinv.self_apply_inverse]
  ext <;> simp

/-- The trace of an endomorphism of the plane. -/
theorem trace_plane (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) : LinearMap.trace ℝ (ℝ × ℝ) A = (A (1, 0)).1 + (A (0, 1)).2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.finTwoProd ℝ), Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- **`e^{2x} (-dt² + dx²)` has no curvature**, though its Christoffel map is not `0`. -/
theorem conformalMinkowski_snd_riemann (x : ℝ × ℝ) :
    (conformalMinkowski ℝ Prod.snd continuous_snd).riemann x = 0 := by
  have h2 : (conformalMinkowski ℝ Prod.snd continuous_snd).christoffelIn (OpenPartialHomeomorph.refl (ℝ × ℝ)) =
      fun _ ↦ planeChristoffel := by
    funext y
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    have h1 : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) y = .snd ℝ ℝ ℝ := fderiv_snd
    rw [conformalMinkowski_christoffelIn continuous_snd differentiableAt_snd, h1, minkowskiForm_inverse_snd]
    rfl
  change (conformalMinkowski ℝ Prod.snd continuous_snd).curvatureIn (chartAt (ℝ × ℝ) x) (chartAt (ℝ × ℝ) x x) = 0
  rw [chartAt_self_eq, Metric.curvatureIn, h2]
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ContinuousLinearMap.ext fun c ↦ ?_
  rw [curvature_apply]
  ext <;> simp [planeChristoffel_apply] <;> ring

/-- The metric `e^{x²} (-dt² + dx²)` on the plane. -/
def curvedPlane : Metric (ℝ × ℝ) (ℝ × ℝ) := conformalMinkowski ℝ (fun p ↦ p.2 ^ 2 / 2) (by fun_prop)

theorem curvedPlane_isCkMetric (n : ℕ∞ω) : curvedPlane.IsCkMetric n :=
  conformalMinkowski_isCkMetric _ (by fun_prop)

theorem curvedPlane_val (x v w : ℝ × ℝ) :
    curvedPlane.form x v w = Real.exp (x.2 ^ 2) * (-(v.1 * w.1) + v.2 * w.2) := by
  change Real.exp (2 * (x.2 ^ 2 / 2)) * minkowskiForm ℝ v w = _
  rw [minkowskiForm_apply, mul_div_cancel₀ _ two_ne_zero]
  simp [mul_comm]

theorem curvedPlane_christoffelIn : curvedPlane.christoffelIn (OpenPartialHomeomorph.refl (ℝ × ℝ)) =
    fun y ↦ y.2 • planeChristoffel := by
  funext y
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2) (y.2 • snd ℝ ℝ ℝ) y := by
    have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).pow 2).mul_const (1 / 2 : ℝ)
    refine (h.congr_of_eventuallyEq (.of_forall fun p ↦ ?_)).congr_fderiv ?_
    · simp [div_eq_mul_inv]
    · ext <;> simp
  rw [curvedPlane, conformalMinkowski_christoffelIn _ h1.differentiableAt, h1.fderiv, map_smul,
    minkowskiForm_inverse_snd]
  change _ = y.2 • planeChristoffel v w
  rw [planeChristoffel_apply]
  ext <;> simp <;> ring

/-- **The Ricci tensor of `e^{x²} (-dt² + dx²)` is `dt² - dx²`**, at every point. -/
theorem curvedPlane_ricci (x v w : ℝ × ℝ) :
    (curvedPlane.ricci x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ →ₗ[ℝ] ℝ) v w = v.1 * w.1 - v.2 * w.2 := by
  have h1 : fderiv ℝ (fun y : ℝ × ℝ ↦ y.2 • planeChristoffel) x = (snd ℝ ℝ ℝ).smulRight planeChristoffel :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).smul_const planeChristoffel).fderiv
  change ricciTrace (curvedPlane.curvatureIn (chartAt (ℝ × ℝ) x) (chartAt (ℝ × ℝ) x x)) v w = _
  rw [chartAt_self_eq, Metric.curvatureIn, curvedPlane_christoffelIn, ricciTrace_apply, trace_plane,
    OpenPartialHomeomorph.refl_apply, id_eq, ricciEndo_apply, ricciEndo_apply, curvature_apply, curvature_apply, h1]
  simp [planeChristoffel_apply]
  ring

/-- `Ric = -e^{-x²} g` for `g = e^{x²} (-dt² + dx²)`. -/
theorem curvedPlane_ricci_eq (x v w : ℝ × ℝ) : (curvedPlane.ricci x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ →ₗ[ℝ] ℝ) v w =
    -Real.exp (-x.2 ^ 2) * curvedPlane.form x v w := by
  rw [curvedPlane_ricci, curvedPlane_val, ← mul_assoc, neg_mul, ← Real.exp_add]
  simp
  ring

/-- **`e^{x²} (-dt² + dx²)` is Ricci-flat on no nonempty open set.** -/
theorem not_isRicciFlat_curvedPlane_restrict (W : Opens (ℝ × ℝ)) [hW : Nonempty W] :
    ¬ IsRicciFlat W (curvedPlane.restrict W) := fun h ↦ by
  obtain ⟨x⟩ := hW
  have h1 := (Metric.ricci_restrict (curvedPlane_isCkMetric 2) W x).symm.trans (h.ricci_eq_zero x)
  have h2 := curvedPlane_ricci x.1 (1, 0) (1, 0)
  rw [h1] at h2
  have h3 : (0 : ℝ) = 1 * 1 - 0 * 0 := h2
  norm_num at h3

/-- **`e^{x²} (-dt² + dx²)` is not Ricci-flat.** -/
theorem not_isRicciFlat_curvedPlane : ¬ IsRicciFlat (ℝ × ℝ) curvedPlane := fun h ↦ by
  have h2 := curvedPlane_ricci 0 (1, 0) (1, 0)
  rw [h.ricci_eq_zero 0] at h2
  have h3 : (0 : ℝ) = 1 * 1 - 0 * 0 := h2
  norm_num at h3

/-- **The class of the Ricci-flat metrics is not that of all metrics**: an analytic metric on the plane is not in it. -/
theorem exists_not_isRicciFlat : ∃ g : Metric (ℝ × ℝ) (ℝ × ℝ), g.IsCkMetric ω ∧ ¬ IsRicciFlat (ℝ × ℝ) g :=
  ⟨curvedPlane, curvedPlane_isCkMetric ω, not_isRicciFlat_curvedPlane⟩

end Plane

end Lorentz
