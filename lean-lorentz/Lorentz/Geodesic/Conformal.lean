import Lorentz.Geodesic.CausalCharacter

/-!
# A curved test: the metrics `e^{2f} η`

Minkowski space has `Γ = 0`, so it cannot detect a wrong sign or factor in the Christoffel map. The
conformally flat metrics do.

* `christoffel_conformal`: for a constant bilinear form `η` with an invertible flat map and `f`
  differentiable, the Christoffel map of `e^{2f} η` is the textbook one,
  `Γ(v, w) = df(w) v + df(v) w - η(v, w) ∇f`, where `∇f` represents `df` for `η`.
* `conformalMinkowski F f`: the Lorentzian metric `e^{2f} (-dt² + |dx|²)` on `ℝ × F`, `f` continuous;
  C^n when `f` is. `conformalMinkowski_christoffelIn` is the formula for it, `F` a Hilbert space.
* `conformalMinkowski_not_isGeodesicOn`: for `e^{2x} (-dt² + dx²)` on `ℝ × ℝ` the coordinate line
  `t ↦ (t, 0)` is not a geodesic. There `Γ(∂_t, ∂_t) = ∂_x` (`conformalMinkowski_christoffelIn_dt`):
  a free particle at rest falls towards the smaller `x`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `f` differentiable at the point | ✓ carried, for the formula |
| `F` complete | ✓ carried, for the formula: `∇f` is given by the Riesz representation |

## SCOPE (disclosed)

A test of `christoffel`, not a theory of conformal changes: `η` is constant.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

section Model

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Christoffel map of `e^{2f} η`**, `η` constant:
`Γ(v, w) = df(w) v + df(v) w - η(v, w) ∇f`. -/
theorem christoffel_conformal {η : E →L[ℝ] E →L[ℝ] ℝ} (hη : η.IsInvertible)
    {f : E → ℝ} {y : E} (hf : DifferentiableAt ℝ f y) (v w : E) :
    christoffel (fun z ↦ Real.exp (2 * f z) • η) y v w =
      fderiv ℝ f y w • v + fderiv ℝ f y v • w - η v w • η.inverse (fderiv ℝ f y) := by
  have hne : Real.exp (2 * f y) ≠ 0 := (Real.exp_pos _).ne'
  have hinv : (Real.exp (2 * f y) • η).IsInvertible := by
    obtain ⟨A, hA⟩ := hη
    refine ⟨A.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hne)), ?_⟩
    ext a b
    simp [← hA, Units.smul_def]
  have hD : HasFDerivAt (fun z ↦ Real.exp (2 * f z) • η)
      ((Real.exp (2 * f y) • (2 : ℝ) • fderiv ℝ f y).smulRight η) y :=
    ((hf.hasFDerivAt.const_mul 2).exp).smul_const η
  refine ((eq_christoffel_iff (B := fun z ↦ Real.exp (2 * f z) • η) hinv v w _).2 fun u ↦ ?_).symm
  rw [hD.fderiv]
  simp only [smul_apply, map_add, map_sub, map_smul, add_apply, sub_apply, smulRight_apply,
    smul_eq_mul, hη.self_apply_inverse]
  ring

end Model

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option backward.isDefEq.respectTransparency false in
/-- A C^n field of bilinear forms on a vector space is a C^n section. -/
theorem contMDiff_form {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {n : ℕ∞ω} (hB : ContDiff ℝ n B) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x : E ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : E ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
        x (B x)) := by
  intro x
  rw [contMDiffAt_section]
  convert! hB.contMDiff.contMDiffAt (x := x)
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

/-- The Lorentzian metric `e^{2f} (-dt² + |dx|²)` on `ℝ × F`. -/
def conformalMinkowski (f : ℝ × F → ℝ) (hf : Continuous f) : Metric (ℝ × F) (ℝ × F) where
  val x := Real.exp (2 * f x) • minkowskiForm F
  symm x v w := congrArg (Real.exp (2 * f x) * ·) ((minkowski F).symm x v w)
  signature x := by
    obtain ⟨t, ht, h⟩ := (minkowski F).signature x
    refine ⟨t, mul_neg_of_pos_of_neg (Real.exp_pos _) ht, fun v hv hv0 ↦
      mul_pos (Real.exp_pos _) (h v ?_ hv0)⟩
    exact (mul_eq_zero.1 hv).resolve_left (Real.exp_pos _).ne'
  contMDiff_zero := contMDiff_form
    (contDiff_zero.2 ((Real.continuous_exp.comp (hf.const_mul 2)).smul continuous_const))

variable {F} {f : ℝ × F → ℝ}

theorem conformalMinkowski_isCkMetric (hf : Continuous f) {n : ℕ∞ω} (h : ContDiff ℝ n f) :
    (conformalMinkowski F f hf).IsCkMetric n :=
  contMDiff_form (((contDiff_const.mul h).exp).smul contDiff_const)

theorem conformalMinkowski_coordIn_refl (hf : Continuous f) :
    (conformalMinkowski F f hf).coordIn (OpenPartialHomeomorph.refl (ℝ × F)) =
      fun y ↦ Real.exp (2 * f y) • minkowskiForm F := by
  funext y
  have h : Metric.dsymm (OpenPartialHomeomorph.refl (ℝ × F)) y = .id ℝ (ℝ × F) := mfderiv_id
  rw [Metric.coordIn, h]
  rfl

/-- The Christoffel map of `e^{2f} (-dt² + |dx|²)`, with `∇f` the gradient for Minkowski's form. -/
theorem conformalMinkowski_christoffelIn [CompleteSpace F] (hf : Continuous f) {y : ℝ × F}
    (hy : DifferentiableAt ℝ f y) (v w : ℝ × F) :
    (conformalMinkowski F f hf).christoffelIn (OpenPartialHomeomorph.refl (ℝ × F)) y v w =
      fderiv ℝ f y w • v + fderiv ℝ f y v • w -
        minkowskiForm F v w • (minkowskiForm F).inverse (fderiv ℝ f y) := by
  rw [Metric.christoffelIn, conformalMinkowski_coordIn_refl]
  exact christoffel_conformal ((minkowski_isStrong F).isInvertible y) hy v w

/-- For `e^{2x} (-dt² + dx²)`, `Γ(∂_t, ∂_t) = ∂_x`. -/
theorem conformalMinkowski_christoffelIn_dt (y : ℝ × ℝ) :
    (conformalMinkowski ℝ Prod.snd continuous_snd).christoffelIn
      (OpenPartialHomeomorph.refl (ℝ × ℝ)) y (1, 0) (1, 0) = (0, 1) := by
  have h1 : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) y = .snd ℝ ℝ ℝ := fderiv_snd
  have h2 : (minkowskiForm ℝ).inverse (.snd ℝ ℝ ℝ) = ((0, 1) : ℝ × ℝ) := by
    have hinv : (minkowskiForm ℝ).IsInvertible := (minkowski_isStrong ℝ).isInvertible y
    refine hinv.injective ?_
    rw [hinv.self_apply_inverse]
    ext <;> simp
  rw [conformalMinkowski_christoffelIn continuous_snd differentiableAt_snd, h1, h2]
  simp

/-- **A coordinate line that is not a geodesic**: `t ↦ (t, 0)` for `e^{2x} (-dt² + dx²)`. -/
theorem conformalMinkowski_not_isGeodesicOn :
    ¬ (conformalMinkowski ℝ Prod.snd continuous_snd).IsGeodesicOn (fun t : ℝ ↦ (t, (0 : ℝ))) univ :=
  fun h ↦ by
  obtain ⟨U, hU, -, v, hv⟩ := h 0 (mem_univ 0)
  rw [Metric.isIntegralCurveOn_sprayIn_iff] at hv
  simp only [chartAt_self_eq, univ_inter] at hv
  -- the velocity is constant near `0`, so its derivative is `0`
  have hv1 : v =ᶠ[𝓝 0] fun _ ↦ ((1, 0) : ℝ × ℝ) := by
    filter_upwards [eventually_mem_nhds_iff.2 hU] with s hs
    have h1 : HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) (v s) s :=
      (hv s (mem_of_mem_nhds hs)).1.hasDerivAt hs
    exact h1.unique ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))
  have h2 := (hv 0 (mem_of_mem_nhds hU)).2.hasDerivAt hU
  rw [hv1.self_of_nhds, conformalMinkowski_christoffelIn_dt] at h2
  have h3 := h2.unique ((hasDerivAt_const (0 : ℝ) ((1, 0) : ℝ × ℝ)).congr_of_eventuallyEq hv1)
  simp at h3

end Lorentz
