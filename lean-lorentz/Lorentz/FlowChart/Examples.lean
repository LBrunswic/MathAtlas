import Lorentz.FlowChart.Orbits
import Lorentz.C0ConeSandwich.Examples

/-!
# Proposition 2.8 for a metric that is not C¹ and a field that is not constant

Tests for T-loc-c0-flow-chart. No label is marked. The metric is `rootMetric = -(1 + √|x|) dt² + dx²` on the plane, continuous, neither C¹
nor locally Lipschitz (`Lorentz.C0ConeSandwich.Examples`); the field is `tiltField (t, x) = (1 + x², x)`:

* `tiltField` is smooth, timelike everywhere, future-directed, and not constant: it is `(1, 0)` at the origin and `(2, 1)` at `(0, 1)`;
* `tilt_instance`: at every point both have a smooth flow chart with timelike connected orbits;
* `coord_instance`: the same metric and field on `ℝ²` as `EuclideanSpace ℝ (Fin 2)`, where the printed statement,
  `TimeOrientation.sbierski_proposition_2_8`, applies word for word;
* `neg_tilt_instance`: so has the past-directed field `-tiltField`, and in every flow chart of it centred at `p` no point `(x₀, 0)`
  with `x₀ ≥ 0` is in `I⁺(p)`. The choice `x₀⁺ ∈ [0, Δ)`, `(x₀⁺, x) ∈ I⁺(0)` of the printed proof is for a future-directed `T`.

## Hypothesis checklist

| hypothesis tested | here |
|---|---|
| `g` continuous, no more | ✓ `rootMetric` |
| `T` smooth and globally timelike | ✓ `contMDiff_tiltField`, `tiltField_isFutureTimelike` |

## SCOPE (disclosed)

* The charts come from the theorem; no explicit formula for them is given.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Relation
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

/-- The field `(1 + x²) ∂_t + x ∂_x` of the plane. -/
def tiltField (p : ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := ((1 + p.2 ^ 2, p.2) : ℝ × ℝ)

theorem contMDiff_tiltField (n : ℕ∞ω) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent n
    (fun p ↦ (⟨p, tiltField p⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
  contMDiff_vectorSpace_iff_contDiff.2 (by unfold tiltField; fun_prop)

/-- The opposite field is smooth too. -/
theorem contMDiff_neg_tiltField (n : ℕ∞ω) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent n
    (fun p ↦ (⟨p, -tiltField p⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := by
  have h : ContDiff ℝ n fun p : ℝ × ℝ ↦ -((1 + p.2 ^ 2, p.2) : ℝ × ℝ) := by fun_prop
  exact contMDiff_vectorSpace_iff_contDiff.2 h

theorem tiltField_isFutureTimelike (p : ℝ × ℝ) : rootTime.IsFutureTimelike (tiltField p) := by
  refine rootTime_isFutureTimelike_iff.2 ⟨?_, ?_⟩
  · change p.2 * p.2 < (1 + √|p.2|) * ((1 + p.2 ^ 2) * (1 + p.2 ^ 2))
    have h := Real.sqrt_nonneg |p.2|
    nlinarith [sq_nonneg p.2, mul_nonneg h (mul_self_nonneg (1 + p.2 ^ 2)), sq_nonneg (p.2 ^ 2)]
  · change 0 < 1 + p.2 ^ 2
    positivity

theorem neg_tiltField_isPastTimelike (p : ℝ × ℝ) : rootTime.IsPastTimelike (-tiltField p) := by
  have h := tiltField_isFutureTimelike p
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    simpa [Metric.IsTimelike] using h1
  · have h2 := h.2
    simpa using h2

/-- `t` increases along `≪` for `rootMetric`. -/
theorem rootTime_fst_lt {p q : ℝ × ℝ} (h : rootTime.causality.lt ⊤ p q) : p.1 < q.1 := by
  have hstep : ∀ {p q : ℝ × ℝ}, rootTime.TimelikeStep ⊤ p q → p.1 < q.1 := by
    rintro p q ⟨γ, hγ⟩
    refine TimeOrientation.IsArc.lt_of_mfderiv_pos (f := fun x : ℝ × ℝ ↦ x.1)
      (fun x _ ↦ hasFDerivAt_fst.hasMFDerivAt.mdifferentiableAt) (fun x _ v hv ↦ ?_) hγ
    rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := x)).hasMFDerivAt.mfderiv]
    exact (rootTime_isFutureTimelike_iff.1 hv).2
  have h' : TransGen (rootTime.TimelikeStep ⊤) p q := h
  clear h
  induction h' with
  | single h => exact hstep h
  | tail _ h ih => exact ih.trans (hstep h)

/-- **The instance**: a continuous metric that is not C¹, a smooth timelike field that is not constant, and at every point `p` a
smooth flow chart centred at `p` with timelike connected orbits. -/
theorem tilt_instance :
    ¬ rootMetric.IsCkMetric 1 ∧ (tiltField (0, 0) : ℝ × ℝ) = (1, 0) ∧ (tiltField (0, 1) : ℝ × ℝ) = (2, 1) ∧
      ∀ p : ℝ × ℝ, ∃ (Δ ε : ℝ) (φ : OpenPartialHomeomorph (ℝ × ℝ) (CoordSpace 1)),
        IsFlowChart tiltField ∞ Δ ε p φ ∧ rootTime.HasTimelikeConnectedOrbits ∞ Δ ε φ := by
  refine ⟨rootMetric_not_isLocallyLipschitz.2, by simp [tiltField], by simp [tiltField]; norm_num, fun p ↦ ?_⟩
  obtain ⟨Δ, ε, φ, h, -, h1⟩ := rootTime.exists_flowChart_connected (d := 1) (n := ⊤) (by simp) (by simp) isOpen_univ
    (contMDiff_tiltField _).contMDiffOn (mem_univ p) (tiltField_isFutureTimelike p).1 univ_mem
  exact ⟨Δ, ε, φ, h, h1⟩

/-- **The same for the past-directed field `-tiltField`**; in every flow chart of it centred at `p`, a point `(s, 0)` with `0 ≤ s < Δ` is
not in `I⁺(p)`. -/
theorem neg_tilt_instance (p : ℝ × ℝ) :
    (∃ (Δ ε : ℝ) (φ : OpenPartialHomeomorph (ℝ × ℝ) (CoordSpace 1)),
        IsFlowChart (fun q ↦ -tiltField q) ∞ Δ ε p φ ∧ rootTime.HasTimelikeConnectedOrbits ∞ Δ ε φ) ∧
      ∀ (Δ ε : ℝ) (φ : OpenPartialHomeomorph (ℝ × ℝ) (CoordSpace 1)), IsFlowChart (fun q ↦ -tiltField q) ∞ Δ ε p φ →
        ∀ s ∈ Ico 0 Δ, φ.symm (flowPoint s fun _ ↦ 0) ∉ rootTime.timelikeFuture ∞ p := by
  constructor
  · obtain ⟨Δ, ε, φ, h, -, h1⟩ := rootTime.exists_flowChart_connected (d := 1) (n := ⊤) (by simp) (by simp) isOpen_univ
      (contMDiff_neg_tiltField _).contMDiffOn (mem_univ p) (neg_tiltField_isPastTimelike p).1 univ_mem
    exact ⟨Δ, ε, φ, h, h1⟩
  · intro Δ ε φ h s hs hlt
    have h1 := h.closed_curve_of_past (by simp) rootTime (fun q _ ↦ neg_tiltField_isPastTimelike q) hs hlt
    exact lt_irrefl _ (rootTime_fst_lt ((TimeOrientation.curveLt_iff (by simp)).1 h1))

/-! ## The same on `EuclideanSpace ℝ (Fin 2)`, for the printed statement -/

/-- The form of `rootMetric` in the coordinates `x = (x₀, x₁)`. -/
def coordRootField (x : CoordSpace 1) : CoordSpace 1 →L[ℝ] CoordSpace 1 →L[ℝ] ℝ :=
  (rootField (planeCoord.symm x)).bilinearComp (planeCoord.symm : CoordSpace 1 →L[ℝ] ℝ × ℝ)
    (planeCoord.symm : CoordSpace 1 →L[ℝ] ℝ × ℝ)

theorem coordRootField_apply (x v w : CoordSpace 1) :
    coordRootField x v w = rootField (planeCoord.symm x) (planeCoord.symm v) (planeCoord.symm w) := rfl

/-- `-(1 + √|x₁|) dx₀² + dx₁²` on `ℝ²`. -/
def coordRootMetric : Metric (CoordSpace 1) (CoordSpace 1) :=
  Metric.ofFormSpace coordRootField
    (fun x ↦ (isLorentzForm_diagForm (a := 1 + √|(planeCoord.symm x).2|) (by positivity) one_pos).bilinearComp
      (Q := planeCoord) (fun v ↦ planeCoord.symm_apply_apply v) fun v hv ↦ planeCoord.symm.map_eq_zero_iff.1 hv)
    (continuous_clm_apply.2 fun v ↦ continuous_clm_apply.2 fun w ↦
      ((continuous_rootField.comp planeCoord.symm.continuous).clm_apply continuous_const).clm_apply continuous_const)

theorem coordRootMetric_not_isCkMetric : ¬ coordRootMetric.IsCkMetric 1 := by
  intro h
  have h1 : ContDiff ℝ 1 coordRootField := (Metric.ofFormSpace_isCkMetric_iff _ _ _ _).1 h
  refine rootMetric_not_isLocallyLipschitz.2 ((Metric.ofFormSpace_isCkMetric_iff _ _ _ _).2 ?_)
  have h2 : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ -coordRootField (planeCoord p) (planeCoord (1, 0)) (planeCoord (1, 0)) :=
    (((h1.comp planeCoord.contDiff).clm_apply contDiff_const).clm_apply contDiff_const).neg
  have h3 : (fun p : ℝ × ℝ ↦ -coordRootField (planeCoord p) (planeCoord (1, 0)) (planeCoord (1, 0))) =
      fun p ↦ 1 + √|p.2| := by
    ext1 p
    rw [coordRootField_apply]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    simp [rootField]
  rw [h3] at h2
  exact contDiffOn_univ.1 (contDiffOn_diagForm h2.contDiffOn contDiffOn_const)

/-- The field `(1 + x₁²) ∂/∂x₀ + x₁ ∂/∂x₁`. -/
def coordTiltField (x : CoordSpace 1) : TangentSpace 𝓘(ℝ, CoordSpace 1) x := planeCoord (1 + x 1 ^ 2, x 1)

/-- The time orientation by `∂/∂x₀`. -/
def coordRootTime : TimeOrientation coordRootMetric :=
  TimeOrientation.ofFieldSpace (fun _ ↦ planeCoord (1, 0)) continuous_const fun x ↦ by
    change rootField (planeCoord.symm x) (planeCoord.symm (planeCoord (1, 0))) (planeCoord.symm (planeCoord (1, 0))) < 0
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact rootTime.timelike (planeCoord.symm x)

theorem coordTiltField_isTimelike (x : CoordSpace 1) : coordRootMetric.IsTimelike (coordTiltField x) := by
  change rootField (planeCoord.symm x) (planeCoord.symm (planeCoord (1 + x 1 ^ 2, x 1)))
    (planeCoord.symm (planeCoord (1 + x 1 ^ 2, x 1))) < 0
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (tiltField_isFutureTimelike (planeCoord.symm x)).1

/-- **An instance of the printed statement**: the hypotheses of `TimeOrientation.sbierski_proposition_2_8` hold for a metric that is not C¹ and
a field that is not constant. -/
theorem coord_instance : ¬ coordRootMetric.IsCkMetric 1 ∧
    (coordTiltField 0 : CoordSpace 1) ≠ (coordTiltField (planeCoord (0, 1)) : CoordSpace 1) ∧
    ∀ p : CoordSpace 1, ∃ (Δ ε : ℝ) (φ : OpenPartialHomeomorph (CoordSpace 1) (CoordSpace 1)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordSpace 1) ∞ (CoordSpace 1) ∧ IsFlowChart coordTiltField ∞ Δ ε p φ ∧
        coordRootTime.HasTimelikeConnectedOrbits ∞ Δ ε φ := by
  refine ⟨coordRootMetric_not_isCkMetric, fun h ↦ ?_, fun p ↦ coordRootTime.sbierski_proposition_2_8 ?_ coordTiltField_isTimelike p⟩
  · have h1 := congrArg (fun x : CoordSpace 1 ↦ x 1) h
    simp [coordTiltField] at h1
  · have h : ContDiff ℝ ∞ fun x : CoordSpace 1 ↦ planeCoord (1 + x 1 ^ 2, x 1) :=
      planeCoord.contDiff.comp (by fun_prop)
    exact contMDiff_vectorSpace_iff_contDiff.2 h

end Lorentz
