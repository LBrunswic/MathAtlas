import Lorentz.C0ConeSandwich.StronglyCausal

/-!
# A metric that is continuous and not Lipschitz, with its chart and its cones

Tests for T-loc-c0-cone-sandwich. No label is marked. The metric `-(1 + √|x|) dt² + dx²` of the plane, `rootMetric`:

* it is continuous, not locally Lipschitz, not C¹ (`rootMetric_not_isLocallyLipschitz`);
* `rootCurve`, `s ↦ (s, s² / 4)`, is a timelike curve that is not straight in the coordinates: Lemma 2.4 and Steps 1.1, 1.2
  apply to it (`rootMetric_lemma_2_4`);
* the coordinates `(t, x)` on `(-1/100, 1/100)²` are a near-Minkowskian chart with `δ = 7/64`
  (`planeChart_isNearMinkowskiChart`); `rootTime_cones` is one point in the future of the origin and one that is not.

## Hypothesis checklist

| hypothesis tested | here |
|---|---|
| `g` continuous, no more | ✓ `rootMetric` |
| `Metric.IsPiecewiseTimelikeCurve` | ✓ `rootCurve`, a smooth curve, no corner |
| `Metric.IsNearMinkowskiChart`, `IsFutureChart`, `IsChartOrientation` | ✓ `planeChart (1/100)`, `rootTime` |

## SCOPE (disclosed)

* That push-up fails for this metric, or that its light cones are not hypersurfaces, is not claimed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Relation
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

/-! ## 1. The metric `-(1 + √|x|) dt² + dx²` -/

/-- The field `-(1 + √|x|) dt² + dx²` of the plane. -/
def rootField (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := diagForm (1 + √|p.2|) 1

theorem continuous_rootField : Continuous rootField := by
  rw [← contDiff_zero (𝕜 := ℝ), ← contDiffOn_univ]
  exact contDiffOn_diagForm (contDiffOn_zero.2 (by fun_prop)) contDiffOn_const

/-- The metric `-(1 + √|x|) dt² + dx²` of the plane. -/
def rootMetric : Metric (ℝ × ℝ) (ℝ × ℝ) :=
  Metric.ofFormSpace rootField (fun _ ↦ isLorentzForm_diagForm (by positivity) one_pos) continuous_rootField

/-- **It is not locally Lipschitz**, hence not C¹. -/
theorem rootMetric_not_isLocallyLipschitz : ¬ rootMetric.IsLocallyLipschitz ∧ ¬ rootMetric.IsCkMetric 1 := by
  have h0 : ¬ rootMetric.IsLocallyLipschitz := by
    intro h
    obtain ⟨K, s, hs, hK⟩ := (Metric.ofFormSpace_isLocallyLipschitz_iff _ _ _).1 h (0, 0)
    obtain ⟨ρ, hρ, hball⟩ := _root_.Metric.mem_nhds_iff.1 hs
    -- `√x ≤ C x` for small `x > 0`
    set v : ℝ × ℝ := (1, 0)
    set C : ℝ := K * ‖v‖ * ‖v‖ + 1 with hC
    have hC0 : 0 < C := by positivity
    have key : ∀ x : ℝ, 0 < x → x < ρ → √x ≤ C * x := by
      intro x hx hxρ
      have h1 : ((0, x) : ℝ × ℝ) ∈ s := hball (by
        rw [_root_.Metric.mem_ball, Prod.dist_eq]
        simpa [abs_of_pos hx] using ⟨hρ, hxρ⟩)
      have h2 := hK.dist_le_mul _ h1 _ (mem_of_mem_nhds hs)
      have h3 : dist ((0, x) : ℝ × ℝ) (0, 0) = x := by
        rw [Prod.dist_eq]; simp [abs_of_pos hx, hx.le]
      rw [h3, dist_eq_norm] at h2
      have h4 := (rootField (0, x) - rootField (0, 0)).le_opNorm₂ v v
      have h5 : (rootField (0, x) - rootField (0, 0)) v v = -√x := by
        simp [rootField, v, abs_of_pos hx]
      rw [h5, norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h4
      calc √x ≤ ‖rootField (0, x) - rootField (0, 0)‖ * ‖v‖ * ‖v‖ := h4
        _ ≤ K * x * ‖v‖ * ‖v‖ := by gcongr
        _ ≤ C * x := by rw [hC]; nlinarith
    -- a contradiction at `x = y²`
    set y := min (√ρ / 2) (1 / (2 * C)) with hy
    have hy0 : 0 < y := lt_min (by positivity) (by positivity)
    have h1 : y ^ 2 < ρ := by
      have h2 : y ≤ √ρ / 2 := min_le_left _ _
      have h3 := Real.sq_sqrt hρ.le
      nlinarith
    have h2 := key (y ^ 2) (by positivity) h1
    rw [Real.sqrt_sq hy0.le] at h2
    have h3 : C * y ≤ 1 / 2 := by
      have h4 : y ≤ 1 / (2 * C) := min_le_right _ _
      calc C * y ≤ C * (1 / (2 * C)) := by gcongr
        _ = 1 / 2 := by field_simp
    nlinarith
  exact ⟨h0, fun h ↦ h0 h.isLocallyLipschitz⟩

/-- Its time orientation by `∂_t`. -/
def rootTime : TimeOrientation rootMetric :=
  TimeOrientation.ofFieldSpace (fun _ ↦ (1, 0)) continuous_const fun x ↦ by
    change diagForm _ _ ((1, 0) : ℝ × ℝ) (1, 0) < 0
    have h : 0 ≤ √|x.2| := Real.sqrt_nonneg _
    simp
    linarith

theorem rootTime_isFutureTimelike_iff {p : ℝ × ℝ} {v : ℝ × ℝ} :
    rootTime.IsFutureTimelike (x := p) v ↔ v.2 * v.2 < (1 + √|p.2|) * (v.1 * v.1) ∧ 0 < v.1 := by
  have h : 0 < 1 + √|p.2| := by positivity
  change diagForm _ _ v v < 0 ∧ diagForm (1 + √|p.2|) 1 ((1, 0) : ℝ × ℝ) v < 0 ↔ _
  simp only [diagForm_apply]
  refine and_congr ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · simp only [one_mul, zero_mul, mul_zero, add_zero, neg_mul, neg_lt_zero] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 h
  · simp only [one_mul, zero_mul, mul_zero, add_zero, neg_mul, neg_lt_zero]
    exact mul_pos h h1

/-! ## 2. A timelike curve that is not straight, for Lemma 2.4 -/

/-- The curve `s ↦ (s, s² / 4)`. -/
def rootCurve (s : ℝ) : ℝ × ℝ := (s, s ^ 2 / 4)

/-- It is a future-directed timelike curve over `[-1, 0]`: the hypothesis of Lemma 2.4 and of Step 1.1. -/
theorem rootCurve_isFutureDirectedCurve : rootTime.IsFutureDirectedCurve ∞ (Icc (-1) 0) rootCurve := by
  refine (TimeOrientation.isFutureDirectedCurve_iff (by simp)).2
    ⟨⟨-1, by simp, 0, by simp, by norm_num⟩, TimeOrientation.IsTimelikeSegment.isPiecewiseTimelike (by simp) ⟨?_, ?_⟩⟩
  · exact contMDiffOn_iff_contDiffOn.2 (by unfold rootCurve; fun_prop)
  · intro t ht
    have h1 : HasDerivAt rootCurve (1, t / 2) t := by
      have h2 := (hasDerivAt_id t).prodMk (((hasDerivAt_id t).pow 2).div_const 4)
      refine h2.congr_deriv ?_
      simp; ring
    have h2 : (Metric.velocityOn (E := ℝ × ℝ) rootCurve (Icc (-1) 0) t : ℝ × ℝ) = (1, t / 2) := by
      unfold Metric.velocityOn
      rw [mfderivWithin_eq_fderivWithin]
      exact h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)
    refine (iff_of_eq (congrArg (fun v : ℝ × ℝ ↦ rootTime.IsFutureTimelike (x := rootCurve t) v) h2)).2
      (rootTime_isFutureTimelike_iff.2 ⟨?_, one_pos⟩)
    have h3 : 0 ≤ √|(rootCurve t).2| := Real.sqrt_nonneg _
    simp only
    nlinarith [ht.1, ht.2]

/-! ## 3. An explicit near-Minkowskian chart: the coordinates `(t, x)` on `(-1/100, 1/100)²` -/

/-- The linear coordinates `(t, x)`. -/
def planeCoord : (ℝ × ℝ) ≃L[ℝ] CoordSpace 1 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      invFun := fun x ↦ (x 0, x 1)
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp
      left_inv := fun p ↦ by simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }

@[simp] theorem planeCoord_symm_apply (x : CoordSpace 1) : planeCoord.symm x = (x 0, x 1) := rfl

@[simp] theorem planeCoord_apply_zero (p : ℝ × ℝ) : planeCoord p 0 = p.1 := rfl

@[simp] theorem planeCoord_apply_one (p : ℝ × ℝ) : planeCoord p 1 = p.2 := rfl

/-- The chart `(t, x)` of the square `(-ε, ε)²`. -/
def planeChart (ε : ℝ) : OpenPartialHomeomorph (ℝ × ℝ) (CoordSpace 1) :=
  (planeCoord.symm.toHomeomorph.toOpenPartialHomeomorph.restrOpen (coordBox 1 ε) (coordBox 1 ε).isOpen).symm

theorem planeChart_target (ε : ℝ) : (planeChart ε).target = coordBox 1 ε := by
  simp [planeChart]

theorem planeChart_apply (ε : ℝ) (p : ℝ × ℝ) : planeChart ε p = planeCoord p := rfl

theorem planeChart_symm_apply (ε : ℝ) (x : CoordSpace 1) : (planeChart ε).symm x = (x 0, x 1) := rfl

theorem chartVector_planeChart (ε : ℝ) (x X : CoordSpace 1) :
    (chartVector (E := ℝ × ℝ) (planeChart ε) x X : ℝ × ℝ) = (X 0, X 1) := by
  have h : HasFDerivAt (fun x ↦ planeCoord.symm x) (planeCoord.symm : CoordSpace 1 →L[ℝ] ℝ × ℝ) x :=
    planeCoord.symm.hasFDerivAt
  exact congrArg (fun L : CoordSpace 1 →L[ℝ] ℝ × ℝ ↦ L X) h.hasMFDerivAt.mfderiv

/-- **The chart `(t, x)` of the square of half-side `1/100` is near-Minkowskian for `rootMetric`**, with the `δ = 7/64` of
Step 1.1: `√|x| < 1/10 < 7/64`. -/
theorem planeChart_isNearMinkowskiChart (n : ℕ∞ω) :
    rootMetric.IsNearMinkowskiChart n (coneDelta 1) (1 / 100) (planeChart (1 / 100)) where
  pos := by norm_num
  target_eq := planeChart_target _
  contMDiffOn := contMDiffOn_iff_contDiffOn.2 planeCoord.contDiff.contDiffOn
  contMDiffOn_symm := contMDiffOn_iff_contDiffOn.2 planeCoord.symm.contDiff.contDiffOn
  near := by
    intro x hx μ ν
    have h1 : √|x 1| < 1 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have := abs_lt.2 (hx 1)
      norm_num at this ⊢
      exact this
    have h0 := Real.sqrt_nonneg |x 1|
    have h2 : rootMetric.components (planeChart (1 / 100)) x μ ν = diagForm (1 + √|x 1|) 1
        ((stdVec μ : CoordSpace 1) 0, (stdVec μ : CoordSpace 1) 1)
        ((stdVec ν : CoordSpace 1) 0, (stdVec ν : CoordSpace 1) 1) := by
      rw [← chartVector_planeChart (1 / 100) x, ← chartVector_planeChart (1 / 100) x]
      rfl
    have h3 : coneDelta 1 = 7 / 64 := by unfold coneDelta; norm_num
    rw [h2, h3]
    fin_cases μ <;> fin_cases ν <;> simp [minkowskiMatrix, diagForm_apply]
    rw [abs_of_nonneg h0]
    linarith

theorem planeChart_isFutureChart (ε : ℝ) : rootTime.IsFutureChart (planeChart ε) := by
  intro x _
  refine (iff_of_eq (congrArg (fun v : ℝ × ℝ ↦ rootTime.IsFutureTimelike (x := (planeChart ε).symm x) v)
    (chartVector_planeChart ε x (stdVec 0)))).2 (rootTime_isFutureTimelike_iff.2 ?_)
  simp
  positivity

/-- **The two cones at the origin of this chart**, `U = (-1/100, 1/100)²`: `(1/200, 1/400)` is in `I⁺(0, U)`, by the inner
cone; `(1/200, 1/160)`, of slope `5/4` against `√39 / 5 = 1.2489…`, is not in `J⁺(0, U)`, by the outer one. -/
theorem rootTime_cones :
    rootTime.causality.lt (chartDomain (planeChart (1 / 100))) (0, 0) (1 / 200, 1 / 400) ∧
      ((1 / 200, 1 / 160) : ℝ × ℝ) ∈ chartDomain (planeChart (1 / 100)) ∧
      ¬ rootTime.causality.le (chartDomain (planeChart (1 / 100))) (0, 0) (1 / 200, 1 / 160) := by
  have hmem : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-(1 / 100) : ℝ) (1 / 100) → p.2 ∈ Ioo (-(1 / 100) : ℝ) (1 / 100) →
      p ∈ (planeChart (1 / 100)).source := by
    intro p h1 h2
    have h3 : planeCoord p ∈ (planeChart (1 / 100)).target := by
      rw [planeChart_target, SetLike.mem_coe, mem_coordBox]
      intro μ
      fin_cases μ
      exacts [h1, h2]
    have h4 := (planeChart (1 / 100)).map_target h3
    rwa [show (planeChart (1 / 100)).symm (planeCoord p) = p from planeCoord.symm_apply_apply p] at h4
  have h := planeChart_isNearMinkowskiChart 1
  have hτ := planeChart_isFutureChart (1 / 100)
  have hnorm : ∀ X : CoordSpace 1, ‖X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 := fun X ↦ by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  refine ⟨?_, hmem _ (by norm_num) (by norm_num), fun h1 ↦ ?_⟩
  · refine TimeOrientation.lt_of_sub_mem_conePlus one_ne_zero h hτ (hmem _ (by norm_num) (by norm_num))
      (hmem _ (by norm_num) (by norm_num)) ?_
    rw [planeChart_apply, planeChart_apply, ← map_sub, mem_conePlus (by norm_num)]
    have h2 := hnorm (planeCoord (((1 / 200, 1 / 400) : ℝ × ℝ) - (0, 0)))
    simp only [planeCoord_apply_zero, planeCoord_apply_one, Prod.fst_sub, Prod.snd_sub] at h2 ⊢
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [mul_pow, h2]; norm_num
  · rcases TimeOrientation.eq_or_sub_mem_conePlus_of_le one_ne_zero h hτ h1 with h2 | h2
    · have := congrArg Prod.fst h2
      norm_num at this
    · rw [planeChart_apply, planeChart_apply, ← map_sub, mem_conePlus (by norm_num)] at h2
      have h3 := hnorm (planeCoord (((1 / 200, 1 / 160) : ℝ × ℝ) - (0, 0)))
      simp only [planeCoord_apply_zero, planeCoord_apply_one, Prod.fst_sub, Prod.snd_sub] at h2 h3
      have h4 := pow_lt_pow_left₀ h2 (by positivity) (two_ne_zero)
      rw [mul_pow, h3] at h4
      norm_num at h4

/-- Lemma 2.4 at the curved curve `rootCurve`. -/
theorem rootMetric_lemma_2_4 : ∃ k > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ N ∈ 𝓝 (rootCurve 0),
    ∃ (ε : ℝ) (φ : OpenPartialHomeomorph (ℝ × ℝ) (CoordSpace 1)), rootMetric.IsNearMinkowskiChart ∞ δ ε φ ∧ φ.source ⊆ N ∧
      rootCurve 0 ∈ φ.source ∧ φ (rootCurve 0) = 0 ∧
      (∀ s ∈ Ioc (-ε) 0, k * s ∈ Icc (-1) 0 ∧ rootCurve (k * s) ∈ φ.source ∧ φ (rootCurve (k * s)) = s • stdVec 0) ∧
      ∀ μ ν, rootMetric.components φ 0 μ ν = minkowskiMatrix 1 μ ν := by
  obtain ⟨k, hk, h⟩ := rootMetric.sbierski_lemma_2_4 (d := 1) (n := ⊤) (by simp) (by simp)
    rootCurve_isFutureDirectedCurve.1
  refine ⟨k, hk, fun δ hδ N hN ↦ ?_⟩
  obtain ⟨ε, φ, h1, h2, h3, h4, h5, h6, -⟩ := h δ hδ N hN
  exact ⟨ε, φ, h1, h2, h3, h4, h5, h6⟩

/-- **The instance**: a metric that is continuous, neither C¹ nor locally Lipschitz; a curved timelike curve, to which Lemma
2.4 applies; an explicit chart for the sandwich; and the ladder property. -/
theorem rootMetric_instance :
    ¬ rootMetric.IsLocallyLipschitz ∧ ¬ rootMetric.IsCkMetric 1 ∧
      rootMetric.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) rootCurve ∧
      rootTime.IsFutureDirectedCurve ∞ (Icc (-1) 0) rootCurve ∧
      rootMetric.IsNearMinkowskiChart ∞ (coneDelta 1) (1 / 100) (planeChart (1 / 100)) ∧
      rootTime.IsFutureChart (planeChart (1 / 100)) ∧
      TimeOrientation.IsChartOrientation (planeChart (1 / 100)) (rootTime.restrict (chartDomain (planeChart (1 / 100)))) ∧
      rootTime.causality.StronglyCausalOn (chartDomain (planeChart (1 / 100))) ∧
      rootTime.causality.LocallyStronglyCausal :=
  ⟨rootMetric_not_isLocallyLipschitz.1, rootMetric_not_isLocallyLipschitz.2, rootCurve_isFutureDirectedCurve.1,
    rootCurve_isFutureDirectedCurve, planeChart_isNearMinkowskiChart _, planeChart_isFutureChart _,
    (planeChart_isFutureChart _).isChartOrientation, rootTime.stronglyCausalOn_chartDomain (by simp) (planeChart_isNearMinkowskiChart ∞),
    rootTime.causality_locallyStronglyCausal⟩

end Lorentz
