import Lorentz.SpacelikeDiameter.Theorem
import Lorentz.HypersurfaceDevelopment
import Lorentz.C0Extension

/-!
# A spacetime with infinite and one with finite spacelike diameter

Target T-loc-spacelike-diameter-finite (`programme/roadmap.toml`; layer 3, model C0). No label is marked. Instances for Definitions 5.1, 5.2 and
Theorem 5.3 of Sbierski, arXiv 1507.00601.

* `minkowski_spacelikeDiam`: Minkowski space of dimension at least two has infinite spacelike diameter.
* `exists_dev`: for `P ⊆ ℝ^d` open and connected, a connected, globally hyperbolic open set `W` of Minkowski space with Cauchy hypersurface `{0} × P`.
  The standard coordinates are one chart on `W` with all the properties of Definition 5.2 but the finite diameter of `B = P`, and `diam_s(W) ≥ diam P`.
* `exists_spacelikeDiam_pos_lt_top`: for the unit ball `P`, all the hypotheses of Theorem 5.3 hold, and `0 < diam_s(W) < ∞`.
* `pathEDist_smoothStep_eq_zero`: on a Cauchy hypersurface of Definition 2.12 the distance may be `0` between two different points.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| those of Theorem 5.3 | ✓ all proved for the ball |

## SCOPE (disclosed)

* `W` is the development given by `openGraph_isDevelopmentIn`; that it is the double cone `|t| < 1 - ‖x‖` over the ball is not proved.
* The value of `diam_s(W)` for the ball is not computed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

/-! ## 1. Minkowski space: `diam_s = ∞` -/

section Minkowski

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- The induced metric of the slice `t = 0` is the Euclidean one. -/
theorem inducedSpeed_slice (x v : F) : (minkowski F).inducedSpeed (F := F) (fun x : F ↦ ((0 : ℝ), x)) x v = ‖v‖ := by
  have h1 : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun x : F ↦ ((0 : ℝ), x)) x v : ℝ × F) = (0, v) := by
    have h : HasFDerivAt (fun x : F ↦ ((0 : ℝ), x)) ((0 : F →L[ℝ] ℝ).prod (.id ℝ F)) x := (hasFDerivAt_const _ x).prodMk (hasFDerivAt_id x)
    rw [mfderiv_eq_fderiv, h.fderiv]; rfl
  change √(minkowskiForm F (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun x : F ↦ ((0 : ℝ), x)) x v : ℝ × F)
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun x : F ↦ ((0 : ℝ), x)) x v : ℝ × F)) = _
  rw [h1, minkowskiForm_apply]
  simp

variable (F) in
/-- **Instance: Minkowski space, of dimension at least two, has infinite spacelike diameter**; its slice `t = 0` has infinite diameter. -/
theorem minkowski_spacelikeDiam [Nontrivial F] : (minkowskiTime F).spacelikeDiam = ⊤ := by
  refine top_le_iff.1 (le_trans ?_ (minkowski_slice_isCauchyHypersurface F).hypersurfaceDiam_le_spacelikeDiam)
  have h1 := pathDiam_image_le (K := 1) (f := (id : F → F)) (ℓ := (minkowski F).inducedSpeed (F := F) fun x : F ↦ ((0 : ℝ), x))
    (ℓ' := normSpeed F) one_ne_zero isOpen_univ contMDiff_id.contMDiffOn fun x _ v ↦ by
      rw [NNReal.coe_one, one_mul, inducedSpeed_slice]
      exact (congrArg (fun L : F →L[ℝ] F ↦ ‖L v‖) (mfderiv_id (I := 𝓘(ℝ, F)) (x := x))).le
  rw [image_id, ENNReal.coe_one, one_mul] at h1
  refine le_trans ?_ (ediam_le_pathDiam.trans h1)
  rw [_root_.Metric.ediam_univ_of_noncompact]

/-- **Instance: the induced metric may be degenerate, and `diam Σ` is then for a distance that is `0` between different points.** In the Minkowski plane the
graph `t = smoothStep(x)` is a Cauchy hypersurface of Definition 2.12 that contains the null segment from `(0, 0)` to `(1, 1)`. -/
theorem pathEDist_smoothStep_eq_zero : (minkowskiTime ℝ).IsCauchyHypersurface ℝ (fun x ↦ (smoothStep x, x)) ∧
    pathEDist ((minkowski ℝ).inducedSpeed (F := ℝ) fun x ↦ (smoothStep x, x)) univ 0 1 = 0 := by
  refine ⟨sbierski_def_2_12_not_ett.1, le_antisymm ?_ zero_le⟩
  refine (pathEDist_le (c := id) ⟨isPiecewiseContMDiff_of_contMDiffOn ordConnected_Icc contMDiff_id.contMDiffOn, mapsTo_univ _ _, rfl, rfl⟩).trans
    (le_of_eq ?_)
  refine (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans (lintegral_zero (α := ℝ))
  have h0 : plateau t = 1 := plateau.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg ht.1.le]; exact ht.2.le)
  have h1 : HasFDerivAt (fun x : ℝ ↦ (smoothStep x, x)) (((ContinuousLinearMap.toSpanSingleton ℝ (plateau t))).prod (.id ℝ ℝ)) t :=
    (hasDerivAt_smoothStep t).hasFDerivAt.prodMk (hasFDerivAt_id t)
  have h2 : ∀ v : ℝ, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ ↦ (smoothStep x, x)) t v : ℝ × ℝ) = (v, v) := fun v ↦ by
    rw [mfderiv_eq_fderiv, h1.fderiv]
    change (ContinuousLinearMap.toSpanSingleton ℝ (plateau t) v, v) = (v, v)
    rw [h0]; simp
  have h3 : ∀ v : ℝ, (minkowski ℝ).inducedSpeed (F := ℝ) (fun x ↦ (smoothStep x, x)) t v = 0 := fun v ↦ by
    change √(minkowskiForm ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ ↦ (smoothStep x, x)) t v : ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ ↦ (smoothStep x, x)) t v : ℝ × ℝ)) = 0
    rw [h2, minkowskiForm_apply]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [show -(v * v) + v ^ 2 = 0 by ring, Real.sqrt_zero]
  change ENNReal.ofReal ((minkowski ℝ).inducedSpeed (F := ℝ) (fun x ↦ (smoothStep x, x)) t _) = 0
  rw [h3, ENNReal.ofReal_zero]

end Minkowski

/-! ## 2. The development of an open set `P` of the slice `t = 0` of Minkowski space -/

section Development

variable {d : ℕ}

/-- `ℝ × ℝ^d` and `ℝ^{d+1}`. -/
def timeSpaceEquiv (d : ℕ) : (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] CoordSpace d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ flowPoint z.1 z.2
      invFun := fun x ↦ (x 0, spacePart d x)
      map_add' := fun z z' ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun k z ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      left_inv := fun z ↦ by ext <;> simp
      right_inv := fun x ↦ flowPoint_spacePart x }

@[simp] theorem timeSpaceEquiv_apply (z : ℝ × EuclideanSpace ℝ (Fin d)) : timeSpaceEquiv d z = flowPoint z.1 z.2 := rfl

@[simp] theorem timeSpaceEquiv_symm_apply (x : CoordSpace d) : (timeSpaceEquiv d).symm x = (x 0, spacePart d x) := rfl

/-- The coordinates of `ℝ^{d+1}` on an open subset `W` of `ℝ × ℝ^d`. -/
def devChart (W : Opens (ℝ × EuclideanSpace ℝ (Fin d))) (hW : Nonempty W) : OpenPartialHomeomorph W (CoordSpace d) :=
  (W.openPartialHomeomorphSubtypeCoe hW).trans (timeSpaceEquiv d).toHomeomorph.toOpenPartialHomeomorph

variable {P : Opens (EuclideanSpace ℝ (Fin d))} {W : Opens (ℝ × EuclideanSpace ℝ (Fin d))}

/-- The slice `{0} × P` as a map to `W`. -/
def devSlice (hPW : range (openGraph P fun _ ↦ 0) ⊆ W) (x : P) : W := ⟨openGraph P (fun _ ↦ 0) x, hPW (mem_range_self x)⟩

theorem devChart_apply (hW : Nonempty W) (q : W) : devChart W hW q = flowPoint q.1.1 q.1.2 := rfl

theorem devChart_source (hW : Nonempty W) : (devChart W hW).source = univ := by simp [devChart]

theorem mem_devChart_target (hW : Nonempty W) {x : CoordSpace d} : x ∈ (devChart W hW).target ↔ (x 0, spacePart d x) ∈ W := by
  constructor
  · intro hx
    have h1 := (devChart W hW).right_inv hx
    rw [← h1, devChart_apply]
    simp
  · intro hx
    have h1 : devChart W hW ⟨_, hx⟩ = x := by rw [devChart_apply]; exact flowPoint_spacePart x
    rw [← h1]
    exact (devChart W hW).map_source (by rw [devChart_source]; trivial)

theorem devChart_symm_val (hW : Nonempty W) {x : CoordSpace d} (hx : x ∈ (devChart W hW).target) :
    ((devChart W hW).symm x).1 = (x 0, spacePart d x) := by
  have h1 := (devChart W hW).right_inv hx
  rw [devChart_apply] at h1
  have h2 := congrArg (timeSpaceEquiv d).symm h1
  simpa using h2

theorem contMDiffOn_devChart (hW : Nonempty W) :
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, CoordSpace d) ∞ (devChart W hW) (devChart W hW).source :=
  ((timeSpaceEquiv d).contDiff.contMDiff.comp contMDiff_subtype_val).contMDiffOn

theorem contMDiffOn_devChart_symm (hW : Nonempty W) :
    ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) ∞ (devChart W hW).symm (devChart W hW).target := by
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_opens_val_comp_iff.1 ?_)
  refine (contMDiffAt_iff_contDiffAt.2 ((timeSpaceEquiv d).symm.contDiff (n := ∞)).contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(devChart W hW).open_target.mem_nhds hx] with z hz using devChart_symm_val hW hz

/-- The coordinate vectors, as vectors of `ℝ × ℝ^d`. -/
theorem chartVector_devChart (hW : Nonempty W) {x : CoordSpace d} (hx : x ∈ (devChart W hW).target) (X : CoordSpace d) :
    (chartVector (E := ℝ × EuclideanSpace ℝ (Fin d)) (devChart W hW) x X : ℝ × EuclideanSpace ℝ (Fin d)) = (timeSpaceEquiv d).symm X := by
  have h1 := ((contMDiffOn_devChart_symm hW).contMDiffAt ((devChart W hW).open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))) (n := 1) (U := W)).mdifferentiable one_ne_zero
    ((devChart W hW).symm x)
  have h3 := h2.hasMFDerivAt.comp x h1.hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (Subtype.val ∘ (devChart W hW).symm) x
      ((timeSpaceEquiv d).symm : CoordSpace d →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d)) :=
    (timeSpaceEquiv d).symm.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq (by
      filter_upwards [(devChart W hW).open_target.mem_nhds hx] with z hz using devChart_symm_val hW hz)
  have h5 := congrArg (fun L : CoordSpace d →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) ↦ L X) (hasMFDerivAt_unique h3 h4)
  exact (mfderiv_opens_val W _ _).symm.trans h5

theorem devChart_components (hW : Nonempty W) {x : CoordSpace d} (hx : x ∈ (devChart W hW).target) (μ ν : Fin (d + 1)) :
    ((minkowski (EuclideanSpace ℝ (Fin d))).restrict W).components (devChart W hW) x μ ν =
      minkowskiForm _ ((timeSpaceEquiv d).symm (stdVec μ)) ((timeSpaceEquiv d).symm (stdVec ν)) := by
  change minkowskiForm _ (chartVector (E := ℝ × EuclideanSpace ℝ (Fin d)) (devChart W hW) x (stdVec μ) : ℝ × EuclideanSpace ℝ (Fin d))
    (chartVector (E := ℝ × EuclideanSpace ℝ (Fin d)) (devChart W hW) x (stdVec ν) : ℝ × EuclideanSpace ℝ (Fin d)) = _
  rw [chartVector_devChart hW hx, chartVector_devChart hW hx]

variable (h : Minkowski.IsDevelopmentIn (range (openGraph P fun _ ↦ 0)) ⊤ W)
include h

theorem dev_mem_iff {y : EuclideanSpace ℝ (Fin d)} : y ∈ P ↔ (0, y) ∈ W := by
  constructor
  · intro hy; exact h.subset ⟨⟨y, hy⟩, rfl⟩
  · intro hy
    have h1 := snd_image_eq_of_isTimelikeCauchyOn (n := ∞) (by simp) h.subset (h.isTimelikeCauchyOn ∞ (by simp))
    have h2 : y ∈ Prod.snd '' (W : Set (ℝ × EuclideanSpace ℝ (Fin d))) := ⟨_, hy, rfl⟩
    rw [← h1, range_openGraph] at h2
    obtain ⟨z, hz, rfl⟩ := h2
    exact hz.1

/-- The vertical lines of `W` are intervals that contain `0`. -/
theorem dev_uIcc_subset {s : ℝ} {y : EuclideanSpace ℝ (Fin d)} (hs : (s, y) ∈ W) : ∀ r ∈ uIcc 0 s, (r, y) ∈ W := by
  have h1 := ((h.isTimelikeCauchyOn ∞ (by simp)).restrict (by simp)).meetsTimelikeCurves
  set e : ℝ × EuclideanSpace ℝ (Fin d) := (1, 0)
  set A : Set ℝ := {r | (s, y) + r • e ∈ W}
  obtain ⟨r, hr, hrS⟩ := exists_mem_of_affine h1 (J := ordConnectedComponent A 0) (z := (s, y)) (w := e)
    ⟨0, self_mem_ordConnectedComponent.2 (by simpa [A] using hs)⟩ inferInstance (by simp [e])
    (fun s hs r hr ↦ mem_ordConnectedComponent_of_uIcc hs hr) (fun s hs ↦ (ordConnectedComponent_subset hs : s ∈ A)) fun s hs ↦ by
      constructor
      · change minkowskiForm _ (1, 0) (1, 0) < 0
        simp
      · change minkowskiForm _ (1, 0) (1, 0) < 0
        simp
  have h2 : s + r = 0 := by
    rw [range_openGraph] at hrS
    simpa [e] using hrS.2
  intro q hq
  have h3 : q - s ∈ A := mem_ordConnectedComponent.1 hr (by
    have hr' : r = -s := by linarith
    rw [hr']
    rcases le_total 0 s with h | h
    · rw [uIcc_of_le h] at hq; rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    · rw [uIcc_of_ge h] at hq; rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩)
  simpa [A, e] using h3

/-- The coordinates of `W` are a chart with all the properties of Definition 5.2, but for the diameter of `B = P`. -/
theorem devChart_isFlowLineChart (hW : Nonempty W) : ((minkowski (EuclideanSpace ℝ (Fin d))).restrict W).IsFlowLineChart (devChart W hW)
    (P : Set (EuclideanSpace ℝ (Fin d))) fun y ↦ {s | (s, y) ∈ W} where
  contMDiffOn := contMDiffOn_devChart hW
  contMDiffOn_symm := contMDiffOn_devChart_symm hW
  bounds := by
    refine ⟨∑ μ : Fin (d + 1), ∑ ν : Fin (d + 1), |minkowskiForm (EuclideanSpace ℝ (Fin d)) ((timeSpaceEquiv d).symm (stdVec μ))
      ((timeSpaceEquiv d).symm (stdVec ν))|, -1, by norm_num, fun x hx ↦ ⟨fun μ ν ↦ ?_, ?_⟩⟩
    · rw [devChart_components hW hx]
      exact (Finset.single_le_sum (f := fun ν ↦ |minkowskiForm (EuclideanSpace ℝ (Fin d)) ((timeSpaceEquiv d).symm (stdVec μ))
        ((timeSpaceEquiv d).symm (stdVec ν))|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ν)).trans
        (Finset.single_le_sum (f := fun μ ↦ ∑ ν : Fin (d + 1), |minkowskiForm (EuclideanSpace ℝ (Fin d)) ((timeSpaceEquiv d).symm (stdVec μ))
          ((timeSpaceEquiv d).symm (stdVec ν))|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ μ))
    · rw [devChart_components hW hx, timeSpaceEquiv_symm_apply, spacePart_stdVec_zero]
      simp
  target_eq := by
    ext x
    rw [mem_devChart_target]
    constructor
    · intro hx
      refine mem_iUnion₂.2 ⟨spacePart d x, (dev_mem_iff h).2 (dev_uIcc_subset h hx 0 left_mem_uIcc), x 0, hx, flowPoint_spacePart x⟩
    · intro hx
      obtain ⟨y, -, s, hs, rfl⟩ := mem_iUnion₂.1 hx
      simpa using hs
  isOpen y _ := W.isOpen.preimage (by fun_prop : Continuous fun s : ℝ ↦ (s, y))
  ordConnected y hy := ordConnected_of_uIcc_subset_left (x := 0) fun s hs r hr ↦ dev_uIcc_subset h hs r hr
  nonempty y hy := ⟨0, (dev_mem_iff h).1 hy⟩
  inextendible y hy p := by
    have hval : ∀ s, (s, y) ∈ W → ((devChart W hW).symm (flowPoint s y)).1 = (s, y) := fun s hs ↦ by
      have h1 : flowPoint s y ∈ (devChart W hW).target := (mem_devChart_target hW).2 (by simpa using hs)
      simpa using devChart_symm_val hW h1
    have hIo : IsOpen {s : ℝ | (s, y) ∈ W} := W.isOpen.preimage (by fun_prop : Continuous fun s : ℝ ↦ (s, y))
    -- an end point `p` of the line would be `(p₀, y)`, a point of the line
    have hpy : ∀ (Q : ℝ → Prop), (∀ O ∈ 𝓝 p, ∃ s, (s, y) ∈ W ∧ Q s ∧ (devChart W hW).symm (flowPoint s y) ∈ O) → p.1.2 = y := by
      intro Q hQ
      by_contra hne
      obtain ⟨s, hs, -, hsO⟩ := hQ {q | q.1.2 ≠ y} ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hne)
      exact hsO (by rw [hval s hs])
    constructor
    · intro hp
      have h1 := hpy (fun _ ↦ True) fun O hO ↦ by
        obtain ⟨t, ht, h2⟩ := hp O hO; exact ⟨t, ht, trivial, h2 t ht le_rfl⟩
      have h2 : p.1.1 ∈ {s : ℝ | (s, y) ∈ W} := by
        have := p.2; rw [show p.1 = (p.1.1, y) from Prod.ext rfl h1] at this; exact this
      obtain ⟨ε, hε, h3⟩ := _root_.Metric.isOpen_iff.1 hIo _ h2
      obtain ⟨t, ht, h4⟩ := hp {q | q.1.1 < p.1.1 + ε / 2} ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
        change p.1.1 < p.1.1 + ε / 2; linarith))
      have h5 : p.1.1 + ε / 2 ∈ {s : ℝ | (s, y) ∈ W} := h3 (by
        rw [_root_.Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith)
      have h6 : t < p.1.1 + ε / 2 := by have := h4 t ht le_rfl; rw [mem_setOf_eq, hval t ht] at this; exact this
      have h7 := h4 _ h5 h6.le
      rw [mem_setOf_eq, hval _ h5] at h7
      exact lt_irrefl _ h7
    · intro hp
      have h1 := hpy (fun _ ↦ True) fun O hO ↦ by
        obtain ⟨t, ht, h2⟩ := hp O hO; exact ⟨t, ht, trivial, h2 t ht le_rfl⟩
      have h2 : p.1.1 ∈ {s : ℝ | (s, y) ∈ W} := by
        have := p.2; rw [show p.1 = (p.1.1, y) from Prod.ext rfl h1] at this; exact this
      obtain ⟨ε, hε, h3⟩ := _root_.Metric.isOpen_iff.1 hIo _ h2
      obtain ⟨t, ht, h4⟩ := hp {q | p.1.1 - ε / 2 < q.1.1} ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (by
        change p.1.1 - ε / 2 < p.1.1; linarith))
      have h5 : p.1.1 - ε / 2 ∈ {s : ℝ | (s, y) ∈ W} := h3 (by
        rw [_root_.Metric.mem_ball, Real.dist_eq, show p.1.1 - ε / 2 - p.1.1 = -(ε / 2) by ring, abs_neg, abs_of_pos] <;> linarith)
      have h6 : p.1.1 - ε / 2 < t := by have := h4 t ht le_rfl; rw [mem_setOf_eq, hval t ht] at this; exact this
      have h7 := h4 _ h5 h6.le
      rw [mem_setOf_eq, hval _ h5] at h7
      exact lt_irrefl _ h7

theorem dev_connectedSpace (hP : IsConnected (P : Set (EuclideanSpace ℝ (Fin d)))) : ConnectedSpace W := by
  refine isConnected_iff_connectedSpace.1 ?_
  obtain ⟨y₀, hy₀⟩ := hP.nonempty
  have h0 : IsPreconnected ((fun y : EuclideanSpace ℝ (Fin d) ↦ ((0 : ℝ), y)) '' P) :=
    hP.isPreconnected.image _ (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ((0 : ℝ), y)).continuousOn
  refine ⟨⟨(0, y₀), (dev_mem_iff h).1 hy₀⟩, isPreconnected_of_forall (0, y₀) fun z hz ↦ ?_⟩
  have h1 : IsPreconnected ((fun s : ℝ ↦ (s, z.2)) '' uIcc 0 z.1) :=
    isPreconnected_uIcc.image _ (by fun_prop : Continuous fun s : ℝ ↦ (s, z.2)).continuousOn
  have hz0 := dev_uIcc_subset h (s := z.1) (y := z.2) hz
  have hzP : z.2 ∈ P := (dev_mem_iff h).2 (hz0 0 left_mem_uIcc)
  have m1 : ((0 : ℝ), y₀) ∈ (fun y : EuclideanSpace ℝ (Fin d) ↦ ((0 : ℝ), y)) '' P := ⟨y₀, hy₀, rfl⟩
  have m2 : ((0 : ℝ), z.2) ∈ (fun y : EuclideanSpace ℝ (Fin d) ↦ ((0 : ℝ), y)) '' P := ⟨z.2, hzP, rfl⟩
  have m3 : ((0 : ℝ), z.2) ∈ (fun s : ℝ ↦ (s, z.2)) '' uIcc 0 z.1 := ⟨0, left_mem_uIcc, rfl⟩
  have m4 : z ∈ (fun s : ℝ ↦ (s, z.2)) '' uIcc 0 z.1 := ⟨z.1, right_mem_uIcc, rfl⟩
  refine ⟨_, union_subset ?_ ?_, .inl m1, .inr m4, h0.union (0, z.2) m2 m3 h1⟩
  · rintro _ ⟨y, hy, rfl⟩; exact (dev_mem_iff h).1 hy
  · rintro _ ⟨s, hs, rfl⟩; exact hz0 s hs

theorem devSlice_val_mfderiv (x : P) (v : EuclideanSpace ℝ (Fin d)) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (devSlice h.subset) x v : ℝ × EuclideanSpace ℝ (Fin d)) = (0, v) := by
  have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) ∞ (devSlice h.subset) := fun x ↦
    contMDiffAt_opens_val_comp_iff.1 (contMDiff_openGraph contDiff_const x)
  have h2 := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d))) (n := 1) (U := W)).mdifferentiable one_ne_zero (devSlice h.subset x)
  have h3 := (h2.hasMFDerivAt.comp x ((hsm x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h4 := mfderiv_openGraph (P := P) (x := x) (hasFDerivAt_const (0 : ℝ) (x : EuclideanSpace ℝ (Fin d))) v
  have h5 := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) ↦ L v) h3
  exact (mfderiv_opens_val W _ _).symm.trans (h5.symm.trans h4)

/-- **The slice `{0} × P` is a Cauchy hypersurface of `W`**, in the sense of Definition 2.12. -/
theorem devSlice_isCauchyHypersurface (hd1 : 1 ≤ d) :
    ((minkowskiTime (EuclideanSpace ℝ (Fin d))).restrict W).IsCauchyHypersurface (EuclideanSpace ℝ (Fin d)) (devSlice h.subset) := by
  have hfr : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 := by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm]
  refine (TimeOrientation.isCauchyHypersurface_iff (by omega)).2 ⟨⟨inferInstance, fun x ↦
    contMDiffAt_opens_val_comp_iff.1 (contMDiff_openGraph contDiff_const x), ?_, fun x v w hvw ↦ ?_, ?_⟩, ?_⟩
  · exact IsEmbedding.of_comp ((isEmbedding_openGraph continuous_const).continuous.subtype_mk _) continuous_subtype_val
      (isEmbedding_openGraph (P := P) (f := fun _ ↦ 0) continuous_const)
  · have h1 := devSlice_val_mfderiv h x v
    have h2 := devSlice_val_mfderiv h x w
    exact congrArg Prod.snd (h1.symm.trans (Eq.trans hvw h2))
  · rw [hfr, finrank_euclideanSpace_fin]
  · have h1 := (h.isTimelikeCauchyOn ∞ (by simp)).restrict (W := W) (by simp)
    convert h1 using 1
    ext q
    constructor
    · rintro ⟨x, rfl⟩; exact mem_range_self x
    · rintro ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩

/-- **The spacelike diameter of `W` is at least the diameter of `P`** for the curves of `P`. -/
theorem pathDiam_le_dev_spacelikeDiam (hd1 : 1 ≤ d) : pathDiam (normSpeed (EuclideanSpace ℝ (Fin d))) (P : Set (EuclideanSpace ℝ (Fin d))) ≤
    ((minkowskiTime (EuclideanSpace ℝ (Fin d))).restrict W).spacelikeDiam := by
  refine le_trans ?_ (devSlice_isCauchyHypersurface h hd1).hypersurfaceDiam_le_spacelikeDiam
  have h1 := pathDiam_image_le (K := 1) (f := (Subtype.val : P → EuclideanSpace ℝ (Fin d)))
    (ℓ := ((minkowski (EuclideanSpace ℝ (Fin d))).restrict W).inducedSpeed (F := EuclideanSpace ℝ (Fin d)) (devSlice h.subset))
    (ℓ' := normSpeed (EuclideanSpace ℝ (Fin d))) one_ne_zero isOpen_univ contMDiff_subtype_val.contMDiffOn fun x _ v ↦ by
      rw [NNReal.coe_one, one_mul]
      have h2 : ((minkowski (EuclideanSpace ℝ (Fin d))).restrict W).inducedSpeed (F := EuclideanSpace ℝ (Fin d)) (devSlice h.subset) x v = ‖v‖ := by
        change √(minkowskiForm _ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (devSlice h.subset) x v :
          ℝ × EuclideanSpace ℝ (Fin d)) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (devSlice h.subset) x v :
          ℝ × EuclideanSpace ℝ (Fin d))) = _
        rw [devSlice_val_mfderiv h x v, minkowskiForm_apply]
        simp
      rw [h2]
      exact (congrArg (fun a : EuclideanSpace ℝ (Fin d) ↦ ‖a‖) (mfderiv_opens_val P x v)).le
  rwa [image_univ, Subtype.range_coe, ENNReal.coe_one, one_mul] at h1

omit h in
/-- **One chart covers the development of the slice `{0} × P` of a connected `P`**, and all the hypotheses of Theorem 5.3 hold for it but
the finite diameter of `P`. -/
theorem exists_dev (hd1 : 1 ≤ d) (P : Opens (EuclideanSpace ℝ (Fin d))) (hP : IsConnected (P : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ W : Opens (ℝ × EuclideanSpace ℝ (Fin d)), ConnectedSpace W ∧
      ((minkowskiTime (EuclideanSpace ℝ (Fin d))).restrict W).HasCauchyHypersurface ∧
      (∃ (ψ : OpenPartialHomeomorph W (CoordSpace d)) (I : EuclideanSpace ℝ (Fin d) → Set ℝ), ψ.source = univ ∧
        ((minkowski (EuclideanSpace ℝ (Fin d))).restrict W).IsFlowLineChart ψ P I) ∧
      pathDiam (normSpeed (EuclideanSpace ℝ (Fin d))) (P : Set (EuclideanSpace ℝ (Fin d))) ≤
        ((minkowskiTime (EuclideanSpace ℝ (Fin d))).restrict W).spacelikeDiam := by
  obtain ⟨W, h⟩ := openGraph_isDevelopmentIn (P := P) (f := fun _ ↦ 0) contDiff_const (fun x _ y _ hxy ↦ by
    simpa using sub_ne_zero.2 hxy) (U := ⊤) (subset_univ _)
  haveI := dev_connectedSpace h hP
  have hW : Nonempty W := inferInstance
  exact ⟨W, this, ⟨_, _, _, _, _, _, _, devSlice_isCauchyHypersurface h hd1⟩,
    ⟨devChart W hW, _, devChart_source hW, devChart_isFlowLineChart h hW⟩, pathDiam_le_dev_spacelikeDiam h hd1⟩

omit h in
/-- **Instance: a spacetime with finite, positive spacelike diameter**, in every dimension `d + 1 ≥ 2`: a globally hyperbolic open subset of Minkowski
space whose Cauchy hypersurface is the open unit ball of `{t = 0}`. All the hypotheses of Theorem 5.3 hold, with one regular flow chart; the bound
is by Theorem 5.3. -/
theorem exists_spacelikeDiam_pos_lt_top (hd1 : 1 ≤ d) : ∃ W : Opens (ℝ × EuclideanSpace ℝ (Fin d)), ConnectedSpace W ∧
    ((minkowskiTime (EuclideanSpace ℝ (Fin d))).restrict W).HasCauchyHypersurface ∧
    (∃ ψ : OpenPartialHomeomorph W (CoordSpace d), ψ.source = univ ∧
      ((minkowski (EuclideanSpace ℝ (Fin d))).restrict W).IsRegularFlowChart ψ) ∧
    0 < ((minkowskiTime (EuclideanSpace ℝ (Fin d))).restrict W).spacelikeDiam ∧
    ((minkowskiTime (EuclideanSpace ℝ (Fin d))).restrict W).spacelikeDiam < ⊤ := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hconv : Convex ℝ (openUnitBall (EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d))) := convex_ball 0 1
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (openUnitBall (EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d))) :=
    _root_.Metric.mem_ball_self one_pos
  obtain ⟨W, h1, h2, ⟨ψ, I, h3, h4⟩, h5⟩ := exists_dev hd1 (openUnitBall (EuclideanSpace ℝ (Fin d))) ⟨⟨0, h0⟩, hconv.isPreconnected⟩
  have hreg := h4.isRegularFlowChart_of_convex hconv (lt_top_iff_ne_top.2 _root_.Metric.isBounded_ball.ediam_ne_top)
  refine ⟨W, h1, h2, ⟨ψ, h3, hreg⟩, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ h5
    obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have he' : e ∈ (openUnitBall (EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d))) :=
      mem_ball_zero_iff.2 (by rw [he]; norm_num)
    refine lt_of_lt_of_le ?_ (edist_le_pathEDist.trans (pathEDist_le_pathDiam h0 he'))
    rw [edist_pos]
    rintro rfl
    norm_num at he
  · haveI : SecondCountableTopology W := inferInstance
    haveI : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
    exact sbierski_theorem_5_3 (d := d) (K := 1) (by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm]) hd1 h2
      (ψ := fun _ ↦ ψ) (fun _ ↦ hreg) (by rw [iUnion_const, h3])

end Development

end Lorentz
