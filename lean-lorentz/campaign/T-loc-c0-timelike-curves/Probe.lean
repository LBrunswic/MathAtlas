import Lorentz.C0Curves

/-! The printed statements, at `n = ∞`, on a smooth manifold; and the axioms. -/

open Lorentz Set TopologicalSpace Topology
open scoped Manifold ContDiff

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : Metric E M} (τ : TimeOrientation g)

-- Prop 2.6
example (p : M) : IsOpen {q | τ.CurveLt ∞ p q} ∧ IsOpen {q | τ.CurveGt ∞ p q} :=
  TimeOrientation.isOpen_timelikeFuture_and_timelikePast (by simp) p

-- Prop 2.7
example {γ : ℝ → M} (hγ : τ.IsFutureDirectedCurve ∞ (Icc 0 1) γ) :
    τ.timelikePast ∞ (γ 1) = ⋃ s ∈ Ico (0 : ℝ) 1, τ.timelikePast ∞ (γ s) :=
  TimeOrientation.timelikePast_eq_biUnion (by simp) hγ

-- the remark at :252, for C¹ curves: `≪` is not made smaller by asking the curves to be smooth
example (p q : M) : τ.CurveLt ∞ p q ↔ τ.CurveLt 1 p q :=
  (TimeOrientation.curveLt_iff (by simp)).trans (TimeOrientation.curveLt_iff one_ne_zero).symm

-- on every open set
example (U : Opens M) (x y : U) : (τ.restrict U).CurveLt ∞ x y ↔ τ.causality.lt U x.1 y.1 :=
  TimeOrientation.restrict_curveLt_iff (by simp)

-- Def 2.2 (1), « and hence at all points »
example {I : Set ℝ} {c : ℝ → M} (h : τ.IsFutureDirectedCurve ∞ I c) {s : ℝ} (hs : s ∈ I)
    (h1 : (I ∩ Ioi s).Nonempty) : τ.IsFutureTimelike (rightVelocity (E := E) c I s) :=
  (((TimeOrientation.isFutureDirectedCurve_iff_forall (by simp)).1 h).2 s hs).2 h1

-- the sentence after Def 2.14
example {K A B : Set M} (hK : IsClosed K) : g.TimelikeSeparated ∞ K A B ↔
    (τ.restrict ⟨Kᶜ, hK.isOpen_compl⟩).timelikeFutureOf ∞ (Subtype.val ⁻¹' A) ∩ Subtype.val ⁻¹' B = ∅ ∧
    (τ.restrict ⟨Kᶜ, hK.isOpen_compl⟩).timelikePastOf ∞ (Subtype.val ⁻¹' A) ∩ Subtype.val ⁻¹' B = ∅ :=
  TimeOrientation.timelikeSeparated_iff_of_isClosed τ (by simp) hK

-- a metric that is continuous and not C¹
example : ¬ kinkMetric.IsCkMetric 1 ∧ IsOpen (kinkTime.timelikeFuture ∞ ((0 : ℝ), (0 : ℝ))) :=
  ⟨kinkMetric_isLocallyLipschitz_not_isCkMetric.2,
    (TimeOrientation.isOpen_timelikeFuture_and_timelikePast (by simp) _).1⟩

-- Remarks 2.3 and 2.11 in dimension 1 + 1
example := exists_curveGt_not_restrict (F := ℝ) (n := ∞) (by simp)
example := exists_futureExtendible_not_timelike (F := ℝ)

#print axioms TimeOrientation.IsArc.exists_chord
#print axioms TimeOrientation.causality_lt_iff_exists_curveOn_Icc
#print axioms isPiecewiseContMDiff_Icc_iff
#print axioms mem_connectedComponentIn_isTimelike_iff
#print axioms Metric.isPiecewiseTimelikeCurve_iff
#print axioms TimeOrientation.isFutureDirectedCurve_iff
#print axioms TimeOrientation.isFutureDirectedCurve_iff_forall
#print axioms TimeOrientation.isPastDirectedCurve_iff_forall
#print axioms TimeOrientation.isFutureDirectedCurve_or_isPastDirectedCurve
#print axioms TimeOrientation.curveLt_iff
#print axioms TimeOrientation.curveGt_iff
#print axioms TimeOrientation.restrict_curveLt_iff
#print axioms TimeOrientation.restrict_curveGt_iff
#print axioms TimeOrientation.isOpen_timelikeFuture_and_timelikePast
#print axioms TimeOrientation.timelikePast_eq_biUnion
#print axioms futureExtendible_iff
#print axioms pastExtendible_iff
#print axioms TimeOrientation.isInextendibleTimelike_iff
#print axioms TimeOrientation.inextensible_of_inextendible
#print axioms TimeOrientation.isTimelikeHomotopy_iff
#print axioms TimeOrientation.timelikeSeparated_iff_of_isClosed
#print axioms TimeOrientation.timelikeSeparated_iff_chronallySeparated
#print axioms exists_curveGt_not_restrict
#print axioms exists_futureExtendible_not_timelike
#print axioms minkowski_isFutureOneConnected
#print axioms minkowski_timelikeSeparated
#print axioms minkowski_corner_isPiecewiseTimelikeCurve
#print axioms minkowski_zigzag_not_isPiecewiseTimelikeCurve
#print axioms nullBend_futureExtensible
