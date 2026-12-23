import Lorentz.TimelikeDiameter

/-! The printed statements, at `n = ∞`, and the axioms. -/

open Lorentz Set TopologicalSpace Topology Filter
open scoped Manifold ContDiff ENNReal

universe u v

section General
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} (τ : TimeOrientation g)

-- Def 2.9 (1), the two cases
example (p q : M) (h : q ∉ {q | τ.CurveLt ∞ p q}) : τ.lorentzDist ∞ p q = 0 :=
  TimeOrientation.lorentzDist_of_not_mem h
example (p q : M) (h : q ∈ {q | τ.CurveLt ∞ p q}) : τ.lorentzDist ∞ p q =
    ⨆ (σ : ℝ → M) (_ : τ.IsFutureDirectedCurve ∞ (Icc 0 1) σ ∧ σ 0 = p ∧ σ 1 = q),
      ENNReal.ofReal (∫ s in (0 : ℝ)..1, √(-g.val (σ s) (Metric.velocityOn (E := E) σ (Icc 0 1) s)
        (Metric.velocityOn (E := E) σ (Icc 0 1) s))) := if_pos h
-- Def 2.9 (2)
example : τ.timelikeDiam ∞ = ⨆ (p : M) (q : M), τ.lorentzDist ∞ p q := rfl
end General

section Minkowski
-- the paper's space, `d ≥ 1`
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

-- « for p ≪ q the unique length maximising geodesic is the straight line », the value
example {p q : ℝ × V} (h : (minkowskiTime V).CurveLt ∞ p q) :
    ((minkowskiTime V).lorentzDist ∞ p q).toReal ^ 2 = -minkowskiForm V (q - p) (q - p) :=
  (minkowski_lorentzDist_sq (by simp) h).2

-- Step 2.2
example {c : ℝ → ℝ × V} (h : (minkowskiTime V).IsFutureDirectedCurve ∞ (Ici 0) c)
    (hend : ¬ ∃ y, Tendsto c atTop (𝓝 y)) :
    Tendsto (fun s ↦ (minkowskiTime V).lorentzDist ∞ (c 0) (c s)) atTop (𝓝 ⊤) :=
  minkowski_tendsto_lorentzDist_atTop (by simp) h hend

-- as Step 2 uses it: `γ : [-1, 0) → M`, `s₀ ∈ (0, 1)`; for every `C` there is `s₁ ∈ (0, s₀)`
example {γ : ℝ → ℝ × V} (h : (minkowskiTime V).IsFutureDirectedCurve ∞ (Ico (-1) 0) γ)
    (hend : FutureInextendible 0 (Ico (-1) 0) γ) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (C : ℝ) :
    ∃ s₁ ∈ Ioo 0 s₀, ENNReal.ofReal C < (minkowskiTime V).lorentzDist ∞ (γ (-s₀)) (γ (-s₁)) := by
  have h1 := minkowski_tendsto_lorentzDist_of_futureInextendible (by simp) h hend (s₀ := -s₀)
    ⟨by linarith [hs₀.2], by linarith [hs₀.1]⟩
  obtain ⟨t, ht, ht'⟩ := ((h1.eventually (lt_mem_nhds ENNReal.ofReal_lt_top)).and
    (Ioo_mem_nhdsLT (show -s₀ < 0 by linarith [hs₀.1]))).exists
  exact ⟨-t, ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, by simpa using ht⟩

-- the examples exist: dimension 1 + 1
example := exists_bounded_length_tendsto_lorentzDist (F := ℝ) (n := ∞) (e := 1) (by simp) (by simp)
example := slab_timelikeDiam (F := ℝ) (n := ∞) (by simp) one_pos
example := funnel_lorentzDist_eq_top (n := ∞) (by simp)
end Minkowski

#print axioms Metric.lorentzLength
#print axioms Metric.intervalIntegrable_speedOn
#print axioms Metric.lorentzLength_add
#print axioms Metric.lorentzLength_pos
#print axioms Metric.lorentzLength_comp
#print axioms Metric.restrict_lorentzLength
#print axioms TimeOrientation.lorentzDist
#print axioms TimeOrientation.timelikeDiam
#print axioms TimeOrientation.lorentzDist_eq_iSup
#print axioms TimeOrientation.lorentzDist_pos_iff
#print axioms TimeOrientation.ofReal_lorentzLength_le
#print axioms TimeOrientation.lorentzDist_add_le
#print axioms TimeOrientation.restrict_lorentzDist_eq
#print axioms minkowski_isGreatest_lorentzLength
#print axioms minkowski_eq_line_of_lorentzLength_eq
#print axioms minkowski_lorentzDist_eq
#print axioms minkowski_lorentzDist_sq
#print axioms minkowski_exists_isFutureEnd_or_tendsto
#print axioms minkowski_exists_forall_lt_lorentzDist
#print axioms futureExtendible_comp_iff
#print axioms minkowski_tendsto_lorentzDist_atTop
#print axioms minkowski_tendsto_lorentzDist_of_futureInextendible
#print axioms minkowski_timelikeDiam
#print axioms exists_bounded_length_tendsto_lorentzDist
#print axioms minkowski_lorentzDist_null
#print axioms minkowski_lorentzDist_two_one
#print axioms slab_timelikeDiam
#print axioms funnelMetric_isCkMetric
#print axioms funnel_lorentzDist_eq_top
