import Lorentz.SmoothCausal

/-! Probe of T-loc-smooth-causal-ladder: the shapes against `Causal.CBG.Geometry`, the smooth and the ETT
specialisations, the axioms. Not part of a library. -/

open Set Topology TopologicalSpace Filter Function Causal.CBG
open scoped Manifold ContDiff

namespace Probe

/-! 1. `A2Facts` is the A2 block of `Geometry`: every geometry gives it, field by field. -/

example (𝔊 : Geometry.{0}) {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : 𝔊.Str M) (hG : (𝔊.causality s).GloballyHyperbolic) :
    A2Facts (𝔊.causality s) (𝔊.sing s 0) where
  causallyArcConnected := 𝔊.causallyArcConnected s hG
  tarentin := 𝔊.tarentin s hG
  pushUp := 𝔊.pushUp s hG
  stronglyTarentinFuture := 𝔊.stronglyTarentinFuture s hG
  stronglyTarentinPast := 𝔊.stronglyTarentinPast s hG
  chronalPastEmpty := 𝔊.chronalPastEmpty s hG
  kPast := 𝔊.kPast s hG
  kPastDense := 𝔊.kPastDense s hG
  timeFunction := 𝔊.timeFunction s hG
  isCompact_Jplus_inter_Jminus := 𝔊.isCompact_Jplus_inter_Jminus s hG
  isCompact_Jminus_inter_Jplus := 𝔊.isCompact_Jminus_inter_Jplus s hG

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [T2Space M] [ConnectedSpace M]
  {g : Lorentz.Metric E M} (τ : Lorentz.TimeOrientation g)

/-! 2. The field `slice_future`, literally, for a C¹ metric on a C² manifold. -/

example [IsManifold 𝓘(ℝ, E) 2 M] [SecondCountableTopology M] (hg : g.IsCkMetric 1) :
    ∀ (U : Opens M) (S : Set M), τ.causality.GloballyHyperbolic →
    τ.causality.GloballyHyperbolicOn U → S ⊆ U → τ.causality.IsCauchySurface S →
    τ.causality.IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
    p ∈ τ.causality.Jplus ⊤ S →
    τ.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S = {p} →
    ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      τ.causality.GloballyHyperbolicOn U' ∧ τ.causality.IsCauchySurfaceOn U' S :=
  fun U S hG _ hSU hS hS' ↦
    τ.causality_slice_future (hg.isLocallyLipschitz_of_one_le le_rfl) U S hG hSU hS hS'

/-! 2'. The field `slice_past`, literally. -/

example [IsManifold 𝓘(ℝ, E) 2 M] [SecondCountableTopology M] (hg : g.IsCkMetric 1) :
    ∀ (U : Opens M) (S : Set M), τ.causality.GloballyHyperbolic →
    τ.causality.GloballyHyperbolicOn U → S ⊆ U → τ.causality.IsCauchySurface S →
    τ.causality.IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
    p ∈ τ.causality.Jminus ⊤ S →
    τ.causality.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jminus ⊤ S = {p} →
    ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      τ.causality.GloballyHyperbolicOn U' ∧ τ.causality.IsCauchySurfaceOn U' S :=
  fun U S hG _ hSU hS hS' ↦
    τ.causality_slice_past (hg.isLocallyLipschitz_of_one_le le_rfl) U S hG hSU hS hS'

/-! 3. Lemma 3.11 for smooth metrics, as printed. -/

example [IsManifold 𝓘(ℝ, E) ∞ M] (hg : g.IsCkMetric ∞) {S : Set M} {U : Opens M}
    (hG : τ.causality.GloballyHyperbolic) (hSU : S ⊆ U) (hS : τ.IsTimelikeCauchyOn ∞ ⊤ S)
    (hS' : τ.IsTimelikeCauchyOn ∞ U S) {p : M} (hp : p ∈ frontier (U : Set M))
    (h310 : τ.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S = {p})
    (W : Set M) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ q ∈ τ.causality.Iplus ⊤ {p},
      τ.causality.Jminus ⊤ {q} ∩ (U : Set M)ᶜ ∩ τ.causality.Jplus ⊤ S ⊆ W :=
  Lorentz.TimeOrientation.sbierski_lemma_3_11 (m := ⊤) (by simp) (n := ∞) (k := ∞) (by simp) (by simp) hg hG
    hSU hS hS' hp h310 (hW.mem_nhds hpW)

/-! 4. The slice of Thm 3.6 for a C² metric on a C³ manifold, from ETT's Cauchy surfaces, no slab hypothesis. -/

example [IsManifold 𝓘(ℝ, E) 3 M] (hg : g.IsCkMetric 2) {S : Set M} {U : Opens M}
    (hG : τ.causality.GloballyHyperbolic) (hSU : S ⊆ U) (hS : τ.causality.IsCauchySurface S)
    (hS' : τ.causality.IsCauchySurfaceOn U S) {p : M} (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ τ.causality.Jplus ⊤ S)
    (h310 : τ.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S ⊆ {p})
    {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ (V W : Opens M) (w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x) (q r₀ : M) (c : ℝ),
      closure (V : Set M) ⊆ O ∧ τ.IsSlice 1 S U W V w p q r₀ c ∧
      τ.causality.Jminus ⊤ {r₀} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S ⊆ {r₀} :=
  Lorentz.TimeOrientation.exists_isSlice_of_isTimelikeCauchyOn (m := 1) one_ne_zero (n := 2) (k := 3)
    (by norm_num) (by norm_num) hg hG hSU
    (Lorentz.TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn one_ne_zero hS)
    (Lorentz.TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn one_ne_zero hS') hp hpS h310 hO

/-! 5. Minkowski space: the facts A2, `F` of finite dimension. -/

example {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    A2Facts (Lorentz.minkowskiTime F).causality ∅ :=
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  Lorentz.Metric.IsCkMetric.a2Facts _ le_rfl (Lorentz.minkowski_isCkMetric F 1)
    Lorentz.minkowskiTime_globallyHyperbolic

end Probe

#print axioms Lorentz.TimeOrientation.causality_a2Facts
#print axioms Lorentz.Metric.IsCkMetric.a2Facts
#print axioms Lorentz.TimeOrientation.causality_compactSlabs
#print axioms Lorentz.TimeOrientation.causality_compactSlabs_opens
#print axioms Lorentz.TimeOrientation.IsTimelikeCauchyOn.compactSlabs
#print axioms Lorentz.TimeOrientation.IsTimelikeCauchyOn.compactSlabs_opens
#print axioms Lorentz.TimeOrientation.causality_kSide
#print axioms Lorentz.TimeOrientation.causality_kSide_dual
#print axioms Lorentz.TimeOrientation.IsTimelikeCauchyOn.kSide
#print axioms Lorentz.TimeOrientation.IsTimelikeCauchyOn.kSide_dual
#print axioms Lorentz.TimeOrientation.exists_isSlice_of_isTimelikeCauchyOn
#print axioms Lorentz.TimeOrientation.exists_isSlice_past_of_isTimelikeCauchyOn
#print axioms Lorentz.TimeOrientation.causality_slice_future
#print axioms Lorentz.TimeOrientation.causality_slice_past
#print axioms Lorentz.TimeOrientation.IsTimelikeCauchyOn.slice_future
#print axioms Lorentz.TimeOrientation.IsTimelikeCauchyOn.slice_past
#print axioms Lorentz.TimeOrientation.IsCommonDevelopment.sbierski_prop_3_7
#print axioms Lorentz.TimeOrientation.IsCommonDevelopment.sbierski_lemma_3_9
#print axioms Lorentz.TimeOrientation.IsCommonDevelopment.sbierski_lemma_3_9_past
#print axioms Lorentz.TimeOrientation.sbierski_lemma_3_11
#print axioms Lorentz.TimeOrientation.sbierski_lemma_3_11_past
#print axioms Lorentz.TimeOrientation.sbierski_lemma_3_3
#print axioms Lorentz.TimeOrientation.causality_le_iff_leOfClass
#print axioms Lorentz.TimeOrientation.causality_lt_iff_ofClass
#print axioms Lorentz.TimeOrientation.globallyHyperbolic_iff_ofClass
#print axioms Lorentz.nullStep_not_isCauchySurface
#print axioms Lorentz.nullStep_compactSlabs
#print axioms Lorentz.nullStep_lemma_3_9_and_3_11
#print axioms Lorentz.nullStep_prop_3_7
#print axioms Lorentz.nullStep_lemma_3_3
