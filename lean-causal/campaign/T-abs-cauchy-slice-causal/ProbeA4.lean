import Causal.CBG.GermGeometry
open Causal Set TopologicalSpace Topology Lean

/-! Probe: the A4 fields of `Causal.CBG.GermGeometry` (of `Geometry` until T-abs-cbg-restart-field), verbatim, from its A2 fields with `sing₀ = ∅`. -/

universe u

variable (𝔊 : CBG.PreGeometry.{u})

/-- The A2 facts of a `Geometry`, `sing s 0 = ∅`, asked as its fields ask them. -/
structure A2Regular : Prop where
  causallyArcConnected : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : 𝔊.Str M), (𝔊.causality s).GloballyHyperbolic →
    (𝔊.causality s).CausallyArcConnected
  pushUp : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : 𝔊.Str M), (𝔊.causality s).GloballyHyperbolic →
    (𝔊.causality s).PushUp
  stronglyTarentinFuture : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : 𝔊.Str M), (𝔊.causality s).GloballyHyperbolic →
    (𝔊.causality s).StronglyTarentinFuture
  stronglyTarentinPast : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : 𝔊.Str M), (𝔊.causality s).GloballyHyperbolic →
    (𝔊.causality s).StronglyTarentinPastOff ∅
  isCompact_Jplus_inter_Jminus : ∀ {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] (s : 𝔊.Str M),
    (𝔊.causality s).GloballyHyperbolic → ∀ S : Set M,
    (𝔊.causality s).IsCauchySurface S → ∀ p : M,
      IsCompact ((𝔊.causality s).Jplus ⊤ S ∩ (𝔊.causality s).Jminus ⊤ {p})
  isCompact_Jminus_inter_Jplus : ∀ {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] (s : 𝔊.Str M),
    (𝔊.causality s).GloballyHyperbolic → ∀ S : Set M,
    (𝔊.causality s).IsCauchySurface S → ∀ p : M,
      IsCompact ((𝔊.causality s).Jminus ⊤ S ∩ (𝔊.causality s).Jplus ⊤ {p})

variable {𝔊}

theorem slice_future_of_A2 (h : A2Regular 𝔊) :
    ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : 𝔊.Str M) (U : Opens M) (S : Set M),
    (𝔊.causality s).GloballyHyperbolic →
    (𝔊.causality s).GloballyHyperbolicOn U → S ⊆ U → (𝔊.causality s).IsCauchySurface S →
    (𝔊.causality s).IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
    p ∈ (𝔊.causality s).Jplus ⊤ S →
    (𝔊.causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jplus ⊤ S = {p} →
    ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  intro M _ _ _ _ s U S hG _ hSU hS hSU' p hp hpS h310 O hO
  obtain ⟨U', -, h1, h2, -, h3, h4⟩ := Causality.exists_cauchy_slice_future_of_stronglyTarentin hG
    (h.causallyArcConnected s hG) (h.pushUp s hG) (h.stronglyTarentinFuture s hG)
    (fun x => h.stronglyTarentinPast s hG x (notMem_empty x)) hSU hS hSU'
    (h.isCompact_Jplus_inter_Jminus s hG S hS) hp hpS h310.subset (O.isOpen.mem_nhds hO)
  exact ⟨U', h1, h2, h3, h4⟩

theorem slice_past_of_A2 (h : A2Regular 𝔊) :
    ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : 𝔊.Str M) (U : Opens M) (S : Set M),
    (𝔊.causality s).GloballyHyperbolic →
    (𝔊.causality s).GloballyHyperbolicOn U → S ⊆ U → (𝔊.causality s).IsCauchySurface S →
    (𝔊.causality s).IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
    p ∈ (𝔊.causality s).Jminus ⊤ S →
    (𝔊.causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jminus ⊤ S = {p} →
    ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  intro M _ _ _ _ s U S hG _ hSU hS hSU' p hp hpS h310 O hO
  obtain ⟨U', -, h1, h2, -, h3, h4⟩ := Causality.exists_cauchy_slice_past_of_stronglyTarentin hG
    (h.causallyArcConnected s hG) (h.pushUp s hG) (h.stronglyTarentinFuture s hG)
    (fun x => h.stronglyTarentinPast s hG x (notMem_empty x)) hSU hS hSU'
    (h.isCompact_Jminus_inter_Jplus s hG S hS) hp hpS h310.subset (O.isOpen.mem_nhds hO)
  exact ⟨U', h1, h2, h3, h4⟩

/-- The A2 fields of a `Geometry` with `sing s 0 = ∅` for every structure `s` give `A2Regular`. -/
theorem a2Regular_of_geometry (𝔊 : CBG.Geometry.{u})
    (h0 : ∀ {M : Type u} [TopologicalSpace M] (s : 𝔊.Str M), 𝔊.sing s 0 = ∅) :
    A2Regular 𝔊.toPreGeometry where
  causallyArcConnected s := 𝔊.causallyArcConnected s
  pushUp s := 𝔊.pushUp s
  stronglyTarentinFuture s := 𝔊.stronglyTarentinFuture s
  stronglyTarentinPast s hG := h0 s ▸ 𝔊.stronglyTarentinPast s hG
  isCompact_Jplus_inter_Jminus s := 𝔊.isCompact_Jplus_inter_Jminus s
  isCompact_Jminus_inter_Jplus s := 𝔊.isCompact_Jminus_inter_Jplus s

/-- The fields fit: a geometry with `sing₀ = ∅` is a `GermGeometry`, with A3 from the restart and A4 the
derived statements (as `Causal.CBG.Geometry.toGermGeometry`). -/
noncomputable example (𝔊 : CBG.Geometry.{u})
    (h0 : ∀ {M : Type u} [TopologicalSpace M] (s : 𝔊.Str M), 𝔊.sing s 0 = ∅) : CBG.GermGeometry.{u} :=
  { 𝔊 with
    germExt_future := 𝔊.germExt_future
    germExt_past := 𝔊.germExt_past
    slice_future := slice_future_of_A2 (a2Regular_of_geometry 𝔊 h0)
    slice_past := slice_past_of_A2 (a2Regular_of_geometry 𝔊 h0) }

#print axioms slice_future_of_A2
#print axioms slice_past_of_A2
