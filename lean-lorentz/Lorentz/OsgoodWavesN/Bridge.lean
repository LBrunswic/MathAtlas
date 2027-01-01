import Causal.Cone.DominatingBridge
import Causal.Model.PdeNegative.BurgersEntropy

/-!
# From hypersurfaces to order, modulo null sets

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`). **No label is marked.** Layer 1: a cone field on a manifold, a measure, an equation; no metric.

The solutions of an equation in a Lebesgue class are not maps. `Causal.PdeNegative.DeterminedByPastAE` is « determined by the past » with « equal near `y` » read as « equal almost everywhere in a neighbourhood of `y` ».

* `DeterminedByFutureAE`, **`DominatesAE C E μ u`**: determined by the past and by the future, modulo the null sets of `μ`. `DominatesEquationAE`: at every solution. `DominatesAE.of_faster`: a faster causality dominates too.
* `UniqueAcrossUpAE`, `UniqueAcrossDownAE`, `UniqueAcrossAE`: « unique across the hypersurfaces » of the cone field, modulo null sets: if `v = u` almost everywhere where `φ < φ(p)`, then `v = u` almost everywhere near `p`.
* **`UniqueAcrossAE.dominatesAE`: the theorem of the bridge (`Causal.UniqueAcross.dominates`) modulo null sets.**

## The proof

It is deduced from the theorem for maps, and its proof is not done again. `u` is fixed. The set of the points near which `v = u` almost everywhere is open; let `w` be `0` on it and `1` off it. The maps which are locally of this form, for
solutions `v`, are the solutions of an equation (`badEquation`), and `v = u` almost everywhere near `y` iff `w = 0` near `y`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz.OsgoodWavesN

open Causal Causal.PdeNegative

universe u v w

section Order

variable {M : Type v} {B : Type w} [TopologicalSpace M] [MeasurableSpace M]

/-- **Determined by the future modulo null sets**: determined by the past for the opposite causality. -/
def DeterminedByFutureAE (C : Causality M) (𝓔 : Equation M B) (μ : Measure M) (u : M → B) : Prop := DeterminedByPastAE C.dual 𝓔 μ u

/-- **`C` dominates the equation at `u`, modulo the null sets of `μ`**: `u` is determined by the past and by the future. -/
def DominatesAE (C : Causality M) (𝓔 : Equation M B) (μ : Measure M) (u : M → B) : Prop := DeterminedByPastAE C 𝓔 μ u ∧ DeterminedByFutureAE C 𝓔 μ u

/-- **`C` dominates the equation modulo the null sets of `μ`**: it does so at every solution. -/
def DominatesEquationAE (C : Causality M) (𝓔 : Equation M B) (μ : Measure M) : Prop := ∀ u : M → B, 𝓔.IsSolution u → DominatesAE C 𝓔 μ u

variable {C C' : Causality M} {𝓔 𝓔' : Equation M B} {μ : Measure M} {u : M → B}

theorem determinedByPastAE_of_faster (h : ∀ (U : Opens M) (x y : M), C.le U x y → C'.le U x y) (hu : DeterminedByPastAE C 𝓔 μ u) : DeterminedByPastAE C' 𝓔 μ u := fun p N hN ↦
  let ⟨U, hpU, hUN, hU⟩ := hu p N hN
  ⟨U, hpU, hUN, fun v hv hvu ↦ hU v hv fun y hy ↦ hvu y (h U y p hy)⟩

/-- **A causality which is faster than a dominating one is dominating.** -/
theorem DominatesAE.of_faster (h : C.LeNested C') (hu : DominatesAE C 𝓔 μ u) : DominatesAE C' 𝓔 μ u :=
  ⟨determinedByPastAE_of_faster (fun _ _ _ ↦ fun hxy ↦ h hxy) hu.1, determinedByPastAE_of_faster (C := C.dual) (C' := C'.dual) (fun _ _ _ ↦ fun hxy ↦ h hxy) hu.2⟩

end Order

section Bridge

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [MeasurableSpace M] {B : Type w}

/-- **Unique across the hypersurfaces of `C`, upwards, modulo null sets**: `φ` is smooth on `V`, with `dφ_p > 0` on `C(p)`. A solution `v` on `V` which is `u` almost everywhere where `φ < φ(p)` is `u` almost everywhere near `p`. -/
def UniqueAcrossUpAE (C : ClosedConeField E M) (𝓔 : Equation M B) (μ : Measure M) (u : M → B) : Prop :=
  ∀ (V : Opens M) (p : M), p ∈ V → ∀ v ∈ 𝓔.Sol V, ∀ φ : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ V → IncAt C φ p →
    (∀ᵐ z ∂μ, ∀ hz : z ∈ V, φ z < φ p → v ⟨z, hz⟩ = u z) → ∀ᶠ z in 𝓝 p ⊓ ae μ, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z

/-- The same downwards, with `φ > φ(p)`. -/
def UniqueAcrossDownAE (C : ClosedConeField E M) (𝓔 : Equation M B) (μ : Measure M) (u : M → B) : Prop :=
  ∀ (V : Opens M) (p : M), p ∈ V → ∀ v ∈ 𝓔.Sol V, ∀ φ : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ V → IncAt C φ p →
    (∀ᵐ z ∂μ, ∀ hz : z ∈ V, φ p < φ z → v ⟨z, hz⟩ = u z) → ∀ᶠ z in 𝓝 p ⊓ ae μ, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z

/-- **`u` is unique across the hypersurfaces of `C`, modulo null sets.** -/
def UniqueAcrossAE (C : ClosedConeField E M) (𝓔 : Equation M B) (μ : Measure M) (u : M → B) : Prop := UniqueAcrossUpAE C 𝓔 μ u ∧ UniqueAcrossDownAE C 𝓔 μ u

/-- `v = u` almost everywhere near `y`. -/
def AEEqNear (μ : Measure M) (u : M → B) {V : Opens M} (v : V → B) (y : M) : Prop := ∀ᶠ z in 𝓝 y ⊓ ae μ, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem AEEqNear.eventually {μ : Measure M} {u : M → B} {V : Opens M} {v : V → B} {y : M} (h : AEEqNear μ u v y) : ∀ᶠ z in 𝓝 y, AEEqNear μ u v z := by
  obtain ⟨N, hN, hae⟩ := eventually_nhds_inf_ae_iff.1 h
  filter_upwards [eventually_mem_nhds_iff.2 hN] with z hz
  exact eventually_nhds_inf_ae_iff.2 ⟨N, hz, hae⟩

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem AEEqNear.restrict_iff {μ : Measure M} {u : M → B} {V V' : Opens M} (hV : V' ≤ V) {v : V → B} {y : M} (hy : y ∈ V') :
    AEEqNear μ u (fun x : V' ↦ v ⟨x, hV x.2⟩) y ↔ AEEqNear μ u v y := by
  constructor
  · intro h
    filter_upwards [h, mem_inf_of_left (V'.isOpen.mem_nhds hy)] with z hz hzV _
    exact hz hzV
  · intro h
    filter_upwards [h] with z hz hzV
    exact hz (hV hzV)

/-- **The sets of the points where a solution differs from `u`**: the maps `w` such that, near each point, `w = 0` exactly at the points near which `v = u` almost everywhere, for some solution `v`. -/
def badEquation (𝓔 : Equation M B) (μ : Measure M) (u : M → B) : Equation M ℝ :=
  localEquation (fun w p ↦ ∃ V : Opens M, p ∈ V ∧ ∃ v ∈ 𝓔.Sol V, ∀ᶠ z in 𝓝 p, w z = 0 ↔ AEEqNear μ u v z)
    fun _ _ _ hfg ⟨V, hp, v, hv, h⟩ ↦ ⟨V, hp, v, hv, by filter_upwards [hfg, h] with z h1 h2; rw [← h1]; exact h2⟩

variable {C : ClosedConeField E M} {𝓔 : Equation M B} {μ : Measure M} {u : M → B}

open scoped Classical in
/-- The map of a solution. -/
theorem bad_mem_sol {U : Opens M} {v : U → B} (hv : v ∈ 𝓔.Sol U) : (fun z : U ↦ if AEEqNear μ u v z then (0 : ℝ) else 1) ∈ (badEquation 𝓔 μ u).Sol U := by
  refine mem_localEquation_iff (f := fun z ↦ if AEEqNear μ u v z then (0 : ℝ) else 1) |>.2 fun p hp ↦ ⟨U, hp, v, hv, Eventually.of_forall fun z ↦ ?_⟩
  by_cases h : AEEqNear μ u v z <;> simp [h]

/-- One step, for the two directions. -/
theorem bad_step [SecondCountableTopology M] {V : Opens M} {p : M} (hp : p ∈ V) {w : V → ℝ} (hw : w ∈ (badEquation 𝓔 μ u).Sol V) {S : Set M} (hS : ∀ z : V, (z : M) ∈ S → w z = 0)
    (hstep : ∀ V' : Opens M, V' ≤ V → p ∈ V' → ∀ v ∈ 𝓔.Sol V', (∀ᵐ z ∂μ, ∀ hz : z ∈ V', z ∈ S → v ⟨z, hz⟩ = u z) → AEEqNear μ u v p) : ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, w ⟨z, hz⟩ = 0 := by
  obtain ⟨V₁, hp₁, v, hv, h⟩ := hw p hp
  obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 h
  set V' : Opens M := V ⊓ V₁ ⊓ ⟨O, hOo⟩ with hV'
  have hpV' : p ∈ V' := ⟨⟨hp, hp₁⟩, hpO⟩
  have hle : V' ≤ V := fun z hz ↦ hz.1.1
  have hle₁ : V' ≤ V₁ := fun z hz ↦ hz.1.2
  have hiff : ∀ z (hz : z ∈ V'), w ⟨z, hle hz⟩ = 0 ↔ AEEqNear μ u v z := fun z hz ↦ by
    have h1 := hO hz.2
    have h2 : zeroExt V w z = w ⟨z, hle hz⟩ := zeroExt_of_mem (hle hz)
    simp only [mem_setOf_eq, h2] at h1
    exact h1
  have hae : ∀ᵐ z ∂μ, ∀ hz : z ∈ V', z ∈ S → (fun x : V' ↦ v ⟨x, hle₁ x.2⟩) ⟨z, hz⟩ = u z := by
    have h1 : μ {z | ∃ hz : z ∈ V', z ∈ S ∧ v ⟨z, hle₁ hz⟩ ≠ u z} = 0 := by
      refine measure_null_of_locally_null _ fun z ⟨hz, hzS, _⟩ ↦ ?_
      obtain ⟨N, hN, hNae⟩ := eventually_nhds_inf_ae_iff.1 ((hiff z hz).1 (hS ⟨z, hle hz⟩ hzS))
      refine ⟨N ∩ {z | ∃ hz : z ∈ V', z ∈ S ∧ v ⟨z, hle₁ hz⟩ ≠ u z}, inter_mem (mem_nhdsWithin_of_mem_nhds hN) self_mem_nhdsWithin, ?_⟩
      refine measure_mono_null (fun y hy ↦ ?_) hNae
      obtain ⟨hyN, hyV, -, hne⟩ := hy
      exact fun hc ↦ hne (hc hyN _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with z hz hzV hzS
    by_contra hc
    exact hz ⟨hzV, hzS, hc⟩
  have h2 := (AEEqNear.restrict_iff hle₁ hpV').1 (hstep V' hle hpV' _ (𝓔.restrict hle₁ hv) hae)
  filter_upwards [h2.eventually, V'.isOpen.mem_nhds hpV'] with z hz hzV' hzV
  exact (hiff z hzV').2 hz

theorem UniqueAcrossUpAE.bad [SecondCountableTopology M] (h : UniqueAcrossUpAE C 𝓔 μ u) : UniqueAcrossUp C (badEquation 𝓔 μ u) fun _ ↦ 0 := fun _ p hp _ hw φ hφ hinc hwφ ↦
  bad_step hp hw (S := {z | φ z < φ p}) hwφ fun V' hV' hpV' v hv hae ↦ h V' p hpV' v hv φ (hφ.mono hV') hinc hae

theorem UniqueAcrossDownAE.bad [SecondCountableTopology M] (h : UniqueAcrossDownAE C 𝓔 μ u) : UniqueAcrossDown C (badEquation 𝓔 μ u) fun _ ↦ 0 := fun _ p hp _ hw φ hφ hinc hwφ ↦
  bad_step hp hw (S := {z | φ p < φ z}) hwφ fun V' hV' hpV' v hv hae ↦ h V' p hpV' v hv φ (hφ.mono hV') hinc hae

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [NormedSpace ℝ E] [NormedAddCommGroup E] in
open scoped Classical in
theorem determinedByPastAE_of_bad {K : Causality M} (h : K.DeterminedByPast (badEquation 𝓔 μ u) fun _ ↦ 0) : DeterminedByPastAE K 𝓔 μ u := by
  intro p N hN
  obtain ⟨U, hpU, hUN, hU⟩ := h p N hN
  refine ⟨U, hpU, hUN, fun v hv hvu ↦ ?_⟩
  have h1 := (hU _ (bad_mem_sol (μ := μ) (u := u) hv) fun y hy hne ↦ by
    have h2 : AEEqNear μ u v y := hvu y hy hne
    filter_upwards [h2.eventually] with z hz _
    exact if_pos hz).self_of_nhds hpU
  by_contra hc
  have hc : ¬ AEEqNear μ u v p := hc
  exact one_ne_zero ((if_neg hc).symm.trans h1)

variable [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- **From hypersurfaces to order, modulo null sets.** If `u` is unique across the hypersurfaces of the closed cone field of `P` modulo the null sets of `μ`, the causality of `P` dominates the equation at `u` modulo these null sets:
by the past and by the future. `μ` is any measure. -/
theorem UniqueAcrossAE.dominatesAE {P : ConePair E M} (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (h : UniqueAcrossAE P.causal 𝓔 μ u) : DominatesAE P.causality 𝓔 μ u := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  exact ⟨determinedByPastAE_of_bad (h.1.bad.determinedByPast hreg), determinedByPastAE_of_bad (h.2.bad.determinedByFuture hreg)⟩

end Bridge

end Lorentz.OsgoodWavesN
