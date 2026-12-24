import Causal.Remarks.BranchedOpen.Topology
import Causal.Remarks.BranchedOpen.Fibres
import Causal.Remarks.EModelsBPrime

/-!
# Every a.e. `(G,X)`-morphism between `E_{≥0}`-manifolds is open

**`rem:hypotheses_proposition_prop_gx`** — `ETT.tex:635`, by `remarkStrong_massA`, in the form of DEC-341:
« On `E_{≥0}`-manifolds, every branched `(G,X)`-morphism is a strong morphism of topological spacetimes ». This
file removes « if it is open » from the positive half proved in `Causal.Remarks.BranchedMorphisms`.

> Under the hypotheses of Proposition \ref{prop:GX_sing_espace_temps_topo}, every branched
> $(G,X)$-morphism is a morphism of topological spacetimes.

* **`isOpenMap_of_isAEMorphism`**: every a.e. `(G,X)`-morphism (DEC-25) between `E_{≥0}`-manifolds is an open map,
  branch points, singular points of the source and BTZ points included.
* **`strongMorphism_of_isAEMorphism`**: so it is a strong morphism of topological spacetimes for the natural
  causalities, with nothing added; `remarkStrong_massA` is the remark in this form.

## The proof

Constant and degenerate maps are no exception: an a.e. morphism is a local homeomorphism on a dense open set by
definition. The point is local. At a regular point of `M` sent to a regular point, `f` is a local
homeomorphism. Otherwise the bad set `Z` is `f⁻¹(Sing N)` near a regular point of `M`, then `Sing M` near a
singular one. In both cases (`nhds_le_map_of_thin`):

* the fibre of `f x` is countable near `x` (`fibre_of_mem_reg`, `fibre_of_mem_sing`), so `x` has small
  compact neighbourhoods `B` with `f x ∉ f(∂B)`: a sphere of almost every radius, in a chart at `x`;
* `f(Z)` meets each time slice near `f x` in at most one point: the singular points of `N` do, and `f` sends the
  pairwise related singular points of `M` to pairwise related points;
* off `f(Z)`, which does not disconnect a box, `f(B)` is open and closed.

The local form of `f` at a singular source point is not needed, so crossing branch lines
(`E_{4π} → E^{1,2} → E_π`) are covered. The weak half `weakMorphism_of_isAEMorphism`, used here, is proved without
openness: it uses that `f` is open at the points of a dense set only.

## Hypothesis checklist

| paper | here |
|---|---|
| "the hypotheses of Proposition …", any models | ⚠ strengthened: the paper's models `E_κ`, `κ ≥ 0`, with their usual causalities. For other causalities satisfying them the remark fails (`Causal.BranchedMorphisms.not_remark_general`) |
| `E_{≥0}`-manifolds and their causality (DEC-25) | ✓ `SingularGXStructure`, `SFALocal.MassACovered`, `IsAtlasCausalityDEC25` |
| "branched `(G,X)`-morphism" | ✓ read: every a.e. `(G,X)`-morphism (`IsAEMorphism`, DEC-25); not defined in the paper |
| "morphism of topological spacetimes" | ✓ strong (`def:category_topological_spacetimes`), hence weak |
| second countable, Hausdorff, connected | ⚠ weakened: not used |

## SCOPE (disclosed)

* The causality is used in the proof (existence:
  `massA_singular_dec25_models`), not in the statement of `isOpenMap_of_isAEMorphism`.
* No separation, countability or connectedness is asked of `M` and `N`.
* It is not claimed that `f` is a branched covering: an open inclusion is an a.e. morphism. Of the fibres it is
  proved that they are countable near each point, not that they are discrete at the singular points of `M`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Filter Topology TopologicalSpace

namespace BranchedOpen

open BranchedMorphisms

universe u v

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]
  {f : M → N}

/-- **Openness at the regular points of the source.** -/
theorem nhds_le_map_of_mem_reg (hcovN : SFALocal.MassACovered N) {C' : Causality N}
    (hC' : IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) massAModelCausality)
    (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) {x : M}
    (hx : x ∈ Reg (Flat.isom 2) (Minkowski 2) M) : 𝓝 (f x) ≤ map f (𝓝 x) := by
  have hfc : Continuous f := IsAEMorphismOf.continuous hf
  have hreg : ∀ p ∈ Reg (Flat.isom 2) (Minkowski 2) M, f p ∈ Reg (Flat.isom 2) (Minkowski 2) N →
      𝓝 (f p) ≤ map f (𝓝 p) := fun p hp hfp =>
    ((isRegularOn_regLocusOf (G := Flat.isom 2) (aeAtlas (Flat.isom 2) (Minkowski 2) M)
      (aeAtlas (Flat.isom 2) (Minkowski 2) N) f).isLocalHomeomorphOn.map_nhds_eq
      (show p ∈ regLocus (Flat.isom 2) (Minkowski 2) f by rw [hf.regLocus_eq]; exact ⟨hp, hfp⟩)).ge
  obtain ⟨χ, hy, -, -, hs⟩ := exists_target_chart hcovN hC' (f x)
  obtain ⟨e, he, hxe⟩ := mem_support.1 hx
  obtain ⟨O₁, hO₁, hfib⟩ := fibre_of_mem_reg hcovN hf hx
  have hcount : ({p | f p = f x} ∩ (e.source ∩ O₁)).Countable :=
    (countable_singleton x).mono fun p hp => hfib p hp.2.2 hp.1
  have hd : Dense (f ⁻¹' Sing (Flat.isom 2) (Minkowski 2) N)ᶜ :=
    (IsAEMorphismOf.isPortly_regLocusOf hf).dense.mono fun p hp h => by
      have hp' : p ∈ regLocus (Flat.isom 2) (Minkowski 2) f := hp
      rw [hf.regLocus_eq] at hp'
      exact h hp'.2
  refine nhds_le_map_of_thin hfc hy (O₀ := e.source ∩ f ⁻¹' χ.source)
    (inter_mem (e.open_source.mem_nhds hxe) ((χ.open_source.preimage hfc).mem_nhds hy))
    ((isClosed_sing (Flat.isom 2) (Minkowski 2) N).preimage hfc) hd
    (fun p hp hpZ => hreg p (mem_support.2 ⟨e, he, hp.1⟩) (not_not.1 hpZ))
    (fun p hp hpZ q hq hqZ h => congrArg χ (hs _ hp.2 hpZ _ hq.2 hqZ h)) fun O hO => ?_
  exact exists_compact_nhds_of_countable e hxe hO₁ hcount hO

/-- **Openness at the singular points of the source.** -/
theorem nhds_le_map_of_mem_sing (hcovM : SFALocal.MassACovered M) (hcovN : SFALocal.MassACovered N)
    {C : Causality M} {C' : Causality N}
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hC' : IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) massAModelCausality)
    (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) {x : M}
    (hx : x ∈ Sing (Flat.isom 2) (Minkowski 2) M) : 𝓝 (f x) ≤ map f (𝓝 x) := by
  have hfc : Continuous f := IsAEMorphismOf.continuous hf
  obtain ⟨χ, hy, hle, -, -⟩ := exists_target_chart hcovN hC' (f x)
  obtain ⟨V, hxV, -, hV, -⟩ := (weakMorphism_of_isAEMorphism hcovM hcovN hC hC' hf).local_mono x
    (chartSource χ) hy
  obtain ⟨O₂, hO₂, hcomp⟩ := (sing_comparable hcovM hC hx).1 V hxV
  obtain ⟨O₁, hO₁, hfib⟩ := fibre_of_mem_sing hcovM hcovN hC hC' hf hx
  -- a metric chart of the model at `x`
  have hcompact : ∀ O ∈ 𝓝 x, ∃ B ⊆ O, IsCompact B ∧ B ∈ 𝓝 x ∧ ∀ p ∈ B, f p = f x → p ∈ interior B := by
    have key : ∀ {Y : Type} [MetricSpace Y] [ProperSpace Y] (e : OpenPartialHomeomorph M Y), x ∈ e.source →
        ∀ O ∈ 𝓝 x, ∃ B ⊆ O, IsCompact B ∧ B ∈ 𝓝 x ∧ ∀ p ∈ B, f p = f x → p ∈ interior B := by
      intro Y _ _ e hxe O hO
      haveI : SecondCountableTopology Y := secondCountable_of_proper
      refine exists_compact_nhds_of_countable (F := {p | f p = f x}) e hxe hO₁ ?_ hO
      have h1 : ({p | f p = f x} ∩ (e.source ∩ O₁) ∩ Reg (Flat.isom 2) (Minkowski 2) M).Countable := by
        refine countable_of_isolated e (F := {p | f p = f x}) (fun p hp => hp.1.2.1) (fun p hp => hp.1.1)
          fun p hp => ?_
        obtain ⟨O', hO', h⟩ := fibre_of_mem_reg hcovN hf hp.2
        exact ⟨O', hO', fun q hq hqf => h q hq ((show f q = f x from hqf).trans hp.1.1.symm)⟩
      refine (h1.union (countable_singleton x)).mono fun p hp => ?_
      by_cases hpr : p ∈ Reg (Flat.isom 2) (Minkowski 2) M
      · exact Or.inl ⟨hp, hpr⟩
      · exact Or.inr (hfib p hp.2.2 hpr hp.1)
    obtain ⟨o, e, -, hxe⟩ := hcovM x hx
    rcases o with _ | ⟨κ, hκ⟩
    · exact key (Y := E0) e hxe
    · haveI : Fact (0 < κ) := ⟨hκ⟩
      exact key (Y := Massive κ) e hxe
  refine nhds_le_map_of_thin hfc hy hO₂ (isClosed_sing (Flat.isom 2) (Minkowski 2) M) ?_
    (fun p _ hpZ => nhds_le_map_of_mem_reg hcovN hC' hf (not_not.1 hpZ)) (fun p hp hpZ q hq hqZ h => ?_) hcompact
  · rw [Sing, compl_compl]; exact (isPortly_reg _ _ M).dense
  · by_cases hpq : p = q
    · rw [hpq]
    · rcases hcomp p hp hpZ q hq hqZ hpq with h' | h'
      · exact congrArg χ (hle _ _ (hV h') h)
      · exact (congrArg χ (hle _ _ (hV h') h.symm)).symm

/-- **Every a.e. `(G,X)`-morphism between `E_{≥0}`-manifolds is an open map**, singular points of the source, branch
points and BTZ points included. -/
theorem isOpenMap_of_isAEMorphism (hcovM : SFALocal.MassACovered M) (hcovN : SFALocal.MassACovered N)
    (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) : IsOpenMap f := by
  obtain ⟨C, hC, -⟩ := massA_singular_dec25_models (M := M) MassAModelsInstance.hreg_massAModel
    EModelsBPrime.hiso_massAModel hcovM
  obtain ⟨C', hC', -⟩ := massA_singular_dec25_models (M := N) MassAModelsInstance.hreg_massAModel
    EModelsBPrime.hiso_massAModel hcovN
  refine isOpenMap_iff_nhds_le.2 fun x => ?_
  by_cases hx : x ∈ Reg (Flat.isom 2) (Minkowski 2) M
  · exact nhds_le_map_of_mem_reg hcovN hC' hf hx
  · exact nhds_le_map_of_mem_sing hcovM hcovN hC hC' hf hx

/-- **Every a.e. `(G,X)`-morphism between `E_{≥0}`-manifolds is a strong morphism of topological spacetimes** for the
natural causalities. -/
theorem strongMorphism_of_isAEMorphism {C : Causality M} {C' : Causality N}
    (hcovM : SFALocal.MassACovered M) (hcovN : SFALocal.MassACovered N)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hC' : IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) massAModelCausality)
    (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) : StrongMorphism C C' f :=
  strongMorphism_of_isAEMorphism_of_isOpenMap hcovM hcovN hC hC' hf
    (isOpenMap_of_isAEMorphism hcovM hcovN hf)

end Manifold

/-- The remark for the models `E_κ`, `κ ≥ 0`, with the causalities `DY`, strong morphisms, no openness asked. -/
def RemarkStrongFor (DY : ∀ o, Causality (MassAModel o)) : Prop :=
  ∀ (M : Type u) (N : Type v) [TopologicalSpace M] [TopologicalSpace N]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) N],
    SFALocal.MassACovered M → SFALocal.MassACovered N → ∀ (C : Causality M) (C' : Causality N),
    IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) DY →
    IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) DY →
    ∀ f : M → N, IsAEMorphism (Flat.isom 2) (Minkowski 2) f → StrongMorphism C C' f

/-- **`rem:hypotheses_proposition_prop_gx` for the causalities of the paper, strong morphisms, nothing added.** -/
theorem remarkStrong_massA : RemarkStrongFor.{u, v} massAModelCausality :=
  fun _ _ _ _ _ _ hM hN _ _ hC hC' _ hf => strongMorphism_of_isAEMorphism hM hN hC hC' hf

end BranchedOpen

end Causal
