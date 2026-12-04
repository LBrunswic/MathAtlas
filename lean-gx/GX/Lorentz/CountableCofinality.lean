import GX.Lorentz.GerochLines
import GX.Lorentz.CauchyComponents
import GX.BBS.ExtensionSeq

/-!
# BBS § 6.5: Geroch for particle structures without connectedness; every chain of causal Cauchy extensions has countable cofinality; `bbsprop:extension1` for DEC-279's class

**`bbsprop:extension1`** — `colI_v1.tex:2654`, in DEC-279's reading (the class of targets
`causalExtensionTargets`, « maximal » `IsMaximalFor` relative to it); **0 `sorry`**, no carried
hypothesis beyond `(M, A, C)` in the class and `S` a Cauchy surface of record.
**`bbsrem:proof_above_sketchy_example`** — `colI_v1.tex:2679`: the inverse limit of a chain of
extensions is a member of the class, so every non-empty chain is bounded.

Target `T-bbs-s6-countable-cofinality` (`roadmap/roadmap.toml`; route
`papers/bbs/NOTES-3+1.md` N35 § 1, with N28 and N34; DEC-213, DEC-214, DEC-279).

> $(M, S)$ admits a maximal singular AdS extension, i.e. a Cauchy embedding into
> a maximal globally hyperbolic singular AdS spacetime $(\widehat{M}, \hat{S})$ without
> interaction. (l.2654–2657)

> Now, any totally ordered subset $A$ of $\overline{\mathcal M}$ admits an upper bound in $A$:
> the inverse limit of (representants of) the elements of $A$. (l.2672–2674)

> The proof above is sketchy: for example, we did not justify the fact that the inverse
> limit is naturally a singular AdS spacetime. This is however a straightforward verification,
> the same as in the classical situation, and is left to the reader. (l.2680–2683; the
> commented-out l.2682 omitted)

## Main declarations

* § 1, Geroch for particle structures with no connectedness:
  `GX.SingularChartStructure.IsParticleStructure.secondCountableTopology_of_isCauchySurface_of_t2Space`
  (a Hausdorff particle structure at `κ = −1` whose Causality of record has a second countable
  Cauchy surface is second countable) and its iff form
  `…IsParticleStructure.secondCountableTopology_iff_of_isCauchySurface_of_t2Space`.
* § 2, chains, any class `P ⊆ extensionTargets` with causal members:
  `…ExtensionFor.chainUnion_secondCountableTopology`, `…ExtensionFor.countableCofinality_of_isCausal`;
  at DEC-279's class `…ExtensionFor.countableCofinality_causalExtensionTargets`,
  `…ExtensionFor.chainUnion_causalExtensionTargets` (the inverse limit is in the class:
  `bbsrem:proof_above_sketchy_example`), `…ExtensionFor.chains_bounded_causal` (l.2672–2674).
* § 3, **`GX.SingularChartStructure.exists_maximal_cauchyEmbedding_causalTargets`**
  (`bbsprop:extension1`, the printed conclusion) and
  `…ExtensionFor.exists_le_maximal_causalTargets` (every extension lies below a maximal one,
  which is moreover inextensible: every morphism out of it is an isometric homeomorphism).
* § 4, instances: `GX.adsStaticBase_countableCofinality_geroch_instance` (§ 1 on the static base
  with its slice), `GX.adsStaticBase_countableCofinality_instance` (§ 2–§ 3 at the static base and
  on the chain `adsStepChain`).

## Hypothesis checklist

| paper / the target | here |
|---|---|
| § 1: `[T2Space M]`, particle structure, `S` Cauchy for the Causality of record, `S` second countable | ✓ carried |
| § 1: `[ConnectedSpace M]` of `GerochLines` | ⚠ weakened: not asked (components, `CauchyComponents`) |
| `(M, S)` a GH singular AdS spacetime without interaction | ✓ `causalExtensionTargets M A C` and `A.IsCauchySurfaceFor C S` (DEC-279) |
| « maximal » (`bbsdef:maximal_cauchy_embedding_singular`, l.2651–2652) | ✓ `IsMaximalFor causalExtensionTargets` (DEC-279) |
| the chain bound of l.2672–2674 | ✓ proved, `CountableCofinality` no longer carried |

## SCOPE (disclosed)

* The reading of the class and of « maximal » is DEC-279's (delegated ruling); the marks are
  claims in that reading.
* The upper bound of a chain in `ExtensionFor` (Type `u`) is obtained through lean-causal's
  `AbstractDev` route (`chains_bounded_of_seqBound_countableCofinality`), not as the chain union
  itself, which lives in `Type (u + 1)` (`GX/BBS/ExtensionChain.lean`, l.58);
  `chainUnion_causalExtensionTargets` states the union's membership at that universe.
* No instance of § 1 on a disconnected space or with a non-empty singular set: no such particle
  structure with a Cauchy surface of record is available in GX (`GX/Lorentz/GerochLines.lean`
  SCOPE (a)). The static base instance is connected and regular.
* Finding, in the proof and the remark, not the statement: the « straightforward verification »
  of l.2680–2683 contains the second countability of the inverse limit, which is a Geroch theorem
  (`GX/BBS/GerochRegular.lean`, `GX/Lorentz/GerochLines.lean`, applied component by component
  through `GX/Lorentz/CauchyComponents.lean`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's `Causal` pin through the strict imports only.
-/

open Set Topology

universe u

namespace GX

namespace SingularChartStructure

/-! ## 1. Geroch for particle structures, without connectedness -/

namespace IsParticleStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **(i) Geroch for particle structures, without connectedness**: a Hausdorff particle structure
at `κ = −1` whose Causality of record has a Cauchy surface `S`, second countable as a subspace, is
second countable. Each component `K` (`exists_component`) is connected, Hausdorff, a particle
structure with the Cauchy surface `Subtype.val ⁻¹' S`, which embeds in `S`; `GerochLines` (ii)
makes `K` second countable, and `CauchyComponents` (i) concludes. -/
theorem secondCountableTopology_of_isCauchySurface_of_t2Space [T2Space M]
    (hA : A.IsParticleStructure) {S : Set M} (hS : (A.adsParticleCausality hA).IsCauchySurface S)
    [SecondCountableTopology S] : SecondCountableTopology M := by
  haveI := hA.locallyConnectedSpace
  refine GX.secondCountableTopology_of_components_of_isCauchySurface hS fun x => ?_
  obtain ⟨⟨K, hKo⟩, hK, -, hconn, hT2, hAK, hSK⟩ := hA.exists_component x
  simp only [TopologicalSpace.Opens.coe_mk] at hK
  subst hK
  haveI := hconn
  haveI := hT2 inferInstance
  let f : (Subtype.val ⁻¹' S : Set (⟨connectedComponent x, hKo⟩ : TopologicalSpace.Opens M)) → S :=
    fun y => ⟨y.1.1, y.2⟩
  have hf : IsInducing f := by
    refine IsInducing.of_comp (g := (Subtype.val : S → M)) (by fun_prop) continuous_subtype_val ?_
    have hcomp : (Subtype.val : S → M) ∘ f = Subtype.val ∘ Subtype.val := rfl
    rw [hcomp]
    exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
  haveI := hf.secondCountableTopology
  exact hAK.secondCountableTopology_of_isCauchySurface (hSK S hS)

/-- **(i), the iff form**: for a Cauchy surface `S` of the Causality of record of a Hausdorff
particle structure, with no countability asked of `S`, `M` is second countable iff `S` is. -/
theorem secondCountableTopology_iff_of_isCauchySurface_of_t2Space [T2Space M]
    (hA : A.IsParticleStructure) {S : Set M}
    (hS : (A.adsParticleCausality hA).IsCauchySurface S) :
    SecondCountableTopology M ↔ SecondCountableTopology S :=
  ⟨fun _ => inferInstance, fun _ => hA.secondCountableTopology_of_isCauchySurface_of_t2Space hS⟩

end IsParticleStructure

/-! ## 2. Chains -/

namespace ExtensionFor

section Chain

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
  (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
    (D : Causal.Causality N), P N B D → extensionTargets N B D)

/-- **(ii) The union of a chain of causal members is second countable**: empty, or (i) at the
Cauchy surface `ι α₀ ∘ α₀.i '' S` (second countable, `secondCountableTopology_chainSurface`). -/
theorem chainUnion_secondCountableTopology {c : Set (ExtensionFor P A C S)}
    (hc : IsChain (· ≤ ·) c) (hcaus : ∀ α ∈ c, α.D.IsCausal) :
    SecondCountableTopology (chainData hP hc).Glued := by
  rcases isEmpty_or_nonempty (chainData hP hc).Glued with hE | ⟨⟨z⟩⟩
  · exact (TopologicalSpace.isTopologicalBasis_empty.2 hE).secondCountableTopology countable_empty
  · obtain ⟨α₀, -, -⟩ := (chainData hP hc).exists_ι z
    haveI := chainUnion_t2Space hP hc
    haveI := secondCountableTopology_chainSurface hP hc (S := S) α₀
    exact (chainStructure_isParticleStructure hP hc).secondCountableTopology_of_isCauchySurface_of_t2Space
      (chainCausality_isCauchySurface hP hc hcaus α₀)

include hP in
/-- **(ii) `CountableCofinality` for every class `P ⊆ extensionTargets` with causal members**
(`countableCofinality_iff_secondCountable`). -/
theorem countableCofinality_of_isCausal
    (hPc : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → D.IsCausal) :
    CountableCofinality P A C S :=
  (countableCofinality_iff_secondCountable hP).2 fun _ hc =>
    chainUnion_secondCountableTopology hP hc fun α _ => hPc _ _ _ α.mem

end Chain

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {C : Causal.Causality M} {S : Set M}

/-- **(ii) at DEC-279's class**: `CountableCofinality causalExtensionTargets A C S`, for every
`(A, C, S)`. -/
theorem countableCofinality_causalExtensionTargets :
    CountableCofinality causalExtensionTargets A C S :=
  countableCofinality_of_isCausal causalExtensionTargets_sub fun _ _ _ _ h => h.2

/-- **(iv) `bbsrem:proof_above_sketchy_example`: the inverse limit of a chain of extensions is a
member of DEC-279's class** (at the universe of the union): Hausdorff, second countable (ii), a
particle structure, with a causal Causality (its Cauchy surface: `chainStructure_isCauchySurfaceFor`). -/
theorem chainUnion_causalExtensionTargets {c : Set (ExtensionFor causalExtensionTargets A C S)}
    (hc : IsChain (· ≤ ·) c) :
    causalExtensionTargets (chainData causalExtensionTargets_sub hc).Glued
      (chainStructure causalExtensionTargets_sub hc)
      (chainCausality causalExtensionTargets_sub hc) :=
  ⟨⟨chainUnion_t2Space _ hc,
      chainUnion_secondCountableTopology causalExtensionTargets_sub hc fun α _ => α.mem.2,
      chainStructure_isParticleStructure _ hc⟩,
    chainCausality_isCausal _ hc fun α _ => α.mem.2⟩

/-- **(iv) l.2672–2674: every non-empty chain of extensions of DEC-279's class has an upper bound
in the class.** -/
theorem chains_bounded_causal (c : Set (ExtensionFor causalExtensionTargets A C S))
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) : ∃ Z, ∀ x ∈ c, x ≤ Z :=
  chains_bounded_of_seqBound_countableCofinality seqBound_causalExtensionTargets
    countableCofinality_causalExtensionTargets c hc hne

/-- **(iii) Every extension lies below a maximal one** (DEC-279's class), maximal for the class
and inextensible, with no carried hypothesis. -/
theorem exists_le_maximal_causalTargets (e : ExtensionFor causalExtensionTargets A C S) :
    ∃ e', e ≤ e' ∧ IsMax e' ∧ IsMaximalFor causalExtensionTargets e'.B e'.D (e'.i '' S) ∧
      ∀ (e'' : ExtensionFor causalExtensionTargets A C S) (j : e'.N → e''.N), Mor e' e'' j →
        ∃ φ : e'.N ≃ₜ e''.N, (φ : e'.N → e''.N) = j ∧
          e'.B.IsIso e''.B φ.toOpenPartialHomeomorph :=
  exists_le_maximal_causal countableCofinality_causalExtensionTargets e

end ExtensionFor

/-- **(iii) `bbsprop:extension1`, the printed conclusion, for DEC-279's class (DEC-279)**:
`(M, S)` has a Cauchy embedding `i` into a member `(N, B, D)` of the class such that `(N, i(S))` is
maximal for the class; no hypothesis beyond `hM` and `hS`. -/
theorem exists_maximal_cauchyEmbedding_causalTargets {M : Type u} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
    (hM : causalExtensionTargets M A C) (hS : A.IsCauchySurfaceFor C S) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (B : SingularKStructure (-1) N)
      (D : Causal.Causality N) (i : M → N),
      causalExtensionTargets N B D ∧ A.IsCauchyEmbeddingFor B C D i S ∧
        IsMaximalFor causalExtensionTargets B D (i '' S) :=
  exists_maximal_cauchyEmbedding_causal hM hS ExtensionFor.countableCofinality_causalExtensionTargets

end SingularChartStructure

/-! ## 4. Instances -/

section Instances

open AdSCover SingularChartStructure ExtensionFor

/-- **Instance of (i)**: the static base `AdsStaticBase` with its slice; the hypotheses hold and
the conclusions are re-derived through (i). -/
theorem adsStaticBase_countableCofinality_geroch_instance :
    ∃ hA : adsStaticBaseStructure.IsParticleStructure,
      T2Space AdsStaticBase ∧
      (adsStaticBaseStructure.adsParticleCausality hA).IsCauchySurface adsStaticBaseSlice ∧
      SecondCountableTopology adsStaticBaseSlice ∧ SecondCountableTopology AdsStaticBase ∧
      (SecondCountableTopology AdsStaticBase ↔ SecondCountableTopology adsStaticBaseSlice) := by
  obtain ⟨hA, hT2, -, -, hS, hSc, -⟩ := adsStaticBase_geroch_lines_instance
  haveI := hSc
  exact ⟨hA, hT2, hS, hSc, hA.secondCountableTopology_of_isCauchySurface_of_t2Space hS,
    hA.secondCountableTopology_iff_of_isCauchySurface_of_t2Space hS⟩

/-- **Instance of (ii)–(iv)**: the static base is in DEC-279's class with its slice a Cauchy
surface of record; `CountableCofinality` holds there; the union of `adsStepChain` is in the class;
`adsStepChain` is bounded; and the static base has a maximal extension, no hypothesis carried. -/
theorem adsStaticBase_countableCofinality_instance :
    causalExtensionTargets AdsStaticBase adsStaticBaseStructure adsStaticBaseCausality ∧
      adsStaticBaseStructure.IsCauchySurfaceFor adsStaticBaseCausality adsStaticBaseSlice ∧
      CountableCofinality causalExtensionTargets adsStaticBaseStructure adsStaticBaseCausality
        adsStaticBaseSlice ∧
      causalExtensionTargets (chainData causalExtensionTargets_sub adsStepChain_isChain).Glued
        (chainStructure causalExtensionTargets_sub adsStepChain_isChain)
        (chainCausality causalExtensionTargets_sub adsStepChain_isChain) ∧
      (∃ Z, ∀ x ∈ adsStepChain, x ≤ Z) ∧
      ∃ (N : Type) (_ : TopologicalSpace N) (B : SingularKStructure (-1) N)
        (D : Causal.Causality N) (i : AdsStaticBase → N),
        causalExtensionTargets N B D ∧
          adsStaticBaseStructure.IsCauchyEmbeddingFor B adsStaticBaseCausality D i
            adsStaticBaseSlice ∧
          IsMaximalFor causalExtensionTargets B D (i '' adsStaticBaseSlice) :=
  ⟨adsStatic_causalExtensionTargets, adsStatic_isCauchyEmbeddingFor.2.1,
    countableCofinality_causalExtensionTargets,
    chainUnion_causalExtensionTargets adsStepChain_isChain,
    chains_bounded_causal _ adsStepChain_isChain ⟨_, adsStepChain₀.2⟩,
    exists_maximal_cauchyEmbedding_causalTargets adsStatic_causalExtensionTargets
      adsStatic_isCauchyEmbeddingFor.2.1⟩

end Instances

end GX
