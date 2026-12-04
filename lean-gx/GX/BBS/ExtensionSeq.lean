import GX.BBS.ExtensionSeqUnion
import GX.BBS.ExtensionZorn

/-!
# BBS § 6.5, the sequence bound of `bbsprop:extension1` (κ = −1, DEC-279's class `extensionTargets ∧ D.IsCausal`): the Cauchy clause of the union of an increasing sequence of Cauchy extensions, the union as an upper bound, and the existence of a maximal extension modulo countable cofinality alone

Target `T-bbs-s6-extension-seq` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N28 §§ 1–2, N29 § 1; DEC-213, DEC-214, DEC-279). `bbsprop:extension1`
(`colI_v1.tex` l.2654–2657, proof l.2660–2676) is proved here for DEC-279's class **under one
carried hypothesis**, `ExtensionFor.CountableCofinality`: it is **not marked**. Imports the strict
`GX.BBS.ExtensionSeqUnion` and `GX.BBS.ExtensionZorn` only (lean-causal through them, DEC-33).
0 `sorry`, standard axioms only.

> Now, any totally ordered subset $A$ of $\overline{\mathcal M}$ admits an upper bound in $A$:
> the inverse limit of (representants of) the elements of $A$. By Zorn Lemma, we obtain that
> $\overline{M}$ contains a maximal element. (`colI_v1.tex` l.2672–2675)

> $(M, S)$ admits a maximal singular AdS extension, i.e. a Cauchy embedding into a maximal
> globally hyperbolic singular AdS spacetime $(\widehat{M}, \hat{S})$ without interaction.
> (`bbsprop:extension1`, l.2655–2656)

## Main declarations

* § 0 `GX.causality_isCauchySurfaceOn_sSup_of_directedOn`: lean-causal's
  `Causality.isCauchySurfaceOn_sSup_of_directedOn` (`Causal/MaximalZorn.lean` l.93–96) restated
  with the same proof, `Causal.MaximalZorn` being unreachable through the strict `GX` modules
  (DEC-33).
* § 1 DEC-279's class `GX.SingularChartStructure.causalExtensionTargets` (`extensionTargets` with
  the target Causality causal), `…causalExtensionTargets_sub` (`P ⊆ extensionTargets`, by
  `And.left`: `ExtensionZorn` applies unchanged); `…ExtensionFor.ofMem` (an extension re-read in
  another class containing its target; the order is unchanged, `…ofMem_le_ofMem_iff`).
* § 2 (i)–(ii), κ = −1, any class `P ⊆ extensionTargets`, `e` monotone with causal members:
  **`…ExtensionFor.seqCausality_isCauchySurfaceOn_O`** (the member's Cauchy surface carried through
  `ι n` is a Cauchy surface of the open `range ι n`, lean-causal's
  `IsEMorphismOn.isCauchySurfaceOn_image_iff`; no causality used),
  **`…seqCausality_isCauchySurface`** (the union's Cauchy clause, by § 0 on the directed opens
  `range ι n` with supremum `⊤`, antisymmetry from `seqCausality_isCausal`).
* § 3 (iii) **`…seqStructure_isCauchySurfaceFor`** (`i(S)` a Cauchy surface of the union, every
  clause), **`…isCauchyEmbeddingFor_seqι`**, **`…isCauchyEmbeddingFor_seqI`**; the union as an
  extension `…ExtensionFor.seqUnion` (any class containing it) with `…le_seqUnion` (an upper bound
  of every `e n`, through `ι n`); **`…ExtensionFor.seqBound_of_mem`** (`SeqBound P` for every class
  `P ⊆ extensionTargets` of causal targets containing the unions of its sequences) and
  **`…ExtensionFor.seqBound_causalExtensionTargets`** (`SeqBound` for DEC-279's class).
* § 4 (iv) **`…ExtensionFor.exists_le_maximal_causal`** and
  **`GX.SingularChartStructure.exists_maximal_cauchyEmbedding_causal`**: `bbsprop:extension1` for
  DEC-279's class under `CountableCofinality` alone, `IsMaximalFor` relative to that class.
* § 5 (v) instances: `GX.adsStatic_causalExtensionTargets` (the static base is in DEC-279's
  class), `GX.adsStatic_exists_maximal_cauchyEmbedding_causal` (only `CountableCofinality` left);
  `GX.adsStaticCausalStepSeq` (the non-constant sequence `adsStaticStepSeq` in DEC-279's class,
  monotone), `GX.adsStaticCausalStepUnion` (its union, an element of `ExtensionFor`) and
  `GX.adsStaticCausalStepSeq_le_union` (an upper bound of every member).

## Hypothesis checklist

| BBS | here |
|---|---|
| `(M, S)` globally hyperbolic singular AdS without interaction, Cauchy surface `S` | ✓ `A`, `C`, `S`, `hS : A.IsCauchySurfaceFor C S`; ⚠ for the printed conclusion `causalExtensionTargets M A C`, which also requires `M`'s own Causality `C` to be causal (DEC-279) |
| the class of targets « globally hyperbolic singular AdS spacetime without interaction » | ⚠ reading (DEC-279): `extensionTargets` (Hausdorff, second countable, particle structure; DEC-213) with `D.IsCausal`; « maximal » is `IsMaximalFor` relative to that class |
| « any totally ordered subset admits an upper bound: the inverse limit » (l.2672–2673) | ✓ for increasing sequences (`seqBound_causalExtensionTargets`, the glued union); ⚠ strengthened for chains: `CountableCofinality` carried (necessary, `ExtensionZorn.countableCofinality_of_chains_bounded`) |
| Zorn (l.2674), « any representant … is a maximal extension » (l.2675–2676) | ✓ `ExtensionZorn.exists_le_maximal` |

## SCOPE (disclosed)

* **Not proved: `CountableCofinality`** (every chain of extensions has a countable cofinal subset).
  The paper does not supply it; it is a Poincaré–Volterra type statement (N27 § 1), not in the
  library. `bbsprop:extension1` stays partial.
* **The class carries `D.IsCausal`** (DEC-279). For `extensionTargets` alone the antisymmetry
  hypothesis of `isCauchySurfaceOn_sSup_of_directedOn` is not available: a member's causality is
  not derived here from its Cauchy surface.
* **Instances are eventually constant** (as in `ExtensionSeqUnion`): `adsStaticCausalStepSeq` has
  one strict step; a strictly increasing infinite instance needs Cauchy embeddings between nested
  static domains, left to a later target.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through the
strict `GX` modules imported.
-/

noncomputable section

open Set Function

universe u

namespace GX

/-! ## 0. lean-causal's directed union of Cauchy surfaces, restated

`Causal.Causality.isCauchySurfaceOn_sSup_of_directedOn` lives in `Causal.MaximalZorn`, which no
strict `GX` module imports and which `GXScaffold/BBS` may not import (DEC-33). Its proof is
reproduced here from the lemmas reachable through the strict `GX` modules. -/

section Directed

open TopologicalSpace

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {S : Set M}

/-- **A directed union of open sets of which `S` is a Cauchy surface has `S` as Cauchy surface**
(`M` Hausdorff, `≤` antisymmetric on the union): lean-causal's
`Causality.isCauchySurfaceOn_sSup_of_directedOn` (`Causal/MaximalZorn.lean` l.93–96), same
statement and proof. It is a verbatim restatement of
`Causal.Causality.isCauchySurfaceOn_sSup_of_directedOn` (`Causal/MaximalZorn.lean` l.93), kept
because DEC-33 forbids a direct `Causal.*` import from `GX/BBS`, after graduation as well. -/
theorem causality_isCauchySurfaceOn_sSup_of_directedOn [T2Space M] {𝒰 : Set (Opens M)}
    (h𝒰 : DirectedOn (· ≤ ·) 𝒰)
    (hanti : ∀ ⦃x y : M⦄, C.le (sSup 𝒰) x y → C.le (sSup 𝒰) y x → x = y)
    (hU : ∀ U ∈ 𝒰, C.IsCauchySurfaceOn U S) : C.IsCauchySurfaceOn (sSup 𝒰) S := by
  intro I c hc
  obtain ⟨t₀, ht₀⟩ := hc.1.nonempty
  obtain ⟨U, hU𝒰, hU₀⟩ := Opens.mem_sSup.1 (hc.1.mem ht₀)
  obtain ⟨_, ⟨⟨τ, hτ, rfl⟩, hτS⟩, -⟩ :=
    hU U hU𝒰 _ c (Causal.Causality.inextensible_ordConnectedComponent_of_le hanti
      (le_sSup hU𝒰) hc ht₀ hU₀)
  have hτI : τ ∈ I := (ordConnectedComponent_subset hτ).1
  refine ⟨c τ, ⟨⟨τ, hτI, rfl⟩, hτS⟩, ?_⟩
  rintro _ ⟨⟨σ, hσI, rfl⟩, hσS⟩
  have hseg : uIcc σ τ ⊆ I := hc.1.ordConnected.uIcc_subset hσI hτI
  have hlo : σ ⊓ τ ∈ I := hseg (left_mem_Icc.2 inf_le_sup)
  have hhi : σ ⊔ τ ∈ I := hseg (right_mem_Icc.2 inf_le_sup)
  have hK : IsCompact (c '' uIcc σ τ) :=
    isCompact_Icc.image_of_continuousOn
      (Causal.CurveOn.continuousOn C.isRelFamily_le (hc.1.curve _ hlo _ hhi))
  haveI : Nonempty 𝒰 := ⟨⟨U, hU𝒰⟩⟩
  obtain ⟨⟨V, hV𝒰⟩, hV⟩ := hK.elim_directed_cover (fun W : 𝒰 => (W.1 : Set M))
    (fun W => W.1.isOpen)
    (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨W, hW, hcW⟩ := Opens.mem_sSup.1 (hc.1.mem (hseg ht))
      exact mem_iUnion.2 ⟨⟨W, hW⟩, hcW⟩)
    (fun W W' => by
      obtain ⟨W'', hW'', h₁, h₂⟩ := h𝒰 W.1 W.2 W'.1 W'.2
      exact ⟨⟨W'', hW''⟩, h₁, h₂⟩)
  have hσV : c σ ∈ V := hV ⟨σ, left_mem_uIcc, rfl⟩
  have hinV := Causal.Causality.inextensible_ordConnectedComponent_of_le hanti (le_sSup hV𝒰) hc
    hσI hσV
  have hτc : τ ∈ ordConnectedComponent (I ∩ c ⁻¹' V) σ :=
    mem_ordConnectedComponent.2 fun t ht => ⟨hseg ht, hV ⟨t, ht, rfl⟩⟩
  have hσc : σ ∈ ordConnectedComponent (I ∩ c ⁻¹' V) σ :=
    self_mem_ordConnectedComponent.2 ⟨hσI, hσV⟩
  exact (hU V hV𝒰 _ c hinV).unique ⟨⟨σ, hσc, rfl⟩, hσS⟩ ⟨⟨τ, hτc, rfl⟩, hτS⟩

end Directed

namespace SingularChartStructure

/-! ## 1. DEC-279's class -/

/-- **DEC-279's class of targets**: `extensionTargets` (Hausdorff, second countable, a particle
structure) with the target Causality causal. -/
def causalExtensionTargets : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
    Causal.Causality N → Prop :=
  fun N _ B D => extensionTargets N B D ∧ D.IsCausal

/-- **DEC-279's class is contained in `extensionTargets`** (`And.left`). -/
theorem causalExtensionTargets_sub : ∀ (N : Type u) [TopologicalSpace N]
    (B : SingularKStructure (-1) N) (D : Causal.Causality N),
    causalExtensionTargets N B D → extensionTargets N B D :=
  fun _ _ _ _ h => h.1

namespace ExtensionFor

section Class

variable {κ : ℝ} {M : Type u} [TopologicalSpace M]
  {P Q : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N → Causal.Causality N → Prop}
  {A : SingularKStructure κ M} {C : Causal.Causality M} {S : Set M}

/-- **An extension re-read in another class** containing its target. -/
def ofMem (e : ExtensionFor P A C S) (h : Q e.N e.B e.D) : ExtensionFor Q A C S where
  N := e.N
  B := e.B
  D := e.D
  i := e.i
  mem := h
  isCauchy := e.isCauchy

/-- The order does not see the class. -/
theorem ofMem_le_ofMem_iff {e₁ e₂ : ExtensionFor P A C S} {h₁ : Q e₁.N e₁.B e₁.D}
    {h₂ : Q e₂.N e₂.B e₂.D} : ofMem e₁ h₁ ≤ ofMem e₂ h₂ ↔ e₁ ≤ e₂ :=
  Iff.rfl

end Class

/-! ## 2. (i)–(ii) The Cauchy clause of the union -/

section Seq

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
  {e : ℕ → ExtensionFor P A C S} (he : Monotone e)
  (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
    (D : Causal.Causality N), P N B D → extensionTargets N B D)

/-- **(i) The member's Cauchy surface, carried through `ι n`**: `i(S)` is a Cauchy surface of the
open `range ι n` of the union (lean-causal's `IsEMorphismOn.isCauchySurfaceOn_image_iff` along the
injective `ι n`, and `ι n ∘ (e n).i = i`). -/
theorem seqCausality_isCauchySurfaceOn_O (n : ℕ) :
    (seqCausality he hP).IsCauchySurfaceOn ((seqData he).O n) (seqI he '' S) := by
  have h := Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff (isEMorphism_seqι he hP n)
    ((seqData he).injective_ι n).injOn le_rfl (U := (seqData he).O n)
    (by show range _ = _ '' univ; rw [image_univ]) (S := (e n).i '' S) (subset_univ _)
  rw [← image_comp, seqι_comp_i] at h
  exact h.1 (e n).isCauchy.2.2.2.2.2.2.2

/-- **(ii) The union's Cauchy clause**: `i(S)` meets every inextensible causal curve of the union
exactly once, when every member is causal (`causality_isCauchySurfaceOn_sSup_of_directedOn` on the
directed opens `range ι n`, whose supremum is `⊤`; antisymmetry from `seqCausality_isCausal`). -/
theorem seqCausality_isCauchySurface (hc : ∀ n, (e n).D.IsCausal) :
    (seqCausality he hP).IsCauchySurface (seqI he '' S) := by
  haveI := seqUnion_t2Space he hP
  have hsup := SeqGlue.sSup_range_ofSeq_O fun n => (seqMor_isIsoEmbedding he n).isOpenEmbedding
  have h := causality_isCauchySurfaceOn_sSup_of_directedOn (C := seqCausality he hP)
    (S := seqI he '' S) (SeqGlue.directedOn_range_ofSeq_O _)
    (fun x y h₁ h₂ => by
      rw [hsup] at h₁ h₂
      exact seqCausality_isCausal he hP hc h₁ h₂)
    (by rintro _ ⟨n, rfl⟩; exact seqCausality_isCauchySurfaceOn_O he hP n)
  rw [hsup] at h
  exact h

/-! ## 3. (iii) The union is an upper bound -/

/-- **(iii) `i(S)` is a Cauchy surface of the union**, every clause of `IsCauchySurfaceFor`. -/
theorem seqStructure_isCauchySurfaceFor (hc : ∀ n, (e n).D.IsCausal) :
    (seqStructure he).IsCauchySurfaceFor (seqCausality he hP) (seqI he '' S) :=
  ⟨rfl, seqStructure_isSpacelikeSurface_image he, seqStructure_isAcausal_image he,
    seqCausality_isAcausal_image he hP, seqCausality_isAchronal_image he hP,
    seqCausality_isCauchySurface he hP hc⟩

/-- **Every `ι n` is a Cauchy embedding** of the marked member `(e n, (e n).i(S))` into the union. -/
theorem isCauchyEmbeddingFor_seqι (hc : ∀ n, (e n).D.IsCausal) (n : ℕ) :
    (e n).B.IsCauchyEmbeddingFor (seqStructure he) (e n).D (seqCausality he hP)
      ((seqData he).ι n) ((e n).i '' S) := by
  refine ⟨isIsometricEmbedding_seqι he n, (e n).isCauchy.2.2, ?_⟩
  rw [← image_comp, seqι_comp_i]
  exact seqStructure_isCauchySurfaceFor he hP hc

/-- **`i = ι 0 ∘ (e 0).i` is a Cauchy embedding** of `(M, S)` into the union. -/
theorem isCauchyEmbeddingFor_seqI (hc : ∀ n, (e n).D.IsCausal) :
    A.IsCauchyEmbeddingFor (seqStructure he) C (seqCausality he hP) (seqI he) S :=
  ⟨isIsometricEmbedding_seqI he, (e 0).isCauchy.2.1, seqStructure_isCauchySurfaceFor he hP hc⟩

/-- **The union as an extension**, in any class `P` containing it. -/
def seqUnion (hc : ∀ n, (e n).D.IsCausal) (hmem : P _ (seqStructure he) (seqCausality he hP)) :
    ExtensionFor P A C S where
  N := (seqData he).Glued
  B := seqStructure he
  D := seqCausality he hP
  i := seqI he
  mem := hmem
  isCauchy := isCauchyEmbeddingFor_seqI he hP hc

/-- **The union is an upper bound of every member**, through `ι n`. -/
theorem le_seqUnion (hc : ∀ n, (e n).D.IsCausal)
    (hmem : P _ (seqStructure he) (seqCausality he hP)) (n : ℕ) :
    e n ≤ seqUnion he hP hc hmem :=
  ⟨(seqData he).ι n, isCauchyEmbeddingFor_seqι he hP hc n, seqι_comp_i he n⟩

end Seq

section Bound

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}

/-- **`SeqBound` for every class of causal targets closed under the unions of its sequences**
(κ = −1, `P ⊆ extensionTargets`). -/
theorem seqBound_of_mem
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    (hcaus : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → D.IsCausal)
    (hmem : ∀ (e : ℕ → ExtensionFor P A C S) (he : Monotone e),
      P _ (seqStructure he) (seqCausality he hP)) :
    SeqBound P A C S := by
  intro s hs
  have he : Monotone s := monotone_nat_of_le_succ hs
  have hc : ∀ n, (s n).D.IsCausal := fun n => hcaus _ _ _ (s n).mem
  exact ⟨seqUnion he hP hc (hmem s he), le_seqUnion he hP hc (hmem s he)⟩

/-- **`SeqBound` for DEC-279's class**: every increasing sequence of extensions with causal
targets has an upper bound, its glued union. -/
theorem seqBound_causalExtensionTargets : SeqBound causalExtensionTargets A C S :=
  seqBound_of_mem causalExtensionTargets_sub (fun _ _ _ _ h => h.2) fun e he =>
    ⟨seqUnion_extensionTargets he causalExtensionTargets_sub,
      seqCausality_isCausal he causalExtensionTargets_sub fun n => (e n).mem.2⟩

/-! ## 4. (iv) Maximal extensions modulo countable cofinality -/

/-- **`bbsprop:extension1`'s proof for DEC-279's class, under `CountableCofinality` alone**:
every extension `e` lies below an `e'` which is a maximal element, maximal for the class
(`IsMaximalFor`), and inextensible (every morphism out of it an isometric homeomorphism). -/
theorem exists_le_maximal_causal (hcof : CountableCofinality causalExtensionTargets A C S)
    (e : ExtensionFor causalExtensionTargets A C S) :
    ∃ e', e ≤ e' ∧ IsMax e' ∧ IsMaximalFor causalExtensionTargets e'.B e'.D (e'.i '' S) ∧
      ∀ (e'' : ExtensionFor causalExtensionTargets A C S) (j : e'.N → e''.N), Mor e' e'' j →
        ∃ φ : e'.N ≃ₜ e''.N, (φ : e'.N → e''.N) = j ∧
          e'.B.IsIso e''.B φ.toOpenPartialHomeomorph :=
  exists_le_maximal causalExtensionTargets_sub seqBound_causalExtensionTargets hcof e

end Bound

end ExtensionFor

/-- **`bbsprop:extension1`, the printed conclusion, for DEC-279's class under
`CountableCofinality` alone** (κ = −1, `(M, A, C)` in the class, `S` a Cauchy surface): `(M, S)`
has a Cauchy embedding `i` into a member `(N, B, D)` of the class such that `(N, i(S))` is maximal
for the class. -/
theorem exists_maximal_cauchyEmbedding_causal {M : Type u} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
    (hM : causalExtensionTargets M A C) (hS : A.IsCauchySurfaceFor C S)
    (hcof : ExtensionFor.CountableCofinality causalExtensionTargets A C S) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (B : SingularKStructure (-1) N)
      (D : Causal.Causality N) (i : M → N),
      causalExtensionTargets N B D ∧ A.IsCauchyEmbeddingFor B C D i S ∧
        IsMaximalFor causalExtensionTargets B D (i '' S) :=
  exists_maximal_cauchyEmbedding causalExtensionTargets_sub hM hS
    ExtensionFor.seqBound_causalExtensionTargets hcof

end SingularChartStructure

/-! ## 5. (v) Instances: the static base -/

section Instance

open AdSCover SingularChartStructure

/-- **Instance of DEC-279's class**: the marked sub-domain `W` of `ExtensionOrder`. -/
theorem adsStatic_causalExtensionTargets :
    causalExtensionTargets AdsStaticBase adsStaticBaseStructure adsStaticBaseCausality :=
  ⟨adsStatic_extensionTargets_sub,
    isCausal_restrict_toSubtype (adsCoverCausality_restrict_isCausal adsStaticDomain) _⟩

/-- **Instance of every hypothesis of `exists_maximal_cauchyEmbedding_causal` but
`CountableCofinality`**: the static base has a maximal Cauchy embedding for DEC-279's class as
soon as countable cofinality holds for it. -/
theorem adsStatic_exists_maximal_cauchyEmbedding_causal
    (hcof : ExtensionFor.CountableCofinality causalExtensionTargets adsStaticBaseStructure
      adsStaticBaseCausality adsStaticBaseSlice) :
    ∃ (N : Type) (_ : TopologicalSpace N) (B : SingularKStructure (-1) N)
      (D : Causal.Causality N) (i : AdsStaticBase → N),
      causalExtensionTargets N B D ∧
        adsStaticBaseStructure.IsCauchyEmbeddingFor B adsStaticBaseCausality D i
          adsStaticBaseSlice ∧
          IsMaximalFor causalExtensionTargets B D (i '' adsStaticBaseSlice) :=
  exists_maximal_cauchyEmbedding_causal adsStatic_causalExtensionTargets
    adsStatic_isCauchyEmbeddingFor.2.1 hcof

/-- **The non-constant sequence `adsStaticStepSeq` in DEC-279's class.** -/
def adsStaticCausalStepSeq (n : ℕ) : ExtensionFor causalExtensionTargets adsStaticBaseStructure
    adsStaticBaseCausality adsStaticBaseSlice :=
  ExtensionFor.ofMem (adsStaticStepSeq n)
    ⟨(adsStaticStepSeq n).mem, adsStaticStepSeq_isCausal_mem n⟩

theorem adsStaticCausalStepSeq_monotone : Monotone adsStaticCausalStepSeq :=
  fun _ _ h => ExtensionFor.ofMem_le_ofMem_iff.2 (adsStaticStepSeq_monotone h)

/-- **Its first step is strict.** -/
theorem adsStaticCausalStepSeq_lt : adsStaticCausalStepSeq 0 < adsStaticCausalStepSeq 1 :=
  adsStaticStepSeq_lt

/-- **(iii) on the instance: the union of `adsStaticCausalStepSeq`**, an element of `ExtensionFor`
for DEC-279's class. -/
def adsStaticCausalStepUnion : ExtensionFor causalExtensionTargets adsStaticBaseStructure
    adsStaticBaseCausality adsStaticBaseSlice :=
  ExtensionFor.seqUnion adsStaticCausalStepSeq_monotone causalExtensionTargets_sub
    (fun n => (adsStaticCausalStepSeq n).mem.2)
    ⟨ExtensionFor.seqUnion_extensionTargets _ _,
      ExtensionFor.seqCausality_isCausal _ _ fun n => (adsStaticCausalStepSeq n).mem.2⟩

/-- **(iii) on the instance: the union is an upper bound of every member.** -/
theorem adsStaticCausalStepSeq_le_union (n : ℕ) :
    adsStaticCausalStepSeq n ≤ adsStaticCausalStepUnion :=
  ExtensionFor.le_seqUnion _ _ _ _ n

end Instance

end GX
