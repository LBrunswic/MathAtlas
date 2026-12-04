import GX.BBS.ExtensionOrder

/-!
# BBS § 6.5, Zorn in the proof of `bbsprop:extension1`: the Cauchy extensions of a marked singular κ-spacetime as abstract developments; a bounded chain has countable cofinality; maximal extensions under a sequence bound and countable cofinality

Target `T-bbs-s6-extension-zorn` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214,
DEC-277; route `papers/bbs/NOTES-3+1.md` N27 § 1). No ledger label of its own. `bbsprop:extension1`
(`colI_v1.tex` l.2654–2657, proof l.2660–2676) is proved here **only under two carried hypotheses**,
`ExtensionFor.SeqBound` and `ExtensionFor.CountableCofinality`: it is **not marked**. Imports the
strict `GX.BBS.ExtensionOrder` only (lean-causal's `Causal.AbstractDev` is reached through it,
DEC-33).

> Now, any totally ordered subset $A$ of $\overline{\mathcal M}$ admits an upper bound in $A$: the
> inverse limit of (representants of) the elements of $A$. By Zorn Lemma, we obtain that
> $\overline{M}$ contains a maximal element. Any representant in $\overline{\mathcal M})$ of this
> maximal element is a maximal extension of $(M, S)$. (l.2672–2676)

> $(M, S)$ admits a maximal singular AdS extension, i.e. a Cauchy embedding into a maximal
> globally hyperbolic singular AdS spacetime $(\widehat{M}, \hat{S})$ without interaction.
> (`bbsprop:extension1`, l.2655–2656)

## Main declarations

* § 1 (every κ, every class `P`) the extensions `ExtensionFor P A C S` as abstract developments:
  carrier `e ↦ e.N`, morphisms `GX.SingularChartStructure.ExtensionFor.Mor` (the Cauchy embeddings
  `j` for `i₁(S)` with `j ∘ i₁ = i₂`); `…ExtensionFor.morphismsCompose`; AbstractDev's `Extends`
  is `≤` (`…ExtensionFor.extends_iff_le`), its `IsMaximal` is `IsMax`
  (`…ExtensionFor.isMaximal_iff_isMax`).
* § 2 (every κ, every class) the two hypotheses `…ExtensionFor.SeqBound` (every increasing
  sequence has an upper bound) and `…ExtensionFor.CountableCofinality` (every chain has a countable
  cofinal subset); `…ExtensionFor.ChainHyp`, the chain hypothesis of
  `Causal.AbstractDev.exists_isMaximal_of_sequences`; **`…ExtensionFor.exists_isMax`**: every
  extension lies below a maximal element.
* § 3 (every κ, every class) `…ExtensionFor.seqBound_of_isTop`, `…ExtensionFor.base` (the marked
  `(M, S)` itself when `(M, A, C) ∈ P`), `…ExtensionFor.le_base_of_isMaximalFor`.
* § 4 (κ = −1, `P ⊆ extensionTargets`) `…ExtensionFor.mor_unique` (the coincide lemma at the
  source), `…ExtensionFor.uniqueMorphisms`, `…ExtensionFor.rigidEndomorphisms`,
  `…ExtensionFor.isInextensible_of_isMax`, `…ExtensionFor.exists_homeomorph_of_isMax`.
* § 5 (κ = −1, `P ⊆ extensionTargets`) **a bounded chain has a countable cofinal subset**,
  `…ExtensionFor.exists_countable_cofinal_of_bounded`; hence
  `…ExtensionFor.countableCofinality_of_chains_bounded` (countable cofinality is necessary for every
  chain to be bounded) and **`…ExtensionFor.countableCofinality_iff_chainHyp`** (it is the exact
  residual hypothesis); **`…ExtensionFor.seqBound_and_countableCofinality_iff`** (the two
  hypotheses together are « every non-empty chain has an upper bound », the paper's unproved step
  l.2672–2673; one direction, `…ExtensionFor.chains_bounded_of_seqBound_countableCofinality`, every
  κ); `…ExtensionFor.countableCofinality_of_isTop`,
  `…ExtensionFor.seqBound_countableCofinality_of_isMaximalFor`.
* § 6 (κ = −1, `P ⊆ extensionTargets`) **`…ExtensionFor.exists_le_maximal`**: every extension lies
  below a maximal element `e'`, maximal for `P` (`IsMaximalFor`) and inextensible (every morphism
  out of it an isometric homeomorphism); **`GX.SingularChartStructure.exists_maximal_cauchyEmbedding`**:
  the printed conclusion when `(M, A, C) ∈ P`.
* § 7 `GX.adsStatic_exists_maximal_cauchyEmbedding`: the static base of `ExtensionOrder`, every
  hypothesis but the two carried ones discharged.

## Hypothesis checklist

| BBS | here |
|---|---|
| `(M, S)` a globally hyperbolic singular AdS spacetime without interaction with Cauchy surface `S` | ✓ `A`, `C`, `S`, `hS : A.IsCauchySurfaceFor C S`, `(M, A, C) ∈ P` for the printed conclusion |
| the class of targets « singular AdS spacetime without interaction » | ⚠ reading (DEC-213, as in `ExtensionOrder`): any `P ⊆ extensionTargets` |
| « any totally ordered subset admits an upper bound: the inverse limit » (l.2672–2673) | ⚠ **carried**: `SeqBound` (increasing sequences bounded) and `CountableCofinality` (every chain has a countable cofinal subset); the second is necessary (`countableCofinality_of_chains_bounded`) |
| Zorn (l.2674) | ✓ `Causal.AbstractDev.exists_isMaximal_of_sequences` |
| « any representant … is a maximal extension » (l.2675–2676) | ✓ `isMax_iff_isMaximalFor` and inextensibility (every morphism out an isometric homeomorphism) |

## SCOPE (disclosed)

* **Not proved: the chain bound.** `SeqBound` waits on the family gluing (T-bbs-kstructure-family-glue,
  T-bbs-s6-extension-seq). `CountableCofinality` is not supplied by the paper: a strictly
  increasing chain of uncountable cofinality would have a union that is not second countable;
  excluding it is a Poincaré–Volterra type statement (N27 § 1), not in the library. This is a gap
  in the « straightforward verification » of `bbsrem:proof_above_sketchy_example`, in the proof,
  not the statement.
* **Instances.** §§ 3 and 5 show both hypotheses hold as soon as the preorder has a top element,
  in particular when `(M, A, C) ∈ P` is itself maximal for `P`
  (`seqBound_countableCofinality_of_isMaximalFor`). No marked singular AdS spacetime is yet proved
  maximal in the library (no `IsMaximalFor` instance in `GX`), so **no concrete class with either
  hypothesis proved is given**: the obstruction is a maximality theorem for an explicit marked AdS
  domain (every Cauchy embedding of it into a Hausdorff, second countable particle structure onto)
  or, for `SeqBound`, the family gluing. Every other hypothesis of
  `exists_maximal_cauchyEmbedding` has an instance: § 7, `GX.adsStatic_exists_maximal_cauchyEmbedding`,
  the static base of `ExtensionOrder` in the class `extensionTargets`, where only `SeqBound` and
  `CountableCofinality` remain.
* In § 5 uniqueness of morphisms into the bound (the coincide lemma at the members of the chain)
  is used to make the images increase along the chain, beside the second countability of the bound.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
noncomputable section

open Set Function

universe u

namespace GX

namespace SingularChartStructure

namespace ExtensionFor

/-! ## 1. The extensions as abstract developments (every κ, every class) -/

section General

variable {κ : ℝ} {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N → Causal.Causality N → Prop}
  {A : SingularKStructure κ M} {C : Causal.Causality M} {S : Set M}

/-- **The morphisms of extensions** (l.2661–2662): `j : N₁ → N₂` is a Cauchy embedding for the
marking `i₁(S)` with `j ∘ i₁ = i₂`. -/
def Mor (e₁ e₂ : ExtensionFor P A C S) (j : e₁.N → e₂.N) : Prop :=
  e₁.B.IsCauchyEmbeddingFor e₂.B e₁.D e₂.D j (e₁.i '' S) ∧ j ∘ e₁.i = e₂.i

/-- **The morphisms compose** (the preorder of `ExtensionOrder`). -/
theorem morphismsCompose :
    Causal.AbstractDev.MorphismsCompose (carrier := fun e : ExtensionFor P A C S => e.N) Mor where
  isMor_id e := ⟨e.isCauchy.id_image, rfl⟩
  isMor_comp e₁ e₂ e₃ j₁ j₂ h₁ h₂ := by
    obtain ⟨hj₁, hi₁⟩ := h₁
    obtain ⟨hj₂, hi₂⟩ := h₂
    refine ⟨?_, by rw [comp_assoc, hi₁, hi₂]⟩
    rw [← hi₁, image_comp] at hj₂
    exact hj₂.comp hj₁

/-- **AbstractDev's extension preorder is the order of extensions.** -/
theorem extends_iff_le {e₁ e₂ : ExtensionFor P A C S} :
    Causal.AbstractDev.Extends (carrier := fun e : ExtensionFor P A C S => e.N) Mor e₁ e₂ ↔
      e₁ ≤ e₂ :=
  Iff.rfl

/-- **AbstractDev's maximality is `IsMax`.** -/
theorem isMaximal_iff_isMax {e : ExtensionFor P A C S} :
    Causal.AbstractDev.IsMaximal (carrier := fun e : ExtensionFor P A C S => e.N) Mor e ↔
      IsMax e :=
  ⟨fun h e' hle => let ⟨j, hj⟩ := hle; h e' j hj, fun h _ j hj => h ⟨j, hj⟩⟩

/-! ## 2. The two hypotheses, and Zorn (every κ, every class) -/

/-- **The hypothesis on sequences** (half of « any totally ordered subset admits an upper
bound », l.2672–2673): every `≤`-increasing sequence of extensions has an upper bound. -/
def SeqBound (P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N →
      Causal.Causality N → Prop)
    (A : SingularKStructure κ M) (C : Causal.Causality M) (S : Set M) : Prop :=
  ∀ s : ℕ → ExtensionFor P A C S, (∀ n, s n ≤ s (n + 1)) → ∃ Z, ∀ n, s n ≤ Z

/-- **Countable cofinality**: every chain of extensions has a countable cofinal subset. -/
def CountableCofinality (P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N →
      Causal.Causality N → Prop)
    (A : SingularKStructure κ M) (C : Causal.Causality M) (S : Set M) : Prop :=
  ∀ c : Set (ExtensionFor P A C S), IsChain (· ≤ ·) c →
    ∃ t ⊆ c, t.Countable ∧ ∀ x ∈ c, ∃ y ∈ t, x ≤ y

/-- **The chain hypothesis of `Causal.AbstractDev.exists_isMaximal_of_sequences`**, for the
extensions: every non-empty chain with no countable cofinal sequence has an upper bound. -/
def ChainHyp (P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N →
      Causal.Causality N → Prop)
    (A : SingularKStructure κ M) (C : Causal.Causality M) (S : Set M) : Prop :=
  ∀ c : Set (ExtensionFor P A C S), IsChain (· ≤ ·) c → c.Nonempty →
    (¬ ∃ s : ℕ → ExtensionFor P A C S, (∀ n, s n ∈ c) ∧ ∀ x ∈ c, ∃ n, x ≤ s n) →
      ∃ Z, ∀ x ∈ c, x ≤ Z

/-- **Countable cofinality makes the chain hypothesis vacuous** (every κ, every class). -/
theorem chainHyp_of_countableCofinality (h : CountableCofinality P A C S) : ChainHyp P A C S := by
  rintro c hc ⟨a₀, ha₀⟩ hno
  exfalso
  obtain ⟨t, htc, htcount, htcof⟩ := h c hc
  obtain ⟨y₀, hy₀, -⟩ := htcof a₀ ha₀
  obtain ⟨f, rfl⟩ := htcount.exists_eq_range ⟨y₀, hy₀⟩
  refine hno ⟨f, fun n => htc (mem_range_self n), fun x hx => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := htcof x hx
  exact ⟨n, hn⟩

/-- **Zorn, every κ and every class** (l.2672–2674): under `SeqBound` and `CountableCofinality`,
every extension lies below a maximal element of the preorder. -/
theorem exists_isMax (hseq : SeqBound P A C S) (hcof : CountableCofinality P A C S)
    (e : ExtensionFor P A C S) : ∃ e', e ≤ e' ∧ IsMax e' := by
  obtain ⟨Z, f, hf, hZ⟩ := Causal.AbstractDev.exists_isMaximal_of_sequences
    (carrier := fun e : ExtensionFor P A C S => e.N) morphismsCompose hseq
    (chainHyp_of_countableCofinality hcof) e
  exact ⟨Z, ⟨f, hf⟩, isMaximal_iff_isMax.1 hZ⟩

/-- **The marked base itself**, an extension when `(M, A, C)` lies in `P`. -/
def base (hM : P M A C) (hS : A.IsCauchySurfaceFor C S) : ExtensionFor P A C S where
  N := M
  B := A
  D := C
  i := id
  mem := hM
  isCauchy := ⟨IsIsometricEmbedding.id A, hS, by rw [image_id]; exact hS⟩

/-- **The two hypotheses bound every non-empty chain** (every κ, every class): a countable cofinal
subset is enumerated, made increasing in the chain (`Directed.sequence`), and bounded by
`SeqBound`. -/
theorem chains_bounded_of_seqBound_countableCofinality (hseq : SeqBound P A C S)
    (hcof : CountableCofinality P A C S) (c : Set (ExtensionFor P A C S))
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) : ∃ Z, ∀ x ∈ c, x ≤ Z := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨t, htc, htcount, htcof⟩ := hcof c hc
  obtain ⟨y₀, hy₀, -⟩ := htcof a₀ ha₀
  obtain ⟨f, rfl⟩ := htcount.exists_eq_range ⟨y₀, hy₀⟩
  have hf : ∀ n, f n ∈ c := fun n => htc (mem_range_self n)
  have hd : Directed (· ≤ ·) f := by
    intro m n
    rcases hc.total (hf m) (hf n) with h | h
    · exact ⟨n, h, le_rfl⟩
    · exact ⟨m, le_rfl, h⟩
  obtain ⟨Z, hZ⟩ := hseq (f ∘ hd.sequence f) hd.sequence_mono_nat
  refine ⟨Z, fun x hx => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := htcof x hx
  exact hn.trans ((hd.rel_sequence n).trans (hZ _))

/-! ## 3. Top extensions (every κ, every class) -/

/-- A top extension bounds every sequence. -/
theorem seqBound_of_isTop {T : ExtensionFor P A C S} (hT : ∀ e, e ≤ T) : SeqBound P A C S :=
  fun _ _ => ⟨T, fun _ => hT _⟩

/-- **A maximal base is a top extension**: if `(M, A, C) ∈ P` and `(M, S)` is maximal for `P`,
every extension lies below the base (and above it). -/
theorem le_base_of_isMaximalFor (hM : P M A C) (hS : A.IsCauchySurfaceFor C S)
    (hmax : IsMaximalFor P A C S) (e : ExtensionFor P A C S) : e ≤ base hM hS := by
  obtain ⟨φ, hφ, hφI⟩ := e.isCauchy.1.surjective_iff.1 (hmax e.N e.B e.D e.i e.mem e.isCauchy)
  exact (le_of_isIso (e₁ := base hM hS) (e₂ := e) φ hφI (by
    show (φ : M → e.N) ∘ id = e.i
    rw [hφ]; rfl)).2

end General

/-! ## 4. κ = −1: unique morphisms -/

section Neg

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}

/-- **Two morphisms between the same extensions are equal** (the coincide lemma at the source,
`IsIsometricEmbedding.eq_of_eqOn_isCauchySurfaceFor`): they agree on the Cauchy surface `i₁(S)`. -/
theorem mor_unique
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    {e₁ e₂ : ExtensionFor P A C S} {j j' : e₁.N → e₂.N} (hj : Mor e₁ e₂ j) (hj' : Mor e₁ e₂ j') :
    j = j' := by
  obtain ⟨hT2, hSC, hpart⟩ := hP e₁.N e₁.B e₁.D e₁.mem
  haveI : T2Space e₂.N := (hP e₂.N e₂.B e₂.D e₂.mem).1
  refine hj.1.1.eq_of_eqOn_isCauchySurfaceFor hpart hj'.1.1 hj.1.2.1 ?_
  rintro _ ⟨x, -, rfl⟩
  exact (congrFun hj.2 x).trans (congrFun hj'.2 x).symm

/-- **`UniqueMorphisms`** for the extensions (κ = −1, `P ⊆ extensionTargets`). -/
theorem uniqueMorphisms
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D) :
    Causal.AbstractDev.UniqueMorphisms (carrier := fun e : ExtensionFor P A C S => e.N) Mor :=
  fun _ _ _ _ hf hg => mor_unique hP hf hg

/-- **`RigidEndomorphisms`** (Chruściel's (2.1)) for the extensions. -/
theorem rigidEndomorphisms
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D) :
    Causal.AbstractDev.RigidEndomorphisms (carrier := fun e : ExtensionFor P A C S => e.N) Mor :=
  (uniqueMorphisms hP).rigidEndomorphisms morphismsCompose

/-- **A maximal element is inextensible** in AbstractDev's sense. -/
theorem isInextensible_of_isMax
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    {e : ExtensionFor P A C S} (h : IsMax e) :
    Causal.AbstractDev.IsInextensible (carrier := fun e : ExtensionFor P A C S => e.N) Mor e :=
  (isMaximal_iff_isMax.2 h).isInextensible morphismsCompose (rigidEndomorphisms hP)

/-- **A maximal element is inextensible, geometrically**: every morphism out of it is an
isometric homeomorphism. -/
theorem exists_homeomorph_of_isMax
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    {e : ExtensionFor P A C S} (h : IsMax e) {e' : ExtensionFor P A C S} {j : e.N → e'.N}
    (hj : Mor e e' j) :
    ∃ φ : e.N ≃ₜ e'.N, (φ : e.N → e'.N) = j ∧ e.B.IsIso e'.B φ.toOpenPartialHomeomorph := by
  exact hj.1.1.surjective_iff.1
    (surjective_of_le_of_le (hP e'.N e'.B e'.D e'.mem) hj.1 hj.2 (h ⟨j, hj⟩))

/-! ## 5. κ = −1: a bounded chain has countable cofinality -/

/-- **A chain with an upper bound has a countable cofinal subset** (κ = −1, `P ⊆ extensionTargets`;
N27 § 1): the images of the members in the bound `Z` are increasing opens of the second countable
`Z`; a countable basis picks countably many members, and either they are cofinal or one member is
a maximum of the chain. -/
theorem exists_countable_cofinal_of_bounded
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    {c : Set (ExtensionFor P A C S)} (hc : IsChain (· ≤ ·) c) {Z : ExtensionFor P A C S}
    (hZ : ∀ x ∈ c, x ≤ Z) : ∃ t ⊆ c, t.Countable ∧ ∀ x ∈ c, ∃ y ∈ t, x ≤ y := by
  classical
  obtain ⟨-, hSCZ, -⟩ := hP Z.N Z.B Z.D Z.mem
  have hZ' : ∀ x ∈ c, ∃ g : x.N → Z.N, Mor x Z g := hZ
  choose g hg using hZ'
  -- the morphism of a member into `Z` factors through every morphism of the chain
  have hfac : ∀ ⦃x y⦄ (hx : x ∈ c) (hy : y ∈ c) {j : x.N → y.N}, Mor x y j → g x hx = g y hy ∘ j :=
    fun x y hx hy j hj => mor_unique hP (hg x hx) (morphismsCompose.isMor_comp hj (hg y hy))
  have hmono : ∀ ⦃x y⦄ (hx : x ∈ c) (hy : y ∈ c), x ≤ y → range (g x hx) ⊆ range (g y hy) := by
    rintro x y hx hy ⟨j, hj⟩ _ ⟨w, rfl⟩
    exact ⟨j w, by rw [hfac hx hy hj]; rfl⟩
  have hopen : ∀ ⦃x⦄ (hx : x ∈ c), IsOpen (range (g x hx)) :=
    fun x hx => (hg x hx).1.1.isOpenEmbedding.isOpen_range
  set ℬ := TopologicalSpace.countableBasis Z.N
  have hℬ := TopologicalSpace.isBasis_countableBasis Z.N
  let T : Set (Set Z.N) := {B ∈ ℬ | ∃ x, ∃ hx : x ∈ c, B ⊆ range (g x hx)}
  have hT : ∀ B : T, ∃ x, ∃ hx : x ∈ c, (B : Set Z.N) ⊆ range (g x hx) := fun B => B.2.2
  choose α hα hαB using hT
  haveI : Countable T :=
    ((TopologicalSpace.countable_countableBasis Z.N).mono fun _ hB => hB.1).to_subtype
  by_cases hcof : ∀ x ∈ c, ∃ y ∈ range α, x ≤ y
  · refine ⟨range α, ?_, countable_range α, hcof⟩
    rintro _ ⟨B, rfl⟩
    exact hα B
  push Not at hcof
  obtain ⟨y, hy, hny⟩ := hcof
  -- `y` is a maximum of the chain
  have hmax : ∀ β ∈ c, β ≤ y := by
    intro β hβ
    rcases hc.total hβ hy with h | h
    · exact h
    obtain ⟨j, hj⟩ := h
    have hsurj : Surjective j := by
      intro w
      obtain ⟨B, hBℬ, hwB, hBsub⟩ :=
        hℬ.exists_subset_of_mem_open (mem_range_self (f := g β hβ) w) (hopen hβ)
      let B' : T := ⟨B, hBℬ, β, hβ, hBsub⟩
      have hαy : α B' ≤ y := by
        rcases hc.total (hα B') hy with h' | h'
        · exact h'
        · exact absurd h' (hny _ ⟨B', rfl⟩)
      obtain ⟨v, hv⟩ := hmono (hα B') hy hαy (hαB B' hwB)
      refine ⟨v, (hg β hβ).1.1.injective ?_⟩
      rw [← hv, hfac hy hβ hj]
      rfl
    obtain ⟨φ, hφ, hφI⟩ := hj.1.1.surjective_iff.1 hsurj
    exact (le_of_isIso φ hφI (by rw [hφ]; exact hj.2)).2
  exact ⟨{y}, singleton_subset_iff.2 hy, countable_singleton y,
    fun β hβ => ⟨y, mem_singleton y, hmax β hβ⟩⟩

/-- **Countable cofinality is necessary for every chain to be bounded.** -/
theorem countableCofinality_of_chains_bounded
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    (h : ∀ c : Set (ExtensionFor P A C S), IsChain (· ≤ ·) c → ∃ Z, ∀ x ∈ c, x ≤ Z) :
    CountableCofinality P A C S :=
  fun c hc => let ⟨_, hZ⟩ := h c hc; exists_countable_cofinal_of_bounded hP hc hZ

/-- **The exact residual hypothesis**: the chain hypothesis of
`Causal.AbstractDev.exists_isMaximal_of_sequences` is equivalent to `CountableCofinality`. -/
theorem countableCofinality_iff_chainHyp
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D) :
    CountableCofinality P A C S ↔ ChainHyp P A C S := by
  refine ⟨chainHyp_of_countableCofinality, fun h c hc => ?_⟩
  rcases c.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, countable_empty, fun x hx => absurd hx (notMem_empty x)⟩
  by_cases hs : ∃ s : ℕ → ExtensionFor P A C S, (∀ n, s n ∈ c) ∧ ∀ x ∈ c, ∃ n, x ≤ s n
  · obtain ⟨s, hsc, hcof⟩ := hs
    refine ⟨range s, by rintro _ ⟨n, rfl⟩; exact hsc n, countable_range s, fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := hcof x hx
    exact ⟨s n, mem_range_self n, hn⟩
  · obtain ⟨Z, hZ⟩ := h c hc hne hs
    exact exists_countable_cofinal_of_bounded hP hc hZ

/-- **The two hypotheses are exactly the paper's chain step** (l.2672–2673, κ = −1,
`P ⊆ extensionTargets`): `SeqBound ∧ CountableCofinality` iff every non-empty chain of extensions
has an upper bound. -/
theorem seqBound_and_countableCofinality_iff
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D) :
    SeqBound P A C S ∧ CountableCofinality P A C S ↔
      ∀ c : Set (ExtensionFor P A C S), IsChain (· ≤ ·) c → c.Nonempty → ∃ Z, ∀ x ∈ c, x ≤ Z := by
  refine ⟨fun h => chains_bounded_of_seqBound_countableCofinality h.1 h.2, fun h => ⟨?_, ?_⟩⟩
  · intro s hs
    have hmono : Monotone s := monotone_nat_of_le_succ hs
    obtain ⟨Z, hZ⟩ := h (range s) (hmono.isChain_range) ⟨s 0, mem_range_self 0⟩
    exact ⟨Z, fun n => hZ _ (mem_range_self n)⟩
  · intro c hc
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, empty_subset _, countable_empty, fun x hx => absurd hx (notMem_empty x)⟩
    · obtain ⟨Z, hZ⟩ := h c hc hne
      exact exists_countable_cofinal_of_bounded hP hc hZ

/-- A top extension gives countable cofinality. -/
theorem countableCofinality_of_isTop
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    {T : ExtensionFor P A C S} (hT : ∀ e, e ≤ T) : CountableCofinality P A C S :=
  fun _ hc => exists_countable_cofinal_of_bounded hP hc fun x _ => hT x

/-- **A maximal base satisfies both hypotheses**: if `(M, A, C) ∈ P` and `(M, S)` is maximal for
`P`, the base is a top extension, so `SeqBound` and `CountableCofinality` hold. -/
theorem seqBound_countableCofinality_of_isMaximalFor
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    (hM : P M A C) (hS : A.IsCauchySurfaceFor C S) (hmax : IsMaximalFor P A C S) :
    SeqBound P A C S ∧ CountableCofinality P A C S :=
  ⟨seqBound_of_isTop (le_base_of_isMaximalFor hM hS hmax),
    countableCofinality_of_isTop hP (le_base_of_isMaximalFor hM hS hmax)⟩

/-! ## 6. κ = −1: maximal extensions -/

/-- **`bbsprop:extension1`'s proof, under the two carried hypotheses** (κ = −1,
`P ⊆ extensionTargets`): every extension `e` lies below an `e'` which is a maximal element,
maximal for `P` (`IsMaximalFor`, the paper's « maximal extension », l.2675–2676), and
inextensible: every morphism out of `e'` is an isometric homeomorphism. -/
theorem exists_le_maximal
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    (hseq : SeqBound P A C S) (hcof : CountableCofinality P A C S) (e : ExtensionFor P A C S) :
    ∃ e', e ≤ e' ∧ IsMax e' ∧ IsMaximalFor P e'.B e'.D (e'.i '' S) ∧
      ∀ (e'' : ExtensionFor P A C S) (j : e'.N → e''.N), Mor e' e'' j →
        ∃ φ : e'.N ≃ₜ e''.N, (φ : e'.N → e''.N) = j ∧
          e'.B.IsIso e''.B φ.toOpenPartialHomeomorph := by
  obtain ⟨e', hle, hmax⟩ := exists_isMax hseq hcof e
  exact ⟨e', hle, hmax, (e'.isMax_iff_isMaximalFor hP).1 hmax,
    fun _ _ hj => exists_homeomorph_of_isMax hP hmax hj⟩

end Neg

end ExtensionFor

/-- **`bbsprop:extension1`, the printed conclusion, under `SeqBound` and `CountableCofinality`**
(κ = −1, a class `P ⊆ extensionTargets` containing `(M, A, C)`, `S` a Cauchy surface): `(M, S)`
has a Cauchy embedding `i` into a member `(N, B, D)` of `P` such that `(N, i(S))` is maximal for
`P`. -/
theorem exists_maximal_cauchyEmbedding {M : Type u} [TopologicalSpace M]
    {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
    {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    (hM : P M A C) (hS : A.IsCauchySurfaceFor C S)
    (hseq : ExtensionFor.SeqBound P A C S) (hcof : ExtensionFor.CountableCofinality P A C S) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (B : SingularKStructure (-1) N)
      (D : Causal.Causality N) (i : M → N),
      P N B D ∧ A.IsCauchyEmbeddingFor B C D i S ∧ IsMaximalFor P B D (i '' S) := by
  obtain ⟨e', -, -, hmax, -⟩ :=
    ExtensionFor.exists_le_maximal hP hseq hcof (ExtensionFor.base hM hS)
  exact ⟨e'.N, e'.top, e'.B, e'.D, e'.i, e'.mem, e'.isCauchy, hmax⟩

end SingularChartStructure

/-! ## 7. Instance: the static base -/

section Instance

open SingularChartStructure

/-- **Instance of every other hypothesis of `exists_maximal_cauchyEmbedding`**: the marked
sub-domain `W` of `ExtensionOrder` (slice `θ = 0`) in the class `extensionTargets` has a maximal
Cauchy embedding as soon as `SeqBound` and `CountableCofinality` hold for it. -/
theorem adsStatic_exists_maximal_cauchyEmbedding
    (hseq : ExtensionFor.SeqBound extensionTargets adsStaticBaseStructure adsStaticBaseCausality
      adsStaticBaseSlice)
    (hcof : ExtensionFor.CountableCofinality extensionTargets adsStaticBaseStructure
      adsStaticBaseCausality adsStaticBaseSlice) :
    ∃ (N : Type) (_ : TopologicalSpace N) (B : SingularKStructure (-1) N)
      (D : Causal.Causality N) (i : AdsStaticBase → N),
      extensionTargets N B D ∧
        adsStaticBaseStructure.IsCauchyEmbeddingFor B adsStaticBaseCausality D i adsStaticBaseSlice ∧
          IsMaximalFor extensionTargets B D (i '' adsStaticBaseSlice) :=
  exists_maximal_cauchyEmbedding (fun _ _ _ _ h => h) adsStatic_extensionTargets_sub
    adsStatic_isCauchyEmbeddingFor.2.1 hseq hcof

end Instance

end GX
