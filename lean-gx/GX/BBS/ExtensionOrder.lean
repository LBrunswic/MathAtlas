import GX.BBS.Coincide
import GX.BBS.AdSCauchyEmbedding

/-!
# BBS § 6.5, the order in the proof of `bbsprop:extension1`: the Cauchy extensions of a marked singular κ-spacetime, preordered by factorisation through a Cauchy embedding; at κ = −1 its antisymmetrisation is the quotient by isometry and its maximal elements are the maximal extensions

Target `T-bbs-s6-extension-order` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214,
DEC-269 (a), DEC-273 (b), DEC-277; route `papers/bbs/NOTES-3+1.md` N26 § 2). No ledger label of
its own: research, nothing is marked; `bbsprop:extension1` stays open (the upper bound of a chain
and Zorn are T-bbs-s6-extension). Source `papers/bbs/legacy/labeled/colI_v1.tex` l.2660–2676, the
first half of the proof of `bbsprop:extension1`. Imports the strict `GX.BBS.Coincide` and
`GX.BBS.AdSCauchyEmbedding` only (lean-causal through them, DEC-33). 0 `sorry`, standard axioms
only.

> Let $\mathcal M$ be set of Cauchy embeddings $i: (M, S) \to (M', S')$.
> We define on $\mathcal M$ the relation $(i_1, M_1, S_1) \preceq (i_2, M_2, S_2)$ if
> there is a Cauchy embedding $i: (M_1, S_1) \to (M_2, S_2)$ such that $i_2 = i \circ i_1$.
> It defines a preorder on $\mathcal M$. Let $\overline{\mathcal M}$ be the space
> of Cauchy embeddings up to isometry, i.e. the quotient space of the equivalence relation
> identifying $(i_1, M_1, S_1)$ and $(i_2, M_2, S_2)$ if
> there is an isometric homeomorphism $i: (M_1, S_1) \to (M_2, S_2)$ such that
> $i_2 = i \circ i_1$. Then $\preceq$ induces on $\overline{\mathcal M}$ a preorder relation, that
> we still denote by $\preceq$. Lemma~\ref{le.coincide} ensures
> that $\preceq$ is a partial order (if $(i_1, M_1, S_1) \preceq (i_2, M_2, S_2)$
> and $(i_2, M_2, S_2) \preceq (i_1, M_1, S_1)$, then $M_1$ and $M_2$ are isometric
> and represent the same element of $\overline{\mathcal M})$. (l.2660–2671)

## The class of extensions (definitional choice, DEC-213)

The paper's $\mathcal M$ (l.2660) is « the set of Cauchy embeddings » of `(M, S)` into
« a maximal globally hyperbolic singular AdS spacetime without interaction » (l.2656), with no
class named for the intermediate targets. Here:

* **the type of extensions** `GX.SingularChartStructure.ExtensionFor P A C S` (every κ, DEC-214): a
  space `N` in the universe of `M`, a singular κ-structure `B` on it, a Causality `D` of it, a
  Cauchy embedding `i : (M, S) → (N, i(S))` (`IsCauchyEmbeddingFor A B C D i S`, whose Cauchy
  clause makes `D` extend `B.precausality`), and membership `P N B D` in a class `P` of targets,
  the same parameter as `IsMaximalFor`. It is a type in `Type (u+1)`, not a set: « the set of
  Cauchy embeddings » is not small (every target is in `Type u`).
* **the class of record** `GX.SingularChartStructure.extensionTargets` (κ = −1): `N` Hausdorff and
  second countable, `B` a particle structure (`IsParticleStructure`: every singular point a
  time-like line, « without interaction »). These are exactly the hypotheses of the coincide lemma
  of record (`IsIsometricEmbedding.eq_of_eqOn_isCauchySurfaceFor`, DEC-277) at the target.
  **Relation to the paper's class**: the printed targets are singular AdS spacetimes without
  interaction (`particleTargets` = `IsSingularAdSSpacetime ∧ IsParticleStructure`, Hausdorff by
  `particleTargets_t2Space`). `extensionTargets` drops the manifold clause and adds second
  countability, which the reading DEC-216 of « 3-manifold » does not contain
  (`IsTopologicalManifold`: no countability). Every theorem below is stated for **any** class `P`
  contained in `extensionTargets` (hypothesis `hP`), so it applies to
  `fun N _ B D => particleTargets N B D ∧ SecondCountableTopology N`, the printed class with
  second countability (`extensionTargets_of_particleTargets`), as to `extensionTargets` itself. The preorder, and « a maximal extension is
  a maximal element », hold for every class `P` and every κ.

## Main declarations

* § 1 isometric and Cauchy embeddings compose and the identity is one:
  `GX.SingularChartStructure.IsIsometricEmbedding.id`, `…IsIsometricEmbedding.comp`
  (`IsIso.trans`), `…IsCauchyEmbeddingFor.comp`, `…IsCauchyEmbeddingFor.id_image`; the inverse
  of an isometric homeomorphism `…isIsometricEmbedding_homeomorph_symm`.
* § 2 the type `…ExtensionFor`, the relation `…ExtensionFor.Le` (« $i_1 \preceq i_2$ iff some
  Cauchy embedding `j : (N₁, i₁(S)) → (N₂, ·)` has `j ∘ i₁ = i₂` »), **the preorder**
  (`…ExtensionFor.instPreorder`, every κ, every class); `…ExtensionFor.le_of_isIso` (an isometric
  homeomorphism over `M` gives `≤` both ways).
* § 3 κ = −1, a class `P ⊆ extensionTargets`: **antisymmetry up to isometry**
  `…ExtensionFor.surjective_of_le_of_le` (the coincide lemma on `j ∘ j′` and `id` at `N₂`),
  **`…ExtensionFor.antisymmRel_iff`**: `e₁ ≤ e₂ ≤ e₁` iff an isometric homeomorphism
  `φ : N₁ ≃ₜ N₂` (`IsIso`) has `φ ∘ i₁ = i₂`, the paper's equivalence of l.2665–2667; so the
  paper's $\overline{\mathcal M}$ is mathlib's `Antisymmetrization`, `…ExtensionClasses`, a
  partial order, and `…ExtensionFor.mk_eq_mk_iff` is its equality.
* § 4 maximality: `…ExtensionFor.isMax_of_isMaximalFor` (every κ, every class),
  **`…ExtensionFor.isMax_iff_isMaximalFor`** (κ = −1, `P ⊆ extensionTargets`): `e` is a maximal
  element iff `(N, i(S))` is maximal for `P` (`IsMaximalFor`, the target's « i maximal »), and
  `…ExtensionFor.isMax_mk_iff`: iff its class is a maximal element of `ExtensionClasses`.
* § 5 instances.

## Hypothesis checklist

| BBS | here |
|---|---|
| « $\mathcal M$ the set of Cauchy embeddings $i: (M, S) \to (M', S')$ » (l.2660) | ✓ reading (DEC-213): a type `ExtensionFor P A C S` in `Type (u+1)`, targets in the universe of `M`, in a class `P` |
| the targets: singular AdS spacetimes without interaction (l.2656) | ⚠ reading: any `P ⊆ extensionTargets` (Hausdorff, second countable, particle structure); see above |
| « a Cauchy embedding $i: (M_1, S_1) \to (M_2, S_2)$, $i_2 = i \circ i_1$ » | ✓ `IsCauchyEmbeddingFor B₁ B₂ D₁ D₂ j (i₁ '' S)` and `j ∘ i₁ = i₂` |
| « It defines a preorder » | ✓ every κ, every class, no hypothesis |
| the quotient by isometric homeomorphisms over `M` (l.2663–2667) | ✓ `Antisymmetrization`, identified with it by `antisymmRel_iff` |
| « Lemma~\ref{le.coincide} ensures that $\preceq$ is a partial order » | ✓ κ = −1, `P ⊆ extensionTargets` (only the larger target of each pair is used) |
| the maximal element is a maximal extension (l.2674–2676) | ✓ `isMax_iff_isMaximalFor`, κ = −1, `P ⊆ extensionTargets` (the direction the proof uses, maximal element ⇒ maximal extension, is the one that needs the coincide lemma; the converse `isMax_of_isMaximalFor` holds for every class and κ) |

## Instances

The static pair of T-bbs-ads-cauchy-embedding: the base is the sub-domain
`W = adsNestedOpens adsStaticDomain adsStaticSubdomain` marked by the slice `θ = 0`;
`GX.adsStaticExtId` (its identity) and `GX.adsStaticExtVal` (the inclusion into
`adsStaticDomain`) are members of `ExtensionFor extensionTargets` (`GX.adsStatic_extensionTargets_*`
inhabit the class), with **`GX.adsStaticExtId_lt_adsStaticExtVal`** (strict: the inclusion is not
onto, `adsStatic_not_surjective`) and `GX.adsStatic_not_isMaximalFor` (the marked sub-domain is
not maximal for `extensionTargets`).

## SCOPE (disclosed)

* The upper bound of a chain (« the inverse limit », l.2672–2673), Zorn and `bbsprop:extension2`
  are not here (T-bbs-s6-extension).
* The order does not see the Causalities beyond the Cauchy clause: `j` need not carry `D₁` to
  `D₂` (an `IsEMorphism` follows, `IsIsometricEmbedding.isEMorphism`), and two extensions with the
  same `(N, B, i)` and different `D` are equivalent.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
noncomputable section

open Set Function

universe u v w

namespace GX

namespace SingularChartStructure

/-! ## 1. Composition and identity -/

section Compose

variable {κ : ℝ} {M : Type u} {N : Type v} {K : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace K] {A : SingularKStructure κ M} {B : SingularKStructure κ N}
  {E : SingularKStructure κ K}

/-- **The identity is an isometric embedding.** -/
theorem IsIsometricEmbedding.id (A : SingularKStructure κ M) :
    A.IsIsometricEmbedding A (_root_.id : M → M) :=
  ⟨OpenPartialHomeomorph.refl M, rfl, rfl, isIso_refl A⟩

/-- **Isometric embeddings compose** (`IsIso.trans`). -/
theorem IsIsometricEmbedding.comp {i : M → N} {j : N → K} (hj : B.IsIsometricEmbedding E j)
    (hi : A.IsIsometricEmbedding B i) : A.IsIsometricEmbedding E (j ∘ i) :=
  by
  obtain ⟨φ, hφs, rfl, hφ⟩ := hi
  obtain ⟨ψ, hψs, rfl, hψ⟩ := hj
  refine ⟨φ.trans ψ, ?_, rfl, hφ.trans hψ⟩
  rw [OpenPartialHomeomorph.trans_source, hφs, hψs, preimage_univ, inter_univ]

/-- **The inverse of an isometric homeomorphism is an isometric embedding.** -/
theorem isIsometricEmbedding_homeomorph_symm (φ : M ≃ₜ N)
    (h : A.IsIso B φ.toOpenPartialHomeomorph) : B.IsIsometricEmbedding A φ.symm :=
  ⟨φ.toOpenPartialHomeomorph.symm, by simp, rfl, h.symm⟩

/-- **Cauchy embeddings compose**: `j` marked by `i(S)` after `i` marked by `S`. -/
theorem IsCauchyEmbeddingFor.comp {C : Causal.Causality M} {D : Causal.Causality N}
    {F : Causal.Causality K} {i : M → N} {j : N → K} {S : Set M}
    (hj : B.IsCauchyEmbeddingFor E D F j (i '' S)) (hi : A.IsCauchyEmbeddingFor B C D i S) :
    A.IsCauchyEmbeddingFor E C F (j ∘ i) S :=
  ⟨hj.1.comp hi.1, hi.2.1, by rw [image_comp]; exact hj.2.2⟩

/-- **The identity of the target of a Cauchy embedding** is a Cauchy embedding for the image
marking. -/
theorem IsCauchyEmbeddingFor.id_image {C : Causal.Causality M} {D : Causal.Causality N}
    {i : M → N} {S : Set M} (hi : A.IsCauchyEmbeddingFor B C D i S) :
    B.IsCauchyEmbeddingFor B D D _root_.id (i '' S) :=
  ⟨IsIsometricEmbedding.id B, hi.2.2, by rw [image_id]; exact hi.2.2⟩

end Compose

/-! ## 2. The type of extensions and its preorder -/

/-- **The class of record of targets** (κ = −1, DEC-213): `N` Hausdorff and second countable, `B`
a particle structure. These are the coincide lemma's hypotheses at the target. -/
def extensionTargets : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
    Causal.Causality N → Prop :=
  fun N _ B _ => T2Space N ∧ SecondCountableTopology N ∧ B.IsParticleStructure

/-- **The printed class with second countability is contained in the class of record**: a
singular AdS spacetime without interaction (`particleTargets`) which is second countable is a
member of `extensionTargets`. -/
theorem extensionTargets_of_particleTargets {N : Type u} [TopologicalSpace N]
    [SecondCountableTopology N] {B : SingularKStructure (-1) N} {D : Causal.Causality N}
    (h : particleTargets N B D) : extensionTargets N B D :=
  ⟨particleTargets_t2Space h, inferInstance, h.2⟩

/-- **A Cauchy extension of the marked `(M, S)` in the class `P`** (the paper's element
$(i, M', S')$ of $\mathcal M$, l.2660; DEC-213): a target `(N, B, D)` in the universe of `M` and
in `P`, and a Cauchy embedding `i : (M, S) → (N, i(S))`. -/
structure ExtensionFor {κ : ℝ} {M : Type u} [TopologicalSpace M]
    (P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N → Causal.Causality N → Prop)
    (A : SingularKStructure κ M) (C : Causal.Causality M) (S : Set M) : Type (u + 1) where
  /-- The target space. -/
  N : Type u
  /-- Its topology. -/
  [top : TopologicalSpace N]
  /-- The singular κ-structure of the target. -/
  B : SingularKStructure κ N
  /-- The Causality of the target. -/
  D : Causal.Causality N
  /-- The Cauchy embedding. -/
  i : M → N
  /-- The target is in the class. -/
  mem : P N B D
  /-- `i : (M, S) → (N, i(S))` is a Cauchy embedding. -/
  isCauchy : A.IsCauchyEmbeddingFor B C D i S

attribute [instance] ExtensionFor.top

namespace ExtensionFor

variable {κ : ℝ} {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N → Causal.Causality N → Prop}
  {A : SingularKStructure κ M} {C : Causal.Causality M} {S : Set M}

/-- **The paper's relation** (l.2661–2662): `e₁ ≤ e₂` iff some Cauchy embedding
`j : (N₁, i₁(S)) → (N₂, ·)` has `j ∘ i₁ = i₂`. -/
def Le (e₁ e₂ : ExtensionFor P A C S) : Prop :=
  ∃ j : e₁.N → e₂.N, e₁.B.IsCauchyEmbeddingFor e₂.B e₁.D e₂.D j (e₁.i '' S) ∧ j ∘ e₁.i = e₂.i

/-- **« It defines a preorder on $\mathcal M$ »** (l.2662), every κ and every class. -/
instance instPreorder : Preorder (ExtensionFor P A C S) where
  le := Le
  le_refl e := ⟨_root_.id, e.isCauchy.id_image, rfl⟩
  le_trans e₁ e₂ e₃ := by
    rintro ⟨j₁, hj₁, h₁⟩ ⟨j₂, hj₂, h₂⟩
    refine ⟨j₂ ∘ j₁, ?_, by rw [comp_assoc, h₁, h₂]⟩
    rw [← h₁, image_comp] at hj₂
    exact hj₂.comp hj₁

theorem le_def {e₁ e₂ : ExtensionFor P A C S} : e₁ ≤ e₂ ↔ ∃ j : e₁.N → e₂.N,
    e₁.B.IsCauchyEmbeddingFor e₂.B e₁.D e₂.D j (e₁.i '' S) ∧ j ∘ e₁.i = e₂.i :=
  Iff.rfl

/-- **An isometric homeomorphism over `M` gives `≤` both ways** (every κ, every class). -/
theorem le_of_isIso {e₁ e₂ : ExtensionFor P A C S} (φ : e₁.N ≃ₜ e₂.N)
    (hφ : e₁.B.IsIso e₂.B φ.toOpenPartialHomeomorph) (hφi : φ ∘ e₁.i = e₂.i) :
    e₁ ≤ e₂ ∧ e₂ ≤ e₁ :=
  by
  have h₁ : e₁.B.IsIsometricEmbedding e₂.B φ := ⟨φ.toOpenPartialHomeomorph, by simp, rfl, hφ⟩
  have himg : φ '' (e₁.i '' S) = e₂.i '' S := by rw [← image_comp, hφi]
  have hinv : φ.symm ∘ e₂.i = e₁.i := by
    rw [← hφi]; ext x; simp
  refine ⟨⟨⇑φ, ⟨h₁, e₁.isCauchy.2.2, by rw [himg]; exact e₂.isCauchy.2.2⟩, hφi⟩,
    ⟨⇑φ.symm, ⟨isIsometricEmbedding_homeomorph_symm φ hφ, e₂.isCauchy.2.2, ?_⟩, hinv⟩⟩
  rw [← image_comp, hinv]
  exact e₁.isCauchy.2.2

/-- **A maximal extension is a maximal element** (every κ, every class): if `(N, i(S))` is
maximal for `P`, nothing lies strictly above `e`. -/
theorem isMax_of_isMaximalFor {e : ExtensionFor P A C S} (h : IsMaximalFor P e.B e.D (e.i '' S)) :
    IsMax e :=
  by
  rintro e' ⟨j, hj, hji⟩
  obtain ⟨φ, hφ, hφI⟩ := hj.1.surjective_iff.1 (h e'.N e'.B e'.D j e'.mem hj)
  exact (le_of_isIso φ hφI (by rw [hφ]; exact hji)).2

end ExtensionFor

/-- **The paper's $\overline{\mathcal M}$** (l.2663–2667): the extensions up to isometric
homeomorphism over `M` (`ExtensionFor.antisymmRel_iff`), a partial order. -/
abbrev ExtensionClasses {κ : ℝ} {M : Type u} [TopologicalSpace M]
    (P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N → Causal.Causality N → Prop)
    (A : SingularKStructure κ M) (C : Causal.Causality M) (S : Set M) : Type (u + 1) :=
  Antisymmetrization (ExtensionFor P A C S) (· ≤ ·)

/-! ## 3. κ = −1: antisymmetry up to isometry -/

namespace ExtensionFor

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}

/-- **`≤` both ways makes the witness onto** (l.2668–2670, the coincide lemma): if `j` witnesses
`e₁ ≤ e₂` and `e₂ ≤ e₁`, then `j ∘ j′` and `id` are isometric embeddings of `N₂` agreeing on the
Cauchy surface `i₂(S)`, so `j ∘ j′ = id`. Only the class of `e₂` is used. -/
theorem surjective_of_le_of_le {e₁ e₂ : ExtensionFor P A C S} (h₂ : extensionTargets e₂.N e₂.B e₂.D)
    {j : e₁.N → e₂.N} (hj : e₁.B.IsCauchyEmbeddingFor e₂.B e₁.D e₂.D j (e₁.i '' S))
    (hji : j ∘ e₁.i = e₂.i) (h21 : e₂ ≤ e₁) : Surjective j :=
  by
  obtain ⟨hT2, hSC, hpart⟩ := h₂
  obtain ⟨j', hj', hj'i⟩ := h21
  have hcomp : e₂.B.IsIsometricEmbedding e₂.B (j ∘ j') := hj.1.comp hj'.1
  have heq : j ∘ j' = _root_.id := by
    refine hcomp.eq_of_eqOn_isCauchySurfaceFor hpart (IsIsometricEmbedding.id e₂.B)
      e₂.isCauchy.2.2 ?_
    rintro _ ⟨x, -, rfl⟩
    simp only [comp_apply, id_eq]
    rw [show j' (e₂.i x) = e₁.i x from congrFun hj'i x]
    exact congrFun hji x
  intro y
  exact ⟨j' y, congrFun heq y⟩

/-- **« Lemma~\ref{le.coincide} ensures that $\preceq$ is a partial order »** (l.2667–2671):
`e₁ ≤ e₂ ≤ e₁` iff an isometric homeomorphism `φ : N₁ ≃ₜ N₂` has `φ ∘ i₁ = i₂`, for a class
`P ⊆ extensionTargets`. -/
theorem antisymmRel_iff
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    {e₁ e₂ : ExtensionFor P A C S} :
    AntisymmRel (· ≤ ·) e₁ e₂ ↔
      ∃ φ : e₁.N ≃ₜ e₂.N, e₁.B.IsIso e₂.B φ.toOpenPartialHomeomorph ∧ φ ∘ e₁.i = e₂.i :=
  by
  constructor
  · rintro ⟨⟨j, hj, hji⟩, h21⟩
    obtain ⟨φ, hφ, hφI⟩ := hj.1.surjective_iff.1
      (surjective_of_le_of_le (hP e₂.N e₂.B e₂.D e₂.mem) hj hji h21)
    exact ⟨φ, hφI, by rw [hφ]; exact hji⟩
  · rintro ⟨φ, hφ, hφi⟩
    exact le_of_isIso φ hφ hφi

/-- **Equality in $\overline{\mathcal M}$** is isometry over `M`. -/
theorem mk_eq_mk_iff
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    {e₁ e₂ : ExtensionFor P A C S} :
    toAntisymmetrization (· ≤ ·) e₁ = toAntisymmetrization (· ≤ ·) e₂ ↔
      ∃ φ : e₁.N ≃ₜ e₂.N, e₁.B.IsIso e₂.B φ.toOpenPartialHomeomorph ∧ φ ∘ e₁.i = e₂.i :=
  Quotient.eq.trans (antisymmRel_iff hP)

/-! ## 4. Maximality -/

/-- **« i maximal iff its class is a maximal element »**: for `P ⊆ extensionTargets`, `e` is a
maximal element of the preorder iff `(N, i(S))` is maximal for `P` (`IsMaximalFor`). -/
theorem isMax_iff_isMaximalFor
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    (e : ExtensionFor P A C S) : IsMax e ↔ IsMaximalFor P e.B e.D (e.i '' S) :=
  by
  refine ⟨fun h N _ B D j hPm hj => ?_, isMax_of_isMaximalFor⟩
  let e' : ExtensionFor P A C S :=
    { N := N, B := B, D := D, i := j ∘ e.i, mem := hPm, isCauchy := hj.comp e.isCauchy }
  have hle : e ≤ e' := ⟨j, hj, rfl⟩
  exact surjective_of_le_of_le (e₂ := e') (hP N B D hPm) hj rfl (h hle)

end ExtensionFor

/-- A class is a maximal element of the antisymmetrisation iff its representatives are maximal. -/
theorem isMax_toAntisymmetrization_iff {α : Type*} [Preorder α] {a : α} :
    IsMax (toAntisymmetrization (· ≤ ·) a) ↔ IsMax a :=
  by
  constructor
  · intro h b hab
    exact toAntisymmetrization_le_toAntisymmetrization_iff.1
      (h (toAntisymmetrization_le_toAntisymmetrization_iff.2 hab))
  · intro h q
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q
    intro hab
    exact toAntisymmetrization_le_toAntisymmetrization_iff.2
      (h (toAntisymmetrization_le_toAntisymmetrization_iff.1 hab))

/-- **The class of `e` is a maximal element of $\overline{\mathcal M}$ iff `(N, i(S))` is maximal
for `P`** (κ = −1, `P ⊆ extensionTargets`). -/
theorem ExtensionFor.isMax_mk_iff {M : Type u} [TopologicalSpace M]
    {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
    {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    (e : ExtensionFor P A C S) :
    IsMax (toAntisymmetrization (· ≤ ·) e) ↔ IsMaximalFor P e.B e.D (e.i '' S) :=
  isMax_toAntisymmetrization_iff.trans (e.isMax_iff_isMaximalFor hP)

end SingularChartStructure

/-! ## 5. Instances: the static pair -/

section Instance

open AdSCover SingularChartStructure

/-- The base: the sub-domain `W` of the static domain, as a type. -/
abbrev AdsStaticBase : Type := adsNestedOpens adsStaticDomain adsStaticSubdomain

/-- Its structure. -/
abbrev adsStaticBaseStructure : SingularKStructure (-1) AdsStaticBase :=
  (adsCoverStructure.restrictOpens adsStaticDomain).restrictOpens
    (adsNestedOpens adsStaticDomain adsStaticSubdomain)

/-- Its Causality. -/
abbrev adsStaticBaseCausality : Causal.Causality AdsStaticBase :=
  ((adsCoverCausality.restrict adsStaticDomain).toSubtype.restrict
    (adsNestedOpens adsStaticDomain adsStaticSubdomain)).toSubtype

/-- Its marking, the slice `θ = 0`. -/
abbrev adsStaticBaseSlice : Set AdsStaticBase :=
  Subtype.val ⁻¹' (Subtype.val ⁻¹' adsSlice 0)

/-- **Instance of `extensionTargets`**: the sub-domain `W`. -/
theorem adsStatic_extensionTargets_sub : extensionTargets AdsStaticBase adsStaticBaseStructure adsStaticBaseCausality :=
  by
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  exact ⟨inferInstance, inferInstance, IsParticleStructure.restrictOpens
    (IsParticleStructure.restrictOpens adsCoverStructure_isParticleStructure)⟩

/-- **Instance of `extensionTargets`**: the static domain. -/
theorem adsStatic_extensionTargets_domain :
    extensionTargets adsStaticDomain (adsCoverStructure.restrictOpens adsStaticDomain)
      ((adsCoverCausality.restrict adsStaticDomain).toSubtype) :=
  by
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  exact ⟨inferInstance, inferInstance,
    IsParticleStructure.restrictOpens adsCoverStructure_isParticleStructure⟩

/-- **The identity of the marked sub-domain**, an extension. -/
def adsStaticExtId : ExtensionFor extensionTargets adsStaticBaseStructure adsStaticBaseCausality adsStaticBaseSlice where
  N := AdsStaticBase
  B := adsStaticBaseStructure
  D := adsStaticBaseCausality
  i := id
  mem := adsStatic_extensionTargets_sub
  isCauchy := ⟨IsIsometricEmbedding.id _, adsStatic_isCauchyEmbeddingFor.2.1, by
    rw [image_id]; exact adsStatic_isCauchyEmbeddingFor.2.1⟩

/-- **The inclusion of the sub-domain into the static domain**, an extension. -/
def adsStaticExtVal : ExtensionFor extensionTargets adsStaticBaseStructure adsStaticBaseCausality adsStaticBaseSlice where
  N := adsStaticDomain
  B := adsCoverStructure.restrictOpens adsStaticDomain
  D := (adsCoverCausality.restrict adsStaticDomain).toSubtype
  i := Subtype.val
  mem := adsStatic_extensionTargets_domain
  isCauchy := adsStatic_isCauchyEmbeddingFor

/-- **Instance, strict**: the identity of the marked sub-domain lies strictly below its inclusion
into the static domain. -/
theorem adsStaticExtId_lt_adsStaticExtVal : adsStaticExtId < adsStaticExtVal :=
  by
  have hc : adsStaticBaseStructure.IsCauchyEmbeddingFor
      (adsCoverStructure.restrictOpens adsStaticDomain) adsStaticBaseCausality
      ((adsCoverCausality.restrict adsStaticDomain).toSubtype) Subtype.val
      (_root_.id '' adsStaticBaseSlice) := by
    rw [image_id]; exact adsStatic_isCauchyEmbeddingFor
  refine lt_of_le_not_ge ⟨Subtype.val, hc, rfl⟩ fun h => ?_
  exact adsStatic_not_surjective (ExtensionFor.surjective_of_le_of_le (e₁ := adsStaticExtId)
    (e₂ := adsStaticExtVal) adsStatic_extensionTargets_domain hc rfl h)

/-- **The marked sub-domain is not maximal** for `extensionTargets`. -/
theorem adsStatic_not_isMaximalFor : ¬ IsMaximalFor extensionTargets adsStaticBaseStructure adsStaticBaseCausality adsStaticBaseSlice :=
  by
  intro h
  have hmax : IsMax adsStaticExtId := ExtensionFor.isMax_of_isMaximalFor (by
    show IsMaximalFor extensionTargets adsStaticBaseStructure adsStaticBaseCausality
      (_root_.id '' adsStaticBaseSlice)
    rw [image_id]; exact h)
  exact hmax.not_lt adsStaticExtId_lt_adsStaticExtVal

end Instance

end GX
