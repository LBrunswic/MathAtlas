import Causal.GluingCausality
import Causal.NoGluing.Basic
import Mathlib.CategoryTheory.Category.Pairwise
import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections

/-!
# A causality is a cosheaf of spaces with two relations

Target `T-abs-causality-sheaf`, part (b); layer 1: no model, no metric. **No label is marked.** It is
Proposition `prop:cosheaf` of the lecture notes `lectures/ett` (Chapter 1):

> The family is a causality if and only if, for every family $(O_i)_{i\in I}$ of open sets of $M$, with union
> $U$, $F(U)$ is the colimit in $\mathbf C$ of the objects $F(O_i)$ and $F(O_i\cap O_j)$, $i,j\in I$, with the
> inclusions […]

It says what the author's « sheaf of relations » (`defi:causalite`, `ETT.tex`) is, once the sheaf clause is read
with gluing (DEC-167), on every open set (DEC-308): `Precausality.Glues`, the field `glues` of `Causality`.

## What is proved

* `CTop`: the category of the notes. The objects are those of the paper's category `𝐂` (`CObj`,
  `defi:categorie_C`, `Causal.Morphism`): a space, a preorder, an open transitive relation contained in it. The
  morphisms are the **continuous** maps which preserve both.
* `Precausality.OpenChronology` (strict, `Causal.NoGluing.Basic`): with it a precausality has the first three
  axioms. `OpenChronology.exists_causality_iff`: with them, `P` is a causality iff it glues.
  `Precausality.functor`: `U ↦ (U, ≤_U, ≪_U)`, a functor `Opens M ⥤ CTop`.
* `Precausality.glues_iff_morphismsGlue`: gluing is the elementary form of the notes, « a continuous map is a
  morphism as soon as its restrictions are ».
* **`Precausality.glues_iff_isColimit`**: gluing holds iff, for every family `O`, the image by the functor of the
  cocone of the `O i` and the `O i ⊓ O j` (mathlib's `Pairwise.cocone`) is a colimit.
* **`Precausality.exists_causality_iff_isColimit`**: the proposition of the notes in one statement, « the family is a causality iff
  every `F(U)` is this colimit ». `Causality.isSheaf_op`: a causality is a cosheaf.
* `Precausality.glues_iff_isSheaf_op`: iff the functor, with values in the opposite category, is a sheaf for
  mathlib (`TopCat.Presheaf.IsSheaf`).
* `Precausality.glues_iff_isColimit_cObj`: the same in the category `𝐂` itself, whose morphisms are not asked to
  be continuous (DEC-12, (d)). So the statement does not depend on this choice.

## Hypothesis checklist

| the notes | here |
|---|---|
| a family of relations with the first three axioms | ✓ `P : Precausality M`, `P.OpenChronology` |
| for every family `(O_i)` | ✓ `ι : Type u`, the universe of `M`; `Glues.isColimit` holds for `ι` in any universe |
| the colimit of the `F(O_i)` and `F(O_i ∩ O_j)` | ✓ all the pairs `(i, j)`, `i = j` too |

## SCOPE (disclosed)

* The empty family is included: `(∅, ≤, ≪)` is an initial object.
* The notion is not empty of content: the line with a transparent point has the first three axioms and is not a cosheaf
  (`transparentLine_not_isSheaf_op`, `Causal.NoGluing.Cosheaf`).
* `Precausality.obj` is `Causality.toCObj` (`Causal.Morphism`) for a precausality: `Causality.toCObj_eq_obj`.
* The equivalence is for families indexed in the universe of `M`; every family has the same members as one of these, and
  `Glues.isColimit` is for all.
* « If the union only contains `U`, we replace `O_i` by `U ∩ O_i` » is `glues_of_chains`, with
  `Precausality.glues_iff_coverGluing` (`Causal.GluingCausality`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology CategoryTheory CategoryTheory.Limits Relation

universe u v

namespace Causal

/-! ## 1. The category -/

/-- **The spaces with two relations**: the objects of the paper's category `𝐂` (`CObj`), with the
continuous morphisms. -/
structure CTop where
  /-- The space, with its two relations. -/
  toCObj : CObj.{u}

/-- A morphism: a continuous map which preserves `≤` and `≪`. -/
structure CTop.Hom (A B : CTop.{u}) extends CObj.Hom A.toCObj B.toCObj where
  continuous : Continuous toFun

/-- A morphism is determined by its map. -/
@[ext] theorem CTop.Hom.ext' {A B : CTop.{u}} {f g : CTop.Hom A B} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  obtain ⟨⟨f, _, _⟩, _⟩ := f
  obtain ⟨⟨g, _, _⟩, _⟩ := g
  obtain rfl : f = g := funext h
  rfl

instance : Category CTop.{u} where
  Hom := CTop.Hom
  id _ := ⟨⟨id, id, id⟩, continuous_id⟩
  comp f g := ⟨⟨g.toFun ∘ f.toFun, fun h => g.map_le (f.map_le h), fun h => g.map_lt (f.map_lt h)⟩,
    g.continuous.comp f.continuous⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace CTop

variable {A B D : CTop.{u}}

/-- A morphism, as a structure. -/
def hom (f : A ⟶ B) : CTop.Hom A B := f

/-- A structure of morphism, as a morphism. -/
def ofHom (f : CTop.Hom A B) : A ⟶ B := f

/-- A morphism is determined by its map. -/
theorem hom_ext {f g : A ⟶ B} (h : ∀ x, (hom f).toFun x = (hom g).toFun x) : f = g := Hom.ext' h

/-- Equal morphisms have the same values. -/
theorem congr_toFun {f g : A ⟶ B} (h : f = g) (x : A.toCObj.carrier) :
    (hom f).toFun x = (hom g).toFun x := h ▸ rfl

@[simp] theorem hom_ofHom (f : CTop.Hom A B) : hom (ofHom f) = f := rfl

@[simp] theorem hom_comp (f : A ⟶ B) (g : B ⟶ D) (x : A.toCObj.carrier) :
    (hom (f ≫ g)).toFun x = (hom g).toFun ((hom f).toFun x) := rfl

end CTop

variable {M : Type u} [TopologicalSpace M]

namespace Precausality

variable {P : Precausality M}

/-- With the gluing axiom, a causality. -/
theorem OpenChronology.exists_causality_iff (hP : P.OpenChronology) :
    (∃ C : Causality M, C.toPrecausality = P) ↔ P.Glues :=
  ⟨fun ⟨C, hC⟩ => hC ▸ C.glues,
    fun h => ⟨⟨P, hP.le_of_lt, hP.isOpen_lt_right, hP.isOpen_lt_left, h⟩, rfl⟩⟩

variable (P) in
/-- `(U, ≤_U, ≪_U)`. -/
def obj (hP : P.OpenChronology) (U : Opens M) : CTop.{u} where
  toCObj :=
    { carrier := U
      le := fun x y => P.le U x y
      lt := fun x y => P.lt U x y
      isCObject :=
        { le_refl := fun x => P.le_refl x.2
          le_trans := fun h₁ h₂ => P.le_trans h₁ h₂
          lt_trans := fun h₁ h₂ => P.lt_trans h₁ h₂
          le_of_lt := fun h => hP.le_of_lt h
          isOpen_lt_right := fun x => (hP.isOpen_lt_right U x).preimage continuous_subtype_val
          isOpen_lt_left := fun x => (hP.isOpen_lt_left U x).preimage continuous_subtype_val } }

/-- For a causality, it is the strict `Causality.toCObj`. -/
theorem _root_.Causal.Causality.toCObj_eq_obj (C : Causality M) (U : Opens M) :
    (C.toPrecausality.obj C.openChronology U).toCObj = C.toCObj U := rfl

variable (P) in
/-- **The functor `U ↦ (U, ≤_U, ≪_U)`**, with the inclusions. -/
def functor (hP : P.OpenChronology) : Opens M ⥤ CTop.{u} where
  obj := P.obj hP
  map f := CTop.ofHom ⟨⟨Set.inclusion f.le, fun h => P.le_mono f.le h, fun h => P.lt_mono f.le h⟩,
    continuous_inclusion f.le⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## 2. The elementary form -/

variable (P) in
/-- **The elementary form** (1.1): for each family `O` with union `U`, a continuous map `f` from `U` to an
object of the category is a morphism as soon as its restrictions to the `O i` are. -/
def MorphismsGlue : Prop :=
  ∀ {ι : Type u} (O : ι → Opens M) (X : CObj.{u}) (f : (⨆ i, O i : Opens M) → X.carrier), Continuous f →
    (∀ i (x y : (⨆ i, O i : Opens M)), (P.le (O i) x y → X.le (f x) (f y)) ∧
      (P.lt (O i) x y → X.lt (f x) (f y))) →
    ∀ x y : (⨆ i, O i : Opens M), (P.le (⨆ i, O i) x y → X.le (f x) (f y)) ∧
      (P.lt (⨆ i, O i) x y → X.lt (f x) (f y))

/-- The gluing axiom, on the union of a family. -/
theorem Glues.transGen_iSup (h : P.Glues) {ι : Type v} (O : ι → Opens M) {x y : M} :
    (P.le (⨆ i, O i) x y → TransGen (fun a b => ∃ i, P.le (O i) a b) x y) ∧
      (P.lt (⨆ i, O i) x y → TransGen (fun a b => ∃ i, P.lt (O i) a b) x y) := by
  have h' := h (⨆ i, O i) (range O) (fun z hz => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hz; exact ⟨O i, ⟨i, rfl⟩, hi⟩) _ le_rfl x y
  refine ⟨fun hxy => (h'.1 hxy).mono ?_, fun hxy => (h'.2 hxy).mono ?_⟩
  · rintro a b ⟨_, ⟨i, rfl⟩, hab⟩; exact ⟨i, P.le_mono inf_le_right hab⟩
  · rintro a b ⟨_, ⟨i, rfl⟩, hab⟩; exact ⟨i, P.lt_mono inf_le_right hab⟩

/-- Gluing gives the elementary form. The continuity of `f` is not used. -/
theorem Glues.map_iSup (h : P.Glues) {ι : Type v} (O : ι → Opens M) (X : CObj.{u})
    (f : (⨆ i, O i : Opens M) → X.carrier)
    (hf : ∀ i (x y : (⨆ i, O i : Opens M)), (P.le (O i) x y → X.le (f x) (f y)) ∧
      (P.lt (O i) x y → X.lt (f x) (f y))) (x y : (⨆ i, O i : Opens M)) :
    (P.le (⨆ i, O i) x y → X.le (f x) (f y)) ∧ (P.lt (⨆ i, O i) x y → X.lt (f x) (f y)) := by
  obtain ⟨x, hx⟩ := x
  constructor
  · intro hxy
    have key : ∀ b, TransGen (fun a b => ∃ i, P.le (O i) a b) x b →
        ∀ hb : b ∈ ⨆ i, O i, X.le (f ⟨x, hx⟩) (f ⟨b, hb⟩) := by
      intro b hxb
      induction hxb with
      | single hs => obtain ⟨i, hs⟩ := hs; exact fun hb => (hf i ⟨x, hx⟩ ⟨_, hb⟩).1 hs
      | tail _ hs ih =>
        obtain ⟨i, hs⟩ := hs
        exact fun hb => X.isCObject.le_trans (ih (Opens.mem_iSup.2 ⟨i, P.le_mem_left hs⟩))
          ((hf i ⟨_, Opens.mem_iSup.2 ⟨i, P.le_mem_left hs⟩⟩ ⟨_, hb⟩).1 hs)
    exact key y ((h.transGen_iSup O).1 hxy) y.2
  · intro hxy
    have key : ∀ b, TransGen (fun a b => ∃ i, P.lt (O i) a b) x b →
        ∀ hb : b ∈ ⨆ i, O i, X.lt (f ⟨x, hx⟩) (f ⟨b, hb⟩) := by
      intro b hxb
      induction hxb with
      | single hs => obtain ⟨i, hs⟩ := hs; exact fun hb => (hf i ⟨x, hx⟩ ⟨_, hb⟩).2 hs
      | tail _ hs ih =>
        obtain ⟨i, hs⟩ := hs
        exact fun hb => X.isCObject.lt_trans (ih (Opens.mem_iSup.2 ⟨i, P.lt_mem_left hs⟩))
          ((hf i ⟨_, Opens.mem_iSup.2 ⟨i, P.lt_mem_left hs⟩⟩ ⟨_, hb⟩).2 hs)
    exact key y ((h.transGen_iSup O).2 hxy) y.2

variable (P) in
/-- The union `U` of the `O i`, with the chains of relations of the `O i`. -/
def chains (hP : P.OpenChronology) {ι : Type v} (O : ι → Opens M) : CObj.{u} where
  carrier := (⨆ i, O i : Opens M)
  le := TransGen fun a b => ∃ i, P.le (O i) a b
  lt := TransGen fun a b => ∃ i, P.lt (O i) a b
  isCObject :=
    { le_refl := fun x => by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
        exact TransGen.single ⟨i, P.le_refl hi⟩
      le_trans := fun h₁ h₂ => h₁.trans h₂
      lt_trans := fun h₁ h₂ => h₁.trans h₂
      le_of_lt := fun h => h.mono fun _ _ ⟨i, hi⟩ => ⟨i, hP.le_of_lt hi⟩
      isOpen_lt_right := fun x => isOpen_iff_forall_mem_open.2 fun y hy => by
        obtain ⟨z, hz, i, hzy⟩ := TransGen.tail'_iff.1 hy
        refine ⟨{y' | P.lt (O i) z y'}, fun y' hy' => TransGen.tail'_iff.2 ⟨z, hz, i, hy'⟩,
          (hP.isOpen_lt_right (O i) z).preimage continuous_subtype_val, hzy⟩
      isOpen_lt_left := fun x => isOpen_iff_forall_mem_open.2 fun y hy => by
        obtain ⟨z, ⟨i, hyz⟩, hz⟩ := TransGen.head'_iff.1 hy
        refine ⟨{y' | P.lt (O i) y' z}, fun y' hy' => TransGen.head'_iff.2 ⟨z, ⟨i, hy'⟩, hz⟩,
          (hP.isOpen_lt_left (O i) z).preimage continuous_subtype_val, hyz⟩ }

/-- If the identity of each union `U` is a morphism to `U` with the chains, `P` glues. -/
theorem glues_of_chains
    (h : ∀ {ι : Type u} (O : ι → Opens M) (x y : (⨆ i, O i : Opens M)),
      (P.le (⨆ i, O i) x y → TransGen (fun a b : (⨆ i, O i : Opens M) => ∃ i, P.le (O i) a b) x y) ∧
      (P.lt (⨆ i, O i) x y → TransGen (fun a b : (⨆ i, O i : Opens M) => ∃ i, P.lt (O i) a b) x y)) :
    P.Glues := by
  refine glues_iff_coverGluing.2 fun U S hS x y => ?_
  let O : S → Opens M := fun s => U ⊓ s.1
  have hU : U = ⨆ s, O s := by
    refine le_antisymm (fun z hz => ?_) (iSup_le fun _ => inf_le_left)
    obtain ⟨s, hs, hzs⟩ := hS z hz
    exact Opens.mem_iSup.2 ⟨⟨s, hs⟩, hz, hzs⟩
  constructor
  · intro hxy
    rw [hU] at hxy
    exact TransGen.lift Subtype.val (fun a b ⟨s, hs⟩ => ⟨s.1, s.2, hs⟩)
      ((h O ⟨x, P.le_mem_left hxy⟩ ⟨y, P.le_mem_right hxy⟩).1 hxy)
  · intro hxy
    rw [hU] at hxy
    exact TransGen.lift Subtype.val (fun a b ⟨s, hs⟩ => ⟨s.1, s.2, hs⟩)
      ((h O ⟨x, P.lt_mem_left hxy⟩ ⟨y, P.lt_mem_right hxy⟩).2 hxy)

/-- **The elementary form is the gluing axiom.** -/
theorem glues_iff_morphismsGlue (hP : P.OpenChronology) : P.Glues ↔ P.MorphismsGlue := by
  refine ⟨fun h ι O X f _ hf => h.map_iSup O X f hf, fun h => glues_of_chains fun O x y => ?_⟩
  exact h O (P.chains hP O) id continuous_id
    (fun i a b => ⟨fun hab => TransGen.single ⟨i, hab⟩, fun hab => TransGen.single ⟨i, hab⟩⟩) x y

/-! ## 3. The colimit -/

section Colimit

variable {ι : Type v} (O : ι → Opens M)

/-- The maps of a cocone agree on the intersections, so they give a map on the union. -/
theorem cocone_agree (hP : P.OpenChronology) (s : Cocone (Pairwise.diagram O ⋙ P.functor hP)) {x : M}
    {i j : ι} (hi : x ∈ O i) (hj : x ∈ O j) :
    (CTop.hom (s.ι.app (Pairwise.single i))).toFun ⟨x, hi⟩ =
      (CTop.hom (s.ι.app (Pairwise.single j))).toFun ⟨x, hj⟩ := by
  have h1 := s.w (Pairwise.Hom.left i j)
  have h2 := s.w (Pairwise.Hom.right i j)
  exact CTop.congr_toFun (h1.trans h2.symm) (⟨x, hi, hj⟩ : (O i ⊓ O j : Opens M))

/-- The map given by a cocone on the union of the `O i`. -/
noncomputable def coconeMap (hP : P.OpenChronology) (s : Cocone (Pairwise.diagram O ⋙ P.functor hP))
    (x : (⨆ i, O i : Opens M)) : s.pt.toCObj.carrier :=
  (CTop.hom (s.ι.app (Pairwise.single (Opens.mem_iSup.1 x.2).choose))).toFun
    ⟨x.1, (Opens.mem_iSup.1 x.2).choose_spec⟩

/-- On `O i` it is the map of the cocone. -/
theorem coconeMap_eq (hP : P.OpenChronology) (s : Cocone (Pairwise.diagram O ⋙ P.functor hP))
    (x : (⨆ i, O i : Opens M)) {i : ι} (hi : x.1 ∈ O i) :
    coconeMap O hP s x = (CTop.hom (s.ι.app (Pairwise.single i))).toFun ⟨x.1, hi⟩ :=
  cocone_agree O hP s _ hi

/-- It is continuous. -/
theorem continuous_coconeMap (hP : P.OpenChronology) (s : Cocone (Pairwise.diagram O ⋙ P.functor hP)) :
    Continuous (coconeMap O hP s) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
  refine ((Opens.isOpenEmbedding_of_le (le_iSup O i)).continuousAt_iff (x := ⟨x.1, hi⟩)).1 ?_
  have e : coconeMap O hP s ∘ Set.inclusion (le_iSup O i) =
      (CTop.hom (s.ι.app (Pairwise.single i))).toFun := funext fun z => coconeMap_eq O hP s _ z.2
  rw [e]
  exact (CTop.hom (s.ι.app (Pairwise.single i))).continuous.continuousAt

/-- **Gluing gives the colimit.** -/
noncomputable def Glues.isColimit (hP : P.OpenChronology) (h : P.Glues) :
    IsColimit ((P.functor hP).mapCocone (Pairwise.cocone O)) :=
  have key : ∀ (s : Cocone (Pairwise.diagram O ⋙ P.functor hP)) (x y : (⨆ i, O i : Opens M)),
      (P.le (⨆ i, O i) x y → s.pt.toCObj.le (coconeMap O hP s x) (coconeMap O hP s y)) ∧
        (P.lt (⨆ i, O i) x y → s.pt.toCObj.lt (coconeMap O hP s x) (coconeMap O hP s y)) := fun s =>
    h.map_iSup O s.pt.toCObj (coconeMap O hP s) fun i a b => ⟨fun hab => by
      rw [coconeMap_eq O hP s a (P.le_mem_left hab), coconeMap_eq O hP s b (P.le_mem_right hab)]
      exact (CTop.hom (s.ι.app (Pairwise.single i))).map_le hab, fun hab => by
      rw [coconeMap_eq O hP s a (P.lt_mem_left hab), coconeMap_eq O hP s b (P.lt_mem_right hab)]
      exact (CTop.hom (s.ι.app (Pairwise.single i))).map_lt hab⟩
  { desc := fun s => CTop.ofHom ⟨⟨coconeMap O hP s, fun {x y} hxy => (key s x y).1 hxy,
      fun {x y} hxy => (key s x y).2 hxy⟩, continuous_coconeMap O hP s⟩
    fac := fun s j => by
      rcases j with i | ⟨i, j⟩
      · exact CTop.hom_ext fun x => coconeMap_eq O hP s (Set.inclusion (le_iSup O i) x) x.2
      · refine CTop.hom_ext fun x => (coconeMap_eq O hP s _ x.2.1).trans ?_
        exact CTop.congr_toFun (s.w (Pairwise.Hom.left i j)) x
    uniq := fun s m hm => CTop.hom_ext fun x => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
      refine Eq.trans ?_ (coconeMap_eq O hP s x hi).symm
      exact CTop.congr_toFun (hm (Pairwise.single i)) (⟨x.1, hi⟩ : O i) }

end Colimit

/-- **A causality is a cosheaf.** Let `P` satisfy the first three axioms. The gluing axiom holds if and only if,
for every family `O` of open sets, with union `U`, `(U, ≤_U, ≪_U)` is the colimit of the objects given by the
`O i` and the `O i ∩ O j`, with the inclusions. -/
theorem glues_iff_isColimit (hP : P.OpenChronology) :
    P.Glues ↔ ∀ {ι : Type u} (O : ι → Opens M),
      Nonempty (IsColimit ((P.functor hP).mapCocone (Pairwise.cocone O))) := by
  refine ⟨fun h ι O => ⟨h.isColimit O hP⟩, fun h => glues_of_chains fun {ι} O x y => ?_⟩
  obtain ⟨hc⟩ := h O
  -- the inclusions, as morphisms to `U` with the chains
  let X : CTop.{u} := ⟨P.chains hP O⟩
  let s : Cocone (Pairwise.diagram O ⋙ P.functor hP) :=
    { pt := X
      ι :=
        { app := fun j => match j with
            | .single i => CTop.ofHom ⟨⟨Set.inclusion (le_iSup O i), fun hab => TransGen.single ⟨i, hab⟩,
                fun hab => TransGen.single ⟨i, hab⟩⟩, continuous_inclusion (le_iSup O i)⟩
            | .pair i j => CTop.ofHom ⟨⟨Set.inclusion (inf_le_left.trans (le_iSup O i)),
                fun hab => TransGen.single ⟨i, P.le_mono inf_le_left hab⟩,
                fun hab => TransGen.single ⟨i, P.lt_mono inf_le_left hab⟩⟩,
                continuous_inclusion (inf_le_left.trans (le_iSup O i))⟩
          naturality := by rintro (i | ⟨i, j⟩) (i' | ⟨i', j'⟩) (_ | _ | _ | _) <;> rfl } }
  have hid : ∀ z : (⨆ i, O i : Opens M), (CTop.hom (hc.desc s)).toFun z = z := fun z => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 z.2
    exact CTop.congr_toFun (hc.fac s (Pairwise.single i)) (⟨z.1, hi⟩ : O i)
  constructor
  · intro hxy
    have h1 := (CTop.hom (hc.desc s)).map_le (x := x) (y := y) hxy
    rw [hid, hid] at h1
    exact h1
  · intro hxy
    have h1 := (CTop.hom (hc.desc s)).map_lt (x := x) (y := y) hxy
    rw [hid, hid] at h1
    exact h1

/-- **Proposition of the notes.** A family of relations with the first three axioms is a causality if and only if, for every
family `O` of open sets, with union `U`, `(U, ≤_U, ≪_U)` is the colimit of the objects given by the `O i` and the `O i ∩ O j`. -/
theorem exists_causality_iff_isColimit (hP : P.OpenChronology) :
    (∃ C : Causality M, C.toPrecausality = P) ↔ ∀ {ι : Type u} (O : ι → Opens M),
      Nonempty (IsColimit ((P.functor hP).mapCocone (Pairwise.cocone O))) :=
  hP.exists_causality_iff.trans (glues_iff_isColimit hP)

/-- **The same in mathlib's word for sheaves**: `P` glues if and only if `U ↦ (U, ≤_U, ≪_U)`, as a presheaf
with values in the opposite category, is a sheaf. -/
theorem glues_iff_isSheaf_op (hP : P.OpenChronology) :
    P.Glues ↔ TopCat.Presheaf.IsSheaf (X := TopCat.of M) (P.functor hP).op := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections, glues_iff_isColimit hP]
  refine forall_congr' fun ι => forall_congr' fun O => ⟨fun ⟨h⟩ => ?_, fun ⟨h⟩ => ?_⟩
  · exact ⟨h.op.ofIsoLimit (Functor.mapCoconeOp (P.functor hP) (Pairwise.cocone O))⟩
  · exact ⟨isColimitOfOp (h.ofIsoLimit (Functor.mapCoconeOp (P.functor hP) (Pairwise.cocone O)).symm)⟩

/-- **A causality is a cosheaf** with values in `CTop`. -/
theorem _root_.Causal.Causality.isSheaf_op (C : Causality M) :
    TopCat.Presheaf.IsSheaf (X := TopCat.of M) (C.toPrecausality.functor C.openChronology).op :=
  (glues_iff_isSheaf_op _).1 C.glues

/-! ## 4. The category of the paper, whose morphisms are not asked continuous (DEC-12) -/

/-- A morphism of `𝐂`, as a structure. -/
def _root_.Causal.CObj.hom {A B : CObj.{u}} (f : A ⟶ B) : CObj.Hom A B := f

/-- A structure of morphism of `𝐂`, as a morphism. -/
def _root_.Causal.CObj.ofHom {A B : CObj.{u}} (f : CObj.Hom A B) : A ⟶ B := f

/-- A morphism of `𝐂` is determined by its map. -/
theorem _root_.Causal.CObj.hom_ext {A B : CObj.{u}} {f g : A ⟶ B}
    (h : ∀ x, (CObj.hom f).toFun x = (CObj.hom g).toFun x) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := funext h
  rfl

/-- Equal morphisms of `𝐂` have the same values. -/
theorem _root_.Causal.CObj.congr_toFun {A B : CObj.{u}} {f g : A ⟶ B} (h : f = g) (x : A.carrier) :
    (CObj.hom f).toFun x = (CObj.hom g).toFun x := h ▸ rfl

variable (P) in
/-- The functor `U ↦ (U, ≤_U, ≪_U)` with values in the paper's category `𝐂`. -/
def functorC (hP : P.OpenChronology) : Opens M ⥤ CObj.{u} where
  obj U := (P.obj hP U).toCObj
  map f := CObj.ofHom ⟨Set.inclusion f.le, fun h => P.le_mono f.le h, fun h => P.lt_mono f.le h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The same with the category `𝐂` of the paper**, whose morphisms are not asked to be continuous. -/
theorem glues_iff_isColimit_cObj (hP : P.OpenChronology) :
    P.Glues ↔ ∀ {ι : Type u} (O : ι → Opens M),
      Nonempty (IsColimit ((P.functorC hP).mapCocone (Pairwise.cocone O))) := by
  refine ⟨fun h ι O => ?_, fun h => glues_of_chains fun {ι} O x y => ?_⟩
  · -- the map given by a cocone
    have hag : ∀ (s : Cocone (Pairwise.diagram O ⋙ P.functorC hP)) {x : M} {i j : ι} (hi : x ∈ O i)
        (hj : x ∈ O j), (CObj.hom (s.ι.app (Pairwise.single i))).toFun ⟨x, hi⟩ =
          (CObj.hom (s.ι.app (Pairwise.single j))).toFun ⟨x, hj⟩ := fun s x i j hi hj =>
      CObj.congr_toFun ((s.w (Pairwise.Hom.left i j)).trans (s.w (Pairwise.Hom.right i j)).symm)
        (⟨x, hi, hj⟩ : (O i ⊓ O j : Opens M))
    let f : ∀ s : Cocone (Pairwise.diagram O ⋙ P.functorC hP), (⨆ i, O i : Opens M) → s.pt.carrier :=
      fun s x => (CObj.hom (s.ι.app (Pairwise.single (Opens.mem_iSup.1 x.2).choose))).toFun
        ⟨x.1, (Opens.mem_iSup.1 x.2).choose_spec⟩
    have hf : ∀ s (x : (⨆ i, O i : Opens M)) {i : ι} (hi : x.1 ∈ O i),
        f s x = (CObj.hom (s.ι.app (Pairwise.single i))).toFun ⟨x.1, hi⟩ := fun s x i hi => hag s _ hi
    have key := fun s => h.map_iSup O s.pt (f s) fun i a b => ⟨fun hab => by
      rw [hf s a (P.le_mem_left hab), hf s b (P.le_mem_right hab)]
      exact (CObj.hom (s.ι.app (Pairwise.single i))).map_le hab, fun hab => by
      rw [hf s a (P.lt_mem_left hab), hf s b (P.lt_mem_right hab)]
      exact (CObj.hom (s.ι.app (Pairwise.single i))).map_lt hab⟩
    exact ⟨{
      desc := fun s => CObj.ofHom ⟨f s, fun {x y} hxy => (key s x y).1 hxy,
        fun {x y} hxy => (key s x y).2 hxy⟩
      fac := fun s j => by
        rcases j with i | ⟨i, j⟩
        · exact CObj.hom_ext fun x => hf s (Set.inclusion (le_iSup O i) x) x.2
        · refine CObj.hom_ext fun x => (hf s _ x.2.1).trans ?_
          exact CObj.congr_toFun (s.w (Pairwise.Hom.left i j)) x
      uniq := fun s m hm => CObj.hom_ext fun x => by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
        refine Eq.trans ?_ (hf s x hi).symm
        exact CObj.congr_toFun (hm (Pairwise.single i)) (⟨x.1, hi⟩ : O i) }⟩
  · obtain ⟨hc⟩ := h O
    let s : Cocone (Pairwise.diagram O ⋙ P.functorC hP) :=
      { pt := P.chains hP O
        ι :=
          { app := fun j => match j with
              | .single i => CObj.ofHom ⟨Set.inclusion (le_iSup O i),
                  fun hab => TransGen.single ⟨i, hab⟩, fun hab => TransGen.single ⟨i, hab⟩⟩
              | .pair i j => CObj.ofHom ⟨Set.inclusion (inf_le_left.trans (le_iSup O i)),
                  fun hab => TransGen.single ⟨i, P.le_mono inf_le_left hab⟩,
                  fun hab => TransGen.single ⟨i, P.lt_mono inf_le_left hab⟩⟩
            naturality := by rintro (i | ⟨i, j⟩) (i' | ⟨i', j'⟩) (_ | _ | _ | _) <;> rfl } }
    have hid : ∀ z : (⨆ i, O i : Opens M), (CObj.hom (hc.desc s)).toFun z = z := fun z => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 z.2
      exact CObj.congr_toFun (hc.fac s (Pairwise.single i)) (⟨z.1, hi⟩ : O i)
    constructor
    · intro hxy
      have h1 := (CObj.hom (hc.desc s)).map_le (x := x) (y := y) hxy
      rw [hid, hid] at h1
      exact h1
    · intro hxy
      have h1 := (CObj.hom (hc.desc s)).map_lt (x := x) (y := y) hxy
      rw [hid, hid] at h1
      exact h1

end Precausality

end Causal
