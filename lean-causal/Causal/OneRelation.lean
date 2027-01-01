import Causal.ArcConnected
import Causal.Margin
import Mathlib.CategoryTheory.Category.Pairwise
import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections

/-!
# One relation: forgetting `≪`, and the cosheaf of ordered spaces

Layer 1: no model. No paper label is certified. Part I of the lecture notes `lectures/ett` is rebuilt on the relations `≤_U` alone. The library has
one structure, `Causality`, with two relations. This module says how the theory with one relation is a part of it, and gives the statement
« a causality is a cosheaf » (`prop:cosheaf`) in the category of the pairs `(X, ≤)`.

## What is proved

* `Causality.forget C`: the causality with the same `≤_U`, and an empty `≪`. The futures and the pasts, tarentin, causally open, the classical case,
  `≺`, causal, globally hyperbolic, strongly causal, causally compact, and the causal curves are the same (`forget_*`).
  `forget_causallyArcConnected_iff`: the part on `≤` of causal arc-connectedness.
* `Causality.eq_of_le_eq`: two causalities with an empty `≪` and the same `≤` are equal. `forget_eq_forget_iff`.
* `OrderFamily M`: a family `(≤_U)` of preorders, one on each open set `U` of `M`, which grow with `U`. `OrderFamily.Glues`: the gluing axiom.
  `OrderFamily.toCausality`, `OrderFamily.exists_causality_iff`: a family is the `≤` of a causality if and only if it glues;
  `OrderFamily.equivCausality`: the families which glue are the causalities with an empty `≪`.
* `OTop`: the category of the topological spaces with a preorder, and of the continuous maps `f` such that `x ≤ y` implies `f(x) ≤ f(y)`.
  `OrderFamily.functor`: `U ↦ (U, ≤_U)`.
* **`OrderFamily.glues_iff_isColimit`**: the family glues if and only if, for every family `(O_i)` of open sets, with union `U`, `(U, ≤_U)` is the
  colimit of the `(O_i, ≤_{O_i})` and the `(O_i ∩ O_j, ≤_{O_i ∩ O_j})`.
* `OrderFamily.glues_iff_morphismsGlue`: the elementary form. `OrderFamily.glues_iff_isSheaf_op`: the same in mathlib's word for sheaves.

## Hypothesis checklist

| the notes | here |
|---|---|
| order and monotonicity | ✓ `OrderFamily` |
| gluing, for every open set and every cover of it | ✓ `OrderFamily.Glues` |
| for every family `(O_i)` of open sets | ✓ indexed in the universe of `M`; `Glues.isColimit` is for all universes |

## SCOPE (disclosed)

* The statement with two relations is `Precausality.exists_causality_iff_isColimit` (`Causal.Sheaf.Cosheaf`). The proofs here are the same ones, for
  one relation.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology CategoryTheory CategoryTheory.Limits Relation

universe u v

namespace Causal

/-! ## 1. Forgetting `≪` -/

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C D : Causality M} {U : Opens M} {x y : M} {A : Set M}

/-- **The causality with the same `≤` and an empty `≪`.** -/
def forget (C : Causality M) : Causality M where
  le := C.le
  lt _ _ _ := False
  le_mem_left := C.le_mem_left
  le_mem_right := C.le_mem_right
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl := C.le_refl
  le_trans := C.le_trans
  lt_trans h _ := h
  le_mono := C.le_mono
  lt_mono _ _ _ h := h
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues W S hS V hV x y := ⟨(C.glues W S hS V hV x y).1, fun h => h.elim⟩

@[simp] theorem forget_le : C.forget.le = C.le := rfl

@[simp] theorem forget_lt : ¬ C.forget.lt U x y := id

@[simp] theorem forget_forget : C.forget.forget = C.forget := rfl

theorem forget_dual : C.dual.forget = C.forget.dual := rfl

@[simp] theorem forget_Jplus : C.forget.Jplus U A = C.Jplus U A := rfl

@[simp] theorem forget_Jminus : C.forget.Jminus U A = C.Jminus U A := rfl

theorem forget_tarentin : C.forget.Tarentin ↔ C.Tarentin := Iff.rfl

theorem forget_causallyOpen : C.forget.CausallyOpen ↔ C.CausallyOpen := Iff.rfl

theorem forget_interiorNeighbours : C.forget.InteriorNeighbours ↔ C.InteriorNeighbours := Iff.rfl

theorem forget_margin : C.forget.Margin U x y ↔ C.Margin U x y := Iff.rfl

theorem forget_isCausal : C.forget.IsCausal ↔ C.IsCausal := Iff.rfl

theorem forget_globallyHyperbolic : C.forget.GloballyHyperbolic ↔ C.GloballyHyperbolic := Iff.rfl

theorem forget_causallyCompact : C.forget.CausallyCompact ↔ C.CausallyCompact := Iff.rfl

theorem forget_stronglyCausal : C.forget.StronglyCausal ↔ C.StronglyCausal := Iff.rfl

/-- The relation `≤` is closed for one if and only if it is for the other, on every open set. -/
theorem forget_isClosed_le (U : Opens M) :
    IsClosed {z : U × U | C.forget.le U z.1 z.2} ↔ IsClosed {z : U × U | C.le U z.1 z.2} := Iff.rfl

/-- The causal curves are the same. -/
theorem forget_causalCurveOn {c : ℝ → M} {a b : ℝ} : C.forget.CausalCurveOn U c a b ↔ C.CausalCurveOn U c a b := Iff.rfl

/-- **Causal arc-connectedness without `≪`** is the part on `≤`: a relation `p ≤_U q` is given by a causal curve of `U`. -/
theorem forget_causallyArcConnected_iff : C.forget.CausallyArcConnected ↔
    ∀ (U : Opens M) (p q : M), C.le U p q ↔ ∃ c : ℝ → M, C.CausalCurveOn U c 0 1 ∧ c 0 = p ∧ c 1 = q := by
  refine ⟨fun h U p q => (h U le_top p q).1, fun h U _ p q => ⟨h U p q, fun h => h.elim, ?_⟩⟩
  rintro ⟨c, hc, rfl, rfl⟩
  exact hc.lt_of_lt le_rfl zero_lt_one le_rfl

theorem CausallyArcConnected.forget (h : C.CausallyArcConnected) : C.forget.CausallyArcConnected :=
  forget_causallyArcConnected_iff.2 fun U p q => (h U le_top p q).1

/-- **Two causalities with an empty `≪` and the same `≤` are equal.** -/
theorem eq_of_le_eq (hC : ∀ U x y, ¬ C.lt U x y) (hD : ∀ U x y, ¬ D.lt U x y) (h : ∀ U x y, C.le U x y ↔ D.le U x y) : C = D := by
  refine Causality.ext (funext₃ fun U x y => propext (h U x y)) (funext₃ fun U x y => propext ?_)
  exact iff_of_false (hC U x y) (hD U x y)

theorem forget_eq_forget_iff : C.forget = D.forget ↔ ∀ U x y, C.le U x y ↔ D.le U x y :=
  ⟨fun h U x y => iff_of_eq (congrFun₃ (congrArg (fun C : Causality M => C.le) h) U x y),
    fun h => eq_of_le_eq (fun _ _ _ => id) (fun _ _ _ => id) h⟩

theorem forget_eq_self_iff : C.forget = C ↔ ∀ U x y, ¬ C.lt U x y :=
  ⟨fun h U x y hxy => by rw [← h] at hxy; exact hxy, fun h => eq_of_le_eq (fun _ _ _ => id) h fun _ _ _ => Iff.rfl⟩

end Causality

/-! ## 2. Families of preorders -/

/-- **A family `(≤_U)` of relations with the axioms of order and of monotonicity**: a preorder `≤_U` on each open set `U` of `M`, which grows with
`U`. -/
@[ext] structure OrderFamily (M : Type u) [TopologicalSpace M] where
  /-- `x ≤_U y`. -/
  le : Opens M → M → M → Prop
  le_mem_left : ∀ {U : Opens M} {x y : M}, le U x y → x ∈ U
  le_mem_right : ∀ {U : Opens M} {x y : M}, le U x y → y ∈ U
  le_refl : ∀ {U : Opens M} {x : M}, x ∈ U → le U x x
  le_trans : ∀ {U : Opens M} {x y z : M}, le U x y → le U y z → le U x z
  le_mono : ∀ {U V : Opens M}, V ≤ U → ∀ {x y : M}, le V x y → le U x y

/-- **The spaces with a preorder**: the pairs `(X, ≤)`. -/
structure OTop where
  /-- The space. -/
  carrier : Type u
  [top : TopologicalSpace carrier]
  /-- The relation. -/
  le : carrier → carrier → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z

attribute [instance] OTop.top

/-- A morphism: a continuous map which preserves `≤`. -/
structure OTop.Hom (A B : OTop.{u}) where
  /-- The map. -/
  toFun : A.carrier → B.carrier
  map_le : ∀ {x y}, A.le x y → B.le (toFun x) (toFun y)
  continuous : Continuous toFun

@[ext] theorem OTop.Hom.ext' {A B : OTop.{u}} {f g : OTop.Hom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := funext h
  rfl

instance : Category OTop.{u} where
  Hom := OTop.Hom
  id _ := ⟨id, id, continuous_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun h => g.map_le (f.map_le h), g.continuous.comp f.continuous⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace OTop

variable {A B : OTop.{u}}

/-- A morphism, as a structure. -/
def hom (f : A ⟶ B) : OTop.Hom A B := f

/-- A structure of morphism, as a morphism. -/
def ofHom (f : OTop.Hom A B) : A ⟶ B := f

theorem hom_ext {f g : A ⟶ B} (h : ∀ x, (hom f).toFun x = (hom g).toFun x) : f = g := Hom.ext' h

theorem congr_toFun {f g : A ⟶ B} (h : f = g) (x : A.carrier) : (hom f).toFun x = (hom g).toFun x := h ▸ rfl

end OTop

namespace OrderFamily

variable {M : Type u} [TopologicalSpace M] {P : OrderFamily M}

variable (P) in
/-- **The gluing axiom**: for every open set `U` and every cover of `U` by open sets, a relation `x ≤_U y` is a chain of relations of the
`U ∩ O`, `O` in the cover. -/
def Glues : Prop := ∀ (U : Opens M) (S : Set (Opens M)), (∀ x ∈ U, ∃ O ∈ S, x ∈ O) → ∀ x y : M,
  P.le U x y → TransGen (fun a b => ∃ O ∈ S, P.le (U ⊓ O) a b) x y

/-- The relations `≤_U` of a causality. -/
def ofCausality (C : Causality M) : OrderFamily M := ⟨C.le, C.le_mem_left, C.le_mem_right, C.le_refl, C.le_trans, C.le_mono⟩

theorem ofCausality_glues (C : Causality M) : (ofCausality C).Glues := fun U S hS x y => (C.glues U S hS U le_rfl x y).1

/-- **A family which glues is the `≤` of a causality**, with an empty `≪`. -/
def toCausality (h : P.Glues) : Causality M where
  le := P.le
  lt _ _ _ := False
  le_mem_left := P.le_mem_left
  le_mem_right := P.le_mem_right
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl := P.le_refl
  le_trans := P.le_trans
  lt_trans h _ := h
  le_mono := P.le_mono
  lt_mono _ _ _ h := h
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues _ S hS V hV x y := ⟨h V S (fun z hz => hS z (hV hz)) x y, fun h => h.elim⟩

@[simp] theorem toCausality_le (h : P.Glues) : (toCausality h).le = P.le := rfl

/-- **A family is the `≤` of a causality if and only if it glues.** -/
theorem exists_causality_iff : (∃ C : Causality M, ofCausality C = P) ↔ P.Glues :=
  ⟨fun ⟨C, hC⟩ => hC ▸ ofCausality_glues C, fun h => ⟨toCausality h, rfl⟩⟩

/-- **The families which glue are the causalities with an empty `≪`.** -/
def equivCausality : {P : OrderFamily M // P.Glues} ≃ {C : Causality M // ∀ U x y, ¬ C.lt U x y} where
  toFun P := ⟨toCausality P.2, fun _ _ _ => id⟩
  invFun C := ⟨ofCausality C.1, ofCausality_glues C.1⟩
  left_inv _ := rfl
  right_inv C := Subtype.ext (Causality.eq_of_le_eq (fun _ _ _ => id) C.2 fun _ _ _ => Iff.rfl)

/-! ## 3. The elementary form -/

variable (P) in
/-- The object `(U, ≤_U)`. -/
def obj (U : Opens M) : OTop.{u} where
  carrier := U
  le x y := P.le U x y
  le_refl x := P.le_refl x.2
  le_trans h h' := P.le_trans h h'

variable (P) in
/-- **The functor `U ↦ (U, ≤_U)`**, with the inclusions. -/
def functor : Opens M ⥤ OTop.{u} where
  obj := P.obj
  map f := OTop.ofHom ⟨Set.inclusion f.le, fun h => P.le_mono f.le h, continuous_inclusion f.le⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (P) in
/-- **The elementary form**: for each family `O` with union `U`, a continuous map from `U` to a space with a preorder is a morphism as soon as its
restrictions to the `O i` are. -/
def MorphismsGlue : Prop := ∀ {ι : Type u} (O : ι → Opens M) (X : OTop.{u}) (f : (⨆ i, O i : Opens M) → X.carrier), Continuous f →
  (∀ i (x y : (⨆ i, O i : Opens M)), P.le (O i) x y → X.le (f x) (f y)) →
    ∀ x y : (⨆ i, O i : Opens M), P.le (⨆ i, O i) x y → X.le (f x) (f y)

/-- Gluing gives the elementary form. The continuity of `f` is not used. -/
theorem Glues.map_iSup (h : P.Glues) {ι : Type v} (O : ι → Opens M) (X : OTop.{u}) (f : (⨆ i, O i : Opens M) → X.carrier)
    (hf : ∀ i (x y : (⨆ i, O i : Opens M)), P.le (O i) x y → X.le (f x) (f y)) (x y : (⨆ i, O i : Opens M))
    (hxy : P.le (⨆ i, O i) x y) : X.le (f x) (f y) := by
  obtain ⟨x, hx⟩ := x
  have h' := h (⨆ i, O i) (range O) (fun z hz => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hz; exact ⟨O i, ⟨i, rfl⟩, hi⟩) x y hxy
  have h'' : TransGen (fun a b => ∃ i, P.le (O i) a b) x y := h'.mono (by
    rintro a b ⟨_, ⟨i, rfl⟩, hab⟩; exact ⟨i, P.le_mono inf_le_right hab⟩)
  have key : ∀ b, TransGen (fun a b => ∃ i, P.le (O i) a b) x b → ∀ hb : b ∈ ⨆ i, O i, X.le (f ⟨x, hx⟩) (f ⟨b, hb⟩) := by
    intro b hxb
    induction hxb with
    | single hs => obtain ⟨i, hs⟩ := hs; exact fun hb => hf i ⟨x, hx⟩ ⟨_, hb⟩ hs
    | tail _ hs ih =>
      obtain ⟨i, hs⟩ := hs
      exact fun hb => X.le_trans (ih (Opens.mem_iSup.2 ⟨i, P.le_mem_left hs⟩))
        (hf i ⟨_, Opens.mem_iSup.2 ⟨i, P.le_mem_left hs⟩⟩ ⟨_, hb⟩ hs)
  exact key y h'' y.2

variable (P) in
/-- The union `U` of the `O i`, with the chains of relations of the `O i`. -/
def chains {ι : Type v} (O : ι → Opens M) : OTop.{u} where
  carrier := (⨆ i, O i : Opens M)
  le := TransGen fun a b => ∃ i, P.le (O i) a b
  le_refl x := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
    exact .single ⟨i, P.le_refl hi⟩
  le_trans h h' := h.trans h'

/-- If the identity of each union `U` is a morphism to `U` with the chains, the family glues. If the union only contains `U`, we replace `O` by
`U ∩ O`. -/
theorem glues_of_chains (h : ∀ {ι : Type u} (O : ι → Opens M) (x y : (⨆ i, O i : Opens M)),
    P.le (⨆ i, O i) x y → TransGen (fun a b : (⨆ i, O i : Opens M) => ∃ i, P.le (O i) a b) x y) : P.Glues := by
  intro U S hS x y hxy
  let O : S → Opens M := fun s => U ⊓ s.1
  have hU : U = ⨆ s, O s := by
    refine le_antisymm (fun z hz => ?_) (iSup_le fun _ => inf_le_left)
    obtain ⟨s, hs, hzs⟩ := hS z hz
    exact Opens.mem_iSup.2 ⟨⟨s, hs⟩, hz, hzs⟩
  have hxy' : P.le (⨆ s, O s) x y := hU ▸ hxy
  exact TransGen.lift Subtype.val (fun a b ⟨s, hs⟩ => ⟨s.1, s.2, hs⟩) (h O ⟨x, P.le_mem_left hxy'⟩ ⟨y, P.le_mem_right hxy'⟩ hxy')

/-- **The elementary form is the gluing axiom.** -/
theorem glues_iff_morphismsGlue : P.Glues ↔ P.MorphismsGlue :=
  ⟨fun h _ O X f _ hf => h.map_iSup O X f hf,
    fun h => glues_of_chains fun O x y => h O (P.chains O) id continuous_id (fun i _ _ hab => .single ⟨i, hab⟩) x y⟩

/-! ## 4. The colimit -/

section Colimit

variable {ι : Type v} (O : ι → Opens M)

/-- The maps of a cocone agree on the intersections. -/
theorem cocone_agree (s : Cocone (Pairwise.diagram O ⋙ P.functor)) {x : M} {i j : ι} (hi : x ∈ O i) (hj : x ∈ O j) :
    (OTop.hom (s.ι.app (Pairwise.single i))).toFun ⟨x, hi⟩ = (OTop.hom (s.ι.app (Pairwise.single j))).toFun ⟨x, hj⟩ :=
  OTop.congr_toFun ((s.w (Pairwise.Hom.left i j)).trans (s.w (Pairwise.Hom.right i j)).symm) (⟨x, hi, hj⟩ : (O i ⊓ O j : Opens M))

/-- The map given by a cocone on the union of the `O i`. -/
noncomputable def coconeMap (s : Cocone (Pairwise.diagram O ⋙ P.functor)) (x : (⨆ i, O i : Opens M)) : s.pt.carrier :=
  (OTop.hom (s.ι.app (Pairwise.single (Opens.mem_iSup.1 x.2).choose))).toFun ⟨x.1, (Opens.mem_iSup.1 x.2).choose_spec⟩

/-- On `O i` it is the map of the cocone. -/
theorem coconeMap_eq (s : Cocone (Pairwise.diagram O ⋙ P.functor)) (x : (⨆ i, O i : Opens M)) {i : ι} (hi : x.1 ∈ O i) :
    coconeMap O s x = (OTop.hom (s.ι.app (Pairwise.single i))).toFun ⟨x.1, hi⟩ := cocone_agree O s _ hi

theorem continuous_coconeMap (s : Cocone (Pairwise.diagram O ⋙ P.functor)) : Continuous (coconeMap O s) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
  refine ((Opens.isOpenEmbedding_of_le (le_iSup O i)).continuousAt_iff (x := ⟨x.1, hi⟩)).1 ?_
  have e : coconeMap O s ∘ Set.inclusion (le_iSup O i) = (OTop.hom (s.ι.app (Pairwise.single i))).toFun :=
    funext fun z => coconeMap_eq O s _ z.2
  rw [e]
  exact (OTop.hom (s.ι.app (Pairwise.single i))).continuous.continuousAt

/-- **Gluing gives the colimit.** -/
noncomputable def Glues.isColimit (h : P.Glues) : IsColimit (P.functor.mapCocone (Pairwise.cocone O)) :=
  have key : ∀ (s : Cocone (Pairwise.diagram O ⋙ P.functor)) (x y : (⨆ i, O i : Opens M)),
      P.le (⨆ i, O i) x y → s.pt.le (coconeMap O s x) (coconeMap O s y) := fun s =>
    h.map_iSup O s.pt (coconeMap O s) fun i a b hab => by
      rw [coconeMap_eq O s a (P.le_mem_left hab), coconeMap_eq O s b (P.le_mem_right hab)]
      exact (OTop.hom (s.ι.app (Pairwise.single i))).map_le hab
  { desc := fun s => OTop.ofHom ⟨coconeMap O s, fun {x y} hxy => key s x y hxy, continuous_coconeMap O s⟩
    fac := fun s j => by
      rcases j with i | ⟨i, j⟩
      · exact OTop.hom_ext fun x => coconeMap_eq O s (Set.inclusion (le_iSup O i) x) x.2
      · refine OTop.hom_ext fun x => (coconeMap_eq O s _ x.2.1).trans ?_
        exact OTop.congr_toFun (s.w (Pairwise.Hom.left i j)) x
    uniq := fun s m hm => OTop.hom_ext fun x => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
      refine Eq.trans ?_ (coconeMap_eq O s x hi).symm
      exact OTop.congr_toFun (hm (Pairwise.single i)) (⟨x.1, hi⟩ : O i) }

end Colimit

/-- **A causality with one relation is a cosheaf of ordered spaces.** A family `(≤_U)` with the axioms of order and of monotonicity glues if and only
if, for every family `O` of open sets, with union `U`, `(U, ≤_U)` is the colimit of the objects given by the `O i` and the `O i ∩ O j`, with
the inclusions. -/
theorem glues_iff_isColimit : P.Glues ↔ ∀ {ι : Type u} (O : ι → Opens M),
    Nonempty (IsColimit (P.functor.mapCocone (Pairwise.cocone O))) := by
  refine ⟨fun h ι O => ⟨h.isColimit O⟩, fun h => glues_of_chains fun {ι} O x y hxy => ?_⟩
  obtain ⟨hc⟩ := h O
  let s : Cocone (Pairwise.diagram O ⋙ P.functor) :=
    { pt := P.chains O
      ι :=
        { app := fun j => match j with
            | .single i => OTop.ofHom ⟨Set.inclusion (le_iSup O i), fun hab => .single ⟨i, hab⟩, continuous_inclusion (le_iSup O i)⟩
            | .pair i j => OTop.ofHom ⟨Set.inclusion (inf_le_left.trans (le_iSup O i)),
                fun hab => .single ⟨i, P.le_mono inf_le_left hab⟩, continuous_inclusion (inf_le_left.trans (le_iSup O i))⟩
          naturality := by rintro (i | ⟨i, j⟩) (i' | ⟨i', j'⟩) (_ | _ | _ | _) <;> rfl } }
  have hid : ∀ z : (⨆ i, O i : Opens M), (OTop.hom (hc.desc s)).toFun z = z := fun z => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 z.2
    exact OTop.congr_toFun (hc.fac s (Pairwise.single i)) (⟨z.1, hi⟩ : O i)
  have h1 := (OTop.hom (hc.desc s)).map_le (x := x) (y := y) hxy
  rw [hid, hid] at h1
  exact h1

/-- **The proposition of the notes, with one relation**: a family is the `≤` of a causality if and only if every `(U, ≤_U)` is this colimit. -/
theorem exists_causality_iff_isColimit : (∃ C : Causality M, ofCausality C = P) ↔ ∀ {ι : Type u} (O : ι → Opens M),
    Nonempty (IsColimit (P.functor.mapCocone (Pairwise.cocone O))) := exists_causality_iff.trans glues_iff_isColimit

/-- **The same in mathlib's word for sheaves**: the family glues if and only if `U ↦ (U, ≤_U)`, as a presheaf with values in the opposite category,
is a sheaf. -/
theorem glues_iff_isSheaf_op : P.Glues ↔ TopCat.Presheaf.IsSheaf (X := TopCat.of M) P.functor.op := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections, glues_iff_isColimit]
  refine forall_congr' fun ι => forall_congr' fun O => ⟨fun ⟨h⟩ => ?_, fun ⟨h⟩ => ?_⟩
  · exact ⟨h.op.ofIsoLimit (Functor.mapCoconeOp P.functor (Pairwise.cocone O))⟩
  · exact ⟨isColimitOfOp (h.ofIsoLimit (Functor.mapCoconeOp P.functor (Pairwise.cocone O)).symm)⟩

/-- The relations `≤` of a causality are a cosheaf of ordered spaces. -/
theorem _root_.Causal.Causality.isSheaf_op_le (C : Causality M) :
    TopCat.Presheaf.IsSheaf (X := TopCat.of M) (ofCausality C).functor.op := glues_iff_isSheaf_op.1 (ofCausality_glues C)

end OrderFamily

end Causal
