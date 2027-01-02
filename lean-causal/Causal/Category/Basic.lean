import Causal.Generated
import Causal.Morphism
import Causal.OneRelation

/-!
# Causal maps, and the two universal causalities: final and initial

Layer 1: no model. No paper label is certified. Lecture notes `lectures/ett`, chapter « The categorical view ». Everything is on the relations `≤_U`
alone; the causalities which are constructed here have an empty `≪` (`Causal.OneRelation`).

* `CausalMap C D f`: `f` is continuous and, for every open `V`, `x ≤_{f⁻¹V} y` implies `f x ≤_V f y`. Identity, composition; it is local
  (`CausalMap.of_cover`).
* `C.Below D`: every relation of `C` is one of `D`.
* `Causality.final f hf C`: the smallest causality on `N` for which the continuous maps `f i : X i → N` are causal. `causalMap_final`, `final_below`,
  **`causalMap_final_iff`** (the universal property).
* `Causality.sup`: the least upper bound of a family, which is the final causality for the identities.
* `Causality.initial f hf C`: the largest causality on `M` for which the continuous maps `f i : M → X i` are causal. `causalMap_initial`,
  `below_initial`, **`causalMap_initial_iff`**.

* `Causality.LeLocallyClosed`: `≤` is locally closed, the definition of the notes (`def:locally-closed`).

## Hypothesis checklist

| the notes | here |
|---|---|
| causal map: continuous, `x ≤_{f⁻¹V} y` implies `f x ≤_V f y` | ✓ `CausalMap` |
| a family of spaces with causalities, and of continuous maps | ✓ any index type |
| the spaces are neither Hausdorff nor second countable | ✓ nothing is asked |

## SCOPE (disclosed)

* The maps are continuous and not asked to be open: the paper's morphisms (`StrongMorphism`) are open too.
* `initial` is a least upper bound, of all the causalities which fit, and is given by no formula.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Relation

universe u v w z

namespace Causal

variable {M : Type u} {N : Type v} {P : Type z} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

omit [TopologicalSpace M] in
/-- A chain of steps which `f` sends to relations of `V` is sent to a relation of `V`. -/
theorem le_of_transGen_map {D : Causality N} {V : Opens N} {f : M → N} {r : M → M → Prop} {x y : M} (h : TransGen r x y)
    (hr : ∀ a b, r a b → D.le V (f a) (f b)) : D.le V (f x) (f y) := by
  induction h with
  | single h => exact hr _ _ h
  | tail _ h ih => exact D.le_trans ih (hr _ _ h)

/-- **A causal map**: continuous, and for every open set `V` of the target, `x ≤_{f⁻¹V} y` implies `f x ≤_V f y`. -/
structure CausalMap (C : Causality M) (D : Causality N) (f : M → N) : Prop where
  continuous : Continuous f
  map_le : ∀ (V : Opens N) ⦃x y : M⦄, C.le (preimageOpens continuous V) x y → D.le V (f x) (f y)

namespace CausalMap

variable {C : Causality M} {D : Causality N} {E : Causality P} {f : M → N} {g : N → P}

protected theorem id : CausalMap C C id := ⟨continuous_id, fun _ _ _ h => h⟩

theorem comp (hg : CausalMap D E g) (hf : CausalMap C D f) : CausalMap C E (g ∘ f) :=
  ⟨hg.continuous.comp hf.continuous, fun V _ _ h => hg.map_le V (hf.map_le (preimageOpens hg.continuous V) h)⟩

/-- The relations of every open set which `f` sends into `V` go to relations of `V`. -/
theorem le_of_mapsTo (hf : CausalMap C D f) {V : Opens N} {U : Opens M} (hU : MapsTo f U V) {x y : M} (h : C.le U x y) : D.le V (f x) (f y) :=
  hf.map_le V (C.le_mono (show U ≤ preimageOpens hf.continuous V from hU) h)

/-- **Being a causal map is local**: it is enough that the open sets of a cover have their relations sent to relations. -/
theorem of_cover (hf : Continuous f) (S : Set (Opens M)) (hS : ∀ x, ∃ O ∈ S, x ∈ O)
    (h : ∀ O ∈ S, ∀ (V : Opens N) ⦃x y : M⦄, C.le (preimageOpens hf V ⊓ O) x y → D.le V (f x) (f y)) : CausalMap C D f :=
  ⟨hf, fun V x y hxy => le_of_transGen_map ((C.glues _ S (fun z _ => hS z) _ le_rfl x y).1 hxy) fun _ _ ⟨O, hO, h'⟩ => h O hO V h'⟩

end CausalMap

namespace Causality

/-- Every relation of `C` is one of `D`. -/
def Below (C D : Causality M) : Prop := ∀ (U : Opens M) ⦃x y : M⦄, C.le U x y → D.le U x y

theorem Below.refl (C : Causality M) : C.Below C := fun _ _ _ h => h

theorem Below.trans {C D E : Causality M} (h : C.Below D) (h' : D.Below E) : C.Below E := fun U _ _ hxy => h' U (h U hxy)

theorem below_iff_causalMap_id {C D : Causality M} : C.Below D ↔ CausalMap C D id :=
  ⟨fun h => ⟨continuous_id, fun V _ _ hxy => h V hxy⟩, fun h V _ _ hxy => h.map_le V hxy⟩

/-- **`≤` is locally closed**: each point has arbitrarily small open neighbourhoods `U` with `≤_U` closed in `U × U`. -/
def LeLocallyClosed (C : Causality M) : Prop :=
  ∀ p : M, ∀ N ∈ 𝓝 p, ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ IsClosed {z : U × U | C.le U z.1 z.2}

/-! ## The final causality -/

section Final

variable {ι : Type*} {X : ι → Type w} [∀ i, TopologicalSpace (X i)] (f : ∀ i, X i → N) (hf : ∀ i, Continuous (f i)) (C : ∀ i, Causality (X i))

/-- A step of the final causality in `V`: a point of `V` and itself, or the image by some `f i` of a relation of `(f i)⁻¹(V)`. -/
def FinalLink (V : Opens N) (a b : N) : Prop :=
  (a = b ∧ a ∈ V) ∨ ∃ (i : ι) (p q : X i), f i p = a ∧ f i q = b ∧ (C i).le (preimageOpens (hf i) V) p q

variable {f hf C}

theorem FinalLink.mem {V : Opens N} {a b : N} (h : FinalLink f hf C V a b) : a ∈ V ∧ b ∈ V := by
  rcases h with ⟨rfl, h⟩ | ⟨i, p, q, rfl, rfl, h⟩
  · exact ⟨h, h⟩
  · exact ⟨(C i).le_mem_left h, (C i).le_mem_right h⟩

theorem FinalLink.mono {V W : Opens N} (hVW : V ≤ W) {a b : N} (h : FinalLink f hf C V a b) : FinalLink f hf C W a b := by
  rcases h with ⟨rfl, h⟩ | ⟨i, p, q, hp, hq, h⟩
  · exact .inl ⟨rfl, hVW h⟩
  · exact .inr ⟨i, p, q, hp, hq, (C i).le_mono (fun _ hx => hVW hx) h⟩

variable (f hf C)

/-- **The final causality** of a family of continuous maps `f i : X i → N`: the chains of images of relations. -/
def final : Causality N where
  le V := TransGen (FinalLink f hf C V)
  lt _ _ _ := False
  le_mem_left h := by
    induction h with
    | single h => exact h.mem.1
    | tail _ _ ih => exact ih
  le_mem_right h := by
    cases h with
    | single h => exact h.mem.2
    | tail _ h => exact h.mem.2
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl h := .single (.inl ⟨rfl, h⟩)
  le_trans := TransGen.trans
  lt_trans h _ := h
  le_mono hVW _ _ h := h.mono fun _ _ => FinalLink.mono hVW
  lt_mono _ _ _ h := h
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues W S hS V hV x y := by
    refine ⟨fun h => GluingGeneric.transGen_flatten (fun a b hab => ?_) h, fun h => h.elim⟩
    rcases hab with ⟨rfl, ha⟩ | ⟨i, p, q, rfl, rfl, h⟩
    · obtain ⟨O, hO, haO⟩ := hS a (hV ha)
      exact .single ⟨O, hO, .single (.inl ⟨rfl, ha, haO⟩)⟩
    · have := ((C i).glues _ ((preimageOpens (hf i)) '' S) (fun z hz => by
        obtain ⟨O, hO, hz'⟩ := hS (f i z) (hV hz)
        exact ⟨_, ⟨O, hO, rfl⟩, hz'⟩) _ le_rfl p q).1 h
      refine TransGen.lift (f i) (fun a b hab => ?_) this
      obtain ⟨-, ⟨O, hO, rfl⟩, hab⟩ := hab
      exact ⟨O, hO, .single (.inr ⟨i, a, b, rfl, rfl, hab⟩)⟩

theorem final_le_iff {V : Opens N} {a b : N} : (final f hf C).le V a b ↔ TransGen (FinalLink f hf C V) a b := Iff.rfl

theorem causalMap_final (i : ι) : CausalMap (C i) (final f hf C) (f i) :=
  ⟨hf i, fun _ p q h => .single (.inr ⟨i, p, q, rfl, rfl, h⟩)⟩

/-- **The universal property of the final causality**: a map from it is causal if and only if its composites with the `f i` are. -/
theorem causalMap_final_iff {D : Causality P} {g : N → P} (hg : Continuous g) :
    CausalMap (final f hf C) D g ↔ ∀ i, CausalMap (C i) D (g ∘ f i) := by
  refine ⟨fun h i => h.comp (causalMap_final f hf C i), fun h => ⟨hg, fun V x y hxy => le_of_transGen_map hxy fun a b hab => ?_⟩⟩
  rcases hab with ⟨rfl, ha⟩ | ⟨i, p, q, rfl, rfl, hpq⟩
  · exact D.le_refl ha
  · exact (h i).map_le V hpq

/-- It is the smallest causality for which the `f i` are causal. -/
theorem final_below {D : Causality N} (h : ∀ i, CausalMap (C i) D (f i)) : (final f hf C).Below D :=
  below_iff_causalMap_id.2 ((causalMap_final_iff f hf C continuous_id).2 h)

end Final

/-! ## Least upper bounds, and the initial causality -/

section Initial

/-- **The least upper bound** of a family of causalities on `M`: the chains of their relations. -/
def sup {ι : Type*} (C : ι → Causality M) : Causality M := final (fun _ : ι => (id : M → M)) (fun _ => continuous_id) C

theorem below_sup {ι : Type*} (C : ι → Causality M) (i : ι) : (C i).Below (sup C) :=
  below_iff_causalMap_id.2 (causalMap_final _ _ C i)

theorem sup_below {ι : Type*} {C : ι → Causality M} {D : Causality M} (h : ∀ i, (C i).Below D) : (sup C).Below D :=
  final_below _ _ C fun i => below_iff_causalMap_id.1 (h i)

theorem causalMap_sup_iff {ι : Type*} {C : ι → Causality M} {D : Causality N} {g : M → N} (hg : Continuous g) :
    CausalMap (sup C) D g ↔ ∀ i, CausalMap (C i) D g := causalMap_final_iff _ _ C hg

variable {ι : Type*} {X : ι → Type w} [∀ i, TopologicalSpace (X i)] (f : ∀ i, M → X i) (hf : ∀ i, Continuous (f i)) (C : ∀ i, Causality (X i))

/-- **The initial causality** of a family of maps `f i : M → X i`: the least upper bound of all the causalities for which they are causal. -/
def initial : Causality M := sup fun D : {D : Causality M // ∀ i, CausalMap D (C i) (f i)} => D.1

include hf in
theorem causalMap_initial (i : ι) : CausalMap (initial f C) (C i) (f i) := (causalMap_sup_iff (hf i)).2 fun D => D.2 i

/-- It is the largest causality for which the `f i` are causal. -/
theorem below_initial {D : Causality M} (h : ∀ i, CausalMap D (C i) (f i)) : D.Below (initial f C) :=
  below_sup (fun D : {D : Causality M // ∀ i, CausalMap D (C i) (f i)} => D.1) ⟨D, h⟩

include hf in
/-- **The universal property of the initial causality**: a map to it is causal if and only if its composites with the `f i` are. -/
theorem causalMap_initial_iff {E : Causality P} {g : P → M} (hg : Continuous g) :
    CausalMap E (initial f C) g ↔ ∀ i, CausalMap E (C i) (f i ∘ g) := by
  refine ⟨fun h i => (causalMap_initial f hf C i).comp h, fun h => ?_⟩
  have h1 : CausalMap E (final (fun _ : Unit => g) (fun _ => hg) fun _ => E) g := causalMap_final (fun _ : Unit => g) (fun _ => hg) (fun _ => E) ()
  have h2 := below_initial f C (D := final (fun _ : Unit => g) (fun _ => hg) fun _ => E) fun i =>
    (causalMap_final_iff _ _ _ (hf i)).2 fun _ => h i
  exact (below_iff_causalMap_id.1 h2).comp h1

end Initial

end Causality

end Causal
