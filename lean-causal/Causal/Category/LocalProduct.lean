import Causal.Category.LocalOpen

/-!
# The product of two causalities

Layer 1: no model. No paper label is certified. Lecture notes `lectures/ett`, chapter « The categorical view ». Everything is on the relations `≤_U`
alone.

* `Causality.prod C D`: the largest causality on `M × N` for which the two projections are causal; `causalMap_fst`, `causalMap_snd`, `below_prod`, `causalMap_prod_iff` (the universal property).
  `prod_eq_initial`: when the two spaces are in the same universe, it is the initial causality of the two projections.
* **`Causality.prod_le_prod_iff`**: on a product `U × V` of open sets, `(x, y) ≤_{U × V} (x', y')` iff `x ≤_U x'` and `y ≤_V y'`.
* **`Causality.forget_eq_prod_of_box`**: the product is the only causality with this formula. It is enough to have it for small products of open sets (`below_of_box`).

## Hypothesis checklist

| the brief | here |
|---|---|
| `U`, `V` open | ✓ carried, no other hypothesis |

## SCOPE (disclosed)

* A general open set `Ω` of `M × N` is not a product: there `≤_Ω` is given by the chains of relations in products `U × V ⊆ Ω` (`prod_le_iff_transGen`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Relation

universe u v z

namespace Causal

variable {M : Type u} {N : Type v} {P : Type z} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The open set `U × V`. -/
def boxOpens (U : Opens M) (V : Opens N) : Opens (M × N) := ⟨(U : Set M) ×ˢ (V : Set N), U.isOpen.prod V.isOpen⟩

namespace Causality

variable {C : Causality M} {D : Causality N}

/-- **The product of two causalities**: the largest one for which the two projections are causal. -/
def prod (C : Causality M) (D : Causality N) : Causality (M × N) :=
  sup fun E : {E : Causality (M × N) // CausalMap E C Prod.fst ∧ CausalMap E D Prod.snd} => E.1

theorem causalMap_fst : CausalMap (C.prod D) C (Prod.fst : M × N → M) := (causalMap_sup_iff continuous_fst).2 fun E => E.2.1

theorem causalMap_snd : CausalMap (C.prod D) D (Prod.snd : M × N → N) := (causalMap_sup_iff continuous_snd).2 fun E => E.2.2

theorem below_prod {E : Causality (M × N)} (h₁ : CausalMap E C Prod.fst) (h₂ : CausalMap E D Prod.snd) : E.Below (C.prod D) :=
  below_sup (fun E : {E : Causality (M × N) // CausalMap E C Prod.fst ∧ CausalMap E D Prod.snd} => E.1) ⟨E, h₁, h₂⟩

/-- **The universal property of the product.** -/
theorem causalMap_prod_iff {E : Causality P} {g : P → M × N} (hg : Continuous g) :
    CausalMap E (C.prod D) g ↔ CausalMap E C (fun p => (g p).1) ∧ CausalMap E D fun p => (g p).2 := by
  refine ⟨fun h => ⟨causalMap_fst.comp h, causalMap_snd.comp h⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  have h := below_prod (E := final (fun _ : Unit => g) (fun _ => hg) fun _ => E)
    ((causalMap_final_iff _ _ _ continuous_fst).2 fun _ => h₁) ((causalMap_final_iff _ _ _ continuous_snd).2 fun _ => h₂)
  exact (below_iff_causalMap_id.1 h).comp (causalMap_final (fun _ : Unit => g) (fun _ => hg) (fun _ => E) ())

/-- The product map of two causal maps is causal. -/
theorem _root_.Causal.CausalMap.prodMk {E : Causality P} {f : P → M} {g : P → N} (hf : CausalMap E C f) (hg : CausalMap E D g) :
    CausalMap E (C.prod D) fun p => (f p, g p) :=
  (causalMap_prod_iff (hf.continuous.prodMk hg.continuous)).2 ⟨hf, hg⟩

/-- **The product causality on a product of open sets**: `(x, y) ≤_{U × V} (x', y')` if and only if `x ≤_U x'` and `y ≤_V y'`. -/
theorem prod_le_prod_iff {U : Opens M} {V : Opens N} {x x' : M} {y y' : N} :
    (C.prod D).le (boxOpens U V) (x, y) (x', y') ↔ C.le U x x' ∧ D.le V y y' := by
  refine ⟨fun h => ⟨causalMap_fst.le_of_mapsTo (U := boxOpens U V) (fun _ hz => hz.1) h, causalMap_snd.le_of_mapsTo (U := boxOpens U V) (fun _ hz => hz.2) h⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  refine (C.prod D).le_trans (y := (x', y)) ?_ ?_
  · exact (CausalMap.id.prodMk (CausalMap.const C D y)).le_of_mapsTo (V := boxOpens U V) (fun z hz => ⟨hz, D.le_mem_left h₂⟩) h₁
  · exact ((CausalMap.const D C x').prodMk CausalMap.id).le_of_mapsTo (V := boxOpens U V) (fun z hz => ⟨C.le_mem_right h₁, hz⟩) h₂

/-- Two causalities on a product, compared on the products of open sets in an open set. -/
theorem below_of_box {E F : Causality (M × N)} (h : ∀ (U : Opens M) (V : Opens N) p q, E.le (boxOpens U V) p q → F.le (boxOpens U V) p q) : E.Below F := by
  intro Ω p q hpq
  refine E.map_le_of_local (D := F) (f := id) (fun p hp => ?_) hpq
  obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := isOpen_prod_iff.1 Ω.isOpen p.1 p.2 hp
  have hle : boxOpens ⟨U, hU⟩ ⟨V, hV⟩ ≤ Ω := hUV
  refine ⟨boxOpens ⟨U, hU⟩ ⟨V, hV⟩, ⟨hpU, hpV⟩, fun a b hab => F.le_mono hle (h _ _ _ _ (E.le_mono inf_le_right hab))⟩

/-- **The product is the only causality with this formula.** -/
theorem forget_eq_prod_of_box {E : Causality (M × N)} (h : ∀ (U : Opens M) (V : Opens N) (x x' : M) (y y' : N),
    E.le (boxOpens U V) (x, y) (x', y') ↔ C.le U x x' ∧ D.le V y y') : E.forget = C.prod D :=
  eq_of_below (not_forget_lt _) (fun _ _ _ => id) (below_of_box (E := E.forget) fun U V p q hpq => prod_le_prod_iff.2 ((h U V p.1 q.1 p.2 q.2).1 hpq))
    (below_of_box (F := E.forget) fun U V p q hpq => (h U V p.1 q.1 p.2 q.2).2 (prod_le_prod_iff.1 hpq))

/-- On any open set `Ω`, the relations of the product are the chains of relations in the products of open sets contained in `Ω`. -/
theorem prod_le_iff_transGen {Ω : Opens (M × N)} {p q : M × N} : (C.prod D).le Ω p q ↔
    TransGen (fun a b => ∃ (U : Opens M) (V : Opens N), boxOpens U V ≤ Ω ∧ C.le U a.1 b.1 ∧ D.le V a.2 b.2) p q := by
  constructor
  · refine (C.prod D).rel_of_local (fun _ _ _ => TransGen.trans) fun p hp => ?_
    obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := isOpen_prod_iff.1 Ω.isOpen p.1 p.2 hp
    refine ⟨boxOpens ⟨U, hU⟩ ⟨V, hV⟩, ⟨hpU, hpV⟩, fun a b hab => .single ⟨⟨U, hU⟩, ⟨V, hV⟩, hUV, ?_⟩⟩
    exact prod_le_prod_iff.1 ((C.prod D).le_mono inf_le_right hab)
  · intro h
    refine le_of_transGen_map (f := id) h ?_
    rintro a b ⟨U, V, hUV, h₁, h₂⟩
    exact (C.prod D).le_mono hUV (prod_le_prod_iff.2 ⟨h₁, h₂⟩)

section Bool

variable {N' : Type u} [TopologicalSpace N']

/-- The two projections, as a family indexed by `Bool` (`true` is the first one). -/
def projPieces (M N' : Type u) : ∀ b, M × N' → Gluing.Pieces M N' b
  | true => Prod.fst
  | false => Prod.snd

theorem continuous_projPieces : ∀ b, Continuous (projPieces M N' b)
  | true => continuous_fst
  | false => continuous_snd

/-- The product is the initial causality of the two projections. -/
theorem prod_eq_initial (C : Causality M) (D : Causality N') : C.prod D = initial (projPieces M N') (Gluing.piecesCausality C D) :=
  eq_of_below (fun _ _ _ => id) (not_initial_lt _ _)
    (below_initial _ _ fun b => match b with | true => causalMap_fst | false => causalMap_snd)
    (below_prod (causalMap_initial (projPieces M N') continuous_projPieces (Gluing.piecesCausality C D) true)
      (causalMap_initial (projPieces M N') continuous_projPieces (Gluing.piecesCausality C D) false))

end Bool

end Causality

end Causal
