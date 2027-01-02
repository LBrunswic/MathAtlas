import Causal.Category.Local
import Causal.LocalOfOpens
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Initial and final causalities on an open set; the complete lattice of the causalities

Layer 1: no model. No paper label is certified. Lecture notes `lectures/ett`, chapter « The categorical view ». Everything is on the relations `≤_U`
alone; the causalities which are constructed here have an empty `≪`, and `C.forget` is `C` without its `≪`.

* `Causality.extendByEq D`: for `D` on the open set `W`, the causality on `M` with `x ≤_U y` iff `x = y ∈ U` or `x ≤^D_{U ∩ W} y` (`extendByEq_le_iff`). It induces `D`
  on `W` (`onOpen_extendByEq`), it is below every causality which induces on `W` one above `D` (`extendByEq_below`), and it is the final causality of the inclusion
  (`extendByEq_forget_eq_final`).
* **`Causality.onOpen_initial`**, **`Causality.onOpen_final`**: the initial and the final causality commute with the restriction to an open set.
* `Causality.inf`, with `inf_below`, `below_inf`: the greatest lower bound of a family. `onOpen_sup`, `onOpen_inf`.
* `Causality.bot`: `x ≤_U y` iff `x = y`. `Causality.top`: the largest one. **`Causality.top_le_iff`**: if `M` is locally connected, `x ≤_U y` iff `y` is in the connected component of `x` in `U`.
* **`OrderCausality M`**, the causalities with an empty `≪`, is a complete lattice (mathlib's `CompleteLattice`), with `OrderCausality.coe_iSup`, `coe_iInf`, `bot_le_iff`, `top_le_iff`.

## Hypothesis checklist

| the brief | here |
|---|---|
| `W` open | ✓ carried. The restriction is `GluedCausality.onOpen` |
| restriction preserves `sup` and `inf` | ✓ for every family; `onOpen_bot`, `onOpen_top` |
| `⊤` with `M` locally connected | ✓ carried |

## SCOPE (disclosed)

* The equalities which are stated are equalities of causalities, both sides having an empty `≪`.
* `inf` is not the intersection of the relations, which does not glue in general: `Causal.Category.ExamplesCircle`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Relation

universe u v w z

namespace Causal

variable {M : Type u} {N : Type v} {P : Type z} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-! ## 1. The induced causality -/

theorem preimageOpens_val_imageOpens {W : Opens M} (V : Opens W) : preimageOpens (continuous_subtype_val (p := (· ∈ W))) (imageOpens V) = V := by
  ext z; exact val_mem_imageOpens

theorem imageOpens_preimageOpens_val_le {W : Opens M} (U : Opens M) : imageOpens (preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) ≤ U := by
  rintro _ ⟨z, hz, rfl⟩; exact hz

/-- The inclusion of an open set is causal. -/
theorem causalMap_val (C : Causality M) (W : Opens M) : CausalMap (GluedCausality.onOpen C W) C (Subtype.val : W → M) :=
  (GluedCausality.onOpen_localIsomorphism C W).localIsoLe.causalMap

/-- **Causal maps are local, in the form of a sheaf**: a map whose restrictions to the open sets of a cover are causal, for the induced causalities, is causal. -/
theorem CausalMap.of_opens {C : Causality M} {D : Causality N} {ι : Type*} (O : ι → Opens M) (hO : ∀ x, ∃ i, x ∈ O i) {f : M → N}
    (h : ∀ i, CausalMap (GluedCausality.onOpen C (O i)) D (fun x : O i => f x)) : CausalMap C D f := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨i, hi⟩ := hO x
    exact ((O i).isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hi⟩)).1 (h i).continuous.continuousAt
  refine CausalMap.of_cover hf (range O) (fun x => let ⟨i, hi⟩ := hO x; ⟨O i, ⟨i, rfl⟩, hi⟩) ?_
  rintro _ ⟨i, rfl⟩ V x y hxy
  have hle : preimageOpens hf V ⊓ O i ≤ imageOpens (preimageOpens (h i).continuous V) := fun z hz =>
    (val_mem_imageOpens (x := ⟨z, hz.2⟩)).2 hz.1
  exact (h i).map_le V (x := ⟨x, (C.le_mem_left hxy).2⟩) (y := ⟨y, (C.le_mem_right hxy).2⟩) (C.le_mono hle hxy)

/-- A causal map restricts to open sets. -/
theorem CausalMap.restrict {C : Causality M} {D : Causality N} {f : M → N} (hf : CausalMap C D f) (W : Opens N) :
    CausalMap (GluedCausality.onOpen C (preimageOpens hf.continuous W)) (GluedCausality.onOpen D W) fun p : preimageOpens hf.continuous W => (⟨f p, p.2⟩ : W) :=
  ((GluedCausality.onOpen_localIsomorphism D W).localIsoLe.causalMap_iff
    ((hf.continuous.comp continuous_subtype_val).subtype_mk _)).2 (hf.comp (causalMap_val C _))

namespace Causality

/-- The restriction to an open set is non-decreasing. -/
theorem Below.onOpen {C D : Causality M} (h : C.Below D) (W : Opens M) : (GluedCausality.onOpen C W).Below (GluedCausality.onOpen D W) :=
  fun V _ _ hxy => h (imageOpens V) hxy

/-- The causalities induced on `W` are compared on the open subsets of `W`. -/
theorem onOpen_below_onOpen_iff {C D : Causality M} {W : Opens M} :
    (GluedCausality.onOpen C W).Below (GluedCausality.onOpen D W) ↔ ∀ U ≤ W, ∀ x y, C.le U x y → D.le U x y := by
  refine ⟨fun h U hU x y hxy => ?_, fun h V x y hxy => h _ (imageOpens_le V) _ _ hxy⟩
  have h1 := h (GluingGeneric.traceOpens W U) (x := ⟨x, hU (C.le_mem_left hxy)⟩) (y := ⟨y, hU (C.le_mem_right hxy)⟩)
  rw [GluedCausality.onOpen_le_iff, GluedCausality.onOpen_le_iff, GluingGeneric.imageOpens_traceOpens hU] at h1
  exact h1 hxy

/-- **The extension by equality** of a causality `D` on the open set `W`. -/
def extendByEq {W : Opens M} (D : Causality W) : Causality M := (LocalCausality.ofOpens D).extend

variable {W : Opens M}

/-- `x ≤_U y` iff `x = y ∈ U`, or `x`, `y` are in `W` and `x ≤^D_{U ∩ W} y`. -/
theorem extendByEq_le_iff (D : Causality W) {U : Opens M} {x y : M} : (extendByEq D).le U x y ↔
    (x = y ∧ x ∈ U) ∨ ∃ (hx : x ∈ W) (hy : y ∈ W), D.le (preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) ⟨x, hx⟩ ⟨y, hy⟩ := by
  have : preimageOpens (continuous_subtype_val (p := (· ∈ W))) (U ⊓ W) = preimageOpens (continuous_subtype_val (p := (· ∈ W))) U := by
    ext z; exact ⟨fun h => h.1, fun h => ⟨h, z.2⟩⟩
  change (x = y ∧ x ∈ U) ∨ (∃ (hx : x ∈ W) (hy : y ∈ W), D.le (preimageOpens _ (U ⊓ W)) ⟨x, hx⟩ ⟨y, hy⟩) ↔ _
  rw [this]

/-- It induces `D` on `W`. -/
theorem onOpen_extendByEq (D : Causality W) : (GluedCausality.onOpen (extendByEq D) W) = D := by
  have hD := LocalCausality.ofOpens_toSubtype D
  refine Causality.ext (funext₃ fun V x y => propext ?_) (funext₃ fun V x y => propext ?_)
  · rw [GluedCausality.onOpen_le_iff, extendByEq_le_iff, preimageOpens_val_imageOpens]
    refine ⟨?_, fun h => .inr ⟨x.2, y.2, h⟩⟩
    rintro (⟨e, hx⟩ | ⟨_, _, h⟩)
    · obtain rfl := Subtype.ext e
      exact D.le_refl (val_mem_imageOpens.1 hx)
    · exact h
  · have h1 : (GluedCausality.onOpen (extendByEq D) W).lt V x y ↔ (LocalCausality.ofOpens D).toSubtype.lt V x y :=
      LocalCausality.extend_lt_iff (L := LocalCausality.ofOpens D) (imageOpens_le V)
    rw [h1, hD]

/-- **It is the smallest extension**: it is below every causality `E` of `M` which induces on `W` a causality above `D`. -/
theorem extendByEq_below {D : Causality W} {E : Causality M} (h : D.Below (GluedCausality.onOpen E W)) : (extendByEq D).Below E := by
  intro U x y hxy
  rcases (extendByEq_le_iff D).1 hxy with ⟨rfl, hx⟩ | ⟨hx, hy, h'⟩
  · exact E.le_refl hx
  · exact E.le_mono (imageOpens_preimageOpens_val_le U) (h _ h')

/-- It is the final causality of the inclusion of `W`. -/
theorem extendByEq_forget_eq_final (D : Causality W) :
    (extendByEq D).forget = final (fun _ : Unit => (Subtype.val : W → M)) (fun _ => continuous_subtype_val) fun _ => D := by
  refine eq_of_below (not_forget_lt _) (not_final_lt _ _ _) ?_ (final_below _ _ _ fun _ => ⟨continuous_subtype_val, fun V x y h => ?_⟩)
  · refine extendByEq_below (E := final _ _ _) fun V x y h => ?_
    exact (causalMap_final (fun _ : Unit => (Subtype.val : W → M)) (fun _ => continuous_subtype_val) (fun _ => D) ()).le_of_mapsTo
      (V := imageOpens V) (fun z hz => val_mem_imageOpens.2 hz) h
  · exact (extendByEq_le_iff D).2 (.inr ⟨x.2, y.2, h⟩)

/-! ## 2. Initial, final, and open sets -/

section InitialFinal

variable {ι : Type*} {X : ι → Type w} [∀ i, TopologicalSpace (X i)]

/-- **The initial causality commutes with open sets**: the initial causality of the `f i : M → X i`, restricted to `W`, is the initial causality of the `f i`
restricted to `W`. -/
theorem onOpen_initial (f : ∀ i, M → X i) (hf : ∀ i, Continuous (f i)) (C : ∀ i, Causality (X i)) (W : Opens M) :
    GluedCausality.onOpen (initial f C) W = initial (fun i (x : W) => f i x) C := by
  refine eq_of_below (fun _ _ _ => id) (not_initial_lt _ _) ?_ ?_
  · exact below_initial _ _ fun i => (causalMap_initial f hf C i).comp (causalMap_val _ W)
  · have hg : ∀ i, CausalMap (initial (fun i (x : W) => f i x) C) (C i) fun x : W => f i x :=
      causalMap_initial _ (fun i => (hf i).comp continuous_subtype_val) C
    have : (extendByEq (initial (fun i (x : W) => f i x) C)).Below (initial f C) := by
      refine below_initial f C fun i => ⟨hf i, fun V x y h => ?_⟩
      rcases (extendByEq_le_iff _).1 h with ⟨rfl, hx⟩ | ⟨hx, hy, h'⟩
      · exact (C i).le_refl hx
      · exact (hg i).map_le V h'
    have h' := this.onOpen W
    rwa [onOpen_extendByEq] at h'

omit [TopologicalSpace M] in
/-- Chains of a relation between points of a set can be read in the set. -/
theorem transGen_subtype {r : M → M → Prop} {W : Set M} {s : W → W → Prop} (h : ∀ a b, r a b → ∃ (ha : a ∈ W) (hb : b ∈ W), s ⟨a, ha⟩ ⟨b, hb⟩)
    {x y : M} (hxy : TransGen r x y) : ∃ (hx : x ∈ W) (hy : y ∈ W), TransGen s ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction hxy with
  | single hab => obtain ⟨ha, hb, h1⟩ := h _ _ hab; exact ⟨ha, hb, .single h1⟩
  | tail _ hab ih =>
    obtain ⟨hx, _, h2⟩ := ih
    obtain ⟨_, hb, h1⟩ := h _ _ hab
    exact ⟨hx, hb, h2.tail h1⟩

/-- **The final causality commutes with open sets**: the final causality of the `f i : X i → N`, restricted to `W`, is the final causality of the maps
`f i : (f i)⁻¹(W) → W`. -/
theorem onOpen_final (f : ∀ i, X i → N) (hf : ∀ i, Continuous (f i)) (C : ∀ i, Causality (X i)) (W : Opens N) :
    GluedCausality.onOpen (final f hf C) W = final (fun i (p : preimageOpens (hf i) W) => (⟨f i p, p.2⟩ : W))
      (fun i => ((hf i).comp continuous_subtype_val).subtype_mk _) fun i => GluedCausality.onOpen (C i) (preimageOpens (hf i) W) := by
  refine eq_of_below (fun _ _ _ => id) (not_final_lt _ _ _) (fun V x y h => ?_) ?_
  · obtain ⟨_, _, h'⟩ := transGen_subtype (W := (W : Set N)) (s := FinalLink (fun i (p : preimageOpens (hf i) W) => (⟨f i p, p.2⟩ : W))
      (fun i => ((hf i).comp continuous_subtype_val).subtype_mk _) (fun i => GluedCausality.onOpen (C i) (preimageOpens (hf i) W)) V) (by
        rintro a b (⟨rfl, ha⟩ | ⟨i, p, q, rfl, rfl, hpq⟩)
        · exact ⟨imageOpens_le V ha, imageOpens_le V ha, .inl ⟨rfl, val_mem_imageOpens.1 ha⟩⟩
        · have hp : f i p ∈ W := imageOpens_le V ((C i).le_mem_left hpq)
          have hq : f i q ∈ W := imageOpens_le V ((C i).le_mem_right hpq)
          refine ⟨hp, hq, .inr ⟨i, ⟨p, hp⟩, ⟨q, hq⟩, rfl, rfl, (C i).le_mono ?_ hpq⟩⟩
          intro z hz
          exact ⟨⟨z, imageOpens_le V hz⟩, val_mem_imageOpens (x := ⟨f i z, imageOpens_le V hz⟩).1 hz, rfl⟩) h
    exact h'
  · exact final_below _ _ _ fun i => (causalMap_final f hf C i).restrict W

end InitialFinal

/-! ## 3. Bounds -/

section Bounds

variable {ι : Type*} (C : ι → Causality M)

/-- **The greatest lower bound** of a family of causalities on `M`. -/
def inf : Causality M := initial (fun _ : ι => (id : M → M)) C

theorem inf_below (i : ι) : (inf C).Below (C i) := below_iff_causalMap_id.2 (causalMap_initial _ (fun _ => continuous_id) C i)

theorem below_inf {D : Causality M} (h : ∀ i, D.Below (C i)) : D.Below (inf C) := below_initial _ _ fun i => below_iff_causalMap_id.1 (h i)

/-- A map to the greatest lower bound is causal iff it is causal to each member. -/
theorem causalMap_inf_iff {D : Causality N} {g : N → M} (hg : Continuous g) : CausalMap D (inf C) g ↔ ∀ i, CausalMap D (C i) g :=
  causalMap_initial_iff _ (fun _ => continuous_id) C hg

/-- **The restriction to an open set commutes with least upper bounds.** -/
theorem onOpen_sup (W : Opens M) : GluedCausality.onOpen (sup C) W = sup fun i => GluedCausality.onOpen (C i) W := by
  refine eq_of_below (fun _ _ _ => id) (not_final_lt _ _ _) (fun V x y h => ?_) (sup_below fun i => (below_sup C i).onOpen W)
  obtain ⟨_, _, h'⟩ := transGen_subtype (W := (W : Set M)) (s := FinalLink (fun _ : ι => (id : W → W)) (fun _ => continuous_id)
    (fun i => GluedCausality.onOpen (C i) W) V) (by
      rintro a b (⟨rfl, ha⟩ | ⟨i, p, q, rfl, rfl, hpq⟩)
      · exact ⟨imageOpens_le V ha, imageOpens_le V ha, .inl ⟨rfl, val_mem_imageOpens.1 ha⟩⟩
      · exact ⟨imageOpens_le V ((C i).le_mem_left hpq), imageOpens_le V ((C i).le_mem_right hpq), .inr ⟨i, _, _, rfl, rfl, hpq⟩⟩) h
  exact h'

/-- **The restriction to an open set commutes with greatest lower bounds.** -/
theorem onOpen_inf (W : Opens M) : GluedCausality.onOpen (inf C) W = inf fun i => GluedCausality.onOpen (C i) W := by
  refine eq_of_below (fun _ _ _ => id) (not_initial_lt _ _) (below_inf _ fun i => (inf_below C i).onOpen W) ?_
  have : (extendByEq (inf fun i => GluedCausality.onOpen (C i) W)).Below (inf C) := below_inf _ fun i => extendByEq_below (inf_below _ i)
  have h' := this.onOpen W
  rwa [onOpen_extendByEq] at h'

end Bounds

/-! ## 4. The smallest and the largest causality -/

variable (M) in
/-- **The smallest causality**: `x ≤_U y` iff `x = y`. -/
def bot : Causality M := OrderFamily.toCausality (P :=
  { le := fun U x y => x = y ∧ x ∈ U
    le_mem_left := fun h => h.2
    le_mem_right := fun h => h.1 ▸ h.2
    le_refl := fun h => ⟨rfl, h⟩
    le_trans := fun h h' => ⟨h.1.trans h'.1, h.2⟩
    le_mono := fun h _ _ h' => ⟨h'.1, h h'.2⟩ }) fun U S hS x y h => by
      obtain ⟨O, hO, hxO⟩ := hS x h.2
      exact .single ⟨O, hO, h.1, h.2, hxO⟩

@[simp] theorem bot_le_iff {U : Opens M} {x y : M} : (bot M).le U x y ↔ x = y ∧ x ∈ U := Iff.rfl

theorem bot_below (C : Causality M) : (bot M).Below C := by
  rintro U x _ ⟨rfl, hx⟩
  exact C.le_refl hx

/-- Every continuous map from the smallest causality is causal. -/
theorem causalMap_bot (D : Causality N) {f : M → N} (hf : Continuous f) : CausalMap (bot M) D f :=
  ⟨hf, by rintro V x _ ⟨rfl, hx⟩; exact D.le_refl hx⟩

variable (M) in
/-- **The largest causality**: the least upper bound of all. -/
def top : Causality M := sup fun C : Causality M => C

theorem below_top (C : Causality M) : C.Below (top M) := below_sup (fun C : Causality M => C) C

/-- Every continuous map to the largest causality is causal. -/
theorem causalMap_top (C : Causality M) {f : M → N} (hf : Continuous f) : CausalMap C (top N) f :=
  (causalMap_final (fun _ : Unit => f) (fun _ => hf) (fun _ => C) ()).comp CausalMap.id |> fun h => (below_iff_causalMap_id.1 (below_top _)).comp h

theorem onOpen_bot (W : Opens M) : GluedCausality.onOpen (bot M) W = bot W :=
  eq_of_below (fun _ _ _ => id) (fun _ _ _ => id)
    (fun _ _ _ h => ⟨Subtype.ext h.1, val_mem_imageOpens.1 h.2⟩) (bot_below _)

theorem onOpen_top (W : Opens M) : GluedCausality.onOpen (top M) W = top W := by
  refine eq_of_below (fun _ _ _ => id) (fun _ _ _ => id) (below_top _) ?_
  have h := (below_top (extendByEq (top W))).onOpen W
  rwa [onOpen_extendByEq] at h

variable (M) in
/-- The causality of the connected components, on a locally connected space. -/
def componentCausality [LocallyConnectedSpace M] : Causality M := OrderFamily.toCausality (P :=
  { le := fun U x y => x ∈ U ∧ y ∈ connectedComponentIn (U : Set M) x
    le_mem_left := fun h => h.1
    le_mem_right := fun h => connectedComponentIn_subset _ _ h.2
    le_refl := fun h => ⟨h, mem_connectedComponentIn h⟩
    le_trans := fun h h' => ⟨h.1, connectedComponentIn_eq h.2 ▸ h'.2⟩
    le_mono := fun h _ _ h' => ⟨h h'.1, connectedComponentIn_mono _ h h'.2⟩ }) fun U S hS x y h => by
      refine IsPreconnected.induction₂' (isPreconnected_connectedComponentIn (F := (U : Set M)) (x := x))
        (fun a b => TransGen (fun a b => ∃ O ∈ S, a ∈ U ⊓ O ∧ b ∈ connectedComponentIn ((U ⊓ O : Opens M) : Set M) a) a b)
        (fun a ha => ?_) (fun _ _ _ _ _ _ => TransGen.trans) (mem_connectedComponentIn h.1) h.2
      have haU : a ∈ U := connectedComponentIn_subset _ _ ha
      obtain ⟨O, hO, haO⟩ := hS a haU
      have haUO : a ∈ ((U ⊓ O : Opens M) : Set M) := ⟨haU, haO⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (((U ⊓ O).isOpen.connectedComponentIn (x := a)).mem_nhds (mem_connectedComponentIn haUO))] with b hb
      exact ⟨.single ⟨O, hO, haUO, hb⟩, .single ⟨O, hO, connectedComponentIn_subset _ _ hb, connectedComponentIn_eq hb ▸ mem_connectedComponentIn haUO⟩⟩

/-- **The largest causality of a locally connected space**: `x ≤_U y` iff `y` is in the connected component of `x` in `U`. -/
theorem top_le_iff [LocallyConnectedSpace M] {U : Opens M} {x y : M} : (top M).le U x y ↔ x ∈ U ∧ y ∈ connectedComponentIn (U : Set M) x := by
  refine ⟨fun h => ?_, fun h => below_top (componentCausality M) U h⟩
  refine (sup_below (C := fun C : Causality M => C) (D := componentCausality M) fun C V a b hab => ?_) U h
  refine C.map_le_of_local (D := componentCausality M) (f := id) (fun p hp => ?_) hab
  refine ⟨⟨_, V.isOpen.connectedComponentIn (x := p)⟩, mem_connectedComponentIn hp, fun a b h => ⟨(C.le_mem_left h).1, ?_⟩⟩
  have ha := (C.le_mem_left h).2
  have hb := (C.le_mem_right h).2
  exact connectedComponentIn_eq ha ▸ hb

end Causality

/-! ## 5. The complete lattice -/

variable (M) in
/-- **The causalities on `M` with an empty `≪`**, that is the families of relations `≤_U` which are the `≤` of a causality (`OrderFamily.equivCausality`). -/
def OrderCausality : Type u := {C : Causality M // ∀ U x y, ¬ C.lt U x y}

namespace OrderCausality

instance : Coe (OrderCausality M) (Causality M) := ⟨Subtype.val⟩

/-- A causality with an empty `≪`, as an element of the lattice. -/
def mk (C : Causality M) (h : ∀ U x y, ¬ C.lt U x y) : OrderCausality M := ⟨C, h⟩

/-- The `≤` of a causality, as an element of the lattice. -/
def ofCausality (C : Causality M) : OrderCausality M := mk C.forget C.not_forget_lt

/-- `C ≤ D` when every relation of `C` is one of `D`. -/
instance : PartialOrder (OrderCausality M) where
  le C D := C.1.Below D.1
  le_refl C := Causality.Below.refl C.1
  le_trans _ _ _ := Causality.Below.trans
  le_antisymm C D h h' := Subtype.ext (Causality.eq_of_below C.2 D.2 h h')

theorem le_def {C D : OrderCausality M} : C ≤ D ↔ C.1.Below D.1 := Iff.rfl

instance : SupSet (OrderCausality M) := ⟨fun S => ⟨Causality.sup fun C : S => C.1.1, fun _ _ _ => id⟩⟩

/-- **The causalities of a space are a complete lattice.** -/
instance : CompleteLattice (OrderCausality M) :=
  completeLatticeOfSup _ fun S => ⟨fun C hC => Causality.below_sup (fun C : S => C.1.1) ⟨C, hC⟩, fun _ hD => Causality.sup_below fun C => hD C.2⟩

/-- The least upper bound of the lattice is `Causality.sup`. -/
theorem coe_iSup {ι : Sort*} (C : ι → OrderCausality M) : (iSup C).1 = Causality.sup fun i : PLift ι => (C i.down).1 :=
  Causality.eq_of_below (iSup C).2 (fun _ _ _ => id)
    (Causality.sup_below fun ⟨_, i, h⟩ => by subst h; exact Causality.below_sup (fun i : PLift ι => (C i.down).1) ⟨i⟩)
    (Causality.sup_below fun i => le_iSup C i.down)

/-- The greatest lower bound of the lattice is `Causality.inf`. -/
theorem coe_iInf {ι : Sort*} (C : ι → OrderCausality M) : (iInf C).1 = Causality.inf fun i : PLift ι => (C i.down).1 :=
  Causality.eq_of_below (iInf C).2 (fun _ _ _ => id) (Causality.below_inf _ fun i => iInf_le C i.down)
    (le_iInf (a := mk (Causality.inf fun i : PLift ι => (C i.down).1) fun _ _ _ => id) fun i => Causality.inf_below (fun i : PLift ι => (C i.down).1) ⟨i⟩)

theorem coe_bot : (⊥ : OrderCausality M).1 = Causality.bot M :=
  Causality.eq_of_below (⊥ : OrderCausality M).2 (fun _ _ _ => id) (bot_le (a := mk (Causality.bot M) fun _ _ _ => id)) (Causality.bot_below _)

theorem coe_top : (⊤ : OrderCausality M).1 = Causality.top M :=
  Causality.eq_of_below (⊤ : OrderCausality M).2 (fun _ _ _ => id) (Causality.below_top _) (le_top (a := mk (Causality.top M) fun _ _ _ => id))

end OrderCausality

end Causal
