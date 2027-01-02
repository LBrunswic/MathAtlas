import Causal.Category.Basic
import Causal.CausalIsoInvariance
import Causal.GluingCausality
import Causal.PushoutCausal
import Mathlib.Topology.Covering.Quotient

/-!
# Isomorphisms and local isomorphisms: they are initial and final

Layer 1: no model. No paper label is certified. Lecture notes `lectures/ett`, chapter « The categorical view ». Everything is on the relations `≤_U`
alone: `C.forget` is the causality with the same `≤` and an empty `≪`, and the equalities of causalities are of the form `C.forget = …`.

* `Causality.rel_of_local`: a transitive relation which contains the relations of `C` in small open sets contains `≤_U`. All the proofs use it.
* `isIso_iff_causalMap`: a homeomorphism `e` with `x ≤_U y ↔ e x ≤_{e(U)} e y` is a homeomorphism causal in both directions.
* `LocalIsoLe`: a local isomorphism on `≤` (`localIsoLe_iff`: it is `LocalIsomorphism` for the two causalities without `≪`). `LocalIsoLe.causalMap`: it is a
  causal map.
* **`LocalIsoLe.forget_eq_initial`**: for a local isomorphism `φ` from `C` to `D`, `C` is the initial causality of `φ`. Consequences: `onOpen_forget_eq_initial` (open set),
  `pullback_forget_eq_initial` (local homeomorphism), `pullback_forget_eq_initial_of_isCoveringMap` (covering).
* **`forget_eq_final_of_localIsoLe`**: for local isomorphisms `f i` from `C i` to `D` which cover the space, `D` is the final causality. Consequences:
  `forget_eq_final_of_cover` (cover by open sets), `localIsoLe_final_of_isQuotientCoveringMap`, `forget_eq_final_of_isQuotientCoveringMap`, `localIsoLe_final_quotientMk` (quotient by a group),
  `Gluing.forget_eq_final`, `Gluing.causalMap_iff` (amalgam).

## Hypothesis checklist

| the brief | here |
|---|---|
| local isomorphisms `f i`, jointly surjective | ✓ carried |
| quotient by a properly discontinuous group | ✓ `Γ` acts by causal maps and `π` is a quotient covering map of `Γ` (`IsQuotientCoveringMap`); for a free properly discontinuous action on a locally compact Hausdorff space this is mathlib's theorem, and `localIsoLe_final_quotientMk` is stated in this case |
| amalgam | ✓ `Gluing`, `IsGluingCausality`; only the part of `IsGluingCausality` on `≤` is used |

## SCOPE (disclosed)

* `localIsoLe_final_of_deck` asks that `π` is a local homeomorphism, and that two points of a fibre are exchanged by a causal map over the identity: no group, no surjectivity.
* In `Gluing.forget_eq_final` the two spaces are in the same universe, since a family of spaces has one universe; `Gluing.causalMap_iff` has no such restriction.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Relation

universe u v w z

namespace Causal

variable {M : Type u} {N : Type v} {P : Type z} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-! ## 1. Tools -/

namespace Causality

/-- **Cutting a relation**: a transitive relation `r` which contains the relations of `C` in `U ∩ O`, for a neighbourhood `O` of each point of `U`, contains `≤_U`. -/
theorem rel_of_local (C : Causality M) {U : Opens M} {r : M → M → Prop} (ht : ∀ a b c, r a b → r b c → r a c)
    (hl : ∀ p ∈ U, ∃ O : Opens M, p ∈ O ∧ ∀ a b, C.le (U ⊓ O) a b → r a b) {x y : M} (h : C.le U x y) : r x y := by
  choose! O hO using hl
  have h' := (C.glues U (O '' U) (fun z hz => ⟨_, ⟨z, hz, rfl⟩, (hO z hz).1⟩) U le_rfl x y).1 h
  have key : ∀ a b, (∃ O' ∈ O '' U, C.le (U ⊓ O') a b) → r a b := by
    rintro a b ⟨_, ⟨z, hz, rfl⟩, hab⟩
    exact (hO z hz).2 a b hab
  clear h
  induction h' with
  | single h => exact key _ _ h
  | tail _ h ih => exact ht _ _ _ ih (key _ _ h)

/-- The same with a map: if the relations of `C` in small open sets are sent by `f` to relations of `V`, so is `≤_U`. -/
theorem map_le_of_local (C : Causality M) {D : Causality N} {U : Opens M} {V : Opens N} {f : M → N}
    (hl : ∀ p ∈ U, ∃ O : Opens M, p ∈ O ∧ ∀ a b, C.le (U ⊓ O) a b → D.le V (f a) (f b)) {x y : M} (h : C.le U x y) : D.le V (f x) (f y) :=
  C.rel_of_local (r := fun a b => D.le V (f a) (f b)) (fun _ _ _ => D.le_trans) hl h

/-- Two causalities without `≪`, each one below the other, are equal. -/
theorem eq_of_below {C D : Causality M} (hC : ∀ U x y, ¬ C.lt U x y) (hD : ∀ U x y, ¬ D.lt U x y) (h : C.Below D) (h' : D.Below C) : C = D :=
  eq_of_le_eq hC hD fun U _ _ => ⟨fun h1 => h U h1, fun h1 => h' U h1⟩

theorem not_final_lt {ι : Type*} {X : ι → Type w} [∀ i, TopologicalSpace (X i)] (f : ∀ i, X i → N) (hf : ∀ i, Continuous (f i)) (C : ∀ i, Causality (X i))
    (U : Opens N) (x y : N) : ¬ (final f hf C).lt U x y := id

theorem not_initial_lt {ι : Type*} {X : ι → Type w} [∀ i, TopologicalSpace (X i)] (f : ∀ i, M → X i) (C : ∀ i, Causality (X i))
    (U : Opens M) (x y : M) : ¬ (initial f C).lt U x y := id

theorem not_forget_lt (C : Causality M) (U : Opens M) (x y : M) : ¬ C.forget.lt U x y := id

end Causality

theorem causalMap_forget_iff {C : Causality M} {D : Causality N} {f : M → N} : CausalMap C.forget D.forget f ↔ CausalMap C D f :=
  ⟨fun h => ⟨h.continuous, h.map_le⟩, fun h => ⟨h.continuous, h.map_le⟩⟩

/-- A constant map is causal. -/
theorem CausalMap.const (C : Causality M) (D : Causality N) (b : N) : CausalMap C D fun _ => b :=
  ⟨continuous_const, fun _ _ _ h => D.le_refl (C.le_mem_left h)⟩

/-! ## 2. Isomorphisms -/

/-- **An isomorphism is a homeomorphism which is causal in both directions**: « `x ≤_U y` if and only if `e x ≤_{e(U)} e y`, for every open `U` »
is « `e` and `e⁻¹` are causal maps ». (`e.opensCongr U` is the open set `e '' U`: `coe_opensCongr`.) -/
theorem isIso_iff_causalMap {C : Causality M} {D : Causality N} (e : M ≃ₜ N) :
    (∀ (U : Opens M) (x y : M), C.le U x y ↔ D.le (e.opensCongr U) (e x) (e y)) ↔ CausalMap C D e ∧ CausalMap D C e.symm := by
  constructor
  · intro H
    refine ⟨⟨e.continuous, fun V x y h => ?_⟩, ⟨e.symm.continuous, fun U a b h => ?_⟩⟩
    · have : e.opensCongr (preimageOpens e.continuous V) = V := SetLike.coe_injective (by rw [coe_opensCongr, coe_preimageOpens, e.image_preimage])
      rw [← this]; exact (H _ x y).1 h
    · refine (H U _ _).2 ?_
      have : e.opensCongr U = preimageOpens e.symm.continuous U :=
        SetLike.coe_injective (by rw [coe_opensCongr, coe_preimageOpens, e.image_eq_preimage_symm])
      rw [this, e.apply_symm_apply, e.apply_symm_apply]; exact h
  · rintro ⟨h1, h2⟩ U x y
    refine ⟨fun h => h1.le_of_mapsTo (fun z hz => (mem_opensCongr e).2 hz) h, fun h => ?_⟩
    have := h2.le_of_mapsTo (V := U) (fun z hz => (mem_opensCongr e).1 (by rw [e.apply_symm_apply]; exact hz)) h
    simpa using this

/-! ## 3. Local isomorphisms, on `≤` -/

/-- **A local isomorphism on `≤`** from `(M, C)` to `(N, D)`: a local homeomorphism such that every point has an open neighbourhood `V`, on which `φ` is
injective, with `y ≤_{V'} z ↔ φ y ≤_{φ(V')} φ z` for every open `V' ⊆ V`. It is `LocalIsomorphism` without `≪`. -/
def LocalIsoLe (C : Causality M) (D : Causality N) (φ : M → N) : Prop :=
  IsLocalHomeomorph φ ∧ ∀ x : M, ∃ V : Opens M, x ∈ V ∧ InjOn φ V ∧
    ∀ V' : Opens M, V' ≤ V → ∀ U : Opens N, (U : Set N) = φ '' V' → ∀ y ∈ V', ∀ z ∈ V', (C.le V' y z ↔ D.le U (φ y) (φ z))

theorem localIsoLe_iff {C : Causality M} {D : Causality N} {φ : M → N} : LocalIsoLe C D φ ↔ LocalIsomorphism C.forget D.forget φ := by
  refine and_congr_right fun _ => forall_congr' fun x => exists_congr fun V => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h V' hV' U hU y hy z hz => ⟨h V' hV' U hU y hy z hz, Iff.rfl⟩, fun h V' hV' U hU y hy z hz => (h V' hV' U hU y hy z hz).1⟩

theorem LocalIsomorphism.localIsoLe {C : Causality M} {D : Causality N} {φ : M → N} (h : LocalIsomorphism C D φ) : LocalIsoLe C D φ :=
  ⟨h.1, fun x => let ⟨V, hx, hi, hV⟩ := h.2 x; ⟨V, hx, hi, fun V' hV' U hU y hy z hz => (hV V' hV' U hU y hy z hz).1⟩⟩

namespace LocalIsoLe

variable {C : Causality M} {D : Causality N} {φ : M → N}

theorem continuous (h : LocalIsoLe C D φ) : Continuous φ := h.1.continuous

/-- **A local isomorphism is a causal map.** -/
theorem causalMap (h : LocalIsoLe C D φ) : CausalMap C D φ := by
  refine ⟨h.continuous, fun V x y hxy => C.map_le_of_local (fun p _ => ?_) hxy⟩
  obtain ⟨O, hp, -, hO⟩ := h.2 p
  refine ⟨O, hp, fun a b hab => ?_⟩
  have := (hO _ inf_le_right ⟨_, h.1.isOpenMap _ (preimageOpens h.continuous V ⊓ O).isOpen⟩ rfl a (C.le_mem_left hab) b (C.le_mem_right hab)).1 hab
  exact D.le_mono (by rintro _ ⟨z, hz, rfl⟩; exact hz.1) this

/-- A causality for which a local isomorphism `φ` from `C` to `D` is causal is below `C`. -/
theorem below_of_causalMap (h : LocalIsoLe C D φ) {E : Causality M} (hE : CausalMap E D φ) : E.Below C := by
  refine fun V x y hxy => E.map_le_of_local (f := id) (fun p _ => ?_) hxy
  obtain ⟨O, hp, -, hO⟩ := h.2 p
  refine ⟨O, hp, fun a b hab => C.le_mono (V := V ⊓ O) inf_le_left ?_⟩
  exact (hO _ inf_le_right ⟨_, h.1.isOpenMap _ (V ⊓ O).isOpen⟩ rfl a (E.le_mem_left hab) b (E.le_mem_right hab)).2
    (hE.le_of_mapsTo (mapsTo_image _ _) hab)

/-- **A local isomorphism is initial**: if `φ` is a local isomorphism from `C` to `D`, then `C` has the `≤` of the initial causality of the one map `φ`. -/
theorem forget_eq_initial (h : LocalIsoLe C D φ) : C.forget = Causality.initial (fun _ : Unit => φ) fun _ => D :=
  Causality.eq_of_below C.not_forget_lt (Causality.not_initial_lt _ _)
    (Causality.below_initial (D := C.forget) _ _ fun _ => ⟨h.continuous, h.causalMap.map_le⟩)
    (h.below_of_causalMap (Causality.causalMap_initial (fun _ : Unit => φ) (fun _ => h.continuous) _ ()))

/-- The universal property, for a local isomorphism. -/
theorem causalMap_iff (h : LocalIsoLe C D φ) {E : Causality P} {g : P → M} (hg : Continuous g) : CausalMap E C g ↔ CausalMap E D (φ ∘ g) := by
  refine ⟨fun h' => h.causalMap.comp h', fun h' => ?_⟩
  have h1 : CausalMap E (Causality.initial (fun _ : Unit => φ) fun _ => D) g :=
    (Causality.causalMap_initial_iff _ (fun _ => h.continuous) _ hg).2 fun _ => h'
  rw [← h.forget_eq_initial] at h1
  exact ⟨hg, h1.map_le⟩

end LocalIsoLe

/-- The causality induced on an open set is the initial causality of the inclusion. -/
theorem onOpen_forget_eq_initial (C : Causality M) (W : Opens M) :
    (GluedCausality.onOpen C W).forget = Causality.initial (fun _ : Unit => (Subtype.val : W → M)) fun _ => C :=
  (GluedCausality.onOpen_localIsomorphism C W).localIsoLe.forget_eq_initial

/-- The causality pulled back along a local homeomorphism is the initial causality. -/
theorem pullback_forget_eq_initial (D : Causality N) {φ : M → N} (hφ : IsLocalHomeomorph φ) :
    (D.pullback hφ.continuous hφ.isOpenMap).forget = Causality.initial (fun _ : Unit => φ) fun _ => D :=
  (D.pullback_localIsomorphism hφ).localIsoLe.forget_eq_initial

/-- The causality of a covering is the initial causality of the projection. -/
theorem pullback_forget_eq_initial_of_isCoveringMap (D : Causality N) {φ : M → N} (hφ : IsCoveringMap φ) :
    (D.pullback hφ.continuous hφ.isLocalHomeomorph.isOpenMap).forget = Causality.initial (fun _ : Unit => φ) fun _ => D :=
  pullback_forget_eq_initial D hφ.isLocalHomeomorph

/-! ## 4. Local isomorphisms which cover are final -/

section Final

variable {ι : Type*} {X : ι → Type w} [∀ i, TopologicalSpace (X i)] {f : ∀ i, X i → N} {C : ∀ i, Causality (X i)} {D : Causality N}

/-- **Local isomorphisms are final**: if the `f i` are local isomorphisms from `C i` to `D`, and each point of `N` is in the image of some `f i`, then `D`
has the `≤` of the final causality of the `f i`. -/
theorem forget_eq_final_of_localIsoLe (hf : ∀ i, Continuous (f i)) (h : ∀ i, LocalIsoLe (C i) D (f i)) (hs : ∀ y, ∃ i x, f i x = y) :
    D.forget = Causality.final f hf C := by
  refine Causality.eq_of_below D.not_forget_lt (Causality.not_final_lt _ _ _) (fun V x y hxy => ?_)
    (Causality.final_below f hf C fun i => ⟨hf i, (h i).causalMap.map_le⟩)
  refine D.map_le_of_local (D := Causality.final f hf C) (f := id) (fun q _ => ?_) hxy
  obtain ⟨i, p, rfl⟩ := hs q
  obtain ⟨O, hp, -, hO⟩ := (h i).2 p
  refine ⟨⟨_, (h i).1.isOpenMap _ O.isOpen⟩, ⟨p, hp, rfl⟩, fun a b hab => ?_⟩
  obtain ⟨a', ha, rfl⟩ := (D.le_mem_left hab).2
  obtain ⟨b', hb, rfl⟩ := (D.le_mem_right hab).2
  refine .single (.inr ⟨i, a', b', rfl, rfl, (C i).le_mono (V := preimageOpens (hf i) V ⊓ O) inf_le_left ?_⟩)
  refine (hO _ inf_le_right _ ?_ a' ⟨(D.le_mem_left hab).1, ha⟩ b' ⟨(D.le_mem_right hab).1, hb⟩).2 hab
  exact (image_preimage_inter (f i) O V).symm

/-- The universal property, for local isomorphisms which cover. -/
theorem causalMap_iff_of_localIsoLe (h : ∀ i, LocalIsoLe (C i) D (f i)) (hs : ∀ y, ∃ i x, f i x = y) {E : Causality P} {g : N → P} (hg : Continuous g) :
    CausalMap D E g ↔ ∀ i, CausalMap (C i) E (g ∘ f i) := by
  rw [← Causality.causalMap_final_iff f (fun i => (h i).continuous) C hg, ← forget_eq_final_of_localIsoLe _ h hs]
  exact ⟨fun h => ⟨hg, h.map_le⟩, fun h => ⟨hg, h.map_le⟩⟩

end Final

/-- **Cover by open sets**: a causality is the final causality of the inclusions of the members of an open cover, with the induced causalities. -/
theorem forget_eq_final_of_cover (D : Causality N) {ι : Type*} (O : ι → Opens N) (hO : ∀ y, ∃ i, y ∈ O i) :
    D.forget = Causality.final (fun i => (Subtype.val : O i → N)) (fun _ => continuous_subtype_val) fun i => GluedCausality.onOpen D (O i) :=
  forget_eq_final_of_localIsoLe _ (fun i => (GluedCausality.onOpen_localIsomorphism D (O i)).localIsoLe) fun y =>
    let ⟨i, hi⟩ := hO y; ⟨i, ⟨y, hi⟩, rfl⟩

/-! ## 5. Quotients -/

/-- **Descent**: let `π : M → N` be a local homeomorphism, and suppose that two points of a fibre of `π` are always exchanged by a causal map `g` of `C` with
`π ∘ g = π`. Then `π` is a local isomorphism from `C` to the final causality of `π`. -/
theorem localIsoLe_final_of_deck (C : Causality M) {π : M → N} (hπ : IsLocalHomeomorph π)
    (hdeck : ∀ a b, π a = π b → ∃ g : M → M, CausalMap C C g ∧ (∀ z, π (g z) = π z) ∧ g a = b) :
    LocalIsoLe C (Causality.final (fun _ : Unit => π) (fun _ => hπ.continuous) fun _ => C) π := by
  refine ⟨hπ, fun x => ?_⟩
  obtain ⟨e, hxe, he⟩ := hπ x
  have hinj : InjOn π e.source := he ▸ e.injOn
  refine ⟨⟨e.source, e.open_source⟩, hxe, hinj, fun V' hV' U hU y hy z hz => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (Causality.causalMap_final (fun _ : Unit => π) _ (fun _ => C) ()).le_of_mapsTo (by rw [hU]; exact mapsTo_image _ _) h
  let r : N → N → Prop := fun a b => ∃ u ∈ V', ∃ v ∈ V', π u = a ∧ π v = b ∧ C.le V' u v
  have ht : ∀ a b c, r a b → r b c → r a c := by
    rintro _ _ _ ⟨u, hu, v, hv, rfl, rfl, h1⟩ ⟨v', hv', w, hw, e1, rfl, h2⟩
    obtain rfl := hinj (hV' hv') (hV' hv) e1
    exact ⟨u, hu, w, hw, rfl, rfl, C.le_trans h1 h2⟩
  have hlink : ∀ a b, Causality.FinalLink (fun _ : Unit => π) (fun _ => hπ.continuous) (fun _ => C) U a b → r a b := by
    rintro a b (⟨rfl, ha⟩ | ⟨i, p, q, rfl, rfl, hpq⟩)
    · rw [← SetLike.mem_coe, hU] at ha
      obtain ⟨u, hu, rfl⟩ := ha
      exact ⟨u, hu, u, hu, rfl, rfl, C.le_refl hu⟩
    · refine C.rel_of_local (r := fun a b => r (π a) (π b)) (fun _ _ _ => ht _ _ _) (fun s hs => ?_) hpq
      have hs' : π s ∈ (U : Set N) := hs
      rw [hU] at hs'
      obtain ⟨v, hv, hvs⟩ := hs'
      obtain ⟨g, hg, hgπ, hgs⟩ := hdeck s v hvs.symm
      refine ⟨preimageOpens hg.continuous V', by change g s ∈ V'; rw [hgs]; exact hv, fun a b hab => ?_⟩
      have := hg.le_of_mapsTo (V := V') (U := preimageOpens hπ.continuous U ⊓ preimageOpens hg.continuous V') (fun z hz => hz.2) hab
      exact ⟨g a, C.le_mem_left this, g b, C.le_mem_right this, hgπ a, hgπ b, this⟩
  have : r (π y) (π z) := by
    have h' : TransGen _ (π y) (π z) := h
    generalize π z = c at h'
    induction h' with
    | single h => exact hlink _ _ h
    | tail _ h ih => exact ht _ _ _ ih (hlink _ _ h)
  obtain ⟨u, hu, v, hv, e1, e2, huv⟩ := this
  rwa [hinj (hV' hu) (hV' hy) e1, hinj (hV' hv) (hV' hz) e2] at huv

section Quotient

variable {Γ : Type w} [Group Γ] [MulAction Γ M] {π : M → N}

/-- **The quotient by a group, existence**: if `Γ` acts on `M` by causal maps, and `π : M → N` is the quotient by `Γ` and a covering, then `π` is a local
isomorphism from `C` to the final causality of `π`. -/
theorem localIsoLe_final_of_isQuotientCoveringMap (C : Causality M) (hπ : IsQuotientCoveringMap π Γ) (hΓ : ∀ γ : Γ, CausalMap C C (γ • ·)) :
    LocalIsoLe C (Causality.final (fun _ : Unit => π) (fun _ => hπ.continuous) fun _ => C) π :=
  localIsoLe_final_of_deck C hπ.isCoveringMap.isLocalHomeomorph fun a b hab => by
    obtain ⟨γ, hγ⟩ := hπ.apply_eq_iff_mem_orbit.1 hab.symm
    exact ⟨(γ • ·), hΓ γ, fun z => hπ.map_smul γ, hγ⟩

/-- **The quotient by a group, uniqueness**: a causality on the quotient for which the projection is a local isomorphism has the `≤` of the final causality. -/
theorem forget_eq_final_of_isQuotientCoveringMap {C : Causality M} {D : Causality N} (hπ : IsQuotientCoveringMap π Γ) (h : LocalIsoLe C D π) :
    D.forget = Causality.final (fun _ : Unit => π) (fun _ => hπ.continuous) fun _ => C :=
  forget_eq_final_of_localIsoLe _ (fun _ => h) fun y => let ⟨x, hx⟩ := hπ.surjective y; ⟨(), x, hx⟩

/-- The case of a free and properly discontinuous action on a locally compact Hausdorff space. -/
theorem localIsoLe_final_quotientMk [ContinuousConstSMul Γ M] [ProperlyDiscontinuousSMul Γ M] [IsCancelSMul Γ M] [LocallyCompactSpace M] [T2Space M]
    (C : Causality M) (hΓ : ∀ γ : Γ, CausalMap C C (γ • ·)) :
    LocalIsoLe C (Causality.final (N := Quotient (MulAction.orbitRel Γ M)) (fun _ : Unit => Quotient.mk (MulAction.orbitRel Γ M)) (fun _ => continuous_quot_mk) fun _ => C)
      (Quotient.mk (MulAction.orbitRel Γ M)) :=
  localIsoLe_final_of_isQuotientCoveringMap C isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul hΓ

/-- **The quotient of the notes** (`cor:transport` (2)): a causality on `Γ\\M` for which the projection is a local isomorphism has the `≤` of the final causality of
the projection. Such a causality exists and is unique by `existsUnique_causality_quotient`, when each point of `M` has a neighbourhood disjoint from its translates. -/
theorem quotient_forget_eq_final {C : Causality M} {D : Causality (MulAction.orbitRel.Quotient Γ M)}
    (h : LocalIsomorphism C D (Quotient.mk (MulAction.orbitRel Γ M))) :
    D.forget = Causality.final (fun _ : Unit => Quotient.mk (MulAction.orbitRel Γ M)) (fun _ => h.localIsoLe.causalMap.continuous) fun _ => C :=
  forget_eq_final_of_localIsoLe _ (fun _ => h.localIsoLe) fun y => let ⟨x, hx⟩ := Quotient.mk_surjective y; ⟨(), x, hx⟩

end Quotient

/-! ## 6. The amalgam -/

namespace Gluing

section

variable {X : Type u} {Y : Type v} {W : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W] {j₁ : W → X} {j₂ : W → Y}
  {hj₁ : IsOpenEmbedding j₁} {hj₂ : IsOpenEmbedding j₂} {C : Causality (Gluing j₁ j₂)} {C₁ : Causality X} {C₂ : Causality Y}

theorem IsGluingCausality.localIsoLe_ι₁ (h : IsGluingCausality hj₁ hj₂ C C₁ C₂) : LocalIsoLe C₁ C (ι₁ j₁ j₂) := by
  refine ⟨(isOpenEmbedding_ι₁ hj₁ hj₂).isLocalHomeomorph, fun _ => ⟨⊤, trivial, (injective_ι₁ hj₁.injective hj₂.injective).injOn, fun V' _ U hU y _ z _ => ?_⟩⟩
  have hUle : U ≤ O₁ hj₁ hj₂ := by
    intro a ha
    rw [← SetLike.mem_coe, hU] at ha
    obtain ⟨b, -, rfl⟩ := ha
    exact ⟨b, rfl⟩
  have hpre : preimageOpens continuous_ι₁ U = V' :=
    SetLike.coe_injective (by rw [coe_preimageOpens, hU]; exact preimage_ι₁_image_ι₁ hj₁.injective hj₂.injective _)
  rw [(h.1 U hUle y z).1, hpre]

theorem IsGluingCausality.localIsoLe_ι₂ (h : IsGluingCausality hj₁ hj₂ C C₁ C₂) : LocalIsoLe C₂ C (ι₂ j₁ j₂) := by
  refine ⟨(isOpenEmbedding_ι₂ hj₁ hj₂).isLocalHomeomorph, fun _ => ⟨⊤, trivial, (injective_ι₂ hj₁.injective hj₂.injective).injOn, fun V' _ U hU y _ z _ => ?_⟩⟩
  have hUle : U ≤ O₂ hj₁ hj₂ := by
    intro a ha
    rw [← SetLike.mem_coe, hU] at ha
    obtain ⟨b, -, rfl⟩ := ha
    exact ⟨b, rfl⟩
  have hpre : preimageOpens continuous_ι₂ U = V' :=
    SetLike.coe_injective (by rw [coe_preimageOpens, hU]; exact preimage_ι₂_image_ι₂ hj₁.injective hj₂.injective _)
  rw [(h.2 U hUle y z).1, hpre]

/-- **The universal property of the amalgam**: a continuous map from it is causal if and only if its two restrictions are. -/
theorem causalMap_iff (h : IsGluingCausality hj₁ hj₂ C C₁ C₂) {E : Causality P} {g : Gluing j₁ j₂ → P} (hg : Continuous g) :
    CausalMap C E g ↔ CausalMap C₁ E (g ∘ ι₁ j₁ j₂) ∧ CausalMap C₂ E (g ∘ ι₂ j₁ j₂) := by
  refine ⟨fun h' => ⟨h'.comp h.localIsoLe_ι₁.causalMap, h'.comp h.localIsoLe_ι₂.causalMap⟩, fun ⟨h1, h2⟩ => ⟨hg, fun V x y hxy => C.map_le_of_local (fun p _ => ?_) hxy⟩⟩
  rcases mem_cover hj₁ hj₂ p with ⟨b, hb⟩
  refine ⟨cover hj₁ hj₂ b, hb, fun a b' hab => ?_⟩
  cases b
  · obtain ⟨a', rfl⟩ : a ∈ range (ι₂ j₁ j₂) := (C.le_mem_left hab).2
    obtain ⟨b', rfl⟩ : b' ∈ range (ι₂ j₁ j₂) := (C.le_mem_right hab).2
    exact h2.le_of_mapsTo (V := V) (U := preimageOpens continuous_ι₂ (preimageOpens hg V ⊓ O₂ hj₁ hj₂)) (fun z hz => hz.1) ((h.2 _ inf_le_right a' b').1.1 hab)
  · obtain ⟨a', rfl⟩ : a ∈ range (ι₁ j₁ j₂) := (C.le_mem_left hab).2
    obtain ⟨b', rfl⟩ : b' ∈ range (ι₁ j₁ j₂) := (C.le_mem_right hab).2
    exact h1.le_of_mapsTo (V := V) (U := preimageOpens continuous_ι₁ (preimageOpens hg V ⊓ O₁ hj₁ hj₂)) (fun z hz => hz.1) ((h.1 _ inf_le_right a' b').1.1 hab)

end

/-- The two pieces, as a family indexed by `Bool` (`true` is the first one). -/
abbrev Pieces (X Y : Type u) : Bool → Type u := fun b => cond b X Y

instance (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] : ∀ b, TopologicalSpace (Pieces X Y b)
  | true => inferInstanceAs (TopologicalSpace X)
  | false => inferInstanceAs (TopologicalSpace Y)

/-- The causalities of the two pieces. -/
def piecesCausality {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (C₁ : Causality X) (C₂ : Causality Y) : ∀ b, Causality (Pieces X Y b)
  | true => C₁
  | false => C₂

variable {X Y : Type u} {W : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

/-- The maps of the two pieces to the amalgam. -/
def ιPieces (j₁ : W → X) (j₂ : W → Y) : ∀ b, Pieces X Y b → Gluing j₁ j₂
  | true => ι₁ j₁ j₂
  | false => ι₂ j₁ j₂

omit [TopologicalSpace W] in
theorem continuous_ιPieces (j₁ : W → X) (j₂ : W → Y) : ∀ b, Continuous (ιPieces j₁ j₂ b)
  | true => continuous_ι₁
  | false => continuous_ι₂

/-- **The amalgam is final**: a causality of the amalgam which restricts to `C₁` and `C₂` has the `≤` of the final causality of the two maps to the amalgam. -/
theorem forget_eq_final {j₁ : W → X} {j₂ : W → Y} {hj₁ : IsOpenEmbedding j₁} {hj₂ : IsOpenEmbedding j₂} {C : Causality (Gluing j₁ j₂)} {C₁ : Causality X} {C₂ : Causality Y}
    (h : IsGluingCausality hj₁ hj₂ C C₁ C₂) :
    C.forget = Causality.final (ιPieces j₁ j₂) (continuous_ιPieces j₁ j₂) (piecesCausality C₁ C₂) :=
  forget_eq_final_of_localIsoLe _ (fun b => match b with | true => h.localIsoLe_ι₁ | false => h.localIsoLe_ι₂) fun y => by
    rcases exists_ι y with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨true, x, hx⟩
    · exact ⟨false, x, hx⟩

end Gluing

end Causal
