import Causal.Category.Germs
import Causal.ErsUniqueness
import Causal.LadderLocal
import Causal.LocalHypotheses
import Causal.Margin
import Causal.Transport.Circle
import Causal.Category.Basic

/-!
# What the germs of a causality see, and what they do not

Target `T-abs-category-germs`, items 2 and 3; layer 1: no model. No paper label is certified. Lecture notes `lectures/ett`, chapter « The categorical
view », for Theorems `thm:arc-local`, `thm:open-local`, `thm:hyp-local` and Definition `def:locally-closed`.

## What is proved

* `IsGermProperty P`: a property `P` of the spaces with a causality is *read on the germs* (*local* in the notes) if it is invariant by isomorphism, passes to the open sets,
  and holds on `M` if each point has an open neighbourhood where it holds. `IsGermProperty.iff_forall_exists`: it holds on `M` iff it holds on a
  neighbourhood of each point. **`IsGermProperty.of_germIso`**: if each germ of `C` is isomorphic to a germ of `D`, and if `D` has the property, so has
  `C`. `IsGermProperty.congr`: two causalities with the same germs, up to isomorphism, have it together.
* The instances: `isGermProperty_causallyArcConnected`, `isGermProperty_causallyOpen`, `isGermProperty_tarentinOn` (tarentin for all the open sets),
  `isGermProperty_noCausalEndpoint` (without end point for all the open sets), `isGermProperty_interiorNeighbours` (strongly tarentin),
  `isGermProperty_leLocallyClosed` (`≤` locally closed).
* **`read_on_germs`**: for two causalities whose germs of `≤` are isomorphic, the five properties of the notes hold for both or for none.
* **What no germ sees**: `germIso_line_circle`, all the germs of the line, and of its quotient by `ℤ`, are isomorphic.
  The line is globally hyperbolic without time loops, on the circle `x ≤ y` for all `x`, `y` (`circle_le`). So **`not_isGermProperty_isCausal`**,
  **`not_isGermProperty_globallyHyperbolic`**.

## Hypothesis checklist

| the notes | here |
|---|---|
| local: invariant by isomorphism, passes to open sets, holds if it holds near each point | ✓ `IsGermProperty` |
| causally arc-connected, on `≤` alone | ✓ `isGermProperty_forget_causallyArcConnected` |
| causally open, strongly tarentin, locally closed | ✓ the three instances |

## SCOPE (disclosed)

* `IsGermProperty` compares spaces in one universe. It is stronger than « the same for two spaces with isomorphic germs »: « `M` is not empty » is only the latter.
* Tarentin (`Causality.Tarentin`) is local: it holds on `M` if it holds near each point. It does not pass to the open sets by its definition, where the
  intervals are those of `M`. This is why the property read on germs is « tarentin for all open sets ». `IsGermProperty.forall_onOpen` does this for
  every local property.
* Causal arc-connectedness has a part on `≪` (`Causality.CausallyArcConnected`); the part on `≤` is that of `C.forget`
  (`Causality.forget_causallyArcConnected_iff`).
* `LeLocallyClosed` is the definition of the notes, for the relations `≤_V` of small open sets. The library's `Causality.LocallyClosedLe` is on `≤_M`.
* The example uses `timelikeLine`, which has the same `≤` as `lightlikeLine`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology

universe u v

namespace Causal

open GluingGeneric

/-! ## 1. Open sets, seen as spaces -/

section OnOpen

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {C : Causality M} {D : Causality N}

/-- An isomorphism between open sets, restricted to a smaller one, is an isomorphism of spaces. -/
theorem exists_isCausalIso_of_chartIso {e : OpenPartialHomeomorph M N} (h : ChartIso C D e) {U : Opens M} (hU : U ≤ chartSource e) :
    ∃ φ : U ≃ₜ chartImage e U, IsCausalIso (GluedCausality.onOpen C U) (GluedCausality.onOpen D (chartImage e U)) φ ∧ ∀ x, (φ x : N) = e x := by
  have hs : ∀ x : U, x.1 ∈ e.source := fun x => hU x.2
  have ht : ∀ y : chartImage e U, e.symm y ∈ U := fun y => by
    obtain ⟨z, -, hz, -, h⟩ := exists_of_mem_chartImage y.2
    rw [h]; exact hz
  let φ : U ≃ₜ chartImage e U :=
    { toFun := fun x => ⟨e x, x, ⟨hs x, x.2⟩, rfl⟩
      invFun := fun y => ⟨e.symm y, ht y⟩
      left_inv := fun x => Subtype.ext (e.left_inv (hs x))
      right_inv := fun y => Subtype.ext (e.right_inv (chartImage_subset_target U y.2))
      continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val hs).subtype_mk _
      continuous_invFun := (e.continuousOn_symm.comp_continuous continuous_subtype_val fun y => chartImage_subset_target U y.2).subtype_mk ht }
  refine ⟨φ, isCausalIso_iff.2 fun V x y => ?_, fun _ => rfl⟩
  have hV : imageOpens (φ.opensCongr V) = chartImage e (imageOpens V) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, rfl⟩ := φ.surjective w
      exact ⟨x, ⟨hs x, x, (mem_opensCongr φ).1 hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, x, hx, rfl⟩, rfl⟩
      exact ⟨φ x, (mem_opensCongr φ).2 hx, rfl⟩
  change (C.le (imageOpens V) x y ↔ D.le (imageOpens (φ.opensCongr V)) (e x) (e y)) ∧
    (C.lt (imageOpens V) x y ↔ D.lt (imageOpens (φ.opensCongr V)) (e x) (e y))
  rw [hV]
  by_cases hxy : x ∈ V ∧ y ∈ V
  · exact h _ ((imageOpens_le V).trans hU) x ⟨x, hxy.1, rfl⟩ y ⟨y, hxy.2, rfl⟩
  · have h1 : ∀ z : U, e z ∈ chartImage e (imageOpens V) → z ∈ V := fun z hz => by
      obtain ⟨w, ⟨hw, hwV⟩, hwz⟩ := hz
      exact val_mem_imageOpens.1 (e.injOn hw (hs z) hwz ▸ hwV)
    exact ⟨⟨fun h => absurd ⟨val_mem_imageOpens.1 (C.le_mem_left h), val_mem_imageOpens.1 (C.le_mem_right h)⟩ hxy,
        fun h => absurd ⟨h1 x (D.le_mem_left h), h1 y (D.le_mem_right h)⟩ hxy⟩,
      fun h => absurd ⟨val_mem_imageOpens.1 (C.lt_mem_left h), val_mem_imageOpens.1 (C.lt_mem_right h)⟩ hxy,
        fun h => absurd ⟨h1 x (D.lt_mem_left h), h1 y (D.lt_mem_right h)⟩ hxy⟩

/-- An open set of an open set is an open set. -/
theorem exists_isCausalIso_onOpen_onOpen (C : Causality M) {W : Opens M} (V : Opens W) {O : Opens M} (hO : O = imageOpens V) :
    ∃ φ : V ≃ₜ O, IsCausalIso (GluedCausality.onOpen (GluedCausality.onOpen C W) V) (GluedCausality.onOpen C O) φ := by
  subst hO
  let φ : V ≃ₜ imageOpens V :=
    { toFun := fun x => ⟨x.1.1, x.1, x.2, rfl⟩
      invFun := fun y => ⟨⟨y.1, imageOpens_le V y.2⟩, val_mem_imageOpens.1 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨φ, isCausalIso_iff.2 fun U x y => ?_⟩
  have hU : imageOpens (φ.opensCongr U) = imageOpens (imageOpens U) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, rfl⟩ := φ.surjective w
      exact ⟨x.1, ⟨x, (mem_opensCongr φ).1 hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨φ x, (mem_opensCongr φ).2 hx, rfl⟩
  change (C.le (imageOpens (imageOpens U)) x y ↔ C.le (imageOpens (φ.opensCongr U)) x y) ∧
    (C.lt (imageOpens (imageOpens U)) x y ↔ C.lt (imageOpens (φ.opensCongr U)) x y)
  rw [hU]
  exact ⟨Iff.rfl, Iff.rfl⟩

end OnOpen

/-! ## 2. The properties read on the germs -/

/-- **A property of the causalities which is read on the germs**: it is invariant by isomorphism, it passes to the open sets, and it holds on a space if
each point has an open neighbourhood where it holds. -/
structure IsGermProperty (P : ∀ {M : Type u} [TopologicalSpace M], Causality M → Prop) : Prop where
  iso : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {C : Causality M} {D : Causality N} {e : M ≃ₜ N}, IsCausalIso C D e → P C → P D
  onOpen : ∀ {M : Type u} [TopologicalSpace M] {C : Causality M}, P C → ∀ W : Opens M, P (GluedCausality.onOpen C W)
  of_cover : ∀ {M : Type u} [TopologicalSpace M] {C : Causality M}, (∀ x, ∃ W : Opens M, x ∈ W ∧ P (GluedCausality.onOpen C W)) → P C

namespace IsGermProperty

variable {P Q : ∀ {M : Type u} [TopologicalSpace M], Causality M → Prop} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {C : Causality M}
  {D : Causality N}

/-- It holds on `M` iff it holds on a neighbourhood of each point. -/
theorem iff_forall_exists (hP : IsGermProperty P) : P C ↔ ∀ x, ∃ W : Opens M, x ∈ W ∧ P (GluedCausality.onOpen C W) :=
  ⟨fun h _ => ⟨⊤, trivial, hP.onOpen h ⊤⟩, hP.of_cover⟩

/-- **A property read on the germs passes from `D` to `C` if each germ of `C` is isomorphic to a germ of `D`.** -/
theorem of_germIso (hP : IsGermProperty P) (h : ∀ x : M, ∃ y : N, GermIso C D x y) (hD : P D) : P C := by
  refine hP.of_cover fun x => ?_
  obtain ⟨_, e, hx, -, he⟩ := h x
  obtain ⟨φ, hφ, -⟩ := exists_isCausalIso_of_chartIso he (U := chartSource e) le_rfl
  exact ⟨chartSource e, hx, hP.iso hφ.symm (hP.onOpen hD _)⟩

/-- **Two causalities with the same germs, up to isomorphism, have such a property together.** -/
theorem congr (hP : IsGermProperty P) (h : ∀ x : M, ∃ y : N, GermIso C D x y) (h' : ∀ y : N, ∃ x : M, GermIso C D x y) : P C ↔ P D :=
  ⟨hP.of_germIso fun y => (h' y).imp fun _ => GermIso.symm, hP.of_germIso h⟩

/-- The same for two causalities on one space, with isomorphic germs at each point. -/
theorem congr_self (hP : IsGermProperty P) {C D : Causality M} (h : ∀ x, GermIso C D x x) : P C ↔ P D := hP.congr (fun x => ⟨x, h x⟩) fun x => ⟨x, h x⟩

/-- **A local property, asked of all the open sets, is read on the germs.** -/
theorem forall_onOpen
    (iso : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {C : Causality M} {D : Causality N} {e : M ≃ₜ N}, IsCausalIso C D e → Q C → Q D)
    (of_cover : ∀ {M : Type u} [TopologicalSpace M] {C : Causality M}, (∀ x, ∃ W : Opens M, x ∈ W ∧ Q (GluedCausality.onOpen C W)) → Q C) :
    IsGermProperty fun {M} _ (C : Causality M) => ∀ W : Opens M, Q (GluedCausality.onOpen C W) where
  iso {M N _ _ C D e} he h W := by
    have hc : ChartIso C D e.toOpenPartialHomeomorph := isCausalIso_iff_chartIso.1 he
    obtain ⟨φ, hφ, -⟩ := exists_isCausalIso_of_chartIso hc (U := e.symm.opensCongr W) fun _ _ => trivial
    have hW : chartImage e.toOpenPartialHomeomorph (e.symm.opensCongr W) = W := by
      rw [chartImage_toOpenPartialHomeomorph, opensCongr_symm_opensCongr]
    have := iso hφ (h _)
    rwa [hW] at this
  onOpen h W V := by
    obtain ⟨φ, hφ⟩ := exists_isCausalIso_onOpen_onOpen _ V rfl
    exact iso hφ.symm (h _)
  of_cover {M _ C} h W := by
    refine of_cover fun x => ?_
    obtain ⟨V, hxV, hV⟩ := h x.1
    refine ⟨traceOpens W V, hxV, ?_⟩
    have e1 : V ⊓ W = imageOpens (traceOpens W V) := (imageOpens_eq_inf rfl).symm
    have e2 : V ⊓ W = imageOpens (traceOpens V W) := by rw [inf_comm]; exact (imageOpens_eq_inf rfl).symm
    obtain ⟨φ, hφ⟩ := exists_isCausalIso_onOpen_onOpen C (traceOpens W V) e1
    obtain ⟨ψ, hψ⟩ := exists_isCausalIso_onOpen_onOpen C (traceOpens V W) e2
    exact iso hφ.symm (iso hψ (hV _))

end IsGermProperty

/-! ## 3. The instances -/

section Instances

variable {M : Type u} [TopologicalSpace M]

/-- **Causal arc-connectedness is read on the germs.** -/
theorem isGermProperty_causallyArcConnected : IsGermProperty.{u} fun C => C.CausallyArcConnected where
  iso h := h.causallyArcConnected_iff.1
  onOpen h _ := Causality.causallyArcConnectedOn_iff_toSubtype.1 (Causality.CausallyArcConnectedOn.mono h le_top)
  of_cover {M _ C} h := by
    refine Causality.LocallyCausallyArcConnected.causallyArcConnected (fun x N hN => ?_) C.absolutelyMinimal
    obtain ⟨W, hxW, hW⟩ := h x
    exact ⟨W ⊓ ⟨interior N, isOpen_interior⟩, ⟨hxW, mem_interior_iff_mem_nhds.2 hN⟩, fun _ hy => interior_subset hy.2,
      Causality.CausallyArcConnectedOn.mono (Causality.causallyArcConnectedOn_iff_toSubtype.2 hW) inf_le_left⟩

/-- **Causal arc-connectedness on `≤` alone, the notion of the notes, is read on the germs.** -/
theorem isGermProperty_forget_causallyArcConnected : IsGermProperty.{u} fun C => C.forget.CausallyArcConnected where
  iso {_ _ _ _ C D _} h hC := isGermProperty_causallyArcConnected.iso (C := C.forget) (D := D.forget)
    (isCausalIso_iff.2 fun V x y => ⟨(isCausalIso_iff.1 h V x y).1, Iff.rfl⟩) hC
  onOpen h W := isGermProperty_causallyArcConnected.onOpen h W
  of_cover h := isGermProperty_causallyArcConnected.of_cover h

/-- **« Causally open » is read on the germs.** -/
theorem isGermProperty_causallyOpen : IsGermProperty.{u} fun C => C.CausallyOpen where
  iso h := h.causallyOpen_iff.1
  onOpen h _ := Causality.causallyOpenOn_iff_toSubtype.1 ⟨fun U V _ hVU => h.1 U V hVU, fun U V _ hVU => h.2 U V hVU⟩
  of_cover {_ _ C} h := Causality.AbsolutelyMinimal.causallyOpen_of_locallyCausallyOpen C.absolutelyMinimal
    (Causality.locallyCausallyOpen_iff.2 fun x => (h x).imp fun _ hW => ⟨hW.1, Causality.causallyOpenOn_iff_toSubtype.2 hW.2⟩)

/-- **« Tarentin for all the open sets » is read on the germs.** -/
theorem isGermProperty_tarentinOn : IsGermProperty.{u} fun C => ∀ W, C.TarentinOn W := by
  have := IsGermProperty.forall_onOpen.{u} (Q := fun C => C.Tarentin) (fun h => h.tarentin_iff.1)
    fun h => Causality.tarentin_of_forall_tarentinOn fun x => (h x).imp fun _ hW => ⟨hW.1, Causality.tarentinOn_iff_toSubtype.2 hW.2⟩
  have e : ∀ {M : Type u} [TopologicalSpace M] (C : Causality M), (∀ W, C.TarentinOn W) ↔ ∀ W, (GluedCausality.onOpen C W).Tarentin :=
    fun C => forall_congr' fun W => Causality.tarentinOn_iff_toSubtype
  exact ⟨fun h hC => (e _).2 (this.iso h ((e _).1 hC)), fun hC W => (e _).2 (this.onOpen ((e _).1 hC) W),
    fun h => (e _).2 (this.of_cover fun x => (h x).imp fun W hW => ⟨hW.1, (e _).1 hW.2⟩)⟩

/-- **« Without end point, for all the open sets » is read on the germs.** -/
theorem isGermProperty_noCausalEndpoint : IsGermProperty.{u} fun {M} _ (C : Causality M) => ∀ W : Opens M, (GluedCausality.onOpen C W).NoCausalEndpoint :=
  IsGermProperty.forall_onOpen.{u} (Q := fun C => C.NoCausalEndpoint) (fun h => h.noCausalEndpoint_iff.1) fun {_ _ C} h => by
    refine Causality.noCausalEndpoint_of_forall_exists_ne fun x => ?_
    obtain ⟨W, hxW, hp, hf⟩ := h x
    refine ⟨W, ?_, ?_⟩
    · by_contra hne
      refine hp ⟨x, hxW⟩ (eq_singleton_iff_unique_mem.2 ⟨⟨_, rfl, (GluedCausality.onOpen C W).le_refl trivial⟩, ?_⟩)
      rintro y ⟨_, rfl, hy⟩
      by_contra hyx
      exact hne ⟨y, fun e => hyx (Subtype.ext e), C.le_mono (imageOpens_le _) hy⟩
    · by_contra hne
      refine hf ⟨x, hxW⟩ (eq_singleton_iff_unique_mem.2 ⟨⟨_, rfl, (GluedCausality.onOpen C W).le_refl trivial⟩, ?_⟩)
      rintro y ⟨_, rfl, hy⟩
      by_contra hyx
      exact hne ⟨y, fun e => hyx (Subtype.ext e), C.le_mono (imageOpens_le _) hy⟩

/-- The interior of the future of a point, in an open set seen as a space. -/
private theorem preimage_interior_Jplus (C : Causality M) {W : Opens M} (U : Opens W) (x : W) :
    Subtype.val ⁻¹' interior (C.Jplus (imageOpens U) {x.1}) = interior ((GluedCausality.onOpen C W).Jplus U {x}) := by
  refine (W.isOpen.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage continuous_subtype_val _).trans (congrArg interior ?_)
  ext y
  simp only [mem_preimage, Precausality.mem_Jplus_singleton]
  exact Iff.rfl

private theorem nonempty_interior_Jplus_iff (C : Causality M) {W : Opens M} (U : Opens W) (x : W) :
    (interior (C.Jplus (imageOpens U) {x.1})).Nonempty ↔ (interior ((GluedCausality.onOpen C W).Jplus U {x})).Nonempty := by
  rw [← preimage_interior_Jplus]
  exact ⟨fun ⟨y, hy⟩ => ⟨⟨y, imageOpens_le U (C.Jplus_subset_carrier (interior_subset hy))⟩, hy⟩, fun ⟨y, hy⟩ => ⟨y.1, hy⟩⟩

/-- **« Strongly tarentin » is read on the germs.** -/
theorem isGermProperty_interiorNeighbours : IsGermProperty.{u} fun C => C.InteriorNeighbours where
  iso {_ _ _ _ _ _ e} h hC U y hy := by
    have hy' : e (e.symm y) = y := e.apply_symm_apply y
    obtain ⟨h1, h2⟩ := hC (e.symm.opensCongr U) (e.symm y) ((mem_opensCongr e.symm).2 hy)
    rw [← opensCongr_symm_opensCongr e U, ← hy', ← image_singleton, h.Jminus_image, h.Jplus_image, ← e.image_interior, ← e.image_interior]
    exact ⟨h1.image e, h2.image e⟩
  onOpen {_ _ C} h W U x hx := by
    obtain ⟨h1, h2⟩ := h (imageOpens U) x (val_mem_imageOpens.2 hx)
    exact ⟨(nonempty_interior_Jplus_iff C.dual U x).1 h1, (nonempty_interior_Jplus_iff C U x).1 h2⟩
  of_cover {_ _ C} h U x hx := by
    obtain ⟨W, hxW, hW⟩ := h x
    obtain ⟨h1, h2⟩ := hW (traceOpens W U) ⟨x, hxW⟩ hx
    have hle : imageOpens (traceOpens W U) ≤ U := by rintro _ ⟨z, hz, rfl⟩; exact hz
    exact ⟨((nonempty_interior_Jplus_iff C.dual (traceOpens W U) ⟨x, hxW⟩).2 h1).mono (interior_mono (C.Jminus_mono_opens hle)),
      ((nonempty_interior_Jplus_iff C (traceOpens W U) ⟨x, hxW⟩).2 h2).mono (interior_mono (C.Jplus_mono_opens hle))⟩

private theorem isClosed_le_comap {N : Type v} [TopologicalSpace N] {C : Causality M} {D : Causality N} {A : Opens M} {B : Opens N} (g : B → A)
    (hg : Continuous g) (h : ∀ x y : B, D.le B x y ↔ C.le A (g x) (g y)) (hA : IsClosed {z : A × A | C.le A z.1 z.2}) :
    IsClosed {z : B × B | D.le B z.1 z.2} := by
  have := hA.preimage (hg.prodMap hg)
  convert this using 1
  ext z
  exact h z.1 z.2

/-- **« `≤` is locally closed » is read on the germs.** -/
theorem isGermProperty_leLocallyClosed : IsGermProperty.{u} fun C => C.LeLocallyClosed where
  iso {_ _ _ _ C D e} h hC y N hN := by
    obtain ⟨V, hxV, hVN, hV⟩ := hC (e.symm y) (e ⁻¹' N) (e.continuous.continuousAt.preimage_mem_nhds (by rwa [e.apply_symm_apply]))
    have hmem : ∀ z : e.opensCongr V, e.symm z ∈ V := fun z => (mem_opensCongr e).1 (by rw [e.apply_symm_apply]; exact z.2)
    refine ⟨e.opensCongr V, by rw [← e.apply_symm_apply y]; exact (mem_opensCongr e).2 hxV, fun z hz => ?_,
      isClosed_le_comap (C := C) (fun z => ⟨e.symm z, hmem z⟩) ((e.symm.continuous.comp continuous_subtype_val).subtype_mk _) (fun z w => ?_) hV⟩
    · have := hVN (hmem ⟨z, hz⟩)
      rwa [mem_preimage, e.apply_symm_apply] at this
    · rw [h.le_iff, e.apply_symm_apply, e.apply_symm_apply]
  onOpen {_ _ C} h W x N hN := by
    obtain ⟨V, hxV, hVN, hV⟩ := h x.1 (Subtype.val '' N) (W.isOpen.isOpenMap_subtype_val.image_mem_nhds hN)
    have hVW : V ≤ W := fun z hz => by obtain ⟨w, -, rfl⟩ := hVN hz; exact w.2
    refine ⟨traceOpens W V, hxV, fun z hz => ?_, isClosed_le_comap (C := C) (fun z => ⟨z.1.1, z.2⟩)
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) (fun z w => ?_) hV⟩
    · obtain ⟨w, hw, e⟩ := hVN hz
      exact Subtype.ext e ▸ hw
    · change C.le (imageOpens (traceOpens W V)) _ _ ↔ _
      rw [imageOpens_traceOpens hVW]
  of_cover {_ _ C} h x N hN := by
    obtain ⟨W, hxW, hW⟩ := h x
    obtain ⟨V, hxV, hVN, hV⟩ := hW ⟨x, hxW⟩ (Subtype.val ⁻¹' N) (continuous_subtype_val.continuousAt.preimage_mem_nhds hN)
    exact ⟨imageOpens V, ⟨_, hxV, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hVN hz,
      isClosed_le_comap (C := GluedCausality.onOpen C W) (fun z => ⟨⟨z.1, imageOpens_le V z.2⟩, val_mem_imageOpens.1 z.2⟩)
        ((continuous_subtype_val.subtype_mk _).subtype_mk _) (fun _ _ => Iff.rfl) hV⟩

/-- **The five properties of the notes are read on the germs of `≤`**: they hold for both causalities or for none, if the germs of `≤` are isomorphic. For
causal arc-connectedness this is the part on `≤`. -/
theorem read_on_germs {N : Type u} [TopologicalSpace N] {C : Causality M} {D : Causality N} (h : ∀ x : M, ∃ y : N, GermIso C.forget D.forget x y)
    (h' : ∀ y : N, ∃ x : M, GermIso C.forget D.forget x y) :
    (C.forget.CausallyArcConnected ↔ D.forget.CausallyArcConnected) ∧ (C.CausallyOpen ↔ D.CausallyOpen) ∧
      ((∀ W, C.TarentinOn W) ↔ ∀ W, D.TarentinOn W) ∧ (C.InteriorNeighbours ↔ D.InteriorNeighbours) ∧ (C.LeLocallyClosed ↔ D.LeLocallyClosed) :=
  ⟨isGermProperty_causallyArcConnected.congr h h', isGermProperty_causallyOpen.congr (C := C.forget) (D := D.forget) h h', isGermProperty_tarentinOn.congr (C := C.forget) (D := D.forget) h h',
    isGermProperty_interiorNeighbours.congr (C := C.forget) (D := D.forget) h h', isGermProperty_leLocallyClosed.congr (C := C.forget) (D := D.forget) h h'⟩

end Instances

/-! ## 4. What no germ sees -/

section Circle

open TransportCircle

attribute [local instance] translations

/-- The quotient of the line by `ℤ`. -/
abbrev LineModZ : Type := MulAction.orbitRel.Quotient Z ℝ

/-- **All the germs of the line and of its quotient by `ℤ` are isomorphic**: one germ for both spaces. -/
theorem germIso_line_circle {D : Causality LineModZ} (hD : LocalIsomorphism timelikeLine D (Quotient.mk (MulAction.orbitRel Z ℝ))) (x : ℝ)
    (q : LineModZ) : GermIso timelikeLine D x q := by
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
  have h : GermIso timelikeLine timelikeLine x y := ⟨(Homeomorph.addRight (y - x)).toOpenPartialHomeomorph, trivial, add_sub_cancel x y,
    isCausalIso_iff_chartIso.1 (timelikeLine_isCausalIso_addRight (y - x))⟩
  exact h.trans (hD.germIso y)

/-- **On the circle every event is before every event.** -/
theorem circle_le {D : Causality LineModZ} (hD : LocalIsomorphism timelikeLine D (Quotient.mk (MulAction.orbitRel Z ℝ))) (p q : LineModZ) :
    D.le ⊤ p q := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective p
  obtain ⟨b, rfl⟩ := Quotient.mk_surjective q
  obtain ⟨n, hn⟩ := exists_int_gt (a - b)
  have e : (Quotient.mk (MulAction.orbitRel Z ℝ) (n + b) : LineModZ) = Quotient.mk (MulAction.orbitRel Z ℝ) b :=
    Quotient.sound (MulAction.orbitRel_apply.2 ⟨Multiplicative.ofAdd n, rfl⟩)
  rw [← e]
  choose V hxV _ hV using hD.2
  have h := (timelikeLine.glues ⊤ (range V) (fun y _ => ⟨V y, ⟨y, rfl⟩, hxV y⟩) ⊤ le_rfl a (n + b)).1
    (show timelikeLine.le ⊤ a (n + b) from ⟨by linarith, fun _ _ => trivial⟩)
  refine le_of_transGen_map h ?_
  rintro c d ⟨_, ⟨y, rfl⟩, h⟩
  exact D.le_mono le_top ((hV y (⊤ ⊓ V y) inf_le_right ⟨_, hD.1.isOpenMap _ (⊤ ⊓ V y).isOpen⟩ rfl c (timelikeLine.le_mem_left h) d
    (timelikeLine.le_mem_right h)).1.1 h)

/-- It has a time loop. -/
theorem circle_not_isCausal {D : Causality LineModZ} (hD : LocalIsomorphism timelikeLine D (Quotient.mk (MulAction.orbitRel Z ℝ))) :
    ¬ D.IsCausal := fun h => by
  have e := h (circle_le hD (Quotient.mk _ 0) (Quotient.mk _ (1 / 2))) (circle_le hD _ _)
  obtain ⟨n, hn⟩ := MulAction.orbitRel_apply.1 (Quotient.exact e)
  have h1 : ((Multiplicative.toAdd n : ℤ) : ℝ) + 1 / 2 = 0 := hn
  have h2 : ((2 * Multiplicative.toAdd n + 1 : ℤ) : ℝ) = (0 : ℤ) := by push_cast; linarith
  have h3 := Int.cast_injective h2
  omega

/-- **What no germ sees**: there are two causalities, all the germs of which are isomorphic, one of them globally hyperbolic without time loop, and the
other one with a time loop. -/
theorem exists_germIso_not_isCausal : ∃ (C : Causality ℝ) (D : Causality LineModZ), (∀ x q, GermIso C D x q) ∧ C.GloballyHyperbolic ∧ C.IsCausal ∧
    ¬ D.IsCausal ∧ ∀ p q, D.le ⊤ p q := by
  obtain ⟨D, hD, -⟩ := existsUnique_causality_circle
  exact ⟨timelikeLine, D, germIso_line_circle hD, timelikeLine_globallyHyperbolic, timelikeLine_globallyHyperbolic.1, circle_not_isCausal hD, circle_le hD⟩

/-- **« Without time loop » is not read on the germs.** -/
theorem not_isGermProperty_isCausal : ¬ IsGermProperty.{0} fun C => C.IsCausal := fun h => by
  obtain ⟨C, D, hg, -, hC, hD, -⟩ := exists_germIso_not_isCausal
  exact hD (h.of_germIso (fun q => ⟨0, (hg 0 q).symm⟩) hC)

/-- **« Globally hyperbolic » is not read on the germs.** -/
theorem not_isGermProperty_globallyHyperbolic : ¬ IsGermProperty.{0} fun C => C.GloballyHyperbolic := fun h => by
  obtain ⟨C, D, hg, hC, -, hD, -⟩ := exists_germIso_not_isCausal
  exact hD (h.of_germIso (fun q => ⟨0, (hg 0 q).symm⟩) hC).1

end Circle

end Causal
