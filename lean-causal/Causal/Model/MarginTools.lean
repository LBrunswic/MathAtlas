import Causal.CausallyPlainLocZ
import Causal.GluingCausality
import Causal.Margin

/-!
# Tools for the table of the examples: what only reads `≤`, and the classical case

Layer 1: no model. No paper label is certified. The modules `Causal.Model.Margin*` say, for the examples of the lecture notes
`lectures/ett`, which of the two local properties of the theory with one relation hold, `Causality.Tarentin` and
`Causality.CausallyOpen`, and which examples are in the *classical case*, `Causality.InteriorNeighbours`. This module has what they share.

## What is proved

* `*.congr_le`: tarentin, causally open, interior neighbours, and `≺` (`Causality.Margin`) only depend on the relations `≤_U`.
* `InteriorNeighboursAt C x`: the classical condition at the point `x`; `interiorNeighbours_iff`.
* `CausallyOpen.tarentin`: in the classical case, causally open implies tarentin.
* `PushUp.classical`: push-up and chronal neighbours give the four facts: tarentin, causally open, interior neighbours, `≪ = ≺`.
* **`pushUp_iff_causallyOpen_and_margin`, `causallyPlain_iff_causallyOpen_and_margin`**: if each point has chronal neighbours, push-up
  (plainness, on a T1 space) is equivalent to « causally open, and `≪ = ≺` ». Causally open alone is not enough
  (`Causal.Model.MarginBubble`).
* On an open set `W`, seen as a spacetime (`GluedCausality.onOpen`): causally open and interior neighbours pass to `W`
  (`CausallyOpen.onOpen`, `InteriorNeighbours.onOpen`), and `≺` of `W` is `≺` of `M` (`margin_onOpen_iff`).
  `causallyOpen_of_onOpen`: to have `J^±_U(V)` open for all `U`, it suffices to have `J^±(V)` open in each spacetime `U`.

## Hypothesis checklist

| the notes | here |
|---|---|
| strongly tarentin (`def:strongly-tarentin`) | `ChronalNeighbours`, the same condition on every open set |
| push-up, causally plain | ✓ `PushUp`, `CausallyPlain` |
| `M` Hausdorff with a countable basis | ⚠ weakened: T1 in `causallyPlain_iff_causallyOpen_and_margin`, nothing elsewhere |

## SCOPE (disclosed)

* That tarentin alone passes to the open sets is not stated. It does with the two other properties (`CausallyOpen.tarentin`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace

universe u

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C D : Causality M} {U : Opens M} {x y : M}

/-! ## 1. What only reads `≤` -/

section CongrLe

variable (h : ∀ (U : Opens M) (x y : M), C.le U x y ↔ D.le U x y)
include h

theorem Jplus_congr_le (U : Opens M) (A : Set M) : C.Jplus U A = D.Jplus U A := by
  ext y; simp [Precausality.mem_Jplus, h]

theorem Jminus_congr_le (U : Opens M) (A : Set M) : C.Jminus U A = D.Jminus U A := by
  ext y; simp [Precausality.mem_Jminus, h]

/-- Tarentin only depends on `≤`. -/
theorem tarentin_congr_le : C.Tarentin ↔ D.Tarentin := by
  simp only [Tarentin, openDiamond, diamond, Jplus_congr_le h, Jminus_congr_le h]

/-- Causally open only depends on `≤`. -/
theorem causallyOpen_congr_le : C.CausallyOpen ↔ D.CausallyOpen := by
  simp only [CausallyOpen, Jplus_congr_le h, Jminus_congr_le h]

/-- The classical case only depends on `≤`. -/
theorem interiorNeighbours_congr_le : C.InteriorNeighbours ↔ D.InteriorNeighbours := by
  simp only [InteriorNeighbours, Jplus_congr_le h, Jminus_congr_le h]

/-- `≺` only depends on `≤`. -/
theorem margin_congr_le : C.Margin U x y ↔ D.Margin U x y := by
  simp only [Margin, Jplus_congr_le h]

end CongrLe

/-! ## 2. The classical case at a point -/

/-- **The classical condition at the point `x`**: in every open `U ∋ x`, the past and the future of `x` have a non-empty interior. -/
def InteriorNeighboursAt (C : Causality M) (x : M) : Prop :=
  ∀ U : Opens M, x ∈ U → (interior (C.Jminus U {x})).Nonempty ∧ (interior (C.Jplus U {x})).Nonempty

theorem interiorNeighbours_iff : C.InteriorNeighbours ↔ ∀ x, C.InteriorNeighboursAt x :=
  ⟨fun h x U hx => h U x hx, fun h U x hx => h x U hx⟩

/-- A point with a chronological past and a chronological future in each open set around it satisfies the classical condition. -/
theorem interiorNeighboursAt_of_lt (h : ∀ U : Opens M, x ∈ U → (∃ p, C.lt U p x) ∧ ∃ q, C.lt U x q) : C.InteriorNeighboursAt x := by
  intro U hx
  obtain ⟨⟨p, hp⟩, q, hq⟩ := h U hx
  exact ⟨⟨p, interior_maximal (fun z hz => by simpa using C.le_of_lt hz) (C.isOpen_lt_left U x) hp⟩,
    ⟨q, interior_maximal (fun z hz => by simpa using C.le_of_lt hz) (C.isOpen_lt_right U x) hq⟩⟩

/-- **In the classical case, causally open implies tarentin.** -/
theorem CausallyOpen.tarentin (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) : C.Tarentin :=
  (tarentin_congr_le (D := C.chronology hO hI) fun _ _ _ => Iff.rfl).2 (chronology_chronalNeighbours hO hI).tarentin

/-! ## 3. Push-up and plainness -/

/-- **Push-up and chronal neighbours give the classical case**: tarentin, causally open, interior neighbours, and `≪` is `≺`. -/
theorem PushUp.classical (hP : C.PushUp) (hN : C.ChronalNeighbours) :
    C.Tarentin ∧ C.CausallyOpen ∧ C.InteriorNeighbours ∧ ∀ U x y, C.lt U x y ↔ C.Margin U x y :=
  ⟨hN.tarentin, hP.causallyOpen_of_chronalNeighbours hN, interiorNeighbours_of_chronalNeighbours hN, fun _ _ _ => lt_iff_margin hP hN⟩

/-- **With chronal neighbours, push-up is « causally open, and `≪ = ≺` ».** -/
theorem pushUp_iff_causallyOpen_and_margin (hN : C.ChronalNeighbours) :
    C.PushUp ↔ C.CausallyOpen ∧ ∀ U x y, C.lt U x y ↔ C.Margin U x y := by
  refine ⟨fun hP => ⟨(hP.classical hN).2.1, (hP.classical hN).2.2.2⟩, fun ⟨hO, h⟩ => ?_⟩
  have hI := interiorNeighbours_of_chronalNeighbours hN
  have hP := pushUp_iff.1 (chronology_pushUp hO hI)
  refine pushUp_iff.2 fun U a b c => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · exact (h U a c).2 ((hP U).1 ((h U a b).1 h1) h2)
  · exact (h U a c).2 ((hP U).2 h1 ((h U b c).1 h2))

/-- **With chronal neighbours, on a T1 space, plainness is « causally open, and `≪ = ≺` ».** -/
theorem causallyPlain_iff_causallyOpen_and_margin [T1Space M] (hN : C.ChronalNeighbours) :
    C.CausallyPlain ↔ C.CausallyOpen ∧ ∀ U x y, C.lt U x y ↔ C.Margin U x y :=
  ⟨fun h => (pushUp_iff_causallyOpen_and_margin hN).1 (pushUp_of_causallyPlain_of_absolutelyMinimal C.absolutelyMinimal h),
    fun h => ((pushUp_iff_causallyOpen_and_margin hN).2 h).causallyPlain_of_chronalNeighbours hN⟩

/-! ## 4. Open sets -/

section OnOpen

variable {W : Opens M}

theorem Jplus_onOpen (V : Opens W) (A : Set W) :
    Subtype.val '' (GluedCausality.onOpen C W).Jplus V A = C.Jplus (imageOpens V) (Subtype.val '' A) := by
  ext y
  constructor
  · rintro ⟨y, ⟨x, hx, hxy⟩, rfl⟩
    exact ⟨x, ⟨x, hx, rfl⟩, hxy⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
    obtain ⟨y, -, rfl⟩ := C.le_mem_right hxy
    exact ⟨y, ⟨x, hx, hxy⟩, rfl⟩

theorem Jminus_onOpen (V : Opens W) (A : Set W) :
    Subtype.val '' (GluedCausality.onOpen C W).Jminus V A = C.Jminus (imageOpens V) (Subtype.val '' A) :=
  Jplus_onOpen (C := C.dual) V A

private theorem isOpen_of_image {A : Set W} (h : IsOpen (Subtype.val '' A)) : IsOpen A := by
  have := h.preimage (continuous_subtype_val (p := (· ∈ W)))
  rwa [preimage_image_eq _ Subtype.val_injective] at this

private theorem image_interior (A : Set W) : Subtype.val '' interior A = interior (Subtype.val '' A) :=
  (W.isOpen.isOpenMap_subtype_val.image_interior_subset A).antisymm fun x hx => by
    obtain ⟨z, hz, rfl⟩ := interior_subset hx
    exact ⟨z, mem_interior.2 ⟨Subtype.val ⁻¹' interior (Subtype.val '' A), fun w hw => by
      obtain ⟨w', hw', e⟩ := interior_subset hw
      exact Subtype.ext e ▸ hw', isOpen_interior.preimage continuous_subtype_val, hx⟩, rfl⟩

/-- An open set of a causally open spacetime is causally open. -/
theorem CausallyOpen.onOpen (h : C.CausallyOpen) (W : Opens M) : (GluedCausality.onOpen C W).CausallyOpen := by
  refine ⟨fun U V hVU => isOpen_of_image ?_, fun U V hVU => isOpen_of_image ?_⟩
  · rw [Jplus_onOpen]; exact h.1 _ (imageOpens V) (image_mono hVU)
  · rw [Jminus_onOpen]; exact h.2 _ (imageOpens V) (image_mono hVU)

/-- The classical case passes to the open sets. -/
theorem InteriorNeighbours.onOpen (h : C.InteriorNeighbours) (W : Opens M) : (GluedCausality.onOpen C W).InteriorNeighbours := by
  intro U x hx
  have := h (imageOpens U) x ⟨x, hx, rfl⟩
  rw [← image_singleton, ← Jplus_onOpen, ← Jminus_onOpen, ← image_interior, ← image_interior, image_nonempty, image_nonempty] at this
  exact this

/-- The relation `≺` of an open set `W`, seen as a spacetime, is that of `M`. -/
theorem margin_onOpen_iff {V : Opens W} {x y : W} : (GluedCausality.onOpen C W).Margin V x y ↔ C.Margin (imageOpens V) x y := by
  rw [Margin, Margin, ← image_singleton, ← Jplus_onOpen, ← image_interior]
  exact (Subtype.val_injective.mem_set_image).symm

/-- **Causally open, from each open set seen as a spacetime**: it suffices that the future and the past of an open set be open in
each spacetime `U`. -/
theorem causallyOpen_of_onOpen (h : ∀ U : Opens M, ∀ V : Set U, IsOpen V →
    IsOpen ((GluedCausality.onOpen C U).Jplus ⊤ V) ∧ IsOpen ((GluedCausality.onOpen C U).Jminus ⊤ V)) : C.CausallyOpen := by
  have e : ∀ U : Opens M, imageOpens (⊤ : Opens U) = U := fun U => by
    ext z; exact ⟨fun ⟨w, _, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨z, hz⟩, trivial, rfl⟩⟩
  have e' : ∀ U V : Opens M, V ≤ U → (Subtype.val '' (Subtype.val ⁻¹' (V : Set M) : Set U)) = V := fun U V hVU => by
    rw [image_preimage_eq_inter_range, Subtype.range_coe]; exact inter_eq_left.2 hVU
  refine ⟨fun U V hVU => ?_, fun U V hVU => ?_⟩
  · have := U.isOpen.isOpenMap_subtype_val _ (h U (Subtype.val ⁻¹' V) (V.isOpen.preimage continuous_subtype_val)).1
    rwa [Jplus_onOpen, e, e' U V hVU] at this
  · have := U.isOpen.isOpenMap_subtype_val _ (h U (Subtype.val ⁻¹' V) (V.isOpen.preimage continuous_subtype_val)).2
    rwa [Jminus_onOpen, e, e' U V hVU] at this

end OnOpen

end Causality

end Causal
