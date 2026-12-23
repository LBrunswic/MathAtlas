import Causal.Generated
import Mathlib.Order.BourbakiWitt

/-!
# Tools on gluing, below the constructors

No label of `ETT.tex` is certified by this file. The general lemmas on absolute minimality that read
no morphism and no constructor, stated on precausalities. They stand below `Causal.Local`, so that
the module of each constructor of a causality can prove that what it builds glues
(`lean-causal/docs/GLUING-DESIGN.md`, § 4, step 1).

* `GluingGeneric.transGen_of_image`: a chain whose steps live in `f '' s` comes from a chain
  upstairs. (`GluingGeneric.transGen_flatten` is in `Causal.Generated`, which uses it.)
* `Precausality.absolutelyMinimalOn_congr`: absolute minimality of `W` reads only the relations of
  the opens of `W`.
* `Precausality.absolutelyMinimalOn_of_supported`, **locality of the hereditary form**: relations
  carried by one open `W`, plus the diagonal, and hereditarily minimal inside `W`, are hereditarily
  minimal; `absolutelyMinimalOn_of_supported_of_le`, its counterpart for the opens above `W`.
* `Precausality.absolutelyMinimalOn_of_subsingleton`.
* **The jump lemma** `Precausality.AbsolutelyMinimalOn.mem_of_le_sup`: an absolutely minimal relation
  in `A ⊔ B` never leaves `A` when `A`, `B` are open and their closures do not meet in `W`;
  `mem_of_le_sup_of_disjoint`, the hereditary instance `W = A ⊔ B`.
* `Precausality.dual_absolutelyMinimalOn_all`: time reversal.

## SCOPE (disclosed)

* Moved from `Causal.GluingGeneric.Basic` (T-abs-gluing-pre-constructors): names, statements and
  proofs unchanged.
* `Mathlib.Order.BourbakiWitt` is imported for no lemma: it is among the imports of
  `Causal.GluingGeneric.Basic`, and with it the order of `Set M` in `mem_of_le_sup_of_disjoint` is
  found by the same instance as before the move, so that no type changes, even up to instances.
* `M` is any topological space: neither Hausdorff nor second countable is asked.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation

universe u

variable {M : Type u} [TopologicalSpace M]

/-! ### Tools on chains -/

namespace GluingGeneric

/-- A chain downstairs whose steps start in `f '' s` and which joins two points of `f '' s` comes
from a chain upstairs, when every step between images of points of `s` lifts. -/
theorem transGen_of_image {α : Type*} {β : Type*} {f : α → β} {s : Set α} {r : β → β → Prop}
    {r' : α → α → Prop} (hr : ∀ c d, r c d → c ∈ f '' s)
    (hstep : ∀ x ∈ s, ∀ y ∈ s, r (f x) (f y) → r' x y) {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (h : TransGen r (f a) (f b)) : TransGen r' a b := by
  suffices key : ∀ q, TransGen r (f a) q → ∀ b ∈ s, f b = q → TransGen r' a b from
    key _ h b hb rfl
  intro q hq
  induction hq with
  | single hl =>
    intro b hb e
    subst e
    exact TransGen.single (hstep a ha b hb hl)
  | tail _ hl ih =>
    intro b hb e
    subst e
    obtain ⟨c₀, hc₀, rfl⟩ := hr _ _ hl
    exact (ih c₀ hc₀ rfl).tail (hstep c₀ hc₀ b hb hl)

end GluingGeneric

/-! ### Precausalities: congruence, locality, the jump lemma -/

namespace Precausality

variable {P Q : Precausality M} {W : Opens M}

/-- Absolute minimality of `W` reads only the relations of the open subsets of `W`. -/
theorem absolutelyMinimalOn_congr
    (h : ∀ V : Opens M, V ≤ W → ∀ x y, (P.le V x y ↔ Q.le V x y) ∧ (P.lt V x y ↔ Q.lt V x y)) :
    P.AbsolutelyMinimalOn W ↔ Q.AbsolutelyMinimalOn W := by
  have key : ∀ P Q : Precausality M, (∀ V : Opens M, V ≤ W → ∀ x y,
      (P.le V x y ↔ Q.le V x y) ∧ (P.lt V x y ↔ Q.lt V x y)) →
      P.AbsolutelyMinimalOn W → Q.AbsolutelyMinimalOn W := by
    intro P Q h hP S hS V hV x y
    refine ⟨fun hxy => ?_, fun hxy => ?_⟩
    · refine TransGen.mono ?_ ((hP S hS V hV x y).1 ((h V hV x y).1.2 hxy))
      rintro a b ⟨O, hO, hab⟩
      exact ⟨O, hO, (h _ (inf_le_left.trans hV) a b).1.1 hab⟩
    · refine TransGen.mono ?_ ((hP S hS V hV x y).2 ((h V hV x y).2.2 hxy))
      rintro a b ⟨O, hO, hab⟩
      exact ⟨O, hO, (h _ (inf_le_left.trans hV) a b).2.1 hab⟩
  exact ⟨key P Q h, key Q P fun V hV x y => ⟨(h V hV x y).1.symm, (h V hV x y).2.symm⟩⟩

/-- Time reversal preserves the hereditary form, both ways. -/
theorem dual_absolutelyMinimalOn_all :
    (∀ W : Opens M, P.dual.AbsolutelyMinimalOn W) ↔ ∀ W : Opens M, P.AbsolutelyMinimalOn W :=
  forall_congr' fun _ => dual_absolutelyMinimalOn

/-- **Locality of the hereditary form, one open set.** If every relation of `P` in an open `V` is
a relation in `V ⊓ W`, or (causal) the diagonal of `V`, and `P` is absolutely minimal on every
open subset of `W`, then `P` is absolutely minimal on every open set. -/
theorem absolutelyMinimalOn_of_supported
    (hle : ∀ (V : Opens M) (x y : M), P.le V x y → x = y ∨ P.le (V ⊓ W) x y)
    (hlt : ∀ (V : Opens M) (x y : M), P.lt V x y → P.lt (V ⊓ W) x y)
    (hW : ∀ W' : Opens M, W' ≤ W → P.AbsolutelyMinimalOn W') (W' : Opens M) :
    P.AbsolutelyMinimalOn W' := by
  intro S hS V hV x y
  have hS' : ∀ z ∈ W' ⊓ W, ∃ O ∈ S, z ∈ O := fun z hz => hS z hz.1
  have hVW : V ⊓ W ≤ W' ⊓ W := inf_le_inf_right _ hV
  have hmono : ∀ O : Opens M, V ⊓ W ⊓ O ≤ V ⊓ O := fun O => inf_le_inf_right O inf_le_left
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · rcases hle V x y hxy with rfl | h
    · have hx := P.le_mem_left hxy
      obtain ⟨O, hO, hxO⟩ := hS x (hV hx)
      exact TransGen.single ⟨O, hO, P.le_refl ⟨hx, hxO⟩⟩
    · refine TransGen.mono ?_ ((hW _ inf_le_right S hS' _ hVW x y).1 h)
      rintro a b ⟨O, hO, hab⟩
      exact ⟨O, hO, P.le_mono (hmono O) hab⟩
  · refine TransGen.mono ?_ ((hW _ inf_le_right S hS' _ hVW x y).2 (hlt V x y hxy))
    rintro a b ⟨O, hO, hab⟩
    exact ⟨O, hO, P.lt_mono (hmono O) hab⟩

/-- The M-only counterpart: under the same support condition, absolute minimality of `W` passes
to every open `W' ⊇ W` (and so to `M`). -/
theorem absolutelyMinimalOn_of_supported_of_le
    (hle : ∀ (V : Opens M) (x y : M), P.le V x y → x = y ∨ P.le (V ⊓ W) x y)
    (hlt : ∀ (V : Opens M) (x y : M), P.lt V x y → P.lt (V ⊓ W) x y)
    (hW : P.AbsolutelyMinimalOn W) {W' : Opens M} (hWW' : W ≤ W') : P.AbsolutelyMinimalOn W' := by
  intro S hS V hV x y
  have hS' : ∀ z ∈ W, ∃ O ∈ S, z ∈ O := fun z hz => hS z (hWW' hz)
  have hmono : ∀ O : Opens M, V ⊓ W ⊓ O ≤ V ⊓ O := fun O => inf_le_inf_right O inf_le_left
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · rcases hle V x y hxy with rfl | h
    · have hx := P.le_mem_left hxy
      obtain ⟨O, hO, hxO⟩ := hS x (hV hx)
      exact TransGen.single ⟨O, hO, P.le_refl ⟨hx, hxO⟩⟩
    · refine TransGen.mono ?_ ((hW S hS' _ inf_le_right x y).1 h)
      rintro a b ⟨O, hO, hab⟩
      exact ⟨O, hO, P.le_mono (hmono O) hab⟩
  · refine TransGen.mono ?_ ((hW S hS' _ inf_le_right x y).2 (hlt V x y hxy))
    rintro a b ⟨O, hO, hab⟩
    exact ⟨O, hO, P.lt_mono (hmono O) hab⟩

/-- On a subsingleton space every precausality is absolutely minimal on every open set. -/
theorem absolutelyMinimalOn_of_subsingleton [Subsingleton M] (P : Precausality M)
    (W : Opens M) : P.AbsolutelyMinimalOn W := by
  intro S hS V hV x y
  have key : x ∈ V → ∃ O ∈ S, V ⊓ O = V := by
    intro hx
    obtain ⟨O, hO, hxO⟩ := hS x (hV hx)
    refine ⟨O, hO, inf_eq_left.2 fun z _ => ?_⟩
    rwa [Subsingleton.elim z x]
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · obtain ⟨O, hO, hVO⟩ := key (P.le_mem_left hxy)
    exact TransGen.single ⟨O, hO, by rwa [hVO]⟩
  · obtain ⟨O, hO, hVO⟩ := key (P.lt_mem_left hxy)
    exact TransGen.single ⟨O, hO, by rwa [hVO]⟩

/-- **The jump lemma.** Let `P` be absolutely minimal on `W` and `A`, `B` open subsets of `W` whose
closures do not meet in `W` (so `A`, `B` are disjoint). A relation in `A ⊔ B` starting in `A`
ends in `A`. -/
theorem AbsolutelyMinimalOn.mem_of_le_sup (h : P.AbsolutelyMinimalOn W) {A B : Opens M}
    (hA : A ≤ W) (hB : B ≤ W)
    (hcl : ∀ z ∈ W, z ∉ closure (A : Set M) ∨ z ∉ closure (B : Set M)) {x y : M} (hx : x ∈ A) :
    (P.le (A ⊔ B) x y → y ∈ A) ∧ (P.lt (A ⊔ B) x y → y ∈ A) := by
  let O₁ : Opens M := ⟨(closure (B : Set M))ᶜ, isClosed_closure.isOpen_compl⟩
  let O₂ : Opens M := ⟨(closure (A : Set M))ᶜ, isClosed_closure.isOpen_compl⟩
  have hS : ∀ z ∈ W, ∃ O ∈ ({O₁, O₂} : Set (Opens M)), z ∈ O := by
    intro z hz
    rcases hcl z hz with h' | h'
    · exact ⟨O₂, by simp, h'⟩
    · exact ⟨O₁, by simp, h'⟩
  have hsup : A ⊔ B ≤ W := sup_le hA hB
  -- one step from a point of `A` ends in `A`
  have step : ∀ a b, a ∈ A → (∃ O ∈ ({O₁, O₂} : Set (Opens M)),
      b ∈ (A ⊔ B) ⊓ O ∧ a ∈ (A ⊔ B) ⊓ O) → b ∈ A := by
    rintro a b ha ⟨O, hO, hb, ha'⟩
    rcases hO with rfl | hO
    · rcases Opens.mem_sup.1 hb.1 with hbA | hbB
      · exact hbA
      · exact absurd (subset_closure hbB) (hb.2 : b ∉ closure (B : Set M))
    · rw [mem_singleton_iff] at hO
      subst hO
      exact absurd (subset_closure ha) (ha'.2 : a ∉ closure (A : Set M))
  have chain : ∀ r : Opens M → M → M → Prop, (∀ {V a b}, r V a b → a ∈ V ∧ b ∈ V) → ∀ b,
      TransGen (fun a b => ∃ O ∈ ({O₁, O₂} : Set (Opens M)), r ((A ⊔ B) ⊓ O) a b) x b →
        b ∈ A := by
    intro r hr b hb
    induction hb with
    | single hl =>
      obtain ⟨O, hO, hl⟩ := hl
      exact step _ _ hx ⟨O, hO, (hr hl).2, (hr hl).1⟩
    | tail _ hl ih =>
      obtain ⟨O, hO, hl⟩ := hl
      exact step _ _ ih ⟨O, hO, (hr hl).2, (hr hl).1⟩
  exact ⟨fun hxy => chain P.le (fun h => ⟨P.le_mem_left h, P.le_mem_right h⟩) y
      ((h _ hS _ hsup x y).1 hxy),
    fun hxy => chain P.lt (fun h => ⟨P.lt_mem_left h, P.lt_mem_right h⟩) y
      ((h _ hS _ hsup x y).2 hxy)⟩

/-- The jump lemma in the hereditary form: `W = A ⊔ B`. -/
theorem AbsolutelyMinimalOn.mem_of_le_sup_of_disjoint {A B : Opens M}
    (h : P.AbsolutelyMinimalOn (A ⊔ B)) (hAB : Disjoint (A : Set M) B) {x y : M} (hx : x ∈ A) :
    (P.le (A ⊔ B) x y → y ∈ A) ∧ (P.lt (A ⊔ B) x y → y ∈ A) := by
  refine h.mem_of_le_sup le_sup_left le_sup_right (fun z hz => ?_) hx
  rcases Opens.mem_sup.1 hz with hzA | hzB
  · exact Or.inr fun hzB => Set.disjoint_left.1 (hAB.closure_right A.isOpen) hzA hzB
  · exact Or.inl fun hzA => Set.disjoint_left.1 (hAB.closure_left B.isOpen) hzA hzB

end Precausality

end Causal
