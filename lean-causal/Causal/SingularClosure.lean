import Causal.CurveComponents
import Causal.GluingCausality
import Causal.GXStructure
import Causal.Lines
import Causal.InteriorChronology

/-!
# The closure criterion along a closed set

Target `T-abs-singular-causal-criterion` (`programme/roadmap.toml`; layer 1: no model is imported). No label of ETT is certified; cited:
`prop:GX_sing_espace_temps_topo`, `rem:hypotheses_proposition_prop_gx` — `ETT.tex:635`. The question is the author's (DEC-341): when does the causality of the
regular locus extend to the singular locus in one way?

`S` is a closed set of a space `M`, `C` a causality, and `U ∖ S` is `Causality.away hS U`. For `a, b ∈ U`, `Causality.IsRegularLimit C hS U a b` says that `(a, b)` is a limit of pairs
related in `U ∖ S`.

> **The criterion** (`Causality.IsClosureAlong C hS`). Each point of `S` has a basis of open neighbourhoods `U` for which `a ≤_U b` if and only if `(a, b)` is in the closure, in `U × U`, of
> the relation `≤` of `U ∖ S`.

## What is proved (no `sorry` in this file)

1. **Uniqueness of `≤`**: `Causality.le_iff_of_isClosureAlong`. Two causalities with the same `≤` on the open sets off `S`, both with the criterion, have the same `≤` on every open set. The two bases
   need not be the same. The two halves of the criterion do different things (`Causality.le_imp_of_dense_closed`): if the relations of `C₁` are limits of regular ones, and the limits of regular
   relations are relations of `C₂`, then `≤` of `C₁` is contained in `≤` of `C₂`.
2. **`≪` is not determined** (`Causality.hollow`): with the same `≤`, `≪` can be kept off `S` only. It is determined when both causalities are causally arc-connected, have push-up, and
   chronal futures at every point (`E0LM.LocZplus`): `Causality.eq_of_isClosureAlong`. Then `≪_U` is the interior of `≤_U`. If the `≪` off `S` is given too, no chronal futures are needed:
   `Causality.eq_of_isClosureAlong_of_lt` (`Causal.SingularClosure.Chronology`).
3. **Existence, exactly** (`Causality.exists_isClosureAlong_iff`): the causality of `M ∖ S` extends to one with the criterion if and only if, for some basis at the points of `S`, the limits of regular
   relations are transitive on each `U` of the basis, and each of them is a chain of smaller ones for every cover of `U`. Transitivity can fail: `timelikeLine_no_closure`, the timelike line with
   `S = {0}`, which separates it.
4. **Density** (`Causality.AvoidsChronally.isRegularLimit_of_le`): if `M ∖ S` is dense, `C` has push-up and chronal futures at every point, and near the points of `S` two chronally related regular points are causally
   related off `S` (`Causality.AvoidsChronally`), then on **every** open set the relations are limits of regular ones. The last hypothesis is automatic when nothing outside `S` is before a point of `S`
   (`Causality.avoidsChronally_of_past`). If a point of `S` has no past but itself, causal arc-connectedness is enough (`Causality.isRegularLimit_of_no_past`).
5. **Morphisms** (`Causality.le_map_of_limit`): a continuous map which respects `≤` near each point off a closed set `Z` respects it everywhere, if the relations of the source are limits of relations off `Z` and
   the target is locally causally closed at the image of `Z`.
6. **The curves that avoid `S`** (`Causality.not_isClosureAlong_relativeTo`): their causality fails the criterion as soon as a point of `S` is before another point.

## SCOPE (disclosed)

* The criterion reads the topology, `S` and `≤`, and no coordinates. By its form it passes to the open subsets of `M`, it may be checked on the members of an open cover, and it goes through homeomorphisms.
* « A basis », not « every small open set »: on a small open set which is not convex `≤_U` need not be closed in `U × U`. Two bases for which it holds give the same `≤` (`Causality.le_iff_of_isClosureAlong`).
* The complement of `S` is then dense (`Causality.dense_compl_of_isDenseAlong`, `Causal.SingularClosure.Chronology`): it is not a separate hypothesis on `S`.
* The condition of `Causality.exists_isClosureAlong_iff` rewrites the question on the regular part; it is not an easy test. The extension it builds has no `≪` at the points of `S`, and is not claimed to be causally arc-connected.
* 5 is close to `BranchedMorphisms.locMonoAt_of_axisApprox`, which asks causal arc-connectedness of the source, and limits for the relations between two points of `Z` only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Relation

universe u v

variable {M : Type u} [TopologicalSpace M] {S : Set M}

omit [TopologicalSpace M] in
/-- Chains of chains. -/
theorem transGen_of_forall {r s : M → M → Prop} (h : ∀ a b, r a b → TransGen s a b) {x y : M} (hxy : TransGen r x y) :
    TransGen s x y := by
  induction hxy with
  | single h1 => exact h _ _ h1
  | tail _ h1 ih => exact ih.trans (h _ _ h1)

namespace Causality

/-- `U ∖ S`, as an open set. -/
def away (hS : IsClosed S) (U : Opens M) : Opens M := U ⊓ ⟨Sᶜ, hS.isOpen_compl⟩

variable {hS : IsClosed S} {C C₁ C₂ : Causality M} {U V : Opens M} {a b c : M}

theorem mem_away : a ∈ away hS U ↔ a ∈ U ∧ a ∉ S := Iff.rfl

theorem away_le : away hS U ≤ U := inf_le_left

theorem away_mono (h : V ≤ U) : away hS V ≤ away hS U := inf_le_inf_right _ h

theorem away_le_top : away hS U ≤ away hS ⊤ := away_mono le_top

theorem away_inf_le (V O : Opens M) : away hS V ⊓ O ≤ away hS (V ⊓ O) := fun _ hz ↦ ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩

theorem away_eq_self (h : U ≤ away hS ⊤) : away hS U = U := le_antisymm away_le fun _ hx ↦ ⟨hx, (h hx).2⟩

variable (C hS) in
/-- `(a, b)` is a limit, in `U × U`, of pairs related in `U ∖ S`. -/
def IsRegularLimit (U : Opens M) (a b : M) : Prop :=
  a ∈ U ∧ b ∈ U ∧ (a, b) ∈ closure {z : M × M | C.le (away hS U) z.1 z.2}

theorem IsRegularLimit.mono (h : C.IsRegularLimit hS V a b) (hVU : V ≤ U) : C.IsRegularLimit hS U a b :=
  ⟨hVU h.1, hVU h.2.1, closure_mono (fun _ hz ↦ C.le_mono (away_mono hVU) hz) h.2.2⟩

theorem isRegularLimit_of_le_away (h : C.le (away hS U) a b) : C.IsRegularLimit hS U a b :=
  ⟨(C.le_mem_left h).1, (C.le_mem_right h).1, subset_closure h⟩

theorem isRegularLimit_congr (h : ∀ U ≤ away hS ⊤, ∀ x y, C₁.le U x y ↔ C₂.le U x y) :
    C₁.IsRegularLimit hS U a b ↔ C₂.IsRegularLimit hS U a b := by
  have : {z : M × M | C₁.le (away hS U) z.1 z.2} = {z | C₂.le (away hS U) z.1 z.2} := ext fun z ↦ h _ away_le_top _ _
  rw [IsRegularLimit, IsRegularLimit, this]

/-- When `M ∖ S` is dense every point is a limit of regular ones. -/
theorem isRegularLimit_refl (hd : Dense Sᶜ) (ha : a ∈ U) : C.IsRegularLimit hS U a a := by
  refine ⟨ha, ha, mem_closure_iff_nhds.2 fun N hN ↦ ?_⟩
  have h1 : (fun x : M ↦ (x, x)) ⁻¹' N ∈ 𝓝 a := (continuous_id.prodMk continuous_id).continuousAt.preimage_mem_nhds hN
  obtain ⟨x, ⟨hxN, hxU⟩, hxS⟩ := mem_closure_iff_nhds.1 (hd a) _ (inter_mem h1 (U.isOpen.mem_nhds ha))
  exact ⟨(x, x), hxN, C.le_refl ⟨hxU, hxS⟩⟩

/-! ### The criterion -/

variable (C hS) in
/-- **The closure criterion along `S`**: each point of `S` has a basis of open neighbourhoods `U` on which `≤_U` is the closure in `U × U` of the `≤` of `U ∖ S`. -/
def IsClosureAlong : Prop := ∀ x ∈ S, ∀ N ∈ 𝓝 x, ∃ U : Opens M, x ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ a b, C.le U a b ↔ C.IsRegularLimit hS U a b

variable (C hS) in
/-- The first half: near `S` every relation is a limit of regular ones. -/
def IsDenseAlong : Prop := ∀ x ∈ S, ∀ N ∈ 𝓝 x, ∃ U : Opens M, x ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ a b, C.le U a b → C.IsRegularLimit hS U a b

variable (C hS) in
/-- The second half: near `S` every limit of regular relations is a relation. -/
def IsClosedAlong : Prop := ∀ x ∈ S, ∀ N ∈ 𝓝 x, ∃ U : Opens M, x ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ a b, C.IsRegularLimit hS U a b → C.le U a b

theorem IsClosureAlong.dense (h : C.IsClosureAlong hS) : C.IsDenseAlong hS := fun x hx N hN ↦
  (h x hx N hN).imp fun _ hU ↦ ⟨hU.1, hU.2.1, fun a b ↦ (hU.2.2 a b).1⟩

theorem IsClosureAlong.closed (h : C.IsClosureAlong hS) : C.IsClosedAlong hS := fun x hx N hN ↦
  (h x hx N hN).imp fun _ hU ↦ ⟨hU.1, hU.2.1, fun a b ↦ (hU.2.2 a b).2⟩

/-- The criterion from its second half and the first on every open set. -/
theorem IsClosedAlong.isClosureAlong (h : C.IsClosedAlong hS) (hd : ∀ U a b, C.le U a b → C.IsRegularLimit hS U a b) : C.IsClosureAlong hS :=
  fun x hx N hN ↦ (h x hx N hN).imp fun U hU ↦ ⟨hU.1, hU.2.1, fun a b ↦ ⟨hd U a b, hU.2.2 a b⟩⟩

/-! ### Uniqueness -/

/-- **Comparison**: if near `S` the relations of `C₁` are limits of regular ones, and the limits of regular relations are relations of `C₂`, then `≤` of `C₁` is contained in `≤` of `C₂`, on every
open set. The bases of the two hypotheses need not be the same. -/
theorem le_imp_of_dense_closed (h : ∀ U ≤ away hS ⊤, ∀ x y, C₁.le U x y → C₂.le U x y) (h₁ : C₁.IsDenseAlong hS) (h₂ : C₂.IsClosedAlong hS)
    (hab : C₁.le U a b) : C₂.le U a b := by
  -- near each point of `U`, an open set whose `C₁`-relations are `C₂`-relations of `U`
  let 𝒮 : Set (Opens M) := {O | ∀ x y, C₁.le O x y → C₂.le U x y}
  have hcov : ∀ x ∈ U, ∃ O ∈ 𝒮, x ∈ O := by
    intro x hx
    by_cases hxS : x ∈ S
    · obtain ⟨U₂, hx₂, hU₂, hc⟩ := h₂ x hxS U (U.isOpen.mem_nhds hx)
      obtain ⟨U₁, hx₁, hU₁, hd⟩ := h₁ x hxS U₂ (U₂.isOpen.mem_nhds hx₂)
      refine ⟨U₁, fun y z hyz ↦ C₂.le_mono hU₂ (hc _ _ ?_), hx₁⟩
      obtain ⟨h3, h4, h5⟩ := hd _ _ hyz
      exact ⟨hU₁ h3, hU₁ h4, closure_mono (fun w hw ↦ h _ away_le_top _ _ (C₁.le_mono (away_mono hU₁) hw)) h5⟩
    · exact ⟨away hS U, fun y z hyz ↦ C₂.le_mono away_le (h _ away_le_top _ _ hyz), hx, hxS⟩
  have hchain := (C₁.glues U 𝒮 hcov U le_rfl a b).1 hab
  clear hab
  induction hchain with
  | single h1 => obtain ⟨O, hO, h1⟩ := h1; exact hO _ _ (C₁.le_mono inf_le_right h1)
  | tail _ h1 ih => obtain ⟨O, hO, h1⟩ := h1; exact C₂.le_trans ih (hO _ _ (C₁.le_mono inf_le_right h1))

/-- **Uniqueness of `≤`**: two causalities with the same `≤` off `S`, both with the closure criterion along `S`, have the same `≤` on every open set. -/
theorem le_iff_of_isClosureAlong (h : ∀ U ≤ away hS ⊤, ∀ x y, C₁.le U x y ↔ C₂.le U x y) (h₁ : C₁.IsClosureAlong hS) (h₂ : C₂.IsClosureAlong hS) :
    C₁.le U a b ↔ C₂.le U a b :=
  ⟨le_imp_of_dense_closed (fun U hU x y ↦ (h U hU x y).1) h₁.dense h₂.closed,
    le_imp_of_dense_closed (fun U hU x y ↦ (h U hU x y).2) h₂.dense h₁.closed⟩

/-- **Uniqueness of the causality**, when `≪` is the interior of `≤`: both causally arc-connected, with push-up and chronal futures at every point. Only the `≤` off `S` is compared. -/
theorem eq_of_isClosureAlong (h : ∀ U ≤ away hS ⊤, ∀ x y, C₁.le U x y ↔ C₂.le U x y) (h₁ : C₁.IsClosureAlong hS) (h₂ : C₂.IsClosureAlong hS)
    (a₁ : C₁.CausallyArcConnected) (a₂ : C₂.CausallyArcConnected) (p₁ : C₁.PushUp) (p₂ : C₂.PushUp) (z₁ : E0LM.LocZplus C₁) (z₂ : E0LM.LocZplus C₂) :
    C₁ = C₂ := by
  have hle : ∀ U x y, C₁.le U x y ↔ C₂.le U x y := fun U x y ↦ le_iff_of_isClosureAlong h h₁ h₂
  refine causality_eq_of_toPrecausality (Precausality.ext (funext fun U ↦ funext fun x ↦ funext fun y ↦ propext (hle U x y))
    (funext fun U ↦ funext fun x ↦ funext fun y ↦ propext ?_))
  rw [C₁.lt_iff_mem_interior_le a₁ p₁ z₁, C₂.lt_iff_mem_interior_le a₂ p₂ z₂]
  simp only [hle]

/-! ### `≪` is not determined -/

variable (C hS) in
/-- **The same `≤`, and `≪` kept off `S` only.** -/
def hollow : Causality M where
  le := C.le
  lt U x y := C.lt (away hS U) x y
  le_mem_left := C.le_mem_left
  le_mem_right := C.le_mem_right
  lt_mem_left h := away_le (C.lt_mem_left h)
  lt_mem_right h := away_le (C.lt_mem_right h)
  le_refl := C.le_refl
  le_trans := C.le_trans
  lt_trans := C.lt_trans
  le_mono := C.le_mono
  lt_mono hVU _ _ h := C.lt_mono (away_mono hVU) h
  le_of_lt h := C.le_of_lt (C.lt_mono away_le h)
  isOpen_lt_right U x := C.isOpen_lt_right (away hS U) x
  isOpen_lt_left U x := C.isOpen_lt_left (away hS U) x
  glues W 𝒮 hcov V hV x y := by
    refine ⟨(C.glues W 𝒮 hcov V hV x y).1, fun h ↦ ?_⟩
    refine TransGen.mono ?_ ((C.glues (away hS V) 𝒮 (fun z hz ↦ hcov z (hV hz.1)) (away hS V) le_rfl x y).2 h)
    rintro a b ⟨O, hO, hab⟩
    exact ⟨O, hO, C.lt_mono (away_inf_le V O) hab⟩

theorem hollow_lt : (C.hollow hS).lt U a b ↔ C.lt (away hS U) a b := Iff.rfl

/-- **The criterion does not determine `≪`**: `hollow` has the relations of `C` off `S`, the same `≤` everywhere, hence the criterion when `C` has it; and no point of `S` is chronally related
to another. -/
theorem hollow_spec : (∀ U ≤ away hS ⊤, ∀ x y, ((C.hollow hS).le U x y ↔ C.le U x y) ∧ ((C.hollow hS).lt U x y ↔ C.lt U x y)) ∧
    ((C.hollow hS).IsClosureAlong hS ↔ C.IsClosureAlong hS) ∧ ∀ U x y, x ∈ S → ¬ (C.hollow hS).lt U x y := by
  refine ⟨fun U hU x y ↦ ⟨Iff.rfl, ?_⟩, Iff.rfl, fun U x y hx h ↦ (C.lt_mem_left h).2 hx⟩
  rw [hollow_lt, away_eq_self hU]

/-! ### Existence -/

variable (C hS) in
/-- The pieces of the extension, for a family `B` of open sets: a limit of regular relations in a member of `B`, or a regular relation. -/
def Piece (B : Set (Opens M)) (W : Opens M) (a b : M) : Prop :=
  (∃ U ∈ B, U ≤ W ∧ C.IsRegularLimit hS U a b) ∨ C.le (away hS W) a b

theorem Piece.mono {B : Set (Opens M)} (h : C.Piece hS B V a b) (hVU : V ≤ U) : C.Piece hS B U a b :=
  h.imp (fun ⟨O, hO, h1, h2⟩ ↦ ⟨O, hO, h1.trans hVU, h2⟩) (C.le_mono (away_mono hVU))

theorem Piece.mem {B : Set (Opens M)} (h : C.Piece hS B V a b) : a ∈ V ∧ b ∈ V := by
  rcases h with ⟨O, -, h1, h2⟩ | h
  · exact ⟨h1 h2.1, h1 h2.2.1⟩
  · exact ⟨(C.le_mem_left h).1, (C.le_mem_right h).1⟩

/-- **When the causality of `M ∖ S` has an extension with the criterion.** `C` is read off `S` only. There is a causality with the `≤` of `C` off `S` and the closure criterion along `S` if and only if some
family `B` of open sets which meet `S`, a basis at each point of `S`, has: (T) on each `U ∈ B` the limits of regular relations are transitive; (G) for each cover of `U ∈ B`, a limit of regular relations of
`U` is a chain of regular relations and of limits, in members of `B`, each inside a set of the cover. -/
theorem exists_isClosureAlong_iff (hd : Dense Sᶜ) :
    (∃ C' : Causality M, (∀ U ≤ away hS ⊤, ∀ x y, C'.le U x y ↔ C.le U x y) ∧ C'.IsClosureAlong hS) ↔
      ∃ B : Set (Opens M), (∀ x ∈ S, ∀ N ∈ 𝓝 x, ∃ U ∈ B, x ∈ U ∧ (U : Set M) ⊆ N) ∧ (∀ U ∈ B, ((U : Set M) ∩ S).Nonempty) ∧
        (∀ U ∈ B, ∀ a b c, C.IsRegularLimit hS U a b → C.IsRegularLimit hS U b c → C.IsRegularLimit hS U a c) ∧
        ∀ U ∈ B, ∀ 𝒮 : Set (Opens M), (∀ x ∈ U, ∃ O ∈ 𝒮, x ∈ O) → ∀ a b, C.IsRegularLimit hS U a b →
          TransGen (fun a b ↦ ∃ O ∈ 𝒮, C.Piece hS B (U ⊓ O) a b) a b := by
  constructor
  · rintro ⟨C', hag, hcl⟩
    have hlim : ∀ U a b, C'.IsRegularLimit hS U a b ↔ C.IsRegularLimit hS U a b := fun _ _ _ ↦ isRegularLimit_congr hag
    refine ⟨{U | ((U : Set M) ∩ S).Nonempty ∧ ∀ a b, C'.le U a b ↔ C'.IsRegularLimit hS U a b}, fun x hx N hN ↦ ?_, fun U hU ↦ hU.1,
      fun U hU a b c h1 h2 ↦ ?_, fun U hU 𝒮 hcov a b hab ↦ ?_⟩
    · obtain ⟨U, h1, h2, h3⟩ := hcl x hx N hN
      exact ⟨U, ⟨⟨x, h1, hx⟩, h3⟩, h1, h2⟩
    · rw [← hlim, ← hU.2] at h1 h2 ⊢
      exact C'.le_trans h1 h2
    · rw [← hlim, ← hU.2] at hab
      -- refine by members of the basis and by regular open sets
      set 𝒯 : Set (Opens M) := {W | (∃ O ∈ 𝒮, W ≤ U ⊓ O) ∧ ((((W : Set M) ∩ S).Nonempty ∧ ∀ a b, C'.le W a b ↔ C'.IsRegularLimit hS W a b) ∨
        W ≤ away hS ⊤)} with h𝒯
      have hcovT : ∀ x ∈ U, ∃ W ∈ 𝒯, x ∈ W := by
        intro x hx
        obtain ⟨O, hO, hxO⟩ := hcov x hx
        by_cases hxS : x ∈ S
        · obtain ⟨W, h1, h2, h3⟩ := hcl x hxS (U ⊓ O : Opens M) ((U ⊓ O).isOpen.mem_nhds ⟨hx, hxO⟩)
          exact ⟨W, ⟨⟨O, hO, h2⟩, Or.inl ⟨⟨x, h1, hxS⟩, h3⟩⟩, h1⟩
        · exact ⟨away hS (U ⊓ O), ⟨⟨O, hO, away_le⟩, Or.inr away_le_top⟩, ⟨hx, hxO⟩, hxS⟩
      refine TransGen.mono ?_ ((C'.glues U 𝒯 hcovT U le_rfl a b).1 hab)
      rintro x y ⟨W, ⟨⟨O, hO, hWO⟩, hW⟩, hxy⟩
      have hxy' := C'.le_mono (inf_le_right : U ⊓ W ≤ W) hxy
      refine ⟨O, hO, ?_⟩
      rcases hW with hW | hW
      · exact Or.inl ⟨W, hW, hWO, (hlim _ _ _).1 ((hW.2 _ _).1 hxy')⟩
      · refine Or.inr (C.le_mono ?_ ((hag W hW _ _).1 hxy'))
        exact fun z hz ↦ ⟨hWO hz, (hW hz).2⟩
  · rintro ⟨B, hB, hBS, hT, hG⟩
    have hmem : ∀ {V a b}, TransGen (C.Piece hS B V) a b → a ∈ V ∧ b ∈ V := by
      intro V a b h
      induction h with
      | single h1 => exact h1.mem
      | tail _ h1 ih => exact ⟨ih.1, h1.mem.2⟩
    have hpiece : ∀ {U}, U ∈ B → ∀ {a b}, C.Piece hS B U a b → C.IsRegularLimit hS U a b := by
      rintro U - a b (⟨O, -, h1, h2⟩ | h)
      · exact h2.mono h1
      · exact isRegularLimit_of_le_away h
    let C' : Causality M :=
      { le := fun V ↦ TransGen (C.Piece hS B V)
        lt := fun V x y ↦ C.lt (away hS V) x y
        le_mem_left := fun h ↦ (hmem h).1
        le_mem_right := fun h ↦ (hmem h).2
        lt_mem_left := fun h ↦ away_le (C.lt_mem_left h)
        lt_mem_right := fun h ↦ away_le (C.lt_mem_right h)
        le_refl := fun {V x} hx ↦ by
          by_cases hxS : x ∈ S
          · obtain ⟨U, hU, h1, h2⟩ := hB x hxS V (V.isOpen.mem_nhds hx)
            exact .single (Or.inl ⟨U, hU, h2, isRegularLimit_refl hd h1⟩)
          · exact .single (Or.inr (C.le_refl ⟨hx, hxS⟩))
        le_trans := fun h h' ↦ h.trans h'
        lt_trans := C.lt_trans
        le_mono := fun hVU _ _ h ↦ TransGen.mono (fun _ _ h ↦ h.mono hVU) h
        lt_mono := fun hVU _ _ h ↦ C.lt_mono (away_mono hVU) h
        le_of_lt := fun h ↦ .single (Or.inr (C.le_of_lt h))
        isOpen_lt_right := fun U x ↦ C.isOpen_lt_right (away hS U) x
        isOpen_lt_left := fun U x ↦ C.isOpen_lt_left (away hS U) x
        glues := fun W 𝒮 hcov V hV x y ↦ by
          constructor
          · intro h
            refine transGen_of_forall ?_ h
            rintro a b (⟨U, hU, hUV, hab⟩ | hab)
            · refine TransGen.mono ?_ (hG U hU 𝒮 (fun z hz ↦ hcov z (hV (hUV hz))) a b hab)
              rintro p q ⟨O, hO, hpq⟩
              exact ⟨O, hO, .single (hpq.mono (inf_le_inf_right _ hUV))⟩
            · refine TransGen.mono ?_ ((C.glues (away hS V) 𝒮 (fun z hz ↦ hcov z (hV hz.1)) (away hS V) le_rfl a b).1 hab)
              rintro p q ⟨O, hO, hpq⟩
              exact ⟨O, hO, .single (Or.inr (C.le_mono (away_inf_le V O) hpq))⟩
          · intro h
            refine TransGen.mono ?_ ((C.glues (away hS V) 𝒮 (fun z hz ↦ hcov z (hV hz.1)) (away hS V) le_rfl x y).2 h)
            rintro a b ⟨O, hO, hab⟩
            exact ⟨O, hO, C.lt_mono (away_inf_le V O) hab⟩ }
    have hag : ∀ U ≤ away hS ⊤, ∀ x y, C'.le U x y ↔ C.le U x y := by
      intro U hU x y
      constructor
      · intro h
        have h' : TransGen (C.Piece hS B U) x y := h
        have step : ∀ a b, C.Piece hS B U a b → C.le U a b := by
          rintro a b (⟨O, hO, h1, -⟩ | h1)
          · obtain ⟨z, hz, hzS⟩ := hBS O hO
            exact absurd hzS (hU (h1 hz)).2
          · exact C.le_mono away_le h1
        clear h
        induction h' with
        | single h1 => exact step _ _ h1
        | tail _ h1 ih => exact C.le_trans ih (step _ _ h1)
      · intro h
        exact TransGen.single (Or.inr (by rwa [away_eq_self hU]))
    refine ⟨C', hag, fun x hx N hN ↦ ?_⟩
    obtain ⟨U, hU, h1, h2⟩ := hB x hx N hN
    refine ⟨U, h1, h2, fun a b ↦ ?_⟩
    rw [isRegularLimit_congr hag]
    constructor
    · intro h
      have h' : TransGen (C.Piece hS B U) a b := h
      clear h
      induction h' with
      | single h3 => exact hpiece hU h3
      | tail _ h3 ih => exact hT U hU _ _ _ ih (hpiece hU h3)
    · exact fun h ↦ TransGen.single (Or.inl ⟨U, hU, le_rfl, h⟩)

/-! ### Density -/

variable (C hS) in
/-- **Near `S` two chronally related regular points are causally related off `S`.** -/
def AvoidsChronally : Prop := ∀ x ∈ S, ∀ N ∈ 𝓝 x, ∃ U : Opens M, x ∈ U ∧ (U : Set M) ⊆ N ∧
  ∀ a b, a ∉ S → b ∉ S → C.lt U a b → C.le (away hS U) a b

/-- From the relations of the whole space, when it is causally arc-connected and strongly causal. -/
theorem avoidsChronally_of_top (hC : C.CausallyArcConnected) (hSC : C.StronglyCausalOpen)
    (h : ∀ a b, a ∉ S → b ∉ S → C.lt ⊤ a b → C.le (away hS ⊤) a b) : C.AvoidsChronally hS := by
  intro x _ N hN
  obtain ⟨U, hxU, hUN, hU⟩ := hSC x N hN
  refine ⟨U, hxU, hUN, fun a b ha hb hab ↦ ?_⟩
  have haU := C.lt_mem_left hab
  have hbU := C.lt_mem_right hab
  obtain ⟨c, hc, rfl, rfl⟩ := ((hC (away hS ⊤) le_top a b).1).1 (h a b ha hb (C.lt_mono le_top hab))
  have hc' : C.CausalCurveOn (away hS U) c 0 1 := CurveOn.restrict hc le_rfl le_rfl (away_mono le_top) fun t ht ↦
    ⟨hU.2 _ haU _ hbU (mem_diamond.2 ⟨C.le_mono le_top (hc.le_of_le le_rfl ht.1 ht.2), C.le_mono le_top (hc.le_of_le ht.1 ht.2 le_rfl)⟩),
      (hc.mem t ht).2⟩
  exact hc'.le_of_le le_rfl zero_le_one le_rfl

/-- When nothing outside `S` is before a point of `S`, a causal curve which starts off `S` stays off it. -/
theorem avoidsChronally_of_past (hC : C.CausallyArcConnected) (h : ∀ x y, C.le ⊤ x y → y ∈ S → x ∈ S) : C.AvoidsChronally hS := by
  refine fun x _ N hN ↦ ?_
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.1 hN
  refine ⟨⟨O, hO⟩, hxO, hON, fun a b ha _ hab ↦ ?_⟩
  obtain ⟨c, hc, rfl, rfl⟩ := ((hC ⟨O, hO⟩ le_top a b).1).1 (C.le_of_lt hab)
  have hc' : C.CausalCurveOn (away hS ⟨O, hO⟩) c 0 1 := CurveOn.restrict hc le_rfl le_rfl away_le fun t ht ↦
    ⟨hc.mem t ht, fun hS' ↦ ha (h _ _ (C.le_mono le_top (hc.le_of_le le_rfl ht.1 ht.2)) hS')⟩
  exact hc'.le_of_le le_rfl zero_le_one le_rfl

/-- **Chronally related regular points are causally related off `S`**, on every open set, when it is so near `S` and `M ∖ S` is dense: a chain is moved off `S` at its intermediate points. -/
theorem AvoidsChronally.le_away (h : C.AvoidsChronally hS) (hd : Dense Sᶜ) (ha : a ∉ S) (hb : b ∉ S) (hab : C.lt U a b) :
    C.le (away hS U) a b := by
  let 𝒮 : Set (Opens M) := {O | O ≤ U ∧ ∀ a b, a ∉ S → b ∉ S → C.lt O a b → C.le (away hS O) a b}
  have hcov : ∀ x ∈ U, ∃ O ∈ 𝒮, x ∈ O := by
    intro x hx
    by_cases hxS : x ∈ S
    · obtain ⟨O, h1, h2, h3⟩ := h x hxS U (U.isOpen.mem_nhds hx)
      exact ⟨O, ⟨h2, h3⟩, h1⟩
    · refine ⟨away hS U, ⟨away_le, fun a b _ _ h1 ↦ ?_⟩, hx, hxS⟩
      rw [away_eq_self away_le_top]; exact C.le_of_lt h1
  -- along the chain: a regular point `w`, after `a` off `S`, chronally before the current point in a set of the cover
  have key : ∀ {m}, TransGen (fun a b ↦ ∃ O ∈ 𝒮, C.lt (U ⊓ O) a b) a m → ∃ w ∉ S, C.le (away hS U) a w ∧ ∃ O ∈ 𝒮, C.lt O w m := by
    intro m hm
    induction hm with
    | single h1 =>
      obtain ⟨O, hO, h1⟩ := h1
      exact ⟨a, ha, C.le_refl ⟨(C.lt_mem_left h1).1, ha⟩, O, hO, C.lt_mono inf_le_right h1⟩
    | @tail m₁ m₂ _ h1 ih =>
      obtain ⟨O', hO', h1⟩ := h1
      obtain ⟨w, hw, haw, O, hO, hwm⟩ := ih
      have hopen : IsOpen ({x | C.lt O w x} ∩ {x | C.lt O' x m₂}) := (C.isOpen_lt_right O w).inter (C.isOpen_lt_left O' m₂)
      obtain ⟨w', ⟨h2, h3⟩, hw'⟩ := hd.inter_open_nonempty _ hopen ⟨_, hwm, C.lt_mono inf_le_right h1⟩
      exact ⟨w', hw', C.le_trans haw (C.le_mono (away_mono hO.1) (hO.2 _ _ hw hw' h2)), O', hO', h3⟩
  obtain ⟨w, hw, haw, O, hO, hwb⟩ := key ((C.glues U 𝒮 hcov U le_rfl a b).2 hab)
  exact C.le_trans haw (C.le_mono (away_mono hO.1) (hO.2 _ _ hw hb hwb))

/-- **Density**: every relation, on every open set, is a limit of relations between regular points through regular points. From `a ≤ b ≪ b'` and push-up, `a` is in the open set `I⁻(b')`, which has regular points
`a'` near `a`. Only the futures of the points are used: the points of `S` may have no past. -/
theorem AvoidsChronally.isRegularLimit_of_le (h : C.AvoidsChronally hS) (hd : Dense Sᶜ) (hP : C.PushUp) (hZ : E0LM.LocZplus C)
    (hab : C.le U a b) : C.IsRegularLimit hS U a b := by
  have ha := C.le_mem_left hab
  have hb := C.le_mem_right hab
  refine ⟨ha, hb, mem_closure_iff_nhds.2 fun N hN ↦ ?_⟩
  rw [nhds_prod_eq] at hN
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hN
  obtain ⟨B', hB'B, hB'o, hbB'⟩ := mem_nhds_iff.1 hB
  obtain ⟨A', hA'A, hA'o, haA'⟩ := mem_nhds_iff.1 hA
  -- `b' ∉ S` after `b`, near `b`
  obtain ⟨z, hz, hbz⟩ := hZ U b hb B' (hB'o.mem_nhds hbB')
  obtain ⟨b', ⟨hb', hbb'⟩, hb'S⟩ := hd.inter_open_nonempty _ (hB'o.inter (C.isOpen_lt_right U b)) ⟨z, hz, hbz⟩
  have hab' : C.lt U a b' := ((Causality.pushUp_iff.1 hP) U).2 hab hbb'
  obtain ⟨a', ⟨ha', ha'b'⟩, ha'S⟩ := hd.inter_open_nonempty _ (hA'o.inter (C.isOpen_lt_left U b')) ⟨a, haA', hab'⟩
  exact ⟨(a', b'), hAB ⟨hA'A ha', hB'B hb'⟩, h.le_away hd ha'S hb'S ha'b'⟩

/-- **Density when the points of `S` have no past**: `x ≤ s`, `s ∈ S`, only for `x = s`. No push-up is asked: a causal curve from a point of `S` stays there until it leaves `S`, for ever. -/
theorem isRegularLimit_of_no_past (hd : Dense Sᶜ) (hC : C.CausallyArcConnected) (hS1 : ∀ x y, C.le ⊤ x y → y ∈ S → x = y)
    (hab : C.le U a b) : C.IsRegularLimit hS U a b := by
  by_cases hbS : b ∈ S
  · obtain rfl := hS1 a b (C.le_mono le_top hab) hbS
    exact isRegularLimit_refl hd (C.le_mem_left hab)
  obtain ⟨c, hc, rfl, rfl⟩ := ((hC U le_top a b).1).1 hab
  have hcont : ContinuousOn c (Icc 0 1) := hc.continuousOn C.isRelFamily_le
  -- regular points of the curve stay regular
  have hstay : ∀ s ∈ Icc (0 : ℝ) 1, c s ∉ S → C.le (away hS U) (c s) (c 1) := by
    intro s hs hsS
    have h1 : C.CausalCurveOn (away hS U) c s 1 := CurveOn.restrict hc hs.1 le_rfl away_le fun t ht ↦
      ⟨hc.mem t ⟨hs.1.trans ht.1, ht.2⟩, fun h2 ↦ hsS (by
        rw [hS1 _ _ (C.le_mono le_top (hc.le_of_le hs.1 ht.1 ht.2)) h2]; exact h2)⟩
    exact h1.le_of_le le_rfl hs.2 le_rfl
  by_cases haS : c 0 ∈ S
  · -- the last parameter on `S`
    have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ c ⁻¹' S) := hcont.preimage_isClosed_of_isClosed isClosed_Icc hS
    obtain ⟨t₀, ⟨ht₀, h0⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, haS⟩
    have h1 : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun h ↦ hbS (h ▸ h0)
    have h2 : c 0 = c t₀ := hS1 _ _ (C.le_mono le_top (hc.le_of_le le_rfl ht₀.1 ht₀.2)) h0
    refine ⟨hc.mem 0 ⟨le_rfl, zero_le_one⟩, hc.mem 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
    haveI : (𝓝[Ioc t₀ 1] t₀).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT h1]; infer_instance
    have hlim : Tendsto (fun s ↦ (c s, c 1)) (𝓝[Ioc t₀ 1] t₀) (𝓝 (c 0, c 1)) := by
      rw [h2]
      exact ((hcont t₀ ht₀).mono fun t ht ↦ ⟨ht₀.1.trans ht.1.le, ht.2⟩).prodMk_nhds tendsto_const_nhds
    refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans hs.1.le, hs.2⟩
    exact hstay s hs' fun h3 ↦ absurd (hmax ⟨hs', h3⟩) (not_le.2 hs.1)
  · exact isRegularLimit_of_le_away (hstay 0 ⟨le_rfl, zero_le_one⟩ haS)

/-- The criterion from density on every open set, and `≤_U` closed in `U × U` near `S`. -/
theorem isClosureAlong_of (hdense : ∀ U a b, C.le U a b → C.IsRegularLimit hS U a b)
    (hcl : ∀ x ∈ S, ∀ N ∈ 𝓝 x, ∃ U : Opens M, x ∈ U ∧ (U : Set M) ⊆ N ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ (U : Set M) ×ˢ (U : Set M) ⊆ {z | C.le U z.1 z.2}) : C.IsClosureAlong hS :=
  fun x hx N hN ↦ (hcl x hx N hN).imp fun _ hU ↦ ⟨hU.1, hU.2.1, fun _ _ ↦ ⟨hdense _ _ _, fun h1 ↦
    hU.2.2 ⟨closure_mono (fun _ hz ↦ C.le_mono away_le hz) h1.2.2, h1.1, h1.2.1⟩⟩⟩

/-- **The criterion, assembled**: dense complement, push-up, chronal futures, chronal avoidance near `S`; and near `S` the relation `≤_U` is closed in `U × U`. -/
theorem AvoidsChronally.isClosureAlong (h : C.AvoidsChronally hS) (hd : Dense Sᶜ) (hP : C.PushUp) (hZ : E0LM.LocZplus C)
    (hcl : ∀ x ∈ S, ∀ N ∈ 𝓝 x, ∃ U : Opens M, x ∈ U ∧ (U : Set M) ⊆ N ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ (U : Set M) ×ˢ (U : Set M) ⊆ {z | C.le U z.1 z.2}) : C.IsClosureAlong hS :=
  isClosureAlong_of (fun _ _ _ ↦ h.isRegularLimit_of_le hd hP hZ) hcl

/-! ### Chronal avoidance in a chart -/

/-- **Chronal avoidance passes through charts**, the model may depend on the point, which send `S` to `S'` and its complement to the complement. -/
theorem avoidsChronally_of_chartIso'
    (h : ∀ x ∈ S, ∃ (X : Type v) (_ : TopologicalSpace X) (D : Causality X) (S' : Set X) (hS' : IsClosed S') (e : OpenPartialHomeomorph M X),
      x ∈ e.source ∧ ChartIso C D e ∧ (∀ y ∈ e.source, y ∈ S ↔ e y ∈ S') ∧ D.AvoidsChronally hS') : C.AvoidsChronally hS := by
  intro x hx N hN
  obtain ⟨X, _, D, S', hS', e, hxe, hiso, hSe, hD⟩ := h x hx
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.1 hN
  let O' : Opens M := ⟨O, hO⟩
  obtain ⟨W, hxW, hWO, hW⟩ := hD (e x) ((hSe x hxe).1 hx) (chartImage e O') ((chartImage e O').isOpen.mem_nhds (mem_chartImage_of_mem hxe hxO))
  -- the part of the source over an open subset of `W`
  let P : Opens X → Opens M := fun Y ↦ ⟨e.source ∩ e ⁻¹' Y, e.isOpen_inter_preimage Y.isOpen⟩
  have hP : ∀ Y ≤ W, chartImage e (P Y) = Y := by
    intro Y hY
    ext y
    constructor
    · rintro ⟨z, ⟨-, -, hz⟩, rfl⟩; exact hz
    · intro hy
      obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hWO (hY hy)
      exact ⟨z, ⟨hz, hz, hy⟩, rfl⟩
  have haway : P (away hS' W) = away hS (P W) := by
    ext z
    exact ⟨fun hz ↦ ⟨⟨hz.1, hz.2.1⟩, fun h1 ↦ hz.2.2 ((hSe z hz.1).1 h1)⟩, fun hz ↦ ⟨hz.1.1, hz.1.2, fun h1 ↦ hz.2 ((hSe z hz.1.1).2 h1)⟩⟩
  refine ⟨P W, ⟨hxe, hxW⟩, fun z hz ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · obtain ⟨z', ⟨hz', hzO⟩, he⟩ := hWO hz.2
    rw [← e.injOn hz' hz.1 he]; exact hON hzO
  · have haP := C.lt_mem_left hab
    have hbP := C.lt_mem_right hab
    have h1 := (hiso (P W) (fun _ hz ↦ hz.1) a haP b hbP).2.1 hab
    rw [hP W le_rfl] at h1
    have ha' : e a ∉ S' := fun h2 ↦ ha ((hSe a haP.1).2 h2)
    have hb' : e b ∉ S' := fun h2 ↦ hb ((hSe b hbP.1).2 h2)
    have h2 := hW _ _ ha' hb' h1
    rw [← haway]
    refine (hiso (P (away hS' W)) (fun _ hz ↦ hz.1) a ⟨haP.1, haP.2, ha'⟩ b ⟨hbP.1, hbP.2, hb'⟩).1.2 ?_
    rwa [hP _ away_le]

/-- The same with one model. -/
theorem avoidsChronally_of_chartIso {X : Type v} [TopologicalSpace X] {D : Causality X} {S' : Set X} {hS' : IsClosed S'}
    (h : ∀ x ∈ S, ∃ e : OpenPartialHomeomorph M X, x ∈ e.source ∧ ChartIso C D e ∧ (∀ y ∈ e.source, y ∈ S ↔ e y ∈ S') ∧ D.AvoidsChronally hS') :
    C.AvoidsChronally hS :=
  avoidsChronally_of_chartIso' fun x hx ↦ (h x hx).elim fun e he ↦ ⟨X, inferInstance, D, S', hS', e, he⟩

/-! ### Morphisms -/

/-- **A map which respects `≤` off a thin closed set respects it.** `f : M → N` is continuous, `Z ⊆ M` closed; near each point off `Z`, `f` respects `≤`; the relations of the source are limits of relations off `Z`;
near the points of `f(Z)` the relation `≤` of the target is closed. Then `f` maps `≤` of `f⁻¹(U)` into `≤` of `U`, for every open `U`. Nothing is asked on `Z` itself. -/
theorem le_map_of_limit {N : Type v} [TopologicalSpace N] {C' : Causality N} {f : M → N} (hf : Continuous f) {Z : Set M} {hZ : IsClosed Z}
    (hoff : ∀ x ∉ Z, ∀ U : Opens N, f x ∈ U → ∃ W : Opens M, x ∈ W ∧ ∀ a b, C.le W a b → C'.le U (f a) (f b))
    (hlim : ∀ x ∈ Z, ∀ O ∈ 𝓝 x, ∃ W : Opens M, x ∈ W ∧ (W : Set M) ⊆ O ∧ ∀ a b, C.le W a b → C.IsRegularLimit hZ W a b)
    (hcl : ∀ x ∈ Z, ∀ O ∈ 𝓝 (f x), ∃ U : Opens N, f x ∈ U ∧ (U : Set N) ⊆ O ∧
      closure {z : N × N | C'.le U z.1 z.2} ∩ (U : Set N) ×ˢ (U : Set N) ⊆ {z | C'.le U z.1 z.2})
    {U : Opens N} (hab : C.le ⟨f ⁻¹' U, U.isOpen.preimage hf⟩ a b) : C'.le U (f a) (f b) := by
  -- off `Z`
  have key : ∀ (O : Opens M) (U : Opens N), MapsTo f O U → (∀ x ∈ O, x ∉ Z) → ∀ a b, C.le O a b → C'.le U (f a) (f b) := by
    intro O U hOU hOZ a b h
    have hch := (C.glues O {W | ∀ a b, C.le W a b → C'.le U (f a) (f b)} (fun x hx ↦ by
      obtain ⟨W, h1, h2⟩ := hoff x (hOZ x hx) U (hOU hx)
      exact ⟨W, h2, h1⟩) O le_rfl a b).1 h
    clear h
    induction hch with
    | single h1 => obtain ⟨W, hW, h1⟩ := h1; exact hW _ _ (C.le_mono inf_le_right h1)
    | tail _ h1 ih => obtain ⟨W, hW, h1⟩ := h1; exact C'.le_trans ih (hW _ _ (C.le_mono inf_le_right h1))
  have hch := (C.glues _ {W | ∀ a b, C.le W a b → C'.le U (f a) (f b)} (fun x hx ↦ by
    by_cases hxZ : x ∈ Z
    · obtain ⟨U', h1, h2, h3⟩ := hcl x hxZ U (U.isOpen.mem_nhds hx)
      obtain ⟨W, h4, h5, h6⟩ := hlim x hxZ (f ⁻¹' U') (hf.continuousAt.preimage_mem_nhds (U'.isOpen.mem_nhds h1))
      refine ⟨W, fun a b hab ↦ C'.le_mono h2 ?_, h4⟩
      obtain ⟨ha, hb, hcab⟩ := h6 a b hab
      have h7 : (f a, f b) ∈ closure {z : N × N | C'.le U' z.1 z.2} := (hf.prodMap hf).continuousAt.continuousWithinAt.mem_closure (f := Prod.map f f) hcab fun p hp ↦
        key (away hZ W) U' (fun z hz ↦ h5 hz.1) (fun z hz ↦ hz.2) _ _ hp
      exact h3 ⟨h7, (h5 ha : f a ∈ (U' : Set N)), (h5 hb : f b ∈ (U' : Set N))⟩
    · obtain ⟨W, h1, h2⟩ := hoff x hxZ U hx
      exact ⟨W, h2, h1⟩) _ le_rfl a b).1 hab
  clear hab
  induction hch with
  | single h1 => obtain ⟨W, hW, h1⟩ := h1; exact hW _ _ (C.le_mono inf_le_right h1)
  | tail _ h1 ih => obtain ⟨W, hW, h1⟩ := h1; exact C'.le_trans ih (hW _ _ (C.le_mono inf_le_right h1))

/-! ### The curves which avoid `S` -/

/-- **The causality of the curves which avoid `S` fails the criterion**, when `C` has it and some point of `S` is before another point: by uniqueness the two would have the same `≤`. -/
theorem not_isClosureAlong_relativeTo (h : C.IsClosureAlong hS) (ha : a ∈ S) (hab : C.le ⊤ a b) (hne : a ≠ b) :
    ¬ (C.relativeTo (away hS ⊤)).IsClosureAlong hS := by
  intro h'
  have h1 := (le_iff_of_isClosureAlong (fun U hU x y ↦ (relativeTo_le_iff (C := C) hU).symm) h h').1 hab
  rcases relativeTo_le_top h1 with h2 | h2
  · exact hne h2
  · exact (C.le_mem_left h2).2 ha

end Causality

/-! ### A closed set which separates -/

/-- **On the timelike line with `S = {0}` no causality with the relations of the line off `0` has the criterion.** In an open `U ∋ 0`, for `x < 0 < y` in `U` close to `0`, `(x, 0)` and `(0, y)` are limits of
regular relations, and `(x, y)` is not: the limits of regular relations are not transitive, condition (T) of `Causality.exists_isClosureAlong_iff`. -/
theorem timelikeLine_no_closure (hS : IsClosed ({0} : Set ℝ)) : ¬ ∃ C : Causality ℝ,
    (∀ U ≤ Causality.away hS ⊤, ∀ x y, C.le U x y ↔ timelikeLine.le U x y) ∧ C.IsClosureAlong hS := by
  rintro ⟨C, hag, hcl⟩
  obtain ⟨U, h0, -, hU⟩ := hcl 0 rfl univ univ_mem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 U.isOpen 0 h0
  have hin : ∀ t : ℝ, |t| < ε → t ∈ U := fun t ht ↦ hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
  have hreg : ∀ x y : ℝ, x ≤ y → |x| < ε → |y| < ε → (0 < x ∨ y < 0) → C.le (Causality.away hS U) x y := by
    intro x y hxy hx hy h
    refine (hag _ Causality.away_le_top _ _).2 (timelikeLine_le.2 ⟨hxy, fun t ht ↦ ⟨hin t ?_, fun h1 ↦ ?_⟩⟩)
    · rw [abs_lt] at hx hy ⊢; constructor <;> linarith [ht.1, ht.2]
    · have h2 : t = 0 := h1
      rcases h with h | h <;> linarith [ht.1, ht.2]
  have hε2 : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
  have hε2' : |-(ε / 2)| < ε := by rwa [abs_neg]
  -- `-ε/2 ≤ 0`
  have h1 : C.le U (-(ε / 2)) 0 := by
    refine (hU _ _).2 ⟨hin _ hε2', h0, ?_⟩
    have ht : Tendsto (fun s : ℝ ↦ (-(ε / 2), -s)) (𝓝[>] 0) (𝓝 (-(ε / 2), 0)) := by
      have : Continuous fun s : ℝ ↦ (-(ε / 2), -s) := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with s hs hs'
    have hs0 : 0 < s := hs
    have hs1 : s < ε / 2 := hs'
    exact hreg _ _ (by linarith) hε2' (by rw [abs_neg, abs_of_pos hs0]; linarith) (Or.inr (by linarith))
  -- `0 ≤ ε/2`
  have h2 : C.le U 0 (ε / 2) := by
    refine (hU _ _).2 ⟨h0, hin _ hε2, ?_⟩
    have ht : Tendsto (fun s : ℝ ↦ (s, ε / 2)) (𝓝[>] 0) (𝓝 (0, ε / 2)) := by
      have : Continuous fun s : ℝ ↦ (s, ε / 2) := by fun_prop
      exact (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with s hs hs'
    have hs0 : 0 < s := hs
    have hs1 : s < ε / 2 := hs'
    exact hreg _ _ hs1.le (by rw [abs_of_pos hs0]; linarith) hε2 (Or.inl hs0)
  obtain ⟨-, -, h3⟩ := (hU _ _).1 (C.le_trans h1 h2)
  have hn : Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (-(ε / 2), ε / 2) :=
    prod_mem_nhds (Iio_mem_nhds (by linarith)) (Ioi_mem_nhds (by linarith))
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := mem_closure_iff_nhds.1 h3 _ hn
  have h4 := (timelikeLine_le.1 ((hag _ Causality.away_le_top _ _).1 hxy)).2 (⟨le_of_lt hx, le_of_lt hy⟩ : (0 : ℝ) ∈ Icc x y)
  exact h4.2 rfl

end Causal
