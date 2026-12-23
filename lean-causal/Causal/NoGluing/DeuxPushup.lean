import Causal.DeuxPushup
import Causal.NoGluing.Basic

/-!
# Plainness without push-up, by a precausality that does not glue

Programme target `T-abs-gluing-retype` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§ 4, step 2). Not marked: `rem:deux_pushup` — `ETT.tex:314`. ETT-layer imports only, no model, no
metric notion. It restates, for the precausality `NoGluing.deuxPushup`, every theorem of
`Causal.DeuxPushup`, `Causal.GluingCausality` and `Causal.GluingModels.NonMinimal` on the causality
`Causal.deuxPushup`, under the same name with `NoGluing` after `Causal`.

> Definitions \ref{defi:causalement_plat} and \ref{defi:pushup} are the topological and the
> relational form of one classical phenomenon, and neither implies the other. The lightlike line
> has $I^\pm=\emptyset$, so it has the push-up property vacuously while failing to be causally
> plain […] (`rem:deux_pushup`, `ETT.tex:314`)

* **The copied predicates** `Precausality.InterpolatesOn`, `Precausality.Interpolates`, with their
  bridges (`Iff.rfl`).
* **The object** — `deuxPushup`, by `Precausality.ofRelation`; `deuxPushup_openChronology`,
  `deuxPushup_not_glues`: a global relation off the diagonal is not glued.
* **The remark, split** — `deux_pushup` is the half without gluing, `deux_pushup_lightlikeLine` the
  half with gluing, on causalities; `deux_pushup_neither` over precausalities,
  `not_causallyPlain_of_pushUp_bare` over causalities.

## Hypothesis checklist

| paper | here |
|---|---|
| "neither implies the other", over topological spacetimes | ⚠ restated: over the precausalities with `OpenChronology`; under DEC-167 plainness implies push-up on `T1` spaces |
| second countable Hausdorff | ✓ the witnesses live on `ℝ` |

## SCOPE (disclosed)

* **The second half of the remark is not true of causalities** (`Causal.not_deux_pushup_neither`,
  `Causal.deux_pushup_absolutelyMinimal`): `deux_pushup` is a statement about precausalities. A
  citation of the old `deux_pushup` for `push_up ⇏ causally_plain` is to be moved to
  `deux_pushup_lightlikeLine`.
* The global relations and their lemmas (`Causal.DeuxPushup.le`, `lt`, `phi`, `psi`, `rich`, …) are
  those of `Causal.DeuxPushup`: they name no causality, and stay there when the causality is deleted.
* `deuxPushup_not_interpolates` and `deuxPushup_not_absolutelyMinimal` are proved directly; the
  originals derive them from the theorems on causalities.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation

universe u

/-! ### Interpolation, copied to precausalities -/

section Interpolates

variable {M : Type u} [TopologicalSpace M]

namespace Precausality

variable (P : Precausality M)

/-- The chronological relation **interpolates** in every open subset of `W`: `x ≪_U z` gives
`x ≪_U w ≪_U z` for some `w`. Not a notion of the paper. -/
def InterpolatesOn (W : Opens M) : Prop :=
  ∀ U : Opens M, U ≤ W → ∀ ⦃x z : M⦄, P.lt U x z → ∃ w, P.lt U x w ∧ P.lt U w z

/-- Interpolation in every open set. -/
def Interpolates : Prop := P.InterpolatesOn ⊤

end Precausality

namespace Causality

variable (C : Causality M)

theorem interpolatesOn_iff_toPrecausality (W : Opens M) :
    C.InterpolatesOn W ↔ C.toPrecausality.InterpolatesOn W := Iff.rfl

theorem interpolates_iff_toPrecausality : C.Interpolates ↔ C.toPrecausality.Interpolates := Iff.rfl

end Causality

end Interpolates

namespace NoGluing

/-! ### The object -/

open Causal.DeuxPushup in
/-- **The witness of the converse half of `rem:deux_pushup`, a precausality on `ℝ`**: causally plain
without push-up. Its relations on `U` are the restrictions of the global ones of
`Causal.DeuxPushup`, the order of `ℝ` away from `-2, -1, 0, 1` with one extra causal pair `-2 ≤ -1`.
It has an open chronology (`deuxPushup_openChronology`) and does not glue
(`deuxPushup_not_glues`). -/
noncomputable def deuxPushup : Precausality ℝ :=
  Precausality.ofRelation DeuxPushup.le DeuxPushup.lt extLe_refl le_trans' lt_trans'

open Causal.DeuxPushup in
/-- The witness has an open chronology: it is a causality but for gluing. -/
theorem deuxPushup_openChronology : deuxPushup.OpenChronology :=
  Precausality.ofRelation_openChronology (fun _ _ h => extLe_of_rel h) isOpen_lt_right
    isOpen_lt_left

@[simp] theorem deuxPushup_le {U : Opens ℝ} {a b : ℝ} :
    deuxPushup.le U a b ↔ a ∈ U ∧ b ∈ U ∧ DeuxPushup.le a b := Iff.rfl

@[simp] theorem deuxPushup_lt {U : Opens ℝ} {a b : ℝ} :
    deuxPushup.lt U a b ↔ a ∈ U ∧ b ∈ U ∧ DeuxPushup.lt a b := Iff.rfl

/-- The witness is causal: `≤_ℝ` is an order, contained in that of `ℝ`. -/
theorem deuxPushup_isCausal : deuxPushup.IsCausal := by
  intro a b hab hba
  rw [deuxPushup_le] at hab hba
  exact le_antisymm (DeuxPushup.le_imp_le hab.2.2) (DeuxPushup.le_imp_le hba.2.2)

/-- **The witness is causally plain.** -/
theorem deuxPushup_causallyPlain : deuxPushup.CausallyPlain := by
  apply Precausality.ofRelation_causallyPlain
  · intro A
    exact DeuxPushup.interior_extLe_subset_closure DeuxPushup.lt_trans'
      (fun O hO hne => by
        obtain ⟨a, ha, b, hb, ha1, -, hab⟩ := DeuxPushup.rich O hO hne
        exact ⟨a, ha, b, hb, ha1, hab⟩)
      DeuxPushup.Iplus_neg_one_subset A
  · intro A
    have h := DeuxPushup.interior_extLe_subset_closure (S := flip DeuxPushup.lt)
      (x := (-1 : ℝ)) (y := (-2 : ℝ)) (fun a b c hab hbc => DeuxPushup.lt_trans' c b a hbc hab)
      (fun O hO hne => by
        obtain ⟨a, ha, b, hb, -, hb2, hab⟩ := DeuxPushup.rich O hO hne
        exact ⟨b, hb, a, ha, hb2, hab⟩)
      DeuxPushup.Iminus_neg_two_subset A
    have e : {b | ∃ a ∈ A, DeuxPushup.le b a} =
        {b | ∃ a ∈ A, DeuxPushup.extLe (flip DeuxPushup.lt) (-1) (-2) a b} := by
      ext b
      simp only [mem_setOf_eq, DeuxPushup.le, DeuxPushup.extLe_flip]
    rw [e]
    exact h

/-- **The witness fails push-up**: `-2 ≤ -1 ≪ 1` and not `-2 ≪ 1`. -/
theorem deuxPushup_not_pushUp : ¬ deuxPushup.PushUp := by
  intro h
  have h1 : deuxPushup.le ⊤ (-2) (-1) := by
    rw [deuxPushup_le]
    exact ⟨trivial, trivial, Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)⟩
  have h2 : deuxPushup.lt ⊤ (-1) 1 := by
    rw [deuxPushup_lt]
    exact ⟨trivial, trivial, DeuxPushup.lt_neg_one_one⟩
  have h3 := ((Precausality.pushUp_iff.1 h) ⊤).2 h1 h2
  rw [deuxPushup_lt] at h3
  exact DeuxPushup.not_lt_neg_two_one h3.2.2

/-- The witness's chronological relation does not interpolate: `-1 ≪ 1` with nothing between. A point
`w` with `-1 ≪ w` is positive, and then `w ≪ 1` would ask `w + 3 < 2`. -/
theorem deuxPushup_not_interpolates : ¬ deuxPushup.Interpolates := by
  intro hi
  obtain ⟨w, hw1, hw2⟩ := hi ⊤ le_top
    (deuxPushup_lt.2 ⟨trivial, trivial, DeuxPushup.lt_neg_one_one⟩)
  have h0 : 0 < w := DeuxPushup.pos_of_lt_neg_one (deuxPushup_lt.1 hw1).2.2
  have h1 : w < 1 := DeuxPushup.lt_imp_lt (deuxPushup_lt.1 hw2).2.2
  have h2 : DeuxPushup.phi w < DeuxPushup.psi 1 := (deuxPushup_lt.1 hw2).2.2
  rw [DeuxPushup.psi_one] at h2
  unfold DeuxPushup.phi at h2
  have e1 : w ≠ -2 := by linarith
  have e2 : w ≠ -1 := by linarith
  simp only [indicator_apply, mem_Ici, mem_singleton_iff, h0.le, e1, e2, if_true, if_false] at h2
  linarith

/-! ### It does not glue -/

/-- The witness is not absolutely minimal: its global relation `-2 ≤ -1` is not on the diagonal
(`Precausality.ofRelation_absolutelyMinimal_iff`). -/
theorem deuxPushup_not_absolutelyMinimal : ¬ deuxPushup.AbsolutelyMinimal := by
  intro h
  have := ((Precausality.ofRelation_absolutelyMinimal_iff _ _ _).1 h).2 _ _
    DeuxPushup.lt_neg_one_one
  norm_num at this

/-- **The witness does not glue** (DEC-167). -/
theorem deuxPushup_not_glues : ¬ deuxPushup.Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal deuxPushup_not_absolutelyMinimal

theorem GluingModels.deuxPushup_not_hereditary : ¬ ∀ W, deuxPushup.AbsolutelyMinimalOn W :=
  deuxPushup_not_glues

/-! ### The remark, split -/

/-- `rem:deux_pushup`, the half without gluing: a precausality with an open chronology, causal and
causally plain, without push-up, and not absolutely minimal. For causalities, which glue, plainness
gives push-up on every `T1` space (`Causality.pushUp_of_causallyPlain_of_absolutelyMinimal`). -/
theorem deux_pushup :
    deuxPushup.OpenChronology ∧ deuxPushup.IsCausal ∧ deuxPushup.CausallyPlain ∧
      ¬ deuxPushup.PushUp ∧ ¬ deuxPushup.AbsolutelyMinimal :=
  ⟨deuxPushup_openChronology, deuxPushup_isCausal, deuxPushup_causallyPlain,
    deuxPushup_not_pushUp, deuxPushup_not_absolutelyMinimal⟩

/-- `rem:deux_pushup`, the half with gluing, on causalities: the lightlike line is absolutely minimal
on every open set, causal, with push-up, and not causally plain. -/
theorem deux_pushup_lightlikeLine :
    (∀ W, lightlikeLine.AbsolutelyMinimalOn W) ∧ lightlikeLine.AbsolutelyMinimal ∧
      lightlikeLine.IsCausal ∧ lightlikeLine.PushUp ∧ ¬ lightlikeLine.CausallyPlain :=
  ⟨lightlikeLine_absolutelyMinimalOn, lightlikeLine_absolutelyMinimal, lightlikeLine_isCausal,
    lightlikeLine_pushUp, lightlikeLine_not_causallyPlain⟩

/-- `rem:deux_pushup`, "neither implies the other", over the precausalities on `ℝ` with an open
chronology. The first half holds over the causalities (`not_causallyPlain_of_pushUp_bare`), the
second does not. -/
theorem deux_pushup_neither :
    ¬ (∀ P : Precausality ℝ, P.OpenChronology → P.PushUp → P.CausallyPlain) ∧
      ¬ (∀ P : Precausality ℝ, P.OpenChronology → P.CausallyPlain → P.PushUp) :=
  ⟨fun h => lightlikeLine_not_causallyPlain
      (h lightlikeLine.toPrecausality lightlikeLine.openChronology lightlikeLine_pushUp),
    fun h => deuxPushup_not_pushUp (h _ deuxPushup_openChronology deuxPushup_causallyPlain)⟩

/-- `rem:deux_pushup`, first half of "neither implies the other", on causalities: push-up does not
imply causal plainness (the lightlike line). -/
theorem not_causallyPlain_of_pushUp_bare :
    ¬ ∀ C : Causality ℝ, C.PushUp → C.CausallyPlain :=
  fun h => lightlikeLine_not_causallyPlain (h _ lightlikeLine_pushUp)

end NoGluing

end Causal
