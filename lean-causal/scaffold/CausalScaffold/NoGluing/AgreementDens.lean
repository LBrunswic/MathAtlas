import Causal.DensSeparates
import Causal.NoGluing.DensSeparates

/-!
# The restated density witnesses are the old ones: the acceptance checks of step 2, part 4

Programme target `T-abs-gluing-retype-dens` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§ 4, step 2, *Acceptance*). No label of `ETT.tex` is certified by this file; it declares private
declarations and `example`s only.

> *Acceptance:* a table old name → new name covers every declaration about the 28 objects, and each
> restated theorem says no less than the old one. Until step 3 an `example` proves
> `oldObject.toPrecausality = NoGluing.object`. (`lean-causal/docs/GLUING-DESIGN.md`, § 4, step 2)

* **The objects** — one `example … := rfl` for each of the four causalities.
* **The common sub-extensions** — `toCausal`, the inverse of `CommonSubExtension.toPre`, and the
  agreement of maximality and of equivalence through it.
* **`CauchyPgcdAbstract` is `Precausality.CauchyPgcdOpenChronology`** today, while a causality is no
  more than a precausality with an open chronology.
* **The restated theorems say no less** — for each restated theorem whose type is not the old type up
  to the `Iff.rfl` bridges (`campaign/T-abs-gluing-retype-dens/check.lean` lists them and checks the
  others by definitional equality), an `example` proves the **old** statement (`type_of%`) from the
  new one.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| none | the file has no public theorem |

## SCOPE (disclosed)

* **This module is deleted at step 3**, with the old objects: it is the one module of the `Dens` part
  which names them.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Function

universe u

/-! ### The objects -/

example : DensWitness.densCausality.toPrecausality = NoGluing.DensWitness.densCausality := rfl
example : DensWitness.bigCausality.toPrecausality = NoGluing.DensWitness.bigCausality := rfl
example : DensWitness.wideCausality.toPrecausality = NoGluing.DensWitness.wideCausality := rfl
example : DensWitness.far2Causality.toPrecausality = NoGluing.DensWitness.far2Causality := rfl

/-! ### Common sub-extensions -/

section SubExtension

variable {M₀ M₁ M₂ : Type u} [TopologicalSpace M₀] [TopologicalSpace M₁] [TopologicalSpace M₂]
  {C₀ : Causality M₀} {C₁ : Causality M₁} {C₂ : Causality M₂} {i₁ : M₀ → M₁} {i₂ : M₀ → M₂}

/-- Today a precausality with an open chronology is a causality. -/
private def ofOpen {M : Type*} [TopologicalSpace M] (P : Precausality M) (h : P.OpenChronology) :
    Causality M := ⟨P, h.le_of_lt, h.isOpen_lt_right, h.isOpen_lt_left⟩

/-- A common sub-extension of the precausalities is one of the causalities. -/
private def toCausal (X : Precausality.CommonSubExtension C₀.toPrecausality C₁.toPrecausality
    C₂.toPrecausality i₁ i₂) : CommonSubExtension C₀ C₁ C₂ i₁ i₂ where
  carrier := X.carrier
  causality := ofOpen X.causality X.openChronology
  a := X.a
  b := X.b
  c := X.c
  ha := (C₀.isCauchyEmbedding_iff_toPrecausality (ofOpen X.causality X.openChronology) X.a).2 X.ha
  hb := ((ofOpen X.causality X.openChronology).isCauchyEmbedding_iff_toPrecausality C₁ X.b).2 X.hb
  hc := ((ofOpen X.causality X.openChronology).isCauchyEmbedding_iff_toPrecausality C₂ X.c).2 X.hc
  comm₁ := X.comm₁
  comm₂ := X.comm₂

private theorem toPre_toCausal (X : Precausality.CommonSubExtension C₀.toPrecausality
    C₁.toPrecausality C₂.toPrecausality i₁ i₂) : (toCausal X).toPre = X := rfl

private theorem toCausal_toPre (X : CommonSubExtension C₀ C₁ C₂ i₁ i₂) :
    toCausal X.toPre = X := rfl

private theorem isMaximal_iff_new (X : CommonSubExtension C₀ C₁ C₂ i₁ i₂) :
    X.IsMaximal ↔ X.toPre.IsMaximal :=
  ⟨fun h Y f hf => h (toCausal Y) f
      ((Causality.commonSubExtension_isMorphism_iff_toPrecausality X (toCausal Y) f).2 hf),
    fun h Y f hf => h Y.toPre f
      ((Causality.commonSubExtension_isMorphism_iff_toPrecausality X Y f).1 hf)⟩

private theorem isMaximal_toCausal {X : Precausality.CommonSubExtension C₀.toPrecausality
    C₁.toPrecausality C₂.toPrecausality i₁ i₂} (h : X.IsMaximal) : (toCausal X).IsMaximal :=
  (isMaximal_iff_new (toCausal X)).2 h

end SubExtension

/-- Today the restated proposition is the old one. -/
private theorem cauchyPgcdAbstract_iff_new :
    CauchyPgcdAbstract.{u} ↔ Precausality.CauchyPgcdOpenChronology.{u} := by
  constructor
  · intro h M₀ M₁ M₂ _ _ _ P₀ P₁ P₂ i₁ i₂ h₀ h₁ h₂ hc ht₁ ht₂ hi₁ hi₂ hr
    obtain ⟨⟨X, hX⟩, hu⟩ := h M₀ M₁ M₂ (ofOpen P₀ h₀) (ofOpen P₁ h₁) (ofOpen P₂ h₂) i₁ i₂ hc ht₁ ht₂
      ((Causality.isCauchyEmbedding_iff_toPrecausality _ _ _).2 hi₁)
      ((Causality.isCauchyEmbedding_iff_toPrecausality _ _ _).2 hi₂)
      ((Causality.isRigid_iff_toPrecausality _ _).2 hr)
    exact ⟨⟨X.toPre, (isMaximal_iff_new X).1 hX⟩, fun Y Z hY hZ =>
      (Causality.commonSubExtension_equivalent_iff_toPrecausality
        (C₀ := ofOpen P₀ h₀) (C₁ := ofOpen P₁ h₁) (C₂ := ofOpen P₂ h₂) (toCausal Y) (toCausal Z)).1
        (hu _ _ (isMaximal_toCausal (C₀ := ofOpen P₀ h₀) (C₁ := ofOpen P₁ h₁) (C₂ := ofOpen P₂ h₂) hY)
          (isMaximal_toCausal (C₀ := ofOpen P₀ h₀) (C₁ := ofOpen P₁ h₁) (C₂ := ofOpen P₂ h₂) hZ))⟩
  · intro h M₀ M₁ M₂ _ _ _ C₀ C₁ C₂ i₁ i₂ hc ht₁ ht₂ hi₁ hi₂ hr
    obtain ⟨⟨X, hX⟩, hu⟩ := h M₀ M₁ M₂ C₀.toPrecausality C₁.toPrecausality C₂.toPrecausality i₁ i₂
      C₀.openChronology C₁.openChronology C₂.openChronology hc ht₁ ht₂
      ((Causality.isCauchyEmbedding_iff_toPrecausality _ _ _).1 hi₁)
      ((Causality.isCauchyEmbedding_iff_toPrecausality _ _ _).1 hi₂)
      ((Causality.isRigid_iff_toPrecausality _ _).1 hr)
    exact ⟨⟨toCausal X, (isMaximal_iff_new (toCausal X)).2 hX⟩, fun Y Z hY hZ =>
      (Causality.commonSubExtension_equivalent_iff_toPrecausality Y Z).2
        (hu _ _ ((isMaximal_iff_new Y).1 hY) ((isMaximal_iff_new Z).1 hZ))⟩

/-! ### The old statements, from the new ones -/

example : type_of% not_cauchyPgcdAbstract := fun h =>
  NoGluing.not_cauchyPgcdAbstract (cauchyPgcdAbstract_iff_new.1 h)

open DensWitness in
example : type_of% cauchyPgcdAbstract_counterexample_symm := by
  obtain ⟨-, -, h₁, h₂, X, Y, hX, hY, hXY, hYX⟩ := NoGluing.cauchyPgcdAbstract_counterexample_symm
  let X' : CommonSubExtension densCausality bigCausality bigCausality id id := toCausal X
  let Y' : CommonSubExtension densCausality bigCausality bigCausality id id := toCausal Y
  exact ⟨(Causality.isCauchyEmbedding_iff_toPrecausality _ _ _).2 h₁,
    (Causality.isRigid_iff_toPrecausality _ _).2 h₂, X', Y', (isMaximal_iff_new X').2 hX,
    (isMaximal_iff_new Y').2 hY,
    fun f hf => hXY f ((Causality.commonSubExtension_isMorphism_iff_toPrecausality X' Y' f).1 hf),
    fun f hf => hYX f ((Causality.commonSubExtension_isMorphism_iff_toPrecausality Y' X' f).1 hf)⟩

example : type_of% densCausality_separates := by
  obtain ⟨-, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆,
    h₁₇, h₁₈, h₁₉, h₂₀⟩ :=
    NoGluing.densCausality_separates
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, (Causality.curvesExtend_iff_toPrecausality _).2 h₇, h₈, h₉, h₁₀, h₁₁,
    h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, (Causality.futureOneConnected_iff_toPrecausality _).2 h₁₈,
    fun W => (Causality.futureOneConnectedOn_iff_toPrecausality _ W).2 (h₁₉ W), h₂₀⟩

example : type_of% densCausality_ers_theorem_4_64_of_isCauchySurfaceOn_secondCountable_noArc := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
    NoGluing.densCausality_ers_theorem_4_64_of_isCauchySurfaceOn_secondCountable_noArc
  refine ⟨h₁, h₂, (Causality.maxCommonDevelopment_eq_toPrecausality _ _ _ _ _).trans h₃, ?_, h₅⟩
  have : {V | DensWitness.densCausality.IsCommonDevelopment ({0} : Set ℝ) ⊤ ersWitnessIoo
      ErsNoArcWitness.clampAgree V} = {V | NoGluing.DensWitness.densCausality.IsCommonDevelopment
      ({0} : Set ℝ) ⊤ ersWitnessIoo ErsNoArcWitness.clampAgree V} :=
    Set.ext fun V => Causality.isCommonDevelopment_iff_toPrecausality _ _ _ _ _ V
  rw [this]; exact h₄

/-! ### The Cauchy surfaces, embeddings and morphisms -/

namespace DensWitness

private theorem isMid_iff_new (D : Causality ℝ) :
    IsMid D ↔ NoGluing.DensWitness.IsMid D.toPrecausality :=
  ⟨fun h => ⟨D.openChronology, h.le_of_dens, h.lt_of_dens, h.le_big, h.lt_big, h.le_small, h.lt_small⟩,
    fun h => ⟨h.le_of_dens, h.lt_of_dens, h.le_big, h.lt_big, h.le_small, h.lt_small⟩⟩

example : type_of% densCausality_isCauchySurface_zero :=
  (Causality.isCauchySurface_iff_toPrecausality _ _).2
    NoGluing.DensWitness.densCausality_isCauchySurface_zero

example : type_of% bigCausality_isCauchySurface_zero :=
  (Causality.isCauchySurface_iff_toPrecausality _ _).2
    NoGluing.DensWitness.bigCausality_isCauchySurface_zero

example : type_of% isEMorphism_dens_big :=
  (Causality.isEMorphism_iff_toPrecausality _ _ _).2 NoGluing.DensWitness.isEMorphism_dens_big

example : type_of% isCauchyEmbedding_dens_big :=
  (Causality.isCauchyEmbedding_iff_toPrecausality _ _ _).2
    NoGluing.DensWitness.isCauchyEmbedding_dens_big

example : type_of% isCauchyEmbedding_big_big :=
  (Causality.isCauchyEmbedding_iff_toPrecausality _ _ _).2
    NoGluing.DensWitness.isCauchyEmbedding_big_big

example : type_of% @key_ineq := fun {_ _} hf {_ _ _ _ _ _} h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ =>
  NoGluing.DensWitness.key_ineq ((Causality.isEMorphismOn_iff_toPrecausality _ _ _ _).1 hf)
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉

example : type_of% @local_midpoint := fun {_ _} hf {_} hx =>
  NoGluing.DensWitness.local_midpoint ((Causality.isEMorphismOn_iff_toPrecausality _ _ _ _).1 hf) hx

example : type_of% bigCausality_isRigid :=
  (Causality.isRigid_iff_toPrecausality _ _).2 NoGluing.DensWitness.bigCausality_isRigid

example : bigSub.toPre = NoGluing.DensWitness.bigSub := rfl

example {D : Causality ℝ} (hD : IsMid D) :
    (midSub hD).toPre = NoGluing.DensWitness.midSub ((isMid_iff_new D).1 hD) := rfl

example : type_of% bigSub_isMaximal :=
  (isMaximal_iff_new bigSub).2 NoGluing.DensWitness.bigSub_isMaximal

example : type_of% not_bigSub_equivalent_base := fun h =>
  NoGluing.DensWitness.not_bigSub_equivalent_base
    ((Causality.commonSubExtension_equivalent_iff_toPrecausality _ _).1 h)

example : type_of% base_equivalent_bigSub :=
  (Causality.commonSubExtension_equivalent_iff_toPrecausality _ _).2
    NoGluing.DensWitness.base_equivalent_bigSub

example : type_of% wideCausality_isMid :=
  (isMid_iff_new _).2 NoGluing.DensWitness.wideCausality_isMid

example : type_of% far2Causality_isMid :=
  (isMid_iff_new _).2 NoGluing.DensWitness.far2Causality_isMid

example : type_of% @IsMid.le_top_iff := fun {_} hD {_ _} =>
  NoGluing.DensWitness.IsMid.le_top_iff ((isMid_iff_new _).1 hD)

example : type_of% @IsMid.globallyHyperbolic := fun {_} hD =>
  NoGluing.DensWitness.IsMid.globallyHyperbolic ((isMid_iff_new _).1 hD)

example : type_of% @IsMid.isCauchySurface_zero := fun {_} hD =>
  (Causality.isCauchySurface_iff_toPrecausality _ _).2
    (NoGluing.DensWitness.IsMid.isCauchySurface_zero ((isMid_iff_new _).1 hD))

example : type_of% @IsMid.isEMorphism_dens := fun {_} hD =>
  (Causality.isEMorphism_iff_toPrecausality _ _ _).2
    (NoGluing.DensWitness.IsMid.isEMorphism_dens ((isMid_iff_new _).1 hD))

example : type_of% @IsMid.isEMorphism_big := fun {_} hD =>
  (Causality.isEMorphism_iff_toPrecausality _ _ _).2
    (NoGluing.DensWitness.IsMid.isEMorphism_big ((isMid_iff_new _).1 hD))

example : type_of% @IsMid.isCauchyEmbedding_dens := fun {_} hD =>
  (Causality.isCauchyEmbedding_iff_toPrecausality _ _ _).2
    (NoGluing.DensWitness.IsMid.isCauchyEmbedding_dens ((isMid_iff_new _).1 hD))

example : type_of% @IsMid.isCauchyEmbedding_big := fun {_} hD =>
  (Causality.isCauchyEmbedding_iff_toPrecausality _ _ _).2
    (NoGluing.DensWitness.IsMid.isCauchyEmbedding_big ((isMid_iff_new _).1 hD))

example : type_of% @midSub_isMaximal := fun {_} hD =>
  (isMaximal_iff_new (midSub hD)).2
    (NoGluing.DensWitness.midSub_isMaximal ((isMid_iff_new _).1 hD))

example : type_of% @isEMorphism_id_of_isMorphism := fun {_ _ hD hD' _} hf =>
  let h := NoGluing.DensWitness.isEMorphism_id_of_isMorphism (hD := (isMid_iff_new _).1 hD)
    (hD' := (isMid_iff_new _).1 hD')
    ((Causality.commonSubExtension_isMorphism_iff_toPrecausality (midSub hD) (midSub hD') _).1 hf)
  ⟨h.1, (Causality.isEMorphism_iff_toPrecausality _ _ _).2 h.2⟩

example : type_of% not_isMorphism_wide_far2 := fun f hf =>
  NoGluing.DensWitness.not_isMorphism_wide_far2 f
    ((Causality.commonSubExtension_isMorphism_iff_toPrecausality (midSub wideCausality_isMid)
      (midSub far2Causality_isMid) f).1 hf)

example : type_of% not_isMorphism_far2_wide := fun f hf =>
  NoGluing.DensWitness.not_isMorphism_far2_wide f
    ((Causality.commonSubExtension_isMorphism_iff_toPrecausality (midSub far2Causality_isMid)
      (midSub wideCausality_isMid) f).1 hf)

end DensWitness

/-! ### The general lemmas on causalities of `ℝ` with the timelike line's curves -/

namespace DensWitness

example : type_of% @not_absolutelyMinimalOn_of_le_gapSet := fun {_} h =>
  NoGluing.DensWitness.not_absolutelyMinimalOn_of_le_gapSet h

example : type_of% @causalCurveOn_iff_timelike := fun {_} h₁ h₂ {_ _ _ _} =>
  Precausality.causalCurveOn_iff_timelike h₁ h₂

example : type_of% @causalCurveIn_iff_timelike := fun {D} h₁ h₂ {_ _ _} =>
  (D.causalCurveIn_iff_toPrecausality _ _ _).trans
    ((Precausality.causalCurveIn_iff_timelike h₁ h₂).trans
      (timelikeLine.causalCurveIn_iff_toPrecausality _ _ _).symm)

example : type_of% @inextensible_iff_timelike := fun {D} h₁ h₂ {_ _ _} =>
  (D.inextensible_iff_toPrecausality _ _ _).trans
    ((Precausality.inextensible_iff_timelike h₁ h₂).trans
      (timelikeLine.inextensible_iff_toPrecausality _ _ _).symm)

example : type_of% @isCauchySurfaceOn_iff_timelike := fun {D} h₁ h₂ {_ _} =>
  (D.isCauchySurfaceOn_iff_toPrecausality _ _).trans
    (Precausality.isCauchySurfaceOn_iff_timelike h₁ h₂)

example : type_of% @chronalNeighbours_of_timelike := fun {_} h =>
  Precausality.chronalNeighbours_of_timelike h

example : type_of% @chronalCurveOn_iff_timelike := fun {_} h₁ h₂ {_ _ _ _} =>
  Precausality.chronalCurveOn_iff_timelike h₁ h₂

example : type_of% @futureOneConnectedOn_of_timelike := fun {D} h₁ h₂ W =>
  (D.futureOneConnectedOn_iff_toPrecausality W).2
    (Precausality.futureOneConnectedOn_of_timelike h₁ h₂ W)

end DensWitness

end Causal
