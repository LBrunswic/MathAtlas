import Causal

/-!
# What the gluing field of `Causality` gives and excludes (T-abs-gluing-field)

The field is there, in both structures; every causality is absolutely minimal, on every open set; and no
causality has the relations of the objects that do not glue.
-/

open Set TopologicalSpace Causal

example {M : Type*} [TopologicalSpace M] (C : Causality M) : ∀ W, C.AbsolutelyMinimalOn W := C.glues
example {M : Type*} [TopologicalSpace M] {W : Opens M} (L : LocalCausality W) :
    ∀ W' ≤ W, L.toLocalPrecausality.extend.AbsolutelyMinimalOn W' := L.glues
example {M : Type*} [TopologicalSpace M] (C : Causality M) (W : Opens M) :
    (GluedCausality.onOpen C W).AbsolutelyMinimal := (GluedCausality.onOpen C W).absolutelyMinimal

/-- A precausality with an open chronology that glues is a causality, and conversely. -/
example {M : Type*} [TopologicalSpace M] (P : Precausality M) :
    (∃ C : Causality M, C.toPrecausality = P) ↔ P.OpenChronology ∧ P.Glues :=
  ⟨by rintro ⟨C, rfl⟩; exact ⟨C.openChronology, C.glues⟩,
    fun ⟨h, hg⟩ => ⟨⟨P, h.le_of_lt, h.isOpen_lt_right, h.isOpen_lt_left, hg⟩, rfl⟩⟩

theorem none_of {M : Type*} [TopologicalSpace M] {P : Precausality M} (h : ¬ P.Glues) :
    ¬ ∃ C : Causality M, C.toPrecausality = P := by
  rintro ⟨C, rfl⟩; exact h C.glues

example : ¬ ∃ C : Causality _, C.toPrecausality = gateLine := none_of gateLine_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = jumpLine := none_of jumpLine_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = globalLine := none_of globalLine_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = pointedLine := none_of pointedLine_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = pointedLineMR := none_of pointedLineMR_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = transparentLine := none_of transparentLine_not_glues.2
example : ¬ ∃ C : Causality _, C.toPrecausality = orderLine := none_of orderLine_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = timelikeLineTop := none_of timelikeLineTop_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = deuxPushup := none_of deuxPushup_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = totalLine := none_of totalLine_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = bowtie := none_of bowtie_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = fan := none_of fan_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = doubledLine := none_of doubledLine_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = linearCausality ℚ := none_of linearCausality_rat_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = linearCausality ℕ := none_of linearCausality_nat_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = LineDevelopment.allRelated ℝ :=
  none_of LineDevelopment.allRelated_real_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = sourceLine := none_of sourceLine_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = radialLine := none_of radialLine_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = puncturedPlane := none_of puncturedPlane_not_glues
example (n : ℕ) (hn : 1 ≤ n) : ¬ ∃ C : Causality _, C.toPrecausality = galileo n :=
  none_of (galileo_not_glues n hn)
example : ¬ ∃ C : Causality _, C.toPrecausality = DensWitness.densCausality :=
  none_of DensWitness.densCausality_not_glues
example : ¬ ∃ C : Causality _, C.toPrecausality = arcPrecausality GluingModels.jumpArc :=
  none_of arcPrecausality_jumpArc_not_glues

/-! The present statement of the ladder's fact, and the theorem the keeper can cite. -/
#check @Causality.absolutelyMinimal
#print axioms Causality.absolutelyMinimal
#print axioms Causality.absolutelyMinimalOn
#print axioms existsUnique_gluedCausality_GX
#print axioms existsUnique_gluedCausality_localIsomorphism
