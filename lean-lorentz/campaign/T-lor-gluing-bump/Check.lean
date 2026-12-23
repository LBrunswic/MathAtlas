import Lorentz

/-! T-lor-gluing-bump: the field is there, and the restated theorem is at least the old one. -/
open TopologicalSpace Lorentz

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) 1 M]
  {g : Metric E M} (τ : TimeOrientation g) (W : Opens M)

example : τ.causality.toPrecausality.Glues := τ.causality.glues
example (T : E → E) : (fieldLines T).toPrecausality.Glues := (fieldLines T).glues

/-- The old statement: a causality with its gluing, now a pair in a subtype. -/
example : (⟨(τ.restrict W).causality, (τ.restrict W).precausality_glues⟩ :
      {C : Causal.Causality W // C.toPrecausality.Glues}) =
    ⟨Causal.GluedCausality.onOpen τ.causality W, (Causal.GluedCausality.onOpen τ.causality W).glues⟩ :=
  Subtype.ext (τ.restrict_gluedCausality W)

#check @TimeOrientation.restrict_gluedCausality
#print axioms TimeOrientation.restrict_gluedCausality
#print axioms TimeOrientation.causality
#print axioms fieldLines
