import Causal.NoGluing.TransparentLine
import Causal.Sheaf.Cosheaf

/-!
# The line with a transparent point is not a cosheaf

Target `T-abs-causality-sheaf`; layer 1. **No label is marked.** `cexemple:point_transparent` (`ETT.tex`) is a precausality and not
a causality under gluing (DEC-167, DEC-308). It has the first three axioms, that is the list (a), (b), (c) of `defi:causalite`,
« Equivalently […] » (`ETT.tex:245`), with an open chronology; and it is not a cosheaf, in the notes' category nor in the paper's
category `𝐂`. So the first sentence of `defi:causalite`, read as « cosheaf », says more than the list.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open CategoryTheory CategoryTheory.Limits TopologicalSpace

/-- **The line with a transparent point is not a cosheaf.** -/
theorem transparentLine_not_isSheaf_op : ¬ TopCat.Presheaf.IsSheaf (X := TopCat.of ℝ)
    (transparentLine.functor transparentLine_openChronology).op := fun h =>
  transparentLine_not_glues.2 ((Precausality.glues_iff_isSheaf_op _).2 h)

/-- Nor is it one in the category `𝐂` of the paper: for some family, the union is not the colimit. -/
theorem transparentLine_not_isColimit_cObj : ∃ (ι : Type) (O : ι → Opens ℝ),
    IsEmpty (IsColimit ((transparentLine.functorC transparentLine_openChronology).mapCocone (Pairwise.cocone O))) := by
  by_contra h
  push Not at h
  exact transparentLine_not_glues.2 ((Precausality.glues_iff_isColimit_cObj transparentLine_openChronology).2 fun O => h _ O)

end Causal
