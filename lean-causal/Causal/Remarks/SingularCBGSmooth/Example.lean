import Causal.Remarks.SingularCBGSmooth
import Causal.Remarks.SingularTwoLines

/-!
# A spacetime diffeomorphic to a strictly larger Cauchy extension, with massive and BTZ lines

Instance of `Causal.Remarks.SingularCBGSmooth` (T-loc-singular-cbg-smooth), layer 3. No label of ETT is certified; cited: `theo:CBG` — `ETT.tex:1884`.

* **`TwoLines.exists_diffeomorph_proper_open`**: in the spacetime `Dbl` with one massive line and two BTZ lines, a proper open part `W`, with points of both kinds, of which `Dbl` is a Cauchy extension, and a diffeomorphism `W → Dbl` which is the inclusion on a
  Cauchy surface of both.

## SCOPE (disclosed)

* The smooth structures are the cylindrical ones. The massive line has the angle `4π`.
* The extension is `Dbl`, not shown maximal.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace
open scoped Manifold ContDiff Real

namespace Causal

namespace TwoLines

open SingularCBG SingularRigid SingularGeneral SingularSmooth

/-- **`W` is a proper part of `Dbl`, and is diffeomorphic to `Dbl`**, by a map which is the inclusion on a Cauchy surface. -/
theorem exists_diffeomorph_proper_open : ∃ (W : Opens Dbl) (hW : IsMassSpacetime (Ici 0) (GluedCausality.onOpen Dbl.causality W)), W ≠ ⊤ ∧
    (SFALocal.sing W 0).Nonempty ∧ (SFALocal.sing W (4 * π)).Nonempty ∧
    letI := smoothBase hW AxisChange.refl; letI := smoothBase Dbl.isMassSpacetime AxisChange.refl
    ∃ S : Set W, (GluedCausality.onOpen Dbl.causality W).IsCauchySurface S ∧ Dbl.causality.IsCauchySurface (Subtype.val '' S) ∧
      ∃ Ψ : Diffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) W Dbl ∞, ∀ x ∈ S, Ψ x = x := by
  obtain ⟨W, hne, hW, hG, h0, h4, he, -⟩ := exists_not_surjective_two_lines
  let F : CauchyExtension.{0, 0} (GluedCausality.onOpen Dbl.causality W) :=
    { carrier := Dbl, covered := Dbl.isMassSpacetime.covered, causality := Dbl.causality, causality_eq := Dbl.isMassSpacetime.causality_eq, emb := Subtype.val, isCauchy := he }
  haveI := hW.t2; haveI := hW.secondCountable
  obtain ⟨T₀, h1, h2, -, -, h3, h5⟩ := SingularSmoothTime.exists_smooth_cauchyTimeFunction hW.isoChartsCover hG
  exact ⟨W, hW, hne, h0, h4, T₀ ⁻¹' {0}, h5 0, (F.exists_diffeomorph_base hW T₀ h1 h2 0 (h5 0)).1, F.exists_diffeomorph_base_carrier hW T₀ h1 h2 h3 h5 0⟩

end TwoLines

end Causal
