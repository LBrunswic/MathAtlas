import Causal.Remarks.SingularTwoLines.Structure
import Causal.Remarks.SingularCBG.Examples

/-!
# A globally hyperbolic singular flat spacetime with a massive line and BTZ lines

Programme target `T-loc-singular-two-lines` (layer 3). No label of ETT is certified; cited: `def:singular_spacetime` — `ETT.tex:1500`, `theo:CBG`.

**The construction**: the double cover of `E₀ ∩ {τ > 0}` branched along a timelike geodesic of its regular part. In `E₀`, `ds² = -2dτdr + dr² + r²dθ²`; the flat chart is `t = τ + rθ²/2`, `x = t - r`, `y = -rθ`, and the
geodesic `{x = y = 0}` is `{θ = 0, r = τ}`, `τ > 0`.
* Around the geodesic the cover is `E_{4π}`, the double cover of `E^{1,2}` branched along a timelike line: a massive line of angle `4π`.
* The BTZ line is off the geodesic, so it is not branched: the points over it are BTZ points.
* The projection is proper with finite fibres and respects `≤`, so global hyperbolicity comes from that of `E₀` (`Causality.GloballyHyperbolic.of_finite_proper`). No gluing, no time function, no slab.

| file | what |
|---|---|
| `Causal.FiniteProperMap` | global hyperbolicity of the source of a finite proper map; no model |
| `SingularTwoLines.Cover` | the space `Dbl`, its charts, connected, the projection proper with finite fibres |
| `SingularTwoLines.Structure` | the structure, the singular points (`mem_sing_iff`), `globallyHyperbolic` |

* **`exists_two_lines`**: a connected, globally hyperbolic singular flat spacetime with a point in `sing₀` and one in `sing_κ`, `κ = 4π`.
* `isMassSpacetime_two_lines_iff`: it is an `E_A`-spacetime iff `0 ∈ A` and `4π ∈ A`.
* **`exists_not_surjective_two_lines`**: a proper open `W` of it, globally hyperbolic, with points of both kinds, of which it is a Cauchy extension; the universal extension of `W` is not onto.
  `SingularCBG.exists_not_surjective_of_isCompact` gives such a `W` around any compact set.
* The singular points are one massive line and two BTZ lines (`Dbl.sing_four_pi_eq`, `Dbl.sing_zero_eq`, `Dbl.disjoint_btzLine`).

## SCOPE (disclosed)

* **The angle is `4π`, larger than `2π`**. ETT calls `E_α` a massive particle for every `α > 0` (`ETT.tex:1327`), so the example is in its class; for a physicist an angle above `2π` is a negative mass. A cover of `E₀` gives
  multiples of `2π` only; an example with a massive line of angle less than `2π` is not here.
* It is not a maximal spacetime: `τ > 0` is cut in `E₀`. Nothing here asks it.
* It is not Cauchy-compact, and nothing is said of that case.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace SingularGeneral SingularRigid
open scoped Real

namespace TwoLines

open Dbl SingularCBG

/-- A point over the axis of `E₀`, at time `1`. -/
def btz : Dbl := ⟨(((1 : ℝ), (0 : ℂ)), 1), by norm_num, by rw [zeta_axis]; norm_num⟩

theorem bp_mem : bp ∈ SFALocal.sing Dbl (4 * π) := mem_sing_four_pi rfl
theorem btz_mem : btz ∈ SFALocal.sing Dbl 0 := mem_sing_zero rfl

/-- **A connected, globally hyperbolic singular flat spacetime with a massive line and BTZ lines.** `4π > 0` and `4π ≠ 2π`. -/
theorem exists_two_lines : ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) N) (C : Causality N),
    IsMassSpacetime (Ici 0) C ∧ C.GloballyHyperbolic ∧ (SFALocal.sing N 0).Nonempty ∧
      ∃ κ : ℝ, 0 < κ ∧ κ ≠ 2 * π ∧ (SFALocal.sing N κ).Nonempty :=
  ⟨Dbl, inferInstance, inferInstance, Dbl.causality, isMassSpacetime, globallyHyperbolic, ⟨btz, btz_mem⟩, 4 * π, by positivity,
    by linarith [Real.pi_pos], ⟨bp, bp_mem⟩⟩

/-- **It is an `E_{0, 4π}`-spacetime, and not an `E_A`-spacetime for a smaller set of angles**: neither massive alone, nor BTZ alone. -/
theorem isMassSpacetime_two_lines_iff {A : Set ℝ} : IsMassSpacetime A Dbl.causality ↔ 0 ∈ A ∧ 4 * π ∈ A := by
  rw [isMassSpacetime_iff_sing]
  refine ⟨fun h ↦ ⟨h.2 _ ⟨btz, btz_mem⟩, h.2 _ ⟨bp, bp_mem⟩⟩, fun h ↦ ⟨isMassSpacetime, fun α ⟨x, hx⟩ ↦ ?_⟩⟩
  rcases mem_sing_iff.1 hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact h.2
  · exact h.1

/-- **`theo:CBG` at a spacetime with both kinds of lines**: a globally hyperbolic open `W` of it, with BTZ points and massive points, has a Cauchy extension which is not onto; so the universal
one is not onto either. -/
theorem exists_not_surjective_two_lines : ∃ W : Opens Dbl, W ≠ ⊤ ∧ IsMassSpacetime (Ici 0) (GluedCausality.onOpen Dbl.causality W) ∧
    (GluedCausality.onOpen Dbl.causality W).GloballyHyperbolic ∧ (SFALocal.sing W 0).Nonempty ∧ (SFALocal.sing W (4 * π)).Nonempty ∧
    IsMassCauchyEmbedding (GluedCausality.onOpen Dbl.causality W) Dbl.causality (Subtype.val : W → Dbl) ∧
    ∃ E : CauchyExtension.{0, 0} (GluedCausality.onOpen Dbl.causality W), E.IsUniversal.{0, 0, 0} ∧ ¬ Function.Surjective E.emb := by
  obtain ⟨W, h1, h2, h3, h4⟩ := exists_not_surjective_of_isCompact isMassSpacetime globallyHyperbolic (K := {btz, bp}) (Set.toFinite _).isCompact ⟨btz, by simp⟩
  have hs : ∀ (x : W) α, (x : Dbl) ∈ SFALocal.sing Dbl α → x ∈ SFALocal.sing W α := fun x α hx ↦
    ((isMorOn_top_of_injective h3.covered isMassSpacetime.covered h4.3 h4.4).mem_sing_iff (x := x) trivial α).2 hx
  obtain ⟨E, hE⟩ := CauchyExtension.exists_isUniversal.{0, 0} h3 h4.1
  exact ⟨W, h2, h3, h4.1, ⟨⟨btz, h1 (by simp)⟩, hs _ _ btz_mem⟩, ⟨⟨bp, h1 (by simp)⟩, hs _ _ bp_mem⟩, h4, E, hE,
    not_surjective_of_isUniversal isMassSpacetime h2 h3 h4 hE⟩

end TwoLines

end Causal
