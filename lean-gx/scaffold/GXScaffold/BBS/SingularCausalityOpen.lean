import GX.BBS.SingularCausality

/-!
# BBS § 6, the bridge to ETT, open part: openness of `I^±_U` at the points of time-like singular lines, and transitivity of `KLe κ`, `KLt κ` near the diagonal for `κ < 0`

Target `T-bbs-s6-precausality` (`roadmap/roadmap.toml`; research target, no label; DEC-213,
DEC-214). The statements the closer of the target could not close, each tagged with its
obstruction. Scaffold only: this file stays in `GXScaffold` and is not graduated. Imports
`GX.BBS.SingularCausality`. 4 `sorry`, standard axioms otherwise.

## Main declarations

* `GX.isLocTrans_kle_of_neg`, `GX.isLocTrans_klt_of_neg`: `KLe κ`, `KLt κ` transitive near the
  diagonal of `X_κ` for `κ < 0` (proved at `κ = 0` in `SingularCausality`: `isLocTrans_kle_zero`,
  `isLocTrans_klt_zero`); with them `IsCurve.concat` applies at `κ = −1`.
* `GX.SingularChartStructure.lt_right_mem_nhds_of_line`, `…lt_left_mem_nhds_of_line`: `I^±_U(x)`
  is a neighbourhood of each of its points lying on a time-like singular line, `κ ≤ 0`.
* `GX.SingularChartStructure.timelikeCausality`: the `Causal.Causality` of a singular κ-structure,
  `κ ≤ 0`, all of whose singular points lie on time-like lines (`HasTimelikeLines`), assembled from
  the two statements above and the proved regular case (`lt_right_mem_nhds`, `lt_left_mem_nhds`).

## SCOPE (disclosed)

* The openness at a point of a time-like line is stated for the chain precausality of record; it is
  not known to the closer whether it holds as stated (a **[r]** expectation, not evidence).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`.
-/

noncomputable section

open Set Filter Topology Relation

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- **`KLe κ` is transitive near the diagonal of `X_κ`, `κ < 0`.** -/
theorem isLocTrans_kle_of_neg {κ : ℝ} (hκ : κ < 0) : IsLocTrans κ (KLe κ) := by
  sorry -- SORRY(T-bbs-s6-precausality): the reverse triangle inequality of AdS near the diagonal: from `−1 < ⟨a, b⟩ ≤ 1`, `ω(a, b) ≥ 0` and the same for `(b, c)`, all three points close, `⟨a, c⟩ ≤ 1` and `ω(a, c) ≥ 0`; the closed-cone algebra of `kle_neg_one_iff` in a normal neighbourhood, not formalized

/-- **`KLt κ` is transitive near the diagonal of `X_κ`, `κ < 0`.** -/
theorem isLocTrans_klt_of_neg {κ : ℝ} (hκ : κ < 0) : IsLocTrans κ (KLt κ) := by
  sorry -- SORRY(T-bbs-s6-precausality): as `isLocTrans_kle_of_neg`, with the strict inequalities of `klt_neg_iff` (`⟨a, c⟩² < 1`, `ω(a, c) > 0`) for three close points

namespace SingularChartStructure

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- **`I⁺_U(x)` is a neighbourhood of each of its points on a time-like singular line**, `κ ≤ 0`. -/
theorem lt_right_mem_nhds_of_line (hκ : κ ≤ 0) {U : TopologicalSpace.Opens M} {x y : M}
    (hy : TransGen (CurveJoin (A.IsCurve (KLt κ)) U) x y)
    (hyl : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (φ : OpenPartialHomeomorph M (Susp (BiSusp L))), y ∈ φ.source ∧
        A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0) :
    {y' | TransGen (CurveJoin (A.IsCurve (KLt κ)) U) x y'} ∈ 𝓝 y := by
  sorry -- SORRY(T-bbs-s6-precausality): the last curve reaches `y` through FutPast's line clause in some local model `φ`; continuing it to the points near `y` needs the local futures of the points of `e(𝔢(L))` near the line (FutPastLine's `futIn_lineNbhd` gives them at the points of the line, `κ = −1`, in the model's own curves only), and their transfer to `A` needs the germ independence of the local models (FutPast SCOPE (b), T-bbs-vertex-germ-rigidity); openness at the apices of a time-like line is HSFutPast SCOPE (b)

/-- **`I⁻_U(x)` is a neighbourhood of each of its points on a time-like singular line**, `κ ≤ 0`. -/
theorem lt_left_mem_nhds_of_line (hκ : κ ≤ 0) {U : TopologicalSpace.Opens M} {x y : M}
    (hy : TransGen (CurveJoin (A.IsCurve (KLt κ)) U) y x)
    (hyl : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (φ : OpenPartialHomeomorph M (Susp (BiSusp L))), y ∈ φ.source ∧
        A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0) :
    {y' | TransGen (CurveJoin (A.IsCurve (KLt κ)) U) y' x} ∈ 𝓝 y := by
  sorry -- SORRY(T-bbs-s6-precausality): the past form of `lt_right_mem_nhds_of_line`, same obstruction

variable (A)

/-- **The causality of a singular κ-spacetime with time-like singular lines only**, `κ ≤ 0`: the
precausality of `A`, its chronological futures and pasts open (the regular points by
`lt_right_mem_nhds`, `lt_left_mem_nhds`; the singular points by the two tagged statements). -/
def timelikeCausality (hκ : κ ≤ 0) (hA : A.HasTimelikeLines) : Causal.Causality M :=
  curveCausality (A.IsCurve (KLe κ)) (A.IsCurve (KLt κ)) A.isCurve_const
    (fun _ hγ => hγ.mono fun _ _ => KLt.kle)
    (fun _ _ => isOpen_iff_mem_nhds.2 fun y hy => by
      by_cases hys : y ∈ A.sing
      · exact lt_right_mem_nhds_of_line hκ hy (hA y hys)
      · exact lt_right_mem_nhds (hasChords_of_nonpos hκ) hy hys)
    (fun _ _ => isOpen_iff_mem_nhds.2 fun y hy => by
      by_cases hys : y ∈ A.sing
      · exact lt_left_mem_nhds_of_line hκ hy (hA y hys)
      · exact lt_left_mem_nhds (hasChords_of_nonpos hκ) hy hys)

theorem timelikeCausality_toPrecausality (hκ : κ ≤ 0) (hA : A.HasTimelikeLines) :
    (A.timelikeCausality hκ hA).toPrecausality = A.precausality := rfl

end SingularChartStructure

end GX
