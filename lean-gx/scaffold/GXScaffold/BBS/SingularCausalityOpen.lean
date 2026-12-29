import GX.BBS.SingularCausality
import GX.BBS.AdSLocTrans
import GX.BBS.TimelikeCausality

/-!
# BBS § 6, the bridge to ETT, open part: openness of `I^±_U` at the points of time-like singular lines (the transitivity for `κ < 0` is now `GX.BBS.AdSLocTrans`)

Target `T-bbs-s6-precausality` (`roadmap/roadmap.toml`; research target, no label; DEC-213,
DEC-214). The statements the closer of the target could not close, each tagged with its
obstruction. Scaffold only: this file stays in `GXScaffold` and is not graduated. Imports
`GX.BBS.SingularCausality`, `GX.BBS.AdSLocTrans` (T-bbs-ads-loc-trans, which closed the
two `κ < 0` transitivity statements) and `GX.BBS.TimelikeCausality`
(T-bbs-s6-timelike-causality, which closed the openness at time-like line points at `κ = −1`).
2 `sorry` (the openness at time-like line points for `κ ≠ −1`), standard axioms otherwise.

## Main declarations

* `GX.isLocTrans_kle_of_neg`, `GX.isLocTrans_klt_of_neg`: `KLe κ`, `KLt κ` transitive near the
  diagonal of `X_κ` for `κ < 0` (proved at `κ = 0` in `SingularCausality`: `isLocTrans_kle_zero`,
  `isLocTrans_klt_zero`); **proved** (T-bbs-ads-loc-trans) as `AdSLocTrans`'s
  `isLocTrans_kle_neg`, `isLocTrans_klt_neg`, of which they are now aliases; with them
  `IsCurve.concat` applies at every `κ < 0`.
* `GX.SingularChartStructure.lt_right_mem_nhds_of_line`, `…lt_left_mem_nhds_of_line`: `I^±_U(x)`
  is a neighbourhood of each of its points lying on a time-like singular line, `κ ≤ 0`; by cases:
  **proved** at `κ = −1` (`TimelikeCausality`'s `lt_right_mem_nhds_of_timelike`,
  `lt_left_mem_nhds_of_timelike`), one tagged `sorry` each for `κ ≠ −1`.
* `GX.SingularChartStructure.timelikeCausality`: the `Causal.Causality` of a singular κ-structure,
  `κ ≤ 0`, all of whose singular points lie on time-like lines (`HasTimelikeLines`), assembled from
  the two statements above and the proved regular case (`lt_right_mem_nhds`, `lt_left_mem_nhds`);
  at `κ = −1` its sorry-free form is `TimelikeCausality`'s `adsTimelikeCausality`.

## SCOPE (disclosed)

* The two `κ < 0` transitivity statements are closed (T-bbs-ads-loc-trans); the openness at
  time-like line points is closed at `κ = −1` (T-bbs-s6-timelike-causality); only `κ ≠ −1` remains
  open here.
* The openness for `κ ≠ −1` is stated for the chain precausality of record; it is not known to the
  closer whether it holds as stated (a **[r]** expectation, not evidence): the `κ = −1` proof uses
  FutPast's vertex computation `chronFuture_vertex` (radial curves, `klt_radial`), which is
  proved at `κ = −1` only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `337f2ca`.
-/

noncomputable section

open Set Filter Topology Relation

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- **`KLe κ` is transitive near the diagonal of `X_κ`, `κ < 0`.** -/
theorem isLocTrans_kle_of_neg {κ : ℝ} (hκ : κ < 0) : IsLocTrans κ (KLe κ) :=
  isLocTrans_kle_neg hκ

/-- **`KLt κ` is transitive near the diagonal of `X_κ`, `κ < 0`.** -/
theorem isLocTrans_klt_of_neg {κ : ℝ} (hκ : κ < 0) : IsLocTrans κ (KLt κ) :=
  isLocTrans_klt_neg hκ

namespace SingularChartStructure

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- **`I⁺_U(x)` is a neighbourhood of each of its points on a time-like singular line**, `κ ≤ 0`. -/
theorem lt_right_mem_nhds_of_line (hκ : κ ≤ 0) {U : TopologicalSpace.Opens M} {x y : M}
    (hy : TransGen (CurveJoin (A.IsCurve (KLt κ)) U) x y)
    (hyl : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (φ : OpenPartialHomeomorph M (Susp (BiSusp L))), y ∈ φ.source ∧
        A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0) :
    {y' | TransGen (CurveJoin (A.IsCurve (KLt κ)) U) x y'} ∈ 𝓝 y := by
  by_cases hκ1 : κ = -1
  · subst hκ1
    exact lt_right_mem_nhds_of_timelike hy hyl
  · sorry -- SORRY(T-bbs-s6-precausality): `κ ≠ −1` (`κ = 0` and `κ < 0`, `κ ≠ −1`): the proof of `TimelikeCausality.lt_right_mem_nhds_of_timelike` reads the future and past of the vertex of `e(𝔢(L))` as `e(ℍ^±(𝔢(L)))` (FutPast's `chronFuture_vertex`, `suspCone_subset_radial`, FutPastConverse's `futIn_subset_of_vertex`) and estimates the centring translations (`exists_trMap_ball`, `centrePH_singLine_zero`), all proved at `κ = −1` only

/-- **`I⁻_U(x)` is a neighbourhood of each of its points on a time-like singular line**, `κ ≤ 0`. -/
theorem lt_left_mem_nhds_of_line (hκ : κ ≤ 0) {U : TopologicalSpace.Opens M} {x y : M}
    (hy : TransGen (CurveJoin (A.IsCurve (KLt κ)) U) y x)
    (hyl : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (φ : OpenPartialHomeomorph M (Susp (BiSusp L))), y ∈ φ.source ∧
        A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0) :
    {y' | TransGen (CurveJoin (A.IsCurve (KLt κ)) U) y' x} ∈ 𝓝 y := by
  by_cases hκ1 : κ = -1
  · subst hκ1
    exact lt_left_mem_nhds_of_timelike hy hyl
  · sorry -- SORRY(T-bbs-s6-precausality): `κ ≠ −1`, the past form of `lt_right_mem_nhds_of_line`, same obstruction (FutPast's vertex futures and pasts, FutPastConverse's `futIn_subset_of_vertex`, the translation estimates of `TimelikeCausality`: `κ = −1` only)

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
    A.precausality_glues

theorem timelikeCausality_toPrecausality (hκ : κ ≤ 0) (hA : A.HasTimelikeLines) :
    (A.timelikeCausality hκ hA).toPrecausality = A.precausality := rfl

end SingularChartStructure

end GX
