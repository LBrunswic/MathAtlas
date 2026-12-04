import GX.Lorentz.LineStaticCausal

/-!
# BBS § 6, the static chart of a time-like line at `κ = −1`, its causal half through the line: the static chart of `GX.Lorentz.LineStaticChart` is a `Causal.ChartIso` from every Causality of record of `e(𝔢(L))` onto `Causal.staticCausality H_α` on the whole ball about the vertex, and its static time is a local time function through the line — on one local lemma at the line points

Target `T-bbs-s6-line-time` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no `\label`, so
nothing is marked; route `papers/bbs/NOTES-3+1.md` N38 § 5; DEC-213, DEC-214). Imports
`GXScaffold.Lorentz.LineStaticCausal` only (the regular part, 0 `sorry`). **1 `sorry`**:
`…PushAngle.exists_isoNear_line`.

> The same map is a `Causal.ChartIso` from the Causality of record of `e(𝔢(L))` (near the vertex)
> onto `staticCausality (SphHemiCone α)`. […] The line points go through `TimelikeCausality`.
> (N38 § 5)
>
> its static time t is the local time function this target first asked for (strictly increasing
> along the causal curves of record, through the line). (roadmap, T-bbs-s6-line-time)

## Main declarations

* `GX.GammaLinkCircle.DevData.PushAngle.exists_isoNear_line` — the local agreement at a point of
  the line (**the `sorry`**, SCOPE (a)).
* `…PushAngle.chartIso_lineStaticChart` — the static chart is a `Causal.ChartIso C'
  (staticCausality H_α)` on the whole ball (local agreement at the regular points,
  `exists_isoNear_reg`, and at the line points, assembled by `GX.E0.chartIso_of_isoNear`).
* `…PushAngle.exists_lineStaticChartIso` — the target's statement: for every small `ε > 0`, an
  open partial homeomorphism with source `Susp.ball ε` onto an open neighbourhood of `(0, apex)`
  in `ℝ × H_α`; the vertex to `(0, apex)`, the singular points exactly to `ℝ × {apex}`, the line
  point of proper time `θ` to `(θ, apex)` (every line point of the ball, no arc condition); a
  `Causal.ChartIso` from every Causality of record.
* `…PushAngle.lineStaticTime` — the static time is a local time function on every open subset of
  the ball, through the line.

## Hypothesis checklist

| N38 § 5 / the target | here |
|---|---|
| the Causality of record | ✓ every `C'` extending the precausality of record |
| « small » ball about the vertex | ✓ every `0 < ε ≤ ε₀` |
| line points | ⚠ the `sorry` |

## SCOPE (disclosed)

* **(a) The line points** (`exists_isoNear_line`). Near a line point the relations of `C'` are
  chains of curves of record whose clause at a line parameter is read in *some* local model
  `e(𝔢(L'))` through an isomorphism (`SingularChartStructure.IsCurve`), with the developed line
  `lineVal` and no condition on two regular parameters. The comparison with 1-Lipschitz graphs
  through the apex needs: (i) that clause carried into this model (`germ_independence_all`);
  (ii) in static coordinates, `KLe (−1) (lineVal θ) (dev z) ⟺ d(apex, x) ≤ t − θ` — **proved in
  the frame** in `GXScaffold.Lorentz.LineStaticCausal` (`kle_lineVal_iff_static`); what remains of
  (ii) is that the other chart values `g · dev z`, `g ∈ Γ_p`, give the same, `Γ_p` fixing
  `lineVal`; (iii) for two regular parameters near a line parameter, a split at the line
  parameters and the regular part; (iv) conversely, a 1-Lipschitz graph through the apex as one
  curve of record of this model, its regular clause read through `isIso_regChart`.
* **(b) Consequences not stated here**: push-up on the ball (`pushUpOn_of_chartIso`,
  T-bbs-s6-pushup) and the cone slice at a line point (`coneSlice_of_chartIso`,
  T-bbs-s6-cone-slice-line) are one lemma each from `chartIso_lineStaticChart`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through `GXScaffold.Lorentz.LineStaticCausal`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable {Δ : C.DevData}

namespace PushAngle

variable (A : Δ.PushAngle)

section Assembly

variable [Fact (0 < C.coneAngle)] {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
  (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1)

/-- **Local agreement at a point of the line** (the singular half of the comparison). -/
theorem exists_isoNear_line {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {y : Susp (BiSusp L)} (hy : y ∈ (Susp.ball ε : Set (Susp (BiSusp L))))
    (hys : y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing) :
    ∃ O : TopologicalSpace.Opens (Susp (BiSusp L)), y ∈ O ∧
      O ≤ Causal.chartSource (A.lineStaticChart h hT) ∧
      E0.IsoNear C' (Causal.staticCausality (SphHemiCone C.coneAngle)) (A.lineStaticChart h hT)
        O := by
  sorry -- SORRY(T-bbs-s6-line-time): a curve of record through the line is read in another
  -- local model (its clause must be carried here by germ_independence_all); the comparison
  -- KLe(lineVal θ, dev z) ⟺ d(apex, x) ≤ t − θ is proved in the frame (kle_lineVal_iff_static)
  -- but not for the other chart values g · dev z, g ∈ Γ_p; pairs of regular parameters near a
  -- line parameter are not split; and a 1-Lipschitz graph through the apex is not yet shown to
  -- be one curve of record of this model

/-- **The static chart is a chart isomorphism** onto `Causal.staticCausality H_α`, for every
Causality extending the precausality of record (rests on `exists_isoNear_line`). -/
theorem chartIso_lineStaticChart {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality) :
    Causal.ChartIso C' (Causal.staticCausality (SphHemiCone C.coneAngle))
      (A.lineStaticChart h hT) := by
  have hmin : ∀ W : TopologicalSpace.Opens (Susp (BiSusp L)), C'.AbsolutelyMinimalOn W :=
    fun W => ((SingularChartStructure.causallyArcConnected hC').mono le_top).absolutelyMinimalOn
  have hminD : ∀ W : TopologicalSpace.Opens (ℝ × SphHemiCone C.coneAngle),
      (Causal.staticCausality (SphHemiCone C.coneAngle)).AbsolutelyMinimalOn W :=
    fun W => (Causal.staticCausality.causallyArcConnected.mono le_top).absolutelyMinimalOn
  refine E0.chartIso_of_isoNear hmin hminD fun y hy => ?_
  by_cases hys : y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing
  · exact A.exists_isoNear_line h hT hC' hy hys
  · exact A.exists_isoNear_reg h hT hC' hy hys


end Assembly

/-! ## The static chart, causal half -/

/-- **The static chart of a time-like line is a chart isomorphism onto the static spacetime over
`H_α`** (N38 § 5, T-bbs-s6-line-time): for every small `ε > 0`, an open partial homeomorphism
`e` with source the ball `Susp.ball ε` about the vertex of `e(𝔢(L))`, onto an open neighbourhood
of `(0, apex)` in `ℝ × H_α`, `α = C.coneAngle`, given by the static coordinates; the vertex to
`(0, apex)`, the singular points exactly to `ℝ × {apex}`, the line point of proper time `θ` to
`(θ, apex)` (every line point of the ball); and `e` is a `Causal.ChartIso` from every Causality
extending the precausality of record onto `Causal.staticCausality H_α`. -/
theorem exists_lineStaticChartIso : ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
    ∃ e : OpenPartialHomeomorph (Susp (BiSusp L)) (ℝ × SphHemiCone C.coneAngle),
      e.source = Susp.ball ε ∧ IsOpen e.target ∧ ((0 : ℝ), SphHemiCone.apex) ∈ e.target ∧
      (∀ x ∈ A.lineCylDom ε, e (A.pt x) = staticCoord C.coneAngle x) ∧
      (∀ y ∈ (Susp.ball ε : Set (Susp (BiSusp L))), y ∈ (Susp.O : Set (Susp (BiSusp L))) →
        e y = (0, SphHemiCone.apex)) ∧
      (∀ (κ : ℝ), ∀ y ∈ (Susp.ball ε : Set (Susp (BiSusp L))),
        (e y).2 = SphHemiCone.apex ↔ y ∈ (Δ.liftedSusp.kSuspStructure κ).sing) ∧
      (haveI := C.nonempty
       ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        e (singLine L s) = (lineTheta (C.pt : 𝕄) s, SphHemiCone.apex)) ∧
      (haveI := A.fact_coneAngle_pos
       ∀ C' : Causal.Causality (Susp (BiSusp L)),
        C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality →
          Causal.ChartIso C' (Causal.staticCausality (SphHemiCone C.coneAngle)) e) := by
  haveI := C.nonempty
  haveI := A.fact_coneAngle_pos
  obtain ⟨ε₀, hε₀, hgood⟩ := A.exists_lineStatic_radius'
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨h, hT, hcos⟩ := hgood ε hεε₀
  have hO : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    show (singLine L 0).r = 0
    simp [singLine]
  have hOb : singLine L 0 ∈ (Susp.ball ε : Set (Susp (BiSusp L))) := Susp.O_subset_ball hε hO
  refine ⟨A.lineStaticChart h hT, rfl, A.isOpen_staticWin ε, ?_, fun x hx => ?_,
    fun y hy hyO => ?_, fun κ y hy => ?_, fun s hs => ?_,
    fun C' hC' => A.chartIso_lineStaticChart h hT hC'⟩
  · rw [← A.lineStaticHomeo_of_mem_O h hT ⟨singLine L 0, hOb⟩ hO]
    exact (A.lineStaticHomeo h hT ⟨singLine L 0, hOb⟩).2
  · rw [A.lineStaticChart_apply h hT hx.2]
    exact A.lineStaticHomeo_pt h hT hx
  · rw [A.lineStaticChart_apply h hT hy]
    exact A.lineStaticHomeo_of_mem_O h hT ⟨y, hy⟩ hyO
  · rw [A.lineStaticChart_apply h hT hy]
    exact A.lineStaticHomeo_snd_eq_apex_iff h hT κ ⟨y, hy⟩
  · rw [A.lineStaticChart_apply h hT hs]
    exact A.lineStaticHomeo_singLine h hT (hcos s hs) hs


/-- **The static time is a local time function through the line**: the same on every open subset
of the ball (rests on `exists_isoNear_line`). -/
theorem lineStaticTime [Fact (0 < C.coneAngle)] {ε : ℝ≥0}
    (h : Topology.IsQuotientMap (A.lineCylMap ε)) (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1)
    {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {U : TopologicalSpace.Opens (Susp (BiSusp L))}
    (hU : (U : Set (Susp (BiSusp L))) ⊆ Susp.ball ε) {x y : Susp (BiSusp L)} :
    (C'.le U x y → (A.lineStaticChart h hT x).1 ≤ (A.lineStaticChart h hT y).1 ∧
        (x ≠ y → (A.lineStaticChart h hT x).1 < (A.lineStaticChart h hT y).1)) ∧
      (C'.lt U x y → (A.lineStaticChart h hT x).1 < (A.lineStaticChart h hT y).1) :=
  staticTime_of_chartIso (A.chartIso_lineStaticChart h hT hC') hU

end PushAngle

end GammaLinkCircle.DevData

end GX
