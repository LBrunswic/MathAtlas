import GX.Lorentz.LineStaticForward
import GX.Lorentz.LineStaticConverse

/-!
# BBS § 6, the static chart of a time-like line at `κ = −1`, its causal half through the line: the static chart of `GX.Lorentz.LineStaticChart` is a `Causal.ChartIso` from every Causality of record of `e(𝔢(L))` onto `Causal.staticCausality H_α` on the whole ball about the vertex, and its static time is a local time function through the line

Target `T-bbs-s6-line-time` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no `\label`, so
nothing is marked; route `papers/bbs/NOTES-3+1.md` N38 § 5, N39 § 1; DEC-213, DEC-214). Imports
the strict `GX.Lorentz.LineStaticForward` and `GX.Lorentz.LineStaticConverse` only. **0 `sorry`**,
standard axioms only.

> The same map is a `Causal.ChartIso` from the Causality of record of `e(𝔢(L))` (near the vertex)
> onto `staticCausality (SphHemiCone α)`. (N38 § 5)
>
> its static time t is the local time function this target first asked for (strictly increasing
> along the causal curves of record, through the line). (roadmap, T-bbs-s6-line-time)
>
> The assembly is then the conjunction. (N39 § 1)

## Main declarations

* `GX.GammaLinkCircle.DevData.PushAngle.cos_lineTheta_nonneg_of_abs_lt_one` — the arc condition
  `cos θ_p(s) ≥ 0` on the line points of the ball follows from `|T| < 1` on the chart domain (so
  no radius restriction beyond the chart's own hypotheses is needed).
* `…PushAngle.exists_isoNear_line` — **the local agreement at every point of the ball** (a line
  point in particular; generalised from the line points): on the window `lineWin y (π/4)`, the
  conjunction of the forward half (`staticCausality_of_rel_lineWin`, T-bbs-s6-line-static-forward)
  and the converse half (`static_to_record_lineWin`, T-bbs-s6-line-static-converse).
* `…PushAngle.chartIso_lineStaticChart` — the static chart is a `Causal.ChartIso C'
  (staticCausality H_α)` on the whole ball (assembled by `GX.E0.chartIso_of_isoNear`).
* `…PushAngle.exists_lineStaticChartIso` — the target's statement: for every small `ε > 0`, an
  open partial homeomorphism with source `Susp.ball ε` onto an open neighbourhood of `(0, apex)`
  in `ℝ × H_α`; the vertex to `(0, apex)`, the singular points exactly to `ℝ × {apex}`, the line
  point of proper time `θ` to `(θ, apex)` (every line point of the ball); a `Causal.ChartIso`
  from every Causality of record.
* `…PushAngle.lineStaticTime` — the static time is a local time function on every open subset of
  the ball, through the line.
* The corollary (the named hypothesis of `GX.Lorentz.ConeSliceLine` proved) is
  `GX.Lorentz.VertexStaticChart`; its instance `GX.exists_vertexStaticChart_instance`.

## Hypothesis checklist

| N38 § 5 / the target | here |
|---|---|
| the Causality of record | ✓ every `C'` extending the precausality of record |
| « small » ball about the vertex | ✓ every `0 < ε ≤ ε₀`; `chartIso_lineStaticChart` and `lineStaticTime` at every radius where the chart is defined (`h`, `hT`) |
| line points | ✓ `exists_isoNear_line`, at every point of the ball |

## SCOPE (disclosed)

* **Consequences not stated here**: push-up on the ball (`pushUpOn_of_chartIso`,
  T-bbs-s6-pushup) is one lemma from `chartIso_lineStaticChart`. The cone slice at a line point is
  `GX.Lorentz.VertexStaticChart`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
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

/-- **The arc condition from `|T| < 1`**: on a ball where the chart domain has `|T| < 1`, every
line point of the ball lies on the arc `cos θ_p(s) ≥ 0`. Otherwise the parameter `s / |u|`,
`u = s √(−Q(p)) / 2`, is a line point of the ball with `cos θ = 0`, which the chart reads at
`T = sin θ = ±1` (`pt_sin_lineTheta`). -/
theorem cos_lineTheta_nonneg_of_abs_lt_one {ε : ℝ≥0} (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) :
    haveI := C.nonempty
    ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
      0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s) := by
  haveI := C.nonempty
  intro s hs
  rw [cos_lineTheta]
  set q := √(-Causal.Flat.minkQ (C.pt : 𝕄)) with hq
  set u := s * q / 2 with hu
  by_contra hneg
  have hu1 : 1 < |u| := by
    by_contra hle
    rw [not_lt] at hle
    have : u ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg u]
    exact hneg (div_nonneg (by linarith) (by positivity))
  have hupos : 0 < |u| := by linarith
  set s' := s / |u| with hs'
  have hu' : s' * q / 2 = u / |u| := by rw [hs', hu]; ring
  have hu'sq : (u / |u|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 (abs_pos.1 hupos))]
  have hcos' : 0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s') := by
    rw [cos_lineTheta, ← hq, hu', hu'sq]; norm_num
  have hsin : |Real.sin (lineTheta (C.pt : 𝕄) s')| = 1 := by
    rw [sin_lineTheta, ← hq, hu', hu'sq, abs_mul]
    have h1 : |timeSign (C.pt : 𝕄)| = 1 := by
      rcases timeSign_eq_or (C.pt : 𝕄) with h | h <;> rw [h] <;> norm_num
    have h2 : abs (u / abs u) = 1 := by
      rw [abs_div, abs_abs, div_self hupos.ne']
    rw [h1, one_mul]
    have : 2 * (u / |u|) / (1 + 1) = u / |u| := by ring
    rw [this, h2]
  have hr : ((singLine L s).r : ℝ) < ε := hs
  rw [singLine_r_coe] at hr
  have hs'b : singLine L s' ∈ (Susp.ball ε : Set (Susp (BiSusp L))) := by
    show ((singLine L s').r : ℝ) < ε
    rw [singLine_r_coe, hs', abs_div, abs_abs]
    refine lt_of_le_of_lt ?_ hr
    rw [div_le_iff₀ hupos]
    nlinarith [abs_nonneg s]
  have hmem : ((Real.sin (lineTheta (C.pt : 𝕄) s'), 0, 0) : ℝ × ℝ × ℝ) ∈ A.lineCylDom ε :=
    ⟨le_rfl, by rw [A.pt_sin_lineTheta hcos' 0]; exact hs'b⟩
  have := hT _ hmem
  rw [hsin] at this
  exact lt_irrefl _ this

section Assembly

variable [Fact (0 < C.coneAngle)] {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
  (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1)

/-- **Local agreement at every point of the ball** (a line point in particular): on the window
`lineWin y (π/4)`, the forward half and the converse half of the comparison. -/
theorem exists_isoNear_line {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {y : Susp (BiSusp L)} (hy : y ∈ (Susp.ball ε : Set (Susp (BiSusp L)))) :
    ∃ O : TopologicalSpace.Opens (Susp (BiSusp L)), y ∈ O ∧
      O ≤ Causal.chartSource (A.lineStaticChart h hT) ∧
      E0.IsoNear C' (Causal.staticCausality (SphHemiCone C.coneAngle)) (A.lineStaticChart h hT)
        O := by
  haveI := C.nonempty
  have hcos := A.cos_lineTheta_nonneg_of_abs_lt_one hT
  have hη : (0 : ℝ) < Real.pi / 4 := by positivity
  refine ⟨A.lineWin h hT y (Real.pi / 4), A.mem_lineWin_self h hT hy hη, fun z hz => hz.1, ?_⟩
  intro V hV a ha b hb
  have hf := A.staticCausality_of_rel_lineWin h hT hcos hC' le_rfl hV (a := a) (b := b)
  have hc := A.static_to_record_lineWin h hT hcos le_rfl hC' V hV a ha b hb
  exact ⟨⟨hf.1, hc.1⟩, ⟨hf.2, hc.2⟩⟩

/-- **The static chart is a chart isomorphism** onto `Causal.staticCausality H_α`, for every
Causality extending the precausality of record. -/
theorem chartIso_lineStaticChart {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality) :
    Causal.ChartIso C' (Causal.staticCausality (SphHemiCone C.coneAngle))
      (A.lineStaticChart h hT) := by
  have hmin : ∀ W : TopologicalSpace.Opens (Susp (BiSusp L)), C'.AbsolutelyMinimalOn W :=
    fun W => ((SingularChartStructure.causallyArcConnected hC').mono le_top).absolutelyMinimalOn
  have hminD : ∀ W : TopologicalSpace.Opens (ℝ × SphHemiCone C.coneAngle),
      (Causal.staticCausality (SphHemiCone C.coneAngle)).AbsolutelyMinimalOn W :=
    fun W => (Causal.staticCausality.causallyArcConnected.mono le_top).absolutelyMinimalOn
  exact E0.chartIso_of_isoNear hmin hminD fun y hy => A.exists_isoNear_line h hT hC' hy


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
of the ball. -/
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
