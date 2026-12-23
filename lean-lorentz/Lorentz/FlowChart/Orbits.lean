import Lorentz.FlowChart.Straighten
import Lorentz.C0Curves.Definitions
import Lorentz.C0ConeSandwich.Cones

/-!
# Flow charts with timelike connected orbits: Sbierski 1507.00601, Proposition 2.8

Target T-loc-c0-flow-chart (`programme/roadmap.toml`; layer 3, model C0). Certified:

* **`schwprop:FlowChart`** — Proposition 2.8, `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:322–332`:
  `Lorentz.TimeOrientation.sbierski_proposition_2_8`.

> Let $(M,g)$ be a time oriented Lorentzian manifold with a continuous metric $g$, and let $T$ be a smooth and globally
> timelike vector field on $M$. For every $p \in M$ there exists a chart $\varphi : U \to (-\Delta, \Delta) \times (-E, E)^d$
> centred at $p$, where $U$ is an open neighbourhood of $p$ in $M$, and $\Delta, E >0$, such that (i) $T$ has the coordinate
> representation $\frac{\partial}{\partial x_0}$ in the chart $\varphi$; (ii) every two orbits of $T$ in the chart $\varphi$
> can be connected by a future as well as a past directed timelike curve. We call such a chart $\varphi$, which satisfies i) a
> \emph{flow chart}, and if it satisfies i) and ii), we call it a \emph{flow chart with timelike connected orbits}.

The declarations:

* `TimeOrientation.HasFutureCurveIn`, `HasPastCurveIn`: a future (past) directed timelike curve of Definitions 2.1 and 2.2 goes
  from a point to another **inside a given set**;
* `TimeOrientation.HasTimelikeConnectedOrbits`: point (ii), for every ordered pair of orbits, the curves inside `U`;
* `IsFlowChart.exists_segments`: in a flow chart onto `(-Δ, Δ) × (-ε, ε)^d` with `T(p)` timelike there are `0 < ρ < Δ` and
  `0 < ε₁ ≤ ε` such that for **every** `ε' ≤ ε₁` the segments from `(s, y)` to `(t, z)`, with `-ρ ≤ s`, `t ≤ ρ`, `t - s ≥ ρ` and
  `y, z ∈ (-ε', ε')^d`, are timelike curves of `(-Δ, Δ) × (-ε', ε')^d`, with the time direction of `T(p)`;
* `IsFlowChart.exists_narrow_connected`: so `Δ` is kept, and each small enough `ε'` gives timelike connected orbits;
* `TimeOrientation.exists_flowChart_connected`: Proposition 2.8 for a field of class C^n near `p`, timelike at `p`;
* `IsFlowChart.closed_curve_of_past`: when `T` is past-directed and no closed timelike curve passes through `p`, no point
  `(x₀, 0)` with `x₀ ≥ 0` is in the future of `p`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `(M, g)` time oriented, `g` continuous | ✓ carried |
| `M` smooth of dimension `d + 1` | ✓ in `sbierski_proposition_2_8` (modelled on `ℝ^{d+1}`); ⚠ weakened to class C^{n+1} in the general form |
| Hausdorff, second countable, `d ≥ 1` (`:228`) | ⚠ weakened: not used |
| `T` smooth on `M` | ✓ carried; ⚠ weakened to C^n on a neighbourhood of `p` in the general form |
| `T` globally timelike | ✓ carried; ⚠ weakened to « at `p` » in the general form |

## SCOPE (disclosed)

* `T` is not asked to be future-directed, as in the statement. The printed proof tacitly takes it so (`x₀⁺ ∈ [0, Δ)` with
  `(x₀⁺, x) ∈ I⁺(0)`); the statement is symmetric under a change of the time orientation, so nothing is lost.
* « Orbits of `T` in the chart »: the lines `(-Δ, Δ) × {y}`; they are the integral curves of `T` in `U`
  (`IsFlowChart.isMIntegralCurveOn`, `IsFlowChart.exists_eq_flowPoint`). An orbit is also connected to itself.
* The curves are in `U`, which the statement does not say. The printed proof gives them by the openness of `I^±(0)`, through `p`, in
  the chart one starts from; that is enough for the statement. Here one segment stays in the last chart.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}

/-! ## 1. The definitions -/

namespace TimeOrientation

/-- A **future-directed timelike curve in `U` from `p` to `q`** (Definitions 2.1 and 2.2; `n = ∞`: piecewise smooth). -/
def HasFutureCurveIn (τ : TimeOrientation g) (n : ℕ∞ω) (U : Set M) (p q : M) : Prop :=
  ∃ (a b : ℝ) (c : ℝ → M), a < b ∧ τ.IsFutureDirectedCurve n (Icc a b) c ∧ MapsTo c (Icc a b) U ∧ c a = p ∧ c b = q

/-- A **past-directed timelike curve in `U` from `p` to `q`**. -/
def HasPastCurveIn (τ : TimeOrientation g) (n : ℕ∞ω) (U : Set M) (p q : M) : Prop :=
  ∃ (a b : ℝ) (c : ℝ → M), a < b ∧ τ.IsPastDirectedCurve n (Icc a b) c ∧ MapsTo c (Icc a b) U ∧ c a = p ∧ c b = q

/-- **Every two orbits of the flow chart `φ` can be connected by a future as well as a past directed timelike curve**
(Proposition 2.8 (ii)). For every ordered pair of orbits, and with curves in the domain `φ.source` of the chart. -/
def HasTimelikeConnectedOrbits (τ : TimeOrientation g) (n : ℕ∞ω) {d : ℕ} (Δ ε : ℝ)
    (φ : OpenPartialHomeomorph M (CoordSpace d)) : Prop :=
  ∀ y z : Fin d → ℝ, (∀ i, y i ∈ Ioo (-ε) ε) → (∀ i, z i ∈ Ioo (-ε) ε) →
    (∃ q ∈ flowOrbit φ Δ y, ∃ r ∈ flowOrbit φ Δ z, τ.HasFutureCurveIn n φ.source q r) ∧
      ∃ q ∈ flowOrbit φ Δ y, ∃ r ∈ flowOrbit φ Δ z, τ.HasPastCurveIn n φ.source q r

variable {τ : TimeOrientation g} {n : ℕ∞ω} {U U' : Set M} {p q : M}

theorem hasPastCurveIn_iff_reverse : τ.HasPastCurveIn n U p q ↔ τ.reverse.HasFutureCurveIn n U p q := by
  simp only [HasPastCurveIn, HasFutureCurveIn, isPastDirectedCurve_iff_reverse]

/-- Run backwards, a future-directed curve is past-directed. -/
theorem hasPastCurveIn_iff (hn : n ≠ 0) : τ.HasPastCurveIn n U p q ↔ τ.HasFutureCurveIn n U q p := by
  constructor
  · rintro ⟨a, b, c, hab, hc, hU, rfl, rfl⟩
    refine ⟨-b, -a, fun t ↦ c (-t), by linarith, ?_, fun t ht ↦ hU ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp, by simp⟩
    have h := (isPastDirectedCurve_neg_iff (I := Icc (-b) (-a)) (c := fun t ↦ c (-t)) (τ := τ) hn).1
    simp only [neg_Icc, neg_neg] at h
    exact h hc
  · rintro ⟨a, b, c, hab, hc, hU, rfl, rfl⟩
    refine ⟨-b, -a, fun t ↦ c (-t), by linarith, ?_, fun t ht ↦ hU ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp, by simp⟩
    have h := (isPastDirectedCurve_neg_iff (τ := τ) hn).2 hc
    rwa [neg_Icc] at h

theorem HasFutureCurveIn.mono (h : τ.HasFutureCurveIn n U p q) (hU : U ⊆ U') : τ.HasFutureCurveIn n U' p q := by
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h
  exact ⟨a, b, c, h1, h2, h3.mono_right hU, h4⟩

theorem HasFutureCurveIn.curveLt (h : τ.HasFutureCurveIn n U p q) : τ.CurveLt n p q := by
  obtain ⟨a, b, c, h1, h2, -, h4⟩ := h
  exact ⟨a, b, c, h1, h2, h4⟩

/-- On an open set these are the `≪_U` of the package, for a continuous metric. -/
theorem hasFutureCurveIn_iff (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {U : Opens M} :
    τ.HasFutureCurveIn n U p q ↔ τ.causality.lt U p q := by
  constructor
  · rintro ⟨a, b, c, hab, hc⟩
    exact (causality_lt_iff_exists_isFutureDirectedCurve hn hab).2 ⟨c, hc⟩
  · intro h
    obtain ⟨c, hc⟩ := (causality_lt_iff_exists_isFutureDirectedCurve hn zero_lt_one).1 h
    exact ⟨0, 1, c, zero_lt_one, hc⟩

end TimeOrientation

/-! ## 2. Segments in a chart -/

section Segments

variable {d : ℕ} {n : ℕ∞ω} {φ : OpenPartialHomeomorph M (CoordSpace d)}

/-- The vectors of a chart, as elements of the tangent bundle, depend continuously on the point and the components. -/
theorem continuousOn_chartVector₂ (hn : n ≠ 0) (hφ : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n φ.symm φ.target) :
    ContinuousOn (fun x : CoordSpace d × CoordSpace d ↦ (⟨φ.symm x.1, chartVector φ x.1 x.2⟩ : TangentBundle 𝓘(ℝ, E) M))
      (φ.target ×ˢ univ) := by
  have h1 := (hφ.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)).continuousOn_tangentMapWithin le_rfl
    φ.open_target.uniqueMDiffOn
  have h2 : Continuous fun x : CoordSpace d × CoordSpace d ↦ (⟨x.1, x.2⟩ : TangentBundle 𝓘(ℝ, CoordSpace d) (CoordSpace d)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, CoordSpace d)).symm.continuous
  refine (h1.comp h2.continuousOn fun x hx ↦ hx.1).congr fun x hx ↦ ?_
  have h3 := tangentMapWithin_eq_tangentMap (p := (⟨x.1, x.2⟩ : TangentBundle 𝓘(ℝ, CoordSpace d) (CoordSpace d)))
    (φ.open_target.uniqueMDiffOn x.1 hx.1)
    ((hφ.contMDiffAt (φ.open_target.mem_nhds hx.1)).mdifferentiableAt hn)
  exact h3.symm

/-- **A segment of the chart with future-directed timelike velocity** is a future-directed timelike curve. -/
theorem TimeOrientation.isFutureDirectedCurve_segment (τ : TimeOrientation g) (hn : n ≠ 0)
    (hφ : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n φ.symm φ.target) {x v : CoordSpace d}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ φ.target)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, τ.IsFutureTimelike (chartVector (E := E) φ (x + t • v) v)) :
    τ.IsFutureDirectedCurve n (Icc 0 1) (fun t ↦ φ.symm (x + t • v)) := by
  refine (TimeOrientation.isFutureDirectedCurve_iff hn).2
    ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, TimeOrientation.IsTimelikeSegment.isPiecewiseTimelike hn ⟨?_, fun t ht ↦ ?_⟩⟩
  · exact hφ.comp (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) hx
  have h1 := ((hφ.contMDiffAt (φ.open_target.mem_nhds (hx t ht))).mdifferentiableAt hn).hasMFDerivAt
  have h2 : HasFDerivWithinAt (fun t : ℝ ↦ x + t • v) (ContinuousLinearMap.toSpanSingleton ℝ v) (Icc 0 1) t := by
    have : HasDerivAt (fun t : ℝ ↦ x + t • v) v t := by simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact this.hasFDerivAt.hasFDerivWithinAt
  have h3 := (h1.comp_hasMFDerivWithinAt t h2.hasMFDerivWithinAt).mfderivWithin
    (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt
  have h4 : (Metric.velocityOn (E := E) (fun t : ℝ ↦ φ.symm (x + t • v)) (Icc 0 1) t : E) =
      chartVector (E := E) φ (x + t • v) v := by
    unfold Metric.velocityOn
    refine (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h3).trans ?_
    change mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) φ.symm (x + t • v) (ContinuousLinearMap.toSpanSingleton ℝ v (1 : ℝ)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rfl
  exact (congrArg (fun w : E ↦ τ.IsFutureTimelike (x := φ.symm (x + t • v)) w) h4).mpr (hv t ht)

end Segments

/-! ## 3. The orbits of a narrow flow chart are timelike connected -/

namespace IsFlowChart

variable {d : ℕ} {T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {n : ℕ∞ω} {Δ ε : ℝ} {p : M}
  {φ : OpenPartialHomeomorph M (CoordSpace d)}

/-- The order of choice: first `ρ`, by the openness of the cone at `T(p)`, then `ε₁` in terms of `ρ`. -/
theorem exists_segments_of_future (h : IsFlowChart T n Δ ε p φ) (hn : n ≠ 0) (τ : TimeOrientation g)
    (hT : τ.IsFutureTimelike (T p)) :
    ∃ ρ ∈ Ioo 0 Δ, ∃ ε₁ ∈ Ioc 0 ε, ∀ ε' ∈ Ioc 0 ε₁, ∀ s t : ℝ, -ρ ≤ s → t ≤ ρ → ρ ≤ t - s →
      ∀ y z : Fin d → ℝ, (∀ i, y i ∈ Ioo (-ε') ε') → (∀ i, z i ∈ Ioo (-ε') ε') →
        τ.HasFutureCurveIn n (φ.symm '' flowBox d Δ ε') (φ.symm (flowPoint s y)) (φ.symm (flowPoint t z)) := by
  have h0t : (0 : CoordSpace d) ∈ φ.target := h.mem_target.2 (zero_mem_flowBox h.pos_time h.pos_space)
  -- the vectors near `∂/∂x₀` at the points near `p` are future-directed
  have hO : IsOpen ((φ.target ×ˢ univ) ∩ (fun x : CoordSpace d × CoordSpace d ↦
      (⟨φ.symm x.1, chartVector φ x.1 x.2⟩ : TangentBundle 𝓘(ℝ, E) M)) ⁻¹' {v | τ.IsFutureTimelike v.2}) :=
    (continuousOn_chartVector₂ hn h.contMDiffOn_symm).isOpen_inter_preimage (φ.open_target.prod isOpen_univ)
      τ.isOpen_isFutureTimelike
  have h0 : ((0 : CoordSpace d), (stdVec 0 : CoordSpace d)) ∈ (φ.target ×ˢ univ) ∩
      (fun x : CoordSpace d × CoordSpace d ↦
        (⟨φ.symm x.1, chartVector φ x.1 x.2⟩ : TangentBundle 𝓘(ℝ, E) M)) ⁻¹' {v | τ.IsFutureTimelike v.2} := by
    refine ⟨⟨h0t, trivial⟩, ?_⟩
    change τ.IsFutureTimelike (chartVector (E := E) φ 0 (stdVec 0))
    rw [h.field 0 h0t, h.symm_zero]
    exact hT
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds h0)
  have hB' : (fun w : CoordSpace d ↦ stdVec 0 + w) ⁻¹' B ∈ 𝓝 (0 : CoordSpace d) :=
    (by fun_prop : Continuous fun w : CoordSpace d ↦ stdVec 0 + w).continuousAt.preimage_mem_nhds (by simpa using hB)
  obtain ⟨η₁, hη₁, hη⟩ := exists_coordBox_subset (inter_mem hA hB')
  set η := min η₁ Δ with hη_def
  have hη0 : 0 < η := lt_min hη₁ h.pos_time
  have hηΔ : η ≤ Δ := min_le_right _ _
  have key : ∀ x ∈ coordBox d η, ∀ w ∈ coordBox d η, τ.IsFutureTimelike (chartVector (E := E) φ x (stdVec 0 + w)) :=
    fun x hx w hw ↦ (hAB (show (x, stdVec 0 + w) ∈ A ×ˢ B from
      ⟨(hη (coordBox_mono (min_le_left _ _) hx)).1, (hη (coordBox_mono (min_le_left _ _) hw)).2⟩)).2
  refine ⟨η / 2, ⟨by positivity, by linarith⟩, min ε (min η (η * (η / 2) / 2)), ⟨by have := h.pos_space; positivity,
    min_le_left _ _⟩, ?_⟩
  rintro ε' ⟨hε', hle⟩ s t hs ht hst y z hy hz
  have hle1 : ε' ≤ ε := hle.trans (min_le_left _ _)
  have hle2 : ε' ≤ η := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : 2 * ε' ≤ η * (η / 2) := by
    have := hle.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hts : 0 < t - s := by linarith
  -- the segment in coordinates
  set X : CoordSpace d := flowPoint s y with hX
  set V : CoordSpace d := flowPoint t z - flowPoint s y with hV
  have hbox : ∀ r ∈ Icc (0 : ℝ) 1, X + r • V ∈ flowBox d Δ ε' ∧ X + r • V ∈ coordBox d η := by
    intro r hr
    have hs' : s ∈ Icc (-(η / 2)) (η / 2) := ⟨hs, by linarith⟩
    have ht' : t ∈ Icc (-(η / 2)) (η / 2) := ⟨by linarith, ht⟩
    have h1 : (X + r • V) 0 ∈ Icc (-(η / 2)) (η / 2) := (convex_Icc _ _).add_smul_sub_mem hs' ht' hr
    have h2 : ∀ i : Fin d, (X + r • V) i.succ ∈ Ioo (-ε') ε' := fun i ↦
      (convex_Ioo _ _).add_smul_sub_mem (hy i) (hz i) hr
    refine ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩, ?_⟩
    refine Fin.forall_fin_succ.2 ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, fun i ↦ ?_⟩
    exact ⟨by linarith [(h2 i).1], (h2 i).2.trans_le hle2⟩
  have hbt : ∀ r ∈ Icc (0 : ℝ) 1, X + r • V ∈ φ.target := fun r hr ↦
    h.mem_target.2 (flowBox_mono le_rfl hle1 (hbox r hr).1)
  -- its direction is a multiple of `e₀ + w`
  set w : CoordSpace d := flowPoint 0 fun i ↦ (z i - y i) / (t - s) with hw
  have hVw : V = (t - s) • (stdVec 0 + w) := by
    ext μ
    induction μ using Fin.cases with
    | zero => simp [hV, hw]
    | succ i => simp [hV, hw, Fin.succ_ne_zero]; field_simp
  have hwb : w ∈ coordBox d η := by
    refine Fin.forall_fin_succ.2 ⟨⟨by simpa [hw] using hη0, by simpa [hw] using hη0⟩, fun i ↦ ?_⟩
    change (z i - y i) / (t - s) ∈ Ioo (-η) η
    have h1 := hy i
    have h2 := hz i
    have h3 : η * (η / 2) ≤ η * (t - s) := by gcongr
    exact ⟨by rw [lt_div_iff₀ hts]; linarith [h1.2, h2.1], by rw [div_lt_iff₀ hts]; linarith [h1.1, h2.2]⟩
  refine ⟨0, 1, fun r ↦ φ.symm (X + r • V), zero_lt_one, τ.isFutureDirectedCurve_segment hn h.contMDiffOn_symm hbt
    fun r hr ↦ ?_, fun r hr ↦ mem_image_of_mem _ (hbox r hr).1, by simp, by simp [hX, hV]⟩
  have h1 := (key _ (hbox r hr).2 w hwb).smul hts
  rw [← chartVector_smul, ← hVw] at h1
  exact h1

/-- **The segments of a flow chart.** `T(p)` is timelike. There are `0 < ρ < Δ` and `0 < ε₁ ≤ ε` such that for every `ε' ≤ ε₁` the
points `(s, y)` and `(t, z)`, with `-ρ ≤ s`, `t ≤ ρ`, `t - s ≥ ρ` and `y, z ∈ (-ε', ε')^d`, are joined in `(-Δ, Δ) × (-ε', ε')^d`: when
`T(p)` is future-directed by a future-directed timelike curve from `(s, y)` to `(t, z)`, when `T(p)` is past-directed by a
future-directed one from `(t, z)` to `(s, y)`. -/
theorem exists_segments (h : IsFlowChart T n Δ ε p φ) (hn : n ≠ 0) (τ : TimeOrientation g) (hT : g.IsTimelike (T p)) :
    ∃ ρ ∈ Ioo 0 Δ, ∃ ε₁ ∈ Ioc 0 ε, ∀ ε' ∈ Ioc 0 ε₁, ∀ s t : ℝ, -ρ ≤ s → t ≤ ρ → ρ ≤ t - s →
      ∀ y z : Fin d → ℝ, (∀ i, y i ∈ Ioo (-ε') ε') → (∀ i, z i ∈ Ioo (-ε') ε') →
        (τ.IsFutureTimelike (T p) →
          τ.HasFutureCurveIn n (φ.symm '' flowBox d Δ ε') (φ.symm (flowPoint s y)) (φ.symm (flowPoint t z))) ∧
        (τ.IsPastTimelike (T p) →
          τ.HasFutureCurveIn n (φ.symm '' flowBox d Δ ε') (φ.symm (flowPoint t z)) (φ.symm (flowPoint s y))) := by
  have hex : ∀ {v : TangentSpace 𝓘(ℝ, E) p}, τ.IsFutureTimelike v → ¬ τ.IsPastTimelike v := fun h1 h2 ↦ lt_asymm h1.2 h2.2
  rcases hT.future_or_past (τ := τ) with h1 | h1
  · obtain ⟨ρ, hρ, ε₁, hε₁, h2⟩ := h.exists_segments_of_future hn τ h1
    exact ⟨ρ, hρ, ε₁, hε₁, fun ε' hε' s t hs ht hst y z hy hz ↦
      ⟨fun _ ↦ h2 ε' hε' s t hs ht hst y z hy hz, fun h3 ↦ absurd h3 (hex h1)⟩⟩
  · obtain ⟨ρ, hρ, ε₁, hε₁, h2⟩ :=
      h.exists_segments_of_future hn τ.reverse (TimeOrientation.reverse_isFutureTimelike_iff_isPastTimelike.2 h1)
    exact ⟨ρ, hρ, ε₁, hε₁, fun ε' hε' s t hs ht hst y z hy hz ↦
      ⟨fun h3 ↦ absurd h1 (hex h3), fun _ ↦ (TimeOrientation.hasPastCurveIn_iff hn).1
        (TimeOrientation.hasPastCurveIn_iff_reverse.2 (h2 ε' hε' s t hs ht hst y z hy hz))⟩⟩

/-- **`Δ` is kept and `ε` made smaller** (the printed order of choice). A flow chart `φ` onto `(-Δ, Δ) × (-ε, ε)^d` with `T(p)`
timelike has an `ε₁ > 0` such that for every `ε' ≤ ε₁` its restriction `φ'` to `(-Δ, Δ) × (-ε', ε')^d` has timelike connected orbits,
with curves in the domain of `φ'`. Also every orbit of `φ'` is connected with `p` itself, by future and past directed curves, from
the orbit to `p` and from `p` to the orbit: the proof of Theorem 5.7 (`:1323`) quotes this from the printed proof. -/
theorem exists_narrow_connected (h : IsFlowChart T n Δ ε p φ) (hn : n ≠ 0) (τ : TimeOrientation g)
    (hT : g.IsTimelike (T p)) :
    ∃ ε₁ ∈ Ioc 0 ε, ∀ ε' ∈ Ioc 0 ε₁, ∃ φ' : OpenPartialHomeomorph M (CoordSpace d),
      IsFlowChart T n Δ ε' p φ' ∧ φ'.source ⊆ φ.source ∧ (∀ q, φ' q = φ q) ∧ (∀ x, φ'.symm x = φ.symm x) ∧
      τ.HasTimelikeConnectedOrbits n Δ ε' φ' ∧
      ∀ y : Fin d → ℝ, (∀ i, y i ∈ Ioo (-ε') ε') →
        ((∃ q ∈ flowOrbit φ' Δ y, τ.HasFutureCurveIn n φ'.source p q) ∧
          ∃ q ∈ flowOrbit φ' Δ y, τ.HasFutureCurveIn n φ'.source q p) ∧
        (∃ q ∈ flowOrbit φ' Δ y, τ.HasPastCurveIn n φ'.source p q) ∧
          ∃ q ∈ flowOrbit φ' Δ y, τ.HasPastCurveIn n φ'.source q p := by
  obtain ⟨ρ, hρ, ε₁, hε₁, H⟩ := h.exists_segments hn τ hT
  refine ⟨ε₁, hε₁, fun ε' hε' ↦ ?_⟩
  obtain ⟨φ', h', hsub, hf, hs⟩ := h.narrow hε'.1 (hε'.2.trans hε₁.2)
  have himg : φ.symm '' flowBox d Δ ε' ⊆ φ'.source := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hs]; exact φ'.map_target (h'.mem_target.2 hx)
  have hp : φ.symm (flowPoint 0 fun _ ↦ 0) = p := by rw [flowPoint_zero_zero, h.symm_zero]
  have h0 : ∀ _ : Fin d, (0 : ℝ) ∈ Ioo (-ε') ε' := fun _ ↦ ⟨by linarith [hε'.1], hε'.1⟩
  have hρ0 := hρ.1
  have horb : ∀ {s : ℝ} (y : Fin d → ℝ), -ρ ≤ s → s ≤ ρ → φ.symm (flowPoint s y) ∈ flowOrbit φ' Δ y := fun {s} y h1 h2 ↦
    ⟨s, ⟨by linarith [hρ.2], by linarith [hρ.2]⟩, hs _⟩
  -- a future-directed curve for every ordered pair of orbits
  have hfut : ∀ y z : Fin d → ℝ, (∀ i, y i ∈ Ioo (-ε') ε') → (∀ i, z i ∈ Ioo (-ε') ε') →
      ∃ q ∈ flowOrbit φ' Δ y, ∃ r ∈ flowOrbit φ' Δ z, τ.HasFutureCurveIn n φ'.source q r := by
    intro y z hy hz
    rcases hT.future_or_past (τ := τ) with h1 | h1
    · exact ⟨_, horb y le_rfl (by linarith), _, horb z (by linarith) le_rfl,
        ((H ε' hε' (-ρ) ρ le_rfl le_rfl (by linarith) y z hy hz).1 h1).mono himg⟩
    · exact ⟨_, horb y (by linarith) le_rfl, _, horb z le_rfl (by linarith),
        ((H ε' hε' (-ρ) ρ le_rfl le_rfl (by linarith) z y hz hy).2 h1).mono himg⟩
  have hcen : ∀ y : Fin d → ℝ, (∀ i, y i ∈ Ioo (-ε') ε') →
      (∃ q ∈ flowOrbit φ' Δ y, τ.HasFutureCurveIn n φ'.source p q) ∧
        ∃ q ∈ flowOrbit φ' Δ y, τ.HasFutureCurveIn n φ'.source q p := by
    intro y hy
    have h2 := H ε' hε' 0 ρ (by linarith) le_rfl (by linarith) (fun _ ↦ 0) y h0 hy
    have h3 := H ε' hε' (-ρ) 0 le_rfl hρ0.le (by linarith) y (fun _ ↦ 0) hy h0
    rw [hp] at h2 h3
    have ho1 := horb y (by linarith : -ρ ≤ ρ) le_rfl
    have ho2 := horb y le_rfl (by linarith : -ρ ≤ ρ)
    rcases hT.future_or_past (τ := τ) with h1 | h1
    · exact ⟨⟨_, ho1, (h2.1 h1).mono himg⟩, _, ho2, (h3.1 h1).mono himg⟩
    · exact ⟨⟨_, ho2, (h3.2 h1).mono himg⟩, _, ho1, (h2.2 h1).mono himg⟩
  refine ⟨φ', h', hsub, hf, hs, fun y z hy hz ↦ ⟨hfut y z hy hz, ?_⟩, fun y hy ↦ ⟨hcen y hy, ?_⟩⟩
  · obtain ⟨r, hr, q, hq, h1⟩ := hfut z y hz hy
    exact ⟨q, hq, r, hr, (TimeOrientation.hasPastCurveIn_iff hn).2 h1⟩
  · simp only [TimeOrientation.hasPastCurveIn_iff hn]
    exact (hcen y hy).symm

/-- **Where the printed proof uses a future-directed `T`.** It takes `x₀⁺ ∈ [0, Δ)` with `(x₀⁺, x) ∈ I⁺(0)`. If `T` is past-directed on
the domain of the chart and `(s, 0) ∈ I⁺(p)` with `s ∈ [0, Δ)`, then `p ≪ p`: a closed timelike curve passes through `p`. -/
theorem closed_curve_of_past (h : IsFlowChart T n Δ ε p φ) (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] (τ : TimeOrientation g)
    (hT : ∀ q ∈ φ.source, τ.IsPastTimelike (T q)) {s : ℝ} (hs : s ∈ Ico 0 Δ)
    (hlt : τ.CurveLt n p (φ.symm (flowPoint s fun _ ↦ 0))) : τ.CurveLt n p p := by
  rcases hs.1.eq_or_lt with rfl | hs0
  · rwa [flowPoint_zero_zero, h.symm_zero] at hlt
  have hx : ∀ r : ℝ, (0 : CoordSpace d) + r • flowPoint s (fun _ ↦ 0) = flowPoint (r * s) fun _ ↦ 0 := fun r ↦ by
    ext μ; induction μ using Fin.cases <;> simp
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, (0 : CoordSpace d) + r • flowPoint s (fun _ ↦ 0) ∈ φ.target := fun r hr ↦ by
    rw [hx]
    refine h.mem_target.2 (flowPoint_mem ⟨?_, ?_⟩ fun _ ↦ ⟨by linarith [h.pos_space], h.pos_space⟩)
    · nlinarith [hr.1, h.pos_time]
    · nlinarith [hr.2, hs.2]
  have hv : (flowPoint s fun _ : Fin d ↦ (0 : ℝ)) = s • stdVec 0 := by
    ext μ; induction μ using Fin.cases <;> simp [Fin.succ_ne_zero]
  have h1 := τ.reverse.isFutureDirectedCurve_segment hn h.contMDiffOn_symm hmem fun r hr ↦ by
    have h2 : τ.reverse.IsFutureTimelike (chartVector (E := E) φ
        ((0 : CoordSpace d) + r • flowPoint s fun _ ↦ 0) (stdVec 0)) := by
      rw [h.field _ (hmem r hr)]
      exact TimeOrientation.reverse_isFutureTimelike_iff_isPastTimelike.2 (hT _ (φ.map_target (hmem r hr)))
    have h3 := h2.smul hs0
    rwa [← chartVector_smul, ← hv] at h3
  have h2 : τ.CurveGt n p (φ.symm (flowPoint s fun _ ↦ 0)) :=
    ⟨0, 1, _, zero_lt_one, TimeOrientation.isPastDirectedCurve_iff_reverse.2 h1, by simp [h.symm_zero], by simp⟩
  rw [TimeOrientation.curveGt_iff hn] at h2
  rw [TimeOrientation.curveLt_iff hn] at hlt ⊢
  exact hlt.trans h2

end IsFlowChart

/-! ## 4. Proposition 2.8 -/

namespace TimeOrientation

/-- **Proposition 2.8 in the class C^n**, `n : ℕ∞`, `n ≠ 0`, on a manifold of class C^{n+1} and dimension `d + 1`, for a continuous
metric. `T` is of class C^n on a neighbourhood `W` of `p` and timelike at `p`. There is a flow chart of `T` centred at `p`, of class C^n, with
domain in a given neighbourhood `N` of `p`, with timelike connected orbits. -/
theorem exists_flowChart_connected [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d + 1) {n : ℕ∞} (hn : n ≠ 0)
    [IsManifold 𝓘(ℝ, E) (n + 1) M] (τ : TimeOrientation g) {T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {W : Set M} (hW : IsOpen W)
    (hT : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M)) W) {p : M} (hp : p ∈ W)
    (hTp : g.IsTimelike (T p)) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (Δ ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)), IsFlowChart T n Δ ε p φ ∧ φ.source ⊆ N ∧
      τ.HasTimelikeConnectedOrbits n Δ ε φ := by
  obtain ⟨Δ, ε, φ, h, hsub⟩ := exists_isFlowChart hd hn hW hT hp hTp.isCausalVector.1 hN
  obtain ⟨ε₁, hε₁, h1⟩ := h.exists_narrow_connected (by exact_mod_cast hn) τ hTp
  obtain ⟨φ', h2, h3, -, -, h4, -⟩ := h1 ε₁ ⟨hε₁.1, le_rfl⟩
  exact ⟨Δ, ε₁, φ', h2, h3.trans hsub, h4⟩

/-- **Sbierski 1507.00601, Proposition 2.8.** `(M, g)` is a smooth manifold of dimension `d + 1` with a continuous Lorentzian metric and
a time orientation, `T` a smooth vector field, timelike everywhere. For every `p` there are `Δ, ε > 0` and a smooth chart `φ`, from an open
neighbourhood `U = φ.source` of `p` onto `(-Δ, Δ) × (-ε, ε)^d`, with `φ(p) = 0`, such that (i) `T = ∂/∂x₀` on `U` (all this is `IsFlowChart`)
and (ii) every two orbits of `T` in the chart are connected by a future as well as by a past directed timelike curve (in `U`). -/
theorem sbierski_proposition_2_8 {d : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (CoordSpace d) M]
    [IsManifold 𝓘(ℝ, CoordSpace d) 1 M] [IsManifold 𝓘(ℝ, CoordSpace d) ∞ M] {g : Metric (CoordSpace d) M} (τ : TimeOrientation g)
    {T : ∀ x : M, TangentSpace 𝓘(ℝ, CoordSpace d) x}
    (hT : ContMDiff 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, CoordSpace d).tangent ∞
      (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, CoordSpace d) M))) (hTt : ∀ x, g.IsTimelike (T x)) (p : M) :
    ∃ (Δ ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)), φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordSpace d) ∞ M ∧
      IsFlowChart T ∞ Δ ε p φ ∧ τ.HasTimelikeConnectedOrbits ∞ Δ ε φ := by
  haveI : IsManifold 𝓘(ℝ, CoordSpace d) (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := ‹IsManifold 𝓘(ℝ, CoordSpace d) ∞ M›
  obtain ⟨Δ, ε, φ, h, -, h1⟩ := τ.exists_flowChart_connected (d := d) (n := ⊤) (by simp) (by simp) isOpen_univ hT.contMDiffOn
    (mem_univ p) (hTt p) univ_mem
  exact ⟨Δ, ε, φ, h.mem_maximalAtlas, h, h1⟩

end TimeOrientation

end Lorentz
