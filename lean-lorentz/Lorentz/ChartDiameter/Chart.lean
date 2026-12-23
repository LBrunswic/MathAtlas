import Lorentz.ChartDiameter.Length
import Lorentz.ChartDiameter.Diamond
import Lorentz.ChartDiameter.Isometry

/-!
# The timelike diameter of the chart diamond: Sbierski 1507.00601, Theorem 3.1, Step 1.3

Target T-loc-c0-chart-diameter (`programme/roadmap.toml`; layer 3, model C0). No label is marked: this is a step of the proof of
`schwthm:MinkInex`, `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:535–558`:

> We show that the timelike diameter of $I^-\big(0, (-\varepsilon, \varepsilon)^{d+1}\big) \cap I^+\big((-s_0, 0, \ldots, 0),
> (-\varepsilon, \varepsilon)^{d+1}\big)$ is bounded. Clearly, we have [it is] $d_{(-\varepsilon, \varepsilon)^{d+1}}\big((-s_0,
> 0, \ldots, 0),0\big)$, where $d_{(-\varepsilon, \varepsilon)^{d+1}}$ is the Lorentzian distance function in $(-\varepsilon,
> \varepsilon)^{d+1}$. […] [The length] is bounded by a constant $C_{td} >0$ which is independent of $\sigma$.

The constant is `C_td = √(39/32) s₀`, less than `(21/19) s₀`: `chartSpeed d (coneDelta d) * s₀`.

* `Metric.IsNearMinkowskiChart.lorentzLength_le`: **every** timelike curve of `M` over `[a, b]` with values in the domain `U` of the
  chart has length at most `√(1 + δ (d + 1)) |x₀(b) - x₀(a)|`. No time orientation of `M`.
* `Metric.IsIsometricMap.lorentzLength_le_chart`: the same for a timelike curve of `(N, gN)` that an isometric map `ι : N → M`
  sends into `U`: the form that contradicts Step 2.
* `TimeOrientation.lorentzDist_le_chart`, `timelikeDiam_le_chart`: in the spacetime `(U, g|_U)`,
  `d(p, q) ≤ √(1 + δ (d + 1)) (x₀(q) - x₀(p))`, and `diam_t ≤ 2 ε √(1 + δ (d + 1))`.
* `TimeOrientation.step_1_3`: the statement of Step 1.3, both displays.
* `Metric.exists_chart_step_1_3`: Lemma 2.4's chart along a timelike curve `γ : [-1, 0] → M`, with Step 1.3 in it.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `g̃` continuous | ✓ carried |
| the chart of Step 1.1 with `δ` small | ✓ carried: `δ = 7 / (32 (d + 1))`, or any smaller one |
| `s₀` as chosen in Step 1.2 | ⚠ weakened: every `s₀ ∈ (0, ε)` |
| `σ` future-directed and smooth « to simplify notation » | ⚠ weakened: piecewise of class C^m, future- or past-directed |
| `γ̃` future-directed, `M̃` not time-oriented | ✓ no time orientation of `M`; that of `U` is by `∂/∂x₀` |

## SCOPE (disclosed)

* `(-ε, ε)^{d+1}` with the metric read in the chart is the spacetime `(U, g|_U)`, `U` the domain of the chart, as in
  `Lorentz.C0ConeSandwich.Cones`; points of the box are points of `U` with these coordinates.
* The value of the diameter is not computed, only bounded above; it is positive.
* Theorem 3.1, its Step 2.1 (the homotopy) and Step 3 (the homotopy stays in the chart) are not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Lorentz

universe u u' v v'

variable {d : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {n m : ℕ∞ω} {δ ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)}

/-! ## 1. The curves of `M` that stay in the chart -/

/-- **The bound on lengths, with no time orientation of `M`**: a timelike curve `c` over `[a, b]` (Definition 2.1, piecewise of class
C^m) with values in the domain of a near-Minkowskian chart has length at most `√(1 + δ (d + 1)) |x₀(c(b)) - x₀(c(a))|`. -/
theorem Metric.IsNearMinkowskiChart.lorentzLength_le (h : g.IsNearMinkowskiChart n δ ε φ) (hn : n ≠ 0) (hm : m ≠ 0)
    (hδ : δ ≤ coneDelta d) {c : ℝ → M} {a b : ℝ} (hab : a < b) (hc : g.IsPiecewiseTimelikeCurve m (Icc a b) c)
    (hU : MapsTo c (Icc a b) φ.source) : g.lorentzLength c a b ≤ chartSpeed d δ * |φ (c b) 0 - φ (c a) 0| := by
  classical
  obtain ⟨σ, -⟩ := TimeOrientation.exists_isChartOrientation hn (h.of_le hδ)
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  let p : chartDomain φ := ⟨c a, hU ha⟩
  let c' : ℝ → chartDomain φ := fun t ↦ if h : c t ∈ φ.source then ⟨c t, h⟩ else p
  have hc' : EqOn (fun t ↦ (c' t).1) c (Icc a b) := fun t ht ↦ by simp only [c', dif_pos (hU ht)]
  have h1 := hc.lift_opens hc'
  have h2 : MapsTo c' (Icc a b) (Lorentz.chartOn φ p).source := fun t _ ↦ by rw [chartOn_source]; trivial
  have h3 : (g.restrict (chartDomain φ)).lorentzLength c' a b ≤
      chartSpeed d δ * |Lorentz.chartOn φ p (c' b) 0 - Lorentz.chartOn φ p (c' a) 0| := by
    rcases ((Metric.isPiecewiseTimelikeCurve_iff σ hm).1 h1).2 with h4 | h4
    · exact TimeOrientation.lorentzLength_le_chart_abs hn hm (h.chartOn hn p) hδ hab h4 h2
    · exact TimeOrientation.lorentzLength_le_chart_abs hn hm (h.chartOn hn p) hδ hab h4 h2
  rw [Metric.restrict_lorentzLength, Metric.lorentzLength_congr hab.le hc', chartOn_apply, chartOn_apply] at h3
  have ea : (c' a).1 = c a := hc' ha
  have eb : (c' b).1 = c b := hc' hb
  rwa [ea, eb] at h3

/-- **The bound for the curves of `(N, gN)` that `ι` sends into the chart**: `ι : N → M` is isometric, of class C^m; `N` is
time-oriented, `M` is not. A timelike curve `c` of `N` with `ι ∘ c` in the domain of the chart has length, in `N`, at most
`√(1 + δ (d + 1)) |x₀(ι(c(b))) - x₀(ι(c(a)))|`. -/
theorem Metric.IsIsometricMap.lorentzLength_le_chart {E₁ : Type u'} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {N : Type v'} [TopologicalSpace N] [ChartedSpace E₁ N] [IsManifold 𝓘(ℝ, E₁) 1 N] {gN : Metric E₁ N} {ι : N → M}
    (hι : gN.IsIsometricMap g ι) (τ : TimeOrientation gN) (hιm : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E) m ι)
    (h : g.IsNearMinkowskiChart n δ ε φ) (hn : n ≠ 0) (hm : m ≠ 0) (hδ : δ ≤ coneDelta d) {c : ℝ → N} {a b : ℝ} (hab : a < b)
    (hc : gN.IsPiecewiseTimelikeCurve m (Icc a b) c) (hU : ∀ t ∈ Icc a b, ι (c t) ∈ φ.source) :
    gN.lorentzLength c a b ≤ chartSpeed d δ * |φ (ι (c b)) 0 - φ (ι (c a)) 0| := by
  rw [← hι.lorentzLength_comp hm hab hc.piecewise]
  exact h.lorentzLength_le hn hm hδ hab (hι.isPiecewiseTimelikeCurve_comp τ hm hιm hc) hU

/-! ## 2. The distance and the timelike diameter of the chart -/

namespace TimeOrientation

variable {σ : TimeOrientation (g.restrict (chartDomain φ))}

section Chart

variable (hn : n ≠ 0) (hm : m ≠ 0) (h : g.IsNearMinkowskiChart n δ ε φ) (hδ : δ ≤ coneDelta d) (hσ : IsChartOrientation φ σ)
include hn hm h hδ hσ

/-- **The distance of the box**: `d(p, q) ≤ √(1 + δ (d + 1)) (x₀(q) - x₀(p))`; it is `0` if `x₀(q) ≤ x₀(p)`. -/
theorem lorentzDist_le_chart (p q : chartDomain φ) :
    σ.lorentzDist m p q ≤ ENNReal.ofReal (chartSpeed d δ * (φ q 0 - φ p 0)) := by
  refine lorentzDist_le fun c hc h0 h1 ↦ ENNReal.ofReal_le_ofReal ?_
  have h2 := lorentzLength_le_chart hn hm (h.chartOn hn p) hδ (hσ.isFutureChart hn (h.of_le hδ) p) zero_lt_one
    ((isFutureDirectedCurve_iff hm).1 hc).2 fun t _ ↦ by rw [chartOn_source]; trivial
  rwa [h0, h1] at h2

/-- **The timelike diameter of the whole box** is at most `2 ε √(1 + δ (d + 1))`. -/
theorem timelikeDiam_le_chart : σ.timelikeDiam m ≤ ENNReal.ofReal (chartSpeed d δ * (2 * ε)) := by
  refine timelikeDiam_le_iff.2 fun p q ↦ (lorentzDist_le_chart hn hm h hδ hσ p q).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := (h.mem_target.1 (φ.map_source p.2)) 0
  have h2 := (h.mem_target.1 (φ.map_source q.2)) 0
  exact mul_le_mul_of_nonneg_left (by linarith [h1.1, h2.2]) (chartSpeed_nonneg d δ)

end Chart

variable [IsManifold 𝓘(ℝ, E) n M]

/-- The diamond of `(U, g|_U)`, read in the chart, is the set of the paper. -/
theorem image_timelikeDiamond (hn : n ≠ 0) {x y : CoordSpace d} {p q : chartDomain φ} (hp : φ p = x) (hq : φ q = y) :
    (fun r : chartDomain φ ↦ φ r) '' (σ.timelikeDiamond hn p q : Set (chartDomain φ)) = chartPast φ σ n y ∩ chartFuture φ σ n x := by
  have hinj : ∀ r s : chartDomain φ, φ r = φ s → r = s := fun r s hrs ↦ Subtype.ext (φ.injOn r.2 s.2 hrs)
  ext z
  constructor
  · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨q, hq, r, h2, rfl⟩, ⟨p, hp, r, h1, rfl⟩⟩
  · rintro ⟨⟨q', hq', r, h2, rfl⟩, ⟨p', hp', s, h1, hs⟩⟩
    obtain rfl := hinj q' q (hq'.trans hq.symm)
    obtain rfl := hinj p' p (hp'.trans hp.symm)
    obtain rfl := hinj s r hs
    exact ⟨s, ⟨h1, h2⟩, rfl⟩

/-- **Sbierski 1507.00601, proof of Theorem 3.1, Step 1.3**, for a continuous metric, in the near-Minkowskian chart with
`δ = 7 / (32 (d + 1))`, for every `s₀ ∈ (0, ε)`. Let `p`, `q` be the points of the domain `U` of the chart with coordinates
`(-s₀, 0, …, 0)` and `0`. The diamond `I⁻(0) ∩ I⁺((-s₀, 0, …, 0))` of the box has timelike diameter `d(p, q)`, the distance of the
box, and `0 < d(p, q) ≤ C_td = √(39/32) s₀`. -/
theorem step_1_3 (hn : n ≠ 0) (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) (hσ : IsChartOrientation φ σ) {s₀ : ℝ}
    (hs : s₀ ∈ Ioo 0 ε) : ∃ p q : chartDomain φ, φ p = -s₀ • stdVec 0 ∧ φ q = 0 ∧
      (fun r : chartDomain φ ↦ φ r) '' (σ.timelikeDiamond hn p q : Set (chartDomain φ)) =
        chartPast φ σ n 0 ∩ chartFuture φ σ n (-s₀ • stdVec 0) ∧
      (σ.restrict (σ.timelikeDiamond hn p q)).timelikeDiam n = σ.lorentzDist n p q ∧
      0 < σ.lorentzDist n p q ∧ σ.lorentzDist n p q ≤ ENNReal.ofReal (√(39 / 32) * s₀) := by
  have h0 : (0 : CoordSpace d) ∈ φ.target := h.mem_target.2 (zero_mem_coordBox h.pos)
  have h1 : -s₀ • stdVec 0 ∈ φ.target := h.mem_target.2 (neg_smul_mem_coordBox hs)
  have hp := φ.right_inv h1
  have hq := φ.right_inv h0
  refine ⟨⟨φ.symm (-s₀ • stdVec 0), φ.map_target h1⟩, ⟨φ.symm 0, φ.map_target h0⟩, hp, hq,
    image_timelikeDiamond hn hp hq, timelikeDiam_timelikeDiamond hn _ _, ?_, ?_⟩
  · refine (lorentzDist_pos_iff hn).2 ((curveLt_iff hn).2 ((hσ.cones hn h _ _).1 ?_))
    change φ (φ.symm 0) - φ (φ.symm (-s₀ • stdVec 0)) ∈ _
    rw [hp, hq, mem_conePlus (by norm_num), zero_sub, neg_smul, neg_neg, norm_smul, Real.norm_of_nonneg hs.1.le]
    simp
    linarith [hs.1]
  · refine (lorentzDist_le_chart hn hn h le_rfl hσ _ _).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    change _ * (φ (φ.symm 0) 0 - φ (φ.symm (-s₀ • stdVec 0)) 0) = _
    rw [hp, hq, chartSpeed_coneDelta]
    simp

end TimeOrientation

/-! ## 3. Along a timelike curve that enters the chart -/

/-- **Lemma 2.4's chart with Step 1.3 in it**, for a continuous metric on `M`, **with no time orientation of `M`**, and a timelike
curve `γ : [-1, 0] → M`. After the reparametrisation `s ↦ γ(k s)` there is a chart `φ` near `γ(0)`, with domain `U` in a given
neighbourhood `N`, onto `(-ε, ε)^{d+1}`, with `φ(γ(k s)) = (s, 0, …, 0)` for `s ∈ (-ε, 0]` and `|g_{μν} - m_{μν}| < 7 / (32 (d + 1))`;
Steps 1.1 and 1.2 hold in it (`Lorentz.C0ConeSandwich`). In it:

* for `0 ≤ s₁ < s₀ < ε`, **every** timelike curve of `M` from `γ(-k s₀)` to `γ(-k s₁)` that stays in `U` has length at most
  `√(39/32) (s₀ - s₁) ≤ C_td = √(39/32) s₀`;
* for every `s₀ ∈ (0, ε)` and the time orientation of `U` by `∂/∂x₀`: with `p = γ(-k s₀)` and `q = γ(0)`, the diamond
  `I⁺(p, U) ∩ I⁻(q, U)` has timelike diameter `d_U(p, q)`, and `0 < d_U(p, q) ≤ √(39/32) s₀`. That this diamond, read in the chart,
  is the set of the paper is in `TimeOrientation.step_1_3`, not repeated here. -/
theorem Metric.exists_chart_step_1_3 [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = d + 1) (g : Metric E M) {n : ℕ∞}
    (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {γ : ℝ → M} (hγ : g.IsPiecewiseTimelikeCurve n (Icc (-1) 0) γ) :
    ∃ k > (0 : ℝ), ∀ N ∈ 𝓝 (γ 0), ∃ (ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)),
      g.IsNearMinkowskiChart n (coneDelta d) ε φ ∧ φ.source ⊆ N ∧ γ 0 ∈ φ.source ∧ φ (γ 0) = 0 ∧
      (∀ s ∈ Ioc (-ε) 0, k * s ∈ Icc (-1) 0 ∧ γ (k * s) ∈ φ.source ∧ φ (γ (k * s)) = s • stdVec 0) ∧
      (∀ s₀ s₁, 0 ≤ s₁ → s₁ < s₀ → s₀ < ε → ∀ (a b : ℝ) (c : ℝ → M), a < b → g.IsPiecewiseTimelikeCurve n (Icc a b) c →
        MapsTo c (Icc a b) φ.source → c a = γ (k * -s₀) → c b = γ (k * -s₁) →
        g.lorentzLength c a b ≤ √(39 / 32) * (s₀ - s₁)) ∧
      ∀ σ : TimeOrientation (g.restrict (chartDomain φ)), TimeOrientation.IsChartOrientation φ σ → ∀ s₀ ∈ Ioo 0 ε,
        ∃ p q : chartDomain φ, φ p = -s₀ • stdVec 0 ∧ φ q = 0 ∧ p.1 = γ (k * -s₀) ∧ q.1 = γ 0 ∧
          (σ.restrict (σ.timelikeDiamond (n := n) (by exact_mod_cast hn) p q)).timelikeDiam n = σ.lorentzDist n p q ∧
          0 < σ.lorentzDist n p q ∧ σ.lorentzDist n p q ≤ ENNReal.ofReal (√(39 / 32) * s₀) := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  obtain ⟨k, hk, h⟩ := g.sbierski_lemma_2_4 hd hn hγ
  refine ⟨k, hk, fun N hN ↦ ?_⟩
  obtain ⟨ε, φ, h1, h2, h3, h4, h5, -, -⟩ := h (coneDelta d) (coneDelta_pos d) N hN
  refine ⟨ε, φ, h1, h2, h3, h4, h5, fun s₀ s₁ h6 h7 h8 a b c hab hc hU ha hb ↦ ?_, fun σ hσ s₀ hs ↦ ?_⟩
  · have h9 := h1.lorentzLength_le hn' hn' le_rfl hab hc hU
    rw [ha, hb, (h5 (-s₀) ⟨by linarith, by linarith⟩).2.2, (h5 (-s₁) ⟨by linarith, by linarith⟩).2.2, chartSpeed_coneDelta] at h9
    refine h9.trans_eq ?_
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true, mul_one]
    rw [abs_of_pos (by linarith)]
    ring
  · obtain ⟨p, q, hp, hq, -, h9, h10, h11⟩ := TimeOrientation.step_1_3 hn' h1 hσ hs
    obtain ⟨-, h12, h13⟩ := h5 (-s₀) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ⟨p, q, hp, hq, φ.injOn p.2 h12 (hp.trans h13.symm), φ.injOn q.2 h3 (hq.trans h4.symm), h9, h10, h11⟩

end Lorentz
