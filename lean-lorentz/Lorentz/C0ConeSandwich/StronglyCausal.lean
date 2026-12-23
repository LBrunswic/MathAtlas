import Lorentz.C0ConeSandwich.Cones

/-!
# A near-Minkowskian chart is strongly causal and its diamonds have compact closure in it

Target T-loc-c0-cone-sandwich (`programme/roadmap.toml`; layer 3, model C0; provides `locally_strongly_causal`). No label is
marked. Source: Sbierski 1507.00601, end of Step 1.2 (`InexSchwarzschild2.tex:528–532`):

> It now follows from [(3.2)] that we can choose $s_0 \in (0, \varepsilon)$ such that the closure of
> $I^-\big(0, (-\varepsilon, \varepsilon)^{d+1}\big) \cap I^+\big((-s_0, 0, \ldots, 0), (-\varepsilon, \varepsilon)^{d+1}\big)$ in
> $(-\varepsilon, \varepsilon)^{d+1}$ is compact.

* `TimeOrientation.isCompact_closure_chartDiamond`: this, for **every** `s₀ ∈ (0, ε)`, in the box and in `M`.
  `isCompact_closure_diamond`: for the causal diamond.
* `TimeOrientation.stronglyCausalOn_chartDomain`: the domain `U` is strongly causal as a spacetime
  (`Causal.Causality.StronglyCausalOn`); `stronglyCausal_restrict_chartDomain`, `IsChartOrientation.stronglyCausal`: the
  spacetime `(U, g|_U)` is `StronglyCausal`. `exists_small_diamonds`: the small diamonds of `U`.
* `TimeOrientation.causality_locallyStronglyCausal`: **a continuous metric is locally strongly causal**, in lean-causal's
  definition `Causal.Causality.LocallyStronglyCausal`.
* `Metric.exists_chart_steps_1_1_1_2`: Lemma 2.4 with Steps 1.1 and 1.2, along a timelike curve.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g` continuous | ✓ carried; no Lipschitz bound, no push-up |
| `M` Hausdorff | ⚠ weakened: only for closures in `M` |
| `M` time-oriented | for the causality of `M`; not in `exists_chart_steps_1_1_1_2` |
| finite dimension | ✓ carried, `d + 1` with `d ≥ 0` |

## SCOPE (disclosed)

* The strong causality uses the outer cone only: the traces of the open double cones are causally convex in `U`.
* The box is not claimed globally hyperbolic. The statements on compact closures are for the diamonds from
  `(-s₀, 0, …, 0)` to `0`, and for the small ones near each point; nothing is said of the other diamonds of the box.
* The timelike diameter of Step 1.3 is not here; it is in `Lorentz.ChartDiameter`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Relation
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {d : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ## 1. Double cones -/

/-- The open double cone `(a + C⁺_{5/8}) ∩ (b + C⁻_{5/8})`. -/
def coneDiamond (a b : CoordSpace d) : Set (CoordSpace d) :=
  {y | y - a ∈ conePlus d (5 / 8) ∧ b - y ∈ conePlus d (5 / 8)}

theorem isOpen_coneDiamond (a b : CoordSpace d) : IsOpen (coneDiamond a b) :=
  ((isOpen_conePlus (by norm_num)).preimage (by fun_prop : Continuous fun y : CoordSpace d ↦ y - a)).inter
    ((isOpen_conePlus (by norm_num)).preimage (by fun_prop : Continuous fun y : CoordSpace d ↦ b - y))

theorem smul_stdVec_mem_conePlus {r : ℝ} (hr : 0 < r) : r • (stdVec 0 : CoordSpace d) ∈ conePlus d (5 / 8) := by
  rw [mem_conePlus (by norm_num), norm_smul, Real.norm_of_nonneg hr.le]
  simp
  linarith

theorem mem_coneDiamond_self (x : CoordSpace d) {r : ℝ} (hr : 0 < r) :
    x ∈ coneDiamond (x - r • stdVec 0) (x + r • stdVec 0) :=
  ⟨by rw [sub_sub_cancel]; exact smul_stdVec_mem_conePlus hr,
    by rw [add_sub_cancel_left]; exact smul_stdVec_mem_conePlus hr⟩

/-- The double cones are small. -/
theorem coneDiamond_subset_ball (x : CoordSpace d) {r : ℝ} (hr : 0 < r) :
    coneDiamond (x - r • stdVec 0) (x + r • stdVec 0) ⊆ _root_.Metric.ball x (5 * r) := by
  rintro y ⟨h1, h2⟩
  rw [mem_conePlus (by norm_num)] at h1 h2
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2
  have e : (stdVec 0 : CoordSpace d) 0 = 1 := by simp
  rw [e] at h1 h2
  have h3 : 0 ≤ ‖x + r • stdVec 0 - y‖ := norm_nonneg _
  rw [mem_ball_iff_norm]
  have h4 : y - x = (y - (x - r • stdVec 0)) - r • stdVec 0 := by abel
  have h5 : ‖y - x‖ ≤ ‖y - (x - r • stdVec 0)‖ + r := by
    conv_lhs => rw [h4]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg hr.le]; simp
  linarith

/-! ## 2. Compact closure -/

/-- The closed double cone from `(-s, 0, …, 0)` to `0`. -/
def closedConeDiamond (d : ℕ) (s : ℝ) : Set (CoordSpace d) :=
  {y | 5 / 8 * ‖y + s • stdVec 0‖ ≤ y 0 + s ∧ 5 / 8 * ‖y‖ ≤ -y 0}

/-- **For every `s ∈ (0, ε)`** the closed double cone is a compact subset of the box `(-ε, ε)^{d+1}`. -/
theorem isCompact_closedConeDiamond {s ε : ℝ} (hs : s ∈ Ioo 0 ε) :
    IsCompact (closedConeDiamond d s) ∧ closedConeDiamond d s ⊆ coordBox d ε := by
  have h0 : ∀ y ∈ closedConeDiamond d s, -s ≤ y 0 ∧ y 0 ≤ 0 := fun y hy ↦
    ⟨by linarith [hy.1, norm_nonneg (y + s • stdVec 0)], by linarith [hy.2, norm_nonneg y]⟩
  constructor
  · refine _root_.Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have c1 : IsClosed {y : CoordSpace d | 5 / 8 * ‖y + s • stdVec 0‖ ≤ y 0 + s} := isClosed_le (by fun_prop) (by fun_prop)
      have c2 : IsClosed {y : CoordSpace d | 5 / 8 * ‖y‖ ≤ -y 0} := isClosed_le (by fun_prop) (by fun_prop)
      exact c1.inter c2
    · refine (_root_.Metric.isBounded_closedBall (x := (0 : CoordSpace d)) (r := 8 / 5 * s)).subset fun y hy ↦ ?_
      rw [mem_closedBall_zero_iff]
      linarith [hy.2, (h0 y hy).1]
  · intro y hy
    obtain ⟨h1, h2⟩ := h0 y hy
    rw [SetLike.mem_coe, mem_coordBox]
    intro μ
    rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨i, rfl⟩
    · exact ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩
    · -- `y_i² ≤ |z|² - z₀²` for `z = y` and `z = y + s e₀`
      have h3 : ∀ z : CoordSpace d, z i.succ ^ 2 + z 0 ^ 2 ≤ ‖z‖ ^ 2 := fun z ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        have := Finset.single_le_sum (f := fun j : Fin d ↦ ‖z j.succ‖ ^ 2) (fun j _ ↦ by positivity)
          (Finset.mem_univ i)
        simp only [Real.norm_eq_abs, sq_abs] at this ⊢
        linarith
      have h4 := h3 y
      have h5 := h3 (y + s • stdVec 0)
      have e1 : (y + s • stdVec 0 : CoordSpace d) i.succ = y i.succ := by simp [Fin.succ_ne_zero]
      have e2 : (y + s • stdVec 0 : CoordSpace d) 0 = y 0 + s := by simp
      rw [e1, e2] at h5
      have h6 : (5 / 8 * ‖y + s • stdVec 0‖) ^ 2 ≤ (y 0 + s) ^ 2 := by
        have := hy.1; gcongr
      have h7 : (5 / 8 * ‖y‖) ^ 2 ≤ (-y 0) ^ 2 := by
        have := hy.2; gcongr
      have h8 : y i.succ ^ 2 ≤ 39 / 25 * (y 0 + s) ^ 2 := by nlinarith
      have h9 : y i.succ ^ 2 ≤ 39 / 25 * y 0 ^ 2 := by nlinarith
      have h10 : y i.succ ^ 2 < s ^ 2 := by
        have hs0 := hs.1
        rcases le_total (-y 0) (s / 2) with h | h
        · have : y 0 ^ 2 ≤ (s / 2) ^ 2 := by rw [← neg_sq]; gcongr; linarith
          nlinarith [pow_pos hs0 2]
        · have : (y 0 + s) ^ 2 ≤ (s / 2) ^ 2 := by
            have : 0 ≤ y 0 + s := by linarith
            gcongr; linarith
          nlinarith [pow_pos hs0 2]
      have h11 := abs_lt.1 (abs_lt_of_sq_lt_sq h10 hs.1.le)
      exact ⟨by linarith [hs.2], by linarith [hs.2]⟩

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} {n : ℕ∞ω} {ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)}

/-- The point `(-s, 0, …, 0)` is in the box for `s ∈ (0, ε)`. -/
theorem _root_.Lorentz.neg_smul_mem_coordBox {s : ℝ} (hs : s ∈ Ioo 0 ε) : -s • stdVec 0 ∈ coordBox d ε := fun μ ↦ by
  by_cases hμ : μ = 0
  · subst hμ; simp; exact ⟨hs.2, by linarith [hs.1, hs.2]⟩
  · simpa [hμ] using hs.1.trans hs.2

/-- **The last sentence of Step 1.2** (`:528–532`), for every `s₀ ∈ (0, ε)`: the closure of
`I⁻(0, (-ε, ε)^{d+1}) ∩ I⁺((-s₀, 0, …, 0), (-ε, ε)^{d+1})` is compact and lies in `(-ε, ε)^{d+1}`; if `M` is Hausdorff the
closure in `M` of the subset of `U` with these coordinates is compact and lies in `U`, as Step 3 uses (`:621`). -/
theorem isCompact_closure_chartDiamond (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M]
    (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) {σ : TimeOrientation (g.restrict (chartDomain φ))}
    (hσ : IsChartOrientation φ σ) {s₀ : ℝ} (hs : s₀ ∈ Ioo 0 ε) :
    (IsCompact (closure (chartPast φ σ n 0 ∩ chartFuture φ σ n (-s₀ • stdVec 0))) ∧
      closure (chartPast φ σ n 0 ∩ chartFuture φ σ n (-s₀ • stdVec 0)) ⊆ coordBox d ε) ∧
    (T2Space M → IsCompact (closure (φ.symm '' (chartPast φ σ n 0 ∩ chartFuture φ σ n (-s₀ • stdVec 0)))) ∧
      closure (φ.symm '' (chartPast φ σ n 0 ∩ chartFuture φ σ n (-s₀ • stdVec 0))) ⊆ φ.source) := by
  obtain ⟨h1, h2⟩ := isCompact_closedConeDiamond (d := d) hs
  have h3 : chartPast φ σ n 0 ∩ chartFuture φ σ n (-s₀ • stdVec 0) ⊆ closedConeDiamond d s₀ := by
    rintro y ⟨hy1, hy2⟩
    obtain ⟨⟨X, hX, hXy⟩, -⟩ := (cone_sandwich hn h hσ (zero_mem_coordBox h.pos)).2.2 hy1
    obtain ⟨⟨Y, hY, hYy⟩, -⟩ := (cone_sandwich hn h hσ (neg_smul_mem_coordBox hs)).1.2 hy2
    simp only [zero_add] at hXy
    subst hXy
    have hY' : Y = X + s₀ • stdVec 0 := by rw [← hYy]; module
    subst hY'
    rw [mem_coneMinus (by norm_num)] at hX
    rw [mem_conePlus (by norm_num)] at hY
    refine ⟨?_, by linarith⟩
    simpa using hY.le
  have h4 := closure_minimal h3 h1.isClosed
  refine ⟨⟨h1.of_isClosed_subset isClosed_closure h4, h4.trans h2⟩, fun _ ↦ ?_⟩
  have h2' : closedConeDiamond d s₀ ⊆ φ.target := fun y hy ↦ h.mem_target.2 (h2 hy)
  have hK : IsCompact (φ.symm '' closedConeDiamond d s₀) := h1.image_of_continuousOn (φ.continuousOn_symm.mono h2')
  have h5 := closure_minimal (image_mono h3) hK.isClosed
  refine ⟨hK.of_isClosed_subset isClosed_closure h5, h5.trans ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact φ.map_target (h2' hy)

/-- The same for the causal diamond, which contains the chronological one, and a time orientation of `M`: the closure in `M` of
`J_U(φ⁻¹(-s₀, 0, …, 0), φ⁻¹(0))` is compact and lies in the domain `U` of the chart, for every `s₀ ∈ (0, ε)`. -/
theorem isCompact_closure_diamond [T2Space M] (hn : n ≠ 0)
    (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) (hτ : τ.IsFutureChart φ) {s₀ : ℝ} (hs : s₀ ∈ Ioo 0 ε) :
    IsCompact (closure (τ.causality.diamond (chartDomain φ) (φ.symm (-s₀ • stdVec 0)) (φ.symm 0))) ∧
      closure (τ.causality.diamond (chartDomain φ) (φ.symm (-s₀ • stdVec 0)) (φ.symm 0)) ⊆ φ.source := by
  obtain ⟨h1, h2⟩ := isCompact_closedConeDiamond (d := d) hs
  have h2' : closedConeDiamond d s₀ ⊆ φ.target := fun y hy ↦ h.mem_target.2 (h2 hy)
  have h0 : (0 : CoordSpace d) ∈ φ.target := h.mem_target.2 (zero_mem_coordBox h.pos)
  have h0s : -s₀ • stdVec 0 ∈ φ.target := h.mem_target.2 (neg_smul_mem_coordBox hs)
  have hK : IsCompact (φ.symm '' closedConeDiamond d s₀) := h1.image_of_continuousOn (φ.continuousOn_symm.mono h2')
  have h3 : τ.causality.diamond (chartDomain φ) (φ.symm (-s₀ • stdVec 0)) (φ.symm 0) ⊆
      φ.symm '' closedConeDiamond d s₀ := by
    intro z hz
    rw [Causal.Causality.mem_diamond] at hz
    have hzs : z ∈ φ.source := τ.causality.le_mem_right hz.1
    refine ⟨φ z, ⟨?_, ?_⟩, φ.left_inv hzs⟩
    · rcases eq_or_sub_mem_conePlus_of_le hn h hτ hz.1 with h4 | h4
      · rw [← h4, φ.right_inv h0s]; simp
      · rw [φ.right_inv h0s, mem_conePlus (by norm_num)] at h4
        have e : φ z - -s₀ • stdVec 0 = φ z + s₀ • stdVec 0 := by module
        rw [e] at h4
        simpa using h4.le
    · rcases eq_or_sub_mem_conePlus_of_le hn h hτ hz.2 with h4 | h4
      · rw [h4, φ.right_inv h0]; simp
      · rw [φ.right_inv h0, mem_conePlus (by norm_num), zero_sub, norm_neg] at h4
        simpa using h4.le
  have h4 := closure_minimal h3 hK.isClosed
  refine ⟨hK.of_isClosed_subset isClosed_closure h4, h4.trans ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact φ.map_target (h2' hy)

/-! ## 3. Strong causality -/

/-- **The domain of a near-Minkowskian chart is strongly causal as a spacetime.** Only the outer cone is used. -/
theorem stronglyCausalOn_chartDomain (τ : TimeOrientation g) (hn : n ≠ 0)
    (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) : τ.causality.StronglyCausalOn (chartDomain φ) := by
  have key : ∀ σ : TimeOrientation g, σ.IsFutureChart φ → σ.causality.StronglyCausalOn (chartDomain φ) := by
    intro σ hσ p hp N hN
    have hp : p ∈ φ.source := hp
    have h1 : φ.symm ⁻¹' N ∈ 𝓝 (φ p) := by
      refine (φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds ?_
      rwa [φ.left_inv hp]
    obtain ⟨ρ, hρ, h2⟩ := _root_.Metric.mem_nhds_iff.1 h1
    have hr : 0 < ρ / 5 := by linarith
    set D := coneDiamond (φ p - (ρ / 5) • stdVec 0) (φ p + (ρ / 5) • stdVec 0) with hD
    refine ⟨φ.source ∩ φ ⁻¹' D, inter_mem (φ.open_source.mem_nhds hp)
      ((φ.continuousAt hp).preimage_mem_nhds ((isOpen_coneDiamond _ _).mem_nhds (mem_coneDiamond_self _ hr))),
      fun q hq ↦ ?_, inter_subset_left, ?_⟩
    · have h3 := h2 (_root_.Metric.ball_subset_ball (by linarith) (coneDiamond_subset_ball _ hr hq.2))
      rwa [mem_preimage, φ.left_inv hq.1] at h3
    · rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ z hz
      rw [Causal.Causality.mem_diamond] at hz
      have hzs : z ∈ φ.source := σ.causality.le_mem_right hz.1
      refine ⟨hzs, ?_, ?_⟩
      · rcases eq_or_sub_mem_conePlus_of_le hn h hσ hz.1 with h4 | h4
        · rw [← h4]; exact ha'.1
        · have := conePlus_add (by norm_num) h4 ha'.1
          rwa [sub_add_sub_cancel] at this
      · rcases eq_or_sub_mem_conePlus_of_le hn h hσ hz.2 with h4 | h4
        · rw [h4]; exact hb'.2
        · have := conePlus_add (by norm_num) hb'.2 h4
          rwa [sub_add_sub_cancel] at this
  rcases isFutureChart_or_reverse τ hn h with h1 | h1
  · exact key τ h1
  · have h2 := key τ.reverse h1
    rwa [reverse_causality, Causal.Causality.dual_stronglyCausalOn] at h2

/-- The same for the causality of the spacetime `(U, g|_U)` itself. -/
theorem stronglyCausal_restrict_chartDomain (τ : TimeOrientation g) (hn : n ≠ 0)
    (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) : (τ.restrict (chartDomain φ)).causality.StronglyCausal :=
  τ.restrict_stronglyCausal_iff.2 (τ.stronglyCausalOn_chartDomain hn h)

/-- **The small diamonds of the chart have compact closure in it**: every point `p` of `U` has, in every neighbourhood
`N`, a neighbourhood `V` such that for `x, y ∈ V` the causal diamond `J_U(x, y)` lies in `V`, and its closure in `M` is
compact and lies in `U`. So does that of `I⁺(x, U) ∩ I⁻(y, U)`, which is smaller. -/
theorem exists_small_diamonds [T2Space M] (τ : TimeOrientation g) (hn : n ≠ 0)
    (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) {p : M} (hp : p ∈ φ.source) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, V ⊆ N ∧ ∀ x ∈ V, ∀ y ∈ V, τ.causality.diamond (chartDomain φ) x y ⊆ V ∧
      IsCompact (closure (τ.causality.diamond (chartDomain φ) x y)) ∧
      closure (τ.causality.diamond (chartDomain φ) x y) ⊆ φ.source ∧
      τ.causality.Iplus (chartDomain φ) {x} ∩ τ.causality.Iminus (chartDomain φ) {y} ⊆
        τ.causality.diamond (chartDomain φ) x y := by
  -- a compact neighbourhood in the chart
  have h1 : φ.target ∩ φ.symm ⁻¹' N ∈ 𝓝 (φ p) := by
    refine inter_mem (φ.open_target.mem_nhds (φ.map_source hp))
      ((φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds ?_)
    rwa [φ.left_inv hp]
  obtain ⟨K, hK, hKN, hKc⟩ := local_compact_nhds h1
  have hKt : K ⊆ φ.target := hKN.trans inter_subset_left
  have hK' : IsCompact (φ.symm '' K) := hKc.image_of_continuousOn (φ.continuousOn_symm.mono hKt)
  have hK's : φ.symm '' K ⊆ φ.source := by rintro _ ⟨y, hy, rfl⟩; exact φ.map_target (hKt hy)
  have h2 : φ.symm '' K ∈ 𝓝 p := by
    filter_upwards [φ.open_source.mem_nhds hp, (φ.continuousAt hp).preimage_mem_nhds hK] with q hq hq'
    exact ⟨φ q, hq', φ.left_inv hq⟩
  obtain ⟨V, hV, hVK, hVc⟩ := τ.stronglyCausalOn_chartDomain hn h p hp _ h2
  refine ⟨V, hV, hVK.trans (by rintro _ ⟨y, hy, rfl⟩; exact (hKN hy).2), fun x hx y hy ↦ ?_⟩
  obtain ⟨h3, h4⟩ := Causal.Causality.diamond_subset_of_causallyConvexIn hVc le_rfl hx hy
  have h5 := closure_minimal (h3.trans hVK) hK'.isClosed
  exact ⟨h3, hK'.of_isClosed_subset isClosed_closure h5, h5.trans hK's, h4⟩

/-- **A continuous Lorentzian metric is locally strongly causal** (ladder `locally_strongly_causal`,
`Causal.Causality.LocallyStronglyCausal`), in finite dimension. No regularity beyond continuity, no separation axiom,
no push-up. -/
theorem causality_locallyStronglyCausal [FiniteDimensional ℝ E] (τ : TimeOrientation g) :
    τ.causality.LocallyStronglyCausal := by
  intro p
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℝ E = d + 1 := by
    haveI : Nontrivial E := ⟨τ.field p, 0, fun h ↦ (τ.isFutureTimelike_field p).isFutureCausal.1.1 h⟩
    exact Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := E)).ne'
  obtain ⟨k, -, h⟩ := g.exists_nearMinkowskiChart hd one_ne_zero p (τ.timelike p)
  obtain ⟨ε, φ, h1, -, h2, -⟩ := h (coneDelta d) (coneDelta_pos d) univ univ_mem
  exact ⟨chartDomain φ, h2, τ.stronglyCausalOn_chartDomain one_ne_zero h1⟩

/-- The same for the spacetime `(U, g|_U)` with a time orientation of its own. -/
theorem IsChartOrientation.stronglyCausal (hn : n ≠ 0) (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ)
    (σ : TimeOrientation (g.restrict (chartDomain φ))) : σ.causality.StronglyCausal := by
  intro p U hU
  have h1 := σ.stronglyCausalOn_chartDomain hn (h.chartOn hn p)
  rw [chartDomain_chartOn] at h1
  exact h1 p trivial U hU

/-! ## 4. Steps 1.1 and 1.2 along a curve -/

/-- **Sbierski 1507.00601, proof of Theorem 3.1, Steps 1.1 and 1.2**, for a continuous metric on a Hausdorff `M`, **with no
time orientation of `M`**, and a timelike curve `γ : [-1, 0] → M`. After the reparametrisation `s ↦ γ(k s)` there is a chart
`φ` near `γ(0)`, with domain `U` in a given neighbourhood `N`, onto a box `(-ε, ε)^{d+1}`, with `φ(γ(k s)) = (s, 0, …, 0)` for
`s ∈ (-ε, 0]` and `|g_{μν} - m_{μν}| < δ = 7 / (32 (d + 1))`. The spacetime `(U, g|_U)` has a time orientation by `∂/∂x₀`, the
direction of `γ`; if `M` has a time orientation `τ` for which `γ` is future-directed, it is that of `τ`. For it:

* the vectors of `C⁺_{5/6}` are future-directed timelike, those of `C⁻_{5/6}` past-directed timelike, those of `C^c_{5/8}`
  spacelike (Step 1.1);
* the cone sandwich holds at every point of the box (Step 1.2);
* for **every** `s₀ ∈ (0, ε)` the closure of the diamond from `(-s₀, 0, …, 0)` to `0` is compact and lies in the box, and in `M`
  it is compact and lies in `U`;
* `(U, g|_U)` is strongly causal. -/
theorem _root_.Lorentz.Metric.exists_chart_steps_1_1_1_2 [FiniteDimensional ℝ E] [T2Space M]
    (hd : Module.finrank ℝ E = d + 1) (g : Metric E M) {n : ℕ∞} (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {γ : ℝ → M}
    (hγ : g.IsPiecewiseTimelikeCurve n (Icc (-1) 0) γ) :
    ∃ k > (0 : ℝ), ∀ N ∈ 𝓝 (γ 0), ∃ (ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)),
      g.IsNearMinkowskiChart n (coneDelta d) ε φ ∧ φ.source ⊆ N ∧ γ 0 ∈ φ.source ∧ φ (γ 0) = 0 ∧
      (∀ s ∈ Ioc (-ε) 0, k * s ∈ Icc (-1) 0 ∧ γ (k * s) ∈ φ.source ∧ φ (γ (k * s)) = s • stdVec 0) ∧
      (∃ σ : TimeOrientation (g.restrict (chartDomain φ)), IsChartOrientation φ σ) ∧
      (∀ τ : TimeOrientation g, τ.IsFutureDirectedCurve n (Icc (-1) 0) γ →
        IsChartOrientation φ (τ.restrict (chartDomain φ))) ∧
      ∀ σ : TimeOrientation (g.restrict (chartDomain φ)), IsChartOrientation φ σ →
        (∀ q : chartDomain φ,
          (∀ X ∈ conePlus d (5 / 6), σ.IsFutureTimelike (x := q) (chartVector (E := E) φ (φ q) X : E)) ∧
          (∀ X ∈ coneMinus d (5 / 6), σ.IsPastTimelike (x := q) (chartVector (E := E) φ (φ q) X : E)) ∧
          ∀ X ∈ coneSpace d (5 / 8), 0 < g.form q (chartVector (E := E) φ (φ q) X) (chartVector (E := E) φ (φ q) X)) ∧
        (∀ x ∈ coordBox d ε,
          ((x + ·) '' conePlus d (5 / 6) ∩ coordBox d ε ⊆ chartFuture φ σ n x ∧
            chartFuture φ σ n x ⊆ (x + ·) '' conePlus d (5 / 8) ∩ coordBox d ε) ∧
          ((x + ·) '' coneMinus d (5 / 6) ∩ coordBox d ε ⊆ chartPast φ σ n x ∧
            chartPast φ σ n x ⊆ (x + ·) '' coneMinus d (5 / 8) ∩ coordBox d ε)) ∧
        (∀ s₀ ∈ Ioo 0 ε,
          (IsCompact (closure (chartPast φ σ n 0 ∩ chartFuture φ σ n (-s₀ • stdVec 0))) ∧
            closure (chartPast φ σ n 0 ∩ chartFuture φ σ n (-s₀ • stdVec 0)) ⊆ coordBox d ε) ∧
          IsCompact (closure (φ.symm '' (chartPast φ σ n 0 ∩ chartFuture φ σ n (-s₀ • stdVec 0)))) ∧
          closure (φ.symm '' (chartPast φ σ n 0 ∩ chartFuture φ σ n (-s₀ • stdVec 0))) ⊆ φ.source) ∧
        σ.causality.StronglyCausal := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  obtain ⟨k, hk, h⟩ := g.sbierski_lemma_2_4 hd hn hγ
  refine ⟨k, hk, fun N hN ↦ ?_⟩
  obtain ⟨ε, φ, h1, h2, h3, h4, h5, -, h7⟩ := h (coneDelta d) (coneDelta_pos d) N hN
  refine ⟨ε, φ, h1, h2, h3, h4, h5, exists_isChartOrientation hn' h1, fun τ hτγ ↦ ?_, fun σ hσ ↦
    ⟨hσ.vectors hn' h1, fun x hx ↦ cone_sandwich hn' h1 hσ hx, fun s₀ hs ↦ ?_,
      IsChartOrientation.stronglyCausal hn' h1 σ⟩⟩
  · -- the tangent of the curve at its end is future-directed
    have hv : τ.IsFutureTimelike (x := γ 0) (Metric.velocityOn (E := E) γ (Icc (-1) 0) 0) := by
      have h8 := (((isFutureDirectedCurve_iff_forall hn').1 hτγ).2 0 (by simp)).1 ⟨-1, by simp, by simp⟩
      unfold leftVelocity at h8
      have h9 : Icc (-1 : ℝ) 0 ∩ Iic 0 = Icc (-1) 0 := inter_eq_left.2 fun x hx ↦ hx.2
      rwa [h9] at h8
    refine IsFutureChart.isChartOrientation (isFutureChart_of_mem hn' h1 (zero_mem_coordBox h1.pos) ?_)
    have h8 : φ.symm 0 = γ 0 := by rw [← h4, φ.left_inv h3]
    have h9 := tangentBundle_mk_eq (E := E) (M := M) h8 h7
    exact (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ τ.IsFutureTimelike p.2) h9).mpr (hv.smul hk)
  · obtain ⟨h8, h9⟩ := isCompact_closure_chartDiamond hn' h1 hσ hs
    exact ⟨h8, h9 inferInstance⟩

end TimeOrientation

end Lorentz
