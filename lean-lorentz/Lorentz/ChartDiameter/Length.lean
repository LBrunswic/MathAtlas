import Lorentz.C0ConeSandwich
import Lorentz.TimelikeDiameter

/-!
# The length of the timelike curves of a near-Minkowskian chart: Sbierski 1507.00601, Theorem 3.1, Step 1.3

Target T-loc-c0-chart-diameter (`programme/roadmap.toml`; layer 3, model C0). No label is marked: this is a step of the proof of
`schwthm:MinkInex`, `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:535–558`:

> From $\dot{\sigma}(s) \in C^+_{\nicefrac{5}{8}}$ for all $s \in [-s_0, 0]$, it follows that $\frac{5}{8} <
> \frac{<\dot{\sigma}(s), e_0>_{\R^{d+1}}}{|\dot{\sigma}(s)|_{\R^{d+1}}} = \frac{1}{\sqrt{1+
> |\dot{\underline{\sigma}}(s)|_{\R^d}}}$. Hence, we obtain $|\dot{\underline{\sigma}}(s)|_{\R^d} < \frac{\sqrt{39}}{5}$ for all
> $s \in [-s_0,0]$. It now follows that [the length] is bounded by a constant $C_{td} >0$ which is independent of $\sigma$,
> since every term in the integral can be bounded by a constant independently of $\sigma$.

* `Metric.IsNearMinkowskiChart.neg_val_le`: `-g(X, X) ≤ (1 + δ (d + 1)) X₀²` in the chart, if `δ (d + 1) ≤ 1`.
* `chartSpeed d δ = √(1 + δ (d + 1))`; it is `√(39/32) < 21/19` for the `δ = 7 / (32 (d + 1))` of Step 1.1.
* `TimeOrientation.lorentzLength_le_chart`: a future-directed timelike curve `σ` over `[a, b]` with values in the domain `U` of
  the chart has length at most `chartSpeed d δ · (x₀(σ(b)) - x₀(σ(a)))`. For the opposite orientation the sign changes;
  `TimeOrientation.lorentzLength_le_chart_abs` is both.
* The slope of `:551–553`: `conePlus_slope_iff`, `slope_iff`, `slope_misprint`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `g̃` continuous | ✓ carried |
| the chart of Step 1.1 | ✓ carried: `Metric.IsNearMinkowskiChart` with `δ ≤ 7 / (32 (d + 1))` |
| `σ` smooth « to simplify notation » | ⚠ weakened: piecewise of class C^m, `m ≠ 0`, corners allowed |
| `σ` from `(-s₀, 0, …, 0)` to `0` | ⚠ weakened: any two points of the box |

## SCOPE (disclosed)

* `σ` is not reparametrised by `x₀` (`:545`): the integral is compared with that of `x₀'` by one-sided derivatives.
* `:551` is a misprint, `|σ̲'|` for `|σ̲'|²` under the root. With the square the bound `√39 / 5` of `:553` is right (`slope_iff`); as
  printed the display does not give it (`slope_misprint`). The conclusion of Step 1.3 is not affected.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ## 1. The slope -/

section Slope

variable {d : ℕ}

/-- `|X|² = X₀² + |X̲|²`, `X̲ = (X₁, …, X_d)`. -/
theorem norm_sq_eq_zero_add_tail (X : CoordSpace d) :
    ‖X‖ ^ 2 = X 0 ^ 2 + ‖(WithLp.toLp 2 fun i : Fin d ↦ X i.succ : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]

/-- **The slope of a vector of `C⁺_{5/8}`** (`:553`): `|X̲| < (√39 / 5) X₀`, and conversely. -/
theorem conePlus_slope_iff (X : CoordSpace d) : X ∈ conePlus d (5 / 8) ↔
    ‖(WithLp.toLp 2 fun i : Fin d ↦ X i.succ : EuclideanSpace ℝ (Fin d))‖ < √39 / 5 * X 0 := by
  have h := norm_sq_eq_zero_add_tail X
  rw [mem_conePlus (by norm_num)]
  set N := ‖(WithLp.toLp 2 fun i : Fin d ↦ X i.succ : EuclideanSpace ℝ (Fin d))‖ with hN
  have h0 : 0 ≤ N := norm_nonneg _
  have h1 := norm_nonneg X
  have h2 : √39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
  have h3 : 0 < √39 := by positivity
  constructor <;> intro h4
  · have h5 : 0 < X 0 := lt_of_le_of_lt (by positivity) h4
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, div_pow, h2]
    nlinarith
  · have h5 : 0 < X 0 := (pos_iff_pos_of_mul_pos (h0.trans_lt h4)).1 (by positivity)
    have h6 : N ^ 2 < (√39 / 5 * X 0) ^ 2 := by gcongr
    rw [mul_pow, div_pow, h2] at h6
    exact lt_of_pow_lt_pow_left₀ 2 h5.le (by nlinarith)

/-- **`:551` with the square**: `5/8 < 1 / √(1 + a²)` is `a < √39 / 5`, the bound of `:553`. -/
theorem slope_iff {a : ℝ} (ha : 0 ≤ a) : 5 / 8 < 1 / √(1 + a ^ 2) ↔ a < √39 / 5 := by
  have h2 : √39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
  rw [lt_div_iff₀ (by positivity), ← lt_div_iff₀' (by norm_num), Real.sqrt_lt' (by norm_num)]
  constructor <;> intro h
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [div_pow, h2]; linarith
  · have h6 : a ^ 2 < (√39 / 5) ^ 2 := by gcongr
    rw [div_pow, h2] at h6; linarith

/-- **`:551` as printed**, without the square, does not give the bound of `:553`: `a = 3/2`. -/
theorem slope_misprint : 5 / 8 < 1 / √(1 + (3 / 2 : ℝ)) ∧ ¬ (3 / 2 : ℝ) < √39 / 5 := by
  constructor
  · rw [lt_div_iff₀ (by positivity), ← lt_div_iff₀' (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  · rw [not_lt, div_le_iff₀ (by norm_num), Real.sqrt_le_left (by norm_num)]
    norm_num

end Slope

/-! ## 2. The estimate for a vector -/

/-- The factor `√(1 + δ (d + 1))` between the length of a timelike curve of the chart and its increase of `x₀`. -/
def chartSpeed (d : ℕ) (δ : ℝ) : ℝ := √(1 + δ * (d + 1))

theorem chartSpeed_nonneg (d : ℕ) (δ : ℝ) : 0 ≤ chartSpeed d δ := Real.sqrt_nonneg _

theorem chartSpeed_pos {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) : 0 < chartSpeed d δ := Real.sqrt_pos.2 (by positivity)

/-- For the `δ` of Step 1.1 the factor is `√(39/32)`, in every dimension. -/
theorem chartSpeed_coneDelta (d : ℕ) : chartSpeed d (coneDelta d) = √(39 / 32) := by
  rw [chartSpeed, coneDelta_mul]; norm_num

theorem chartSpeed_coneDelta_lt (d : ℕ) : 1 < chartSpeed d (coneDelta d) ∧ chartSpeed d (coneDelta d) < 21 / 19 := by
  rw [chartSpeed_coneDelta]
  exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

variable {d : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {n m : ℕ∞ω} {δ ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)} {x X : CoordSpace d}

/-- **« Every term in the integral can be bounded »** (`:558`): `-g(X, X) ≤ (1 + δ (d + 1)) X₀²` for every vector `X` at every
point of the box. -/
theorem Metric.IsNearMinkowskiChart.neg_val_le (h : g.IsNearMinkowskiChart n δ ε φ) (hδ : δ * (d + 1) ≤ 1)
    (hx : x ∈ coordBox d ε) (X : CoordSpace d) :
    -g.val (φ.symm x) (chartVector φ x X) (chartVector φ x X) ≤ (1 + δ * (d + 1)) * X 0 ^ 2 := by
  rcases eq_or_ne X 0 with rfl | hX
  · rw [chartVector_zero]; simp
  have h1 := (abs_lt.1 (h.abs_sub_lt hx hX)).1
  have h2 := norm_sq_eq_zero_add_tail X
  have h3 : X 0 ^ 2 ≤ ‖X‖ ^ 2 := by rw [h2]; exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hδ)]

/-- The same for the integrand of the length. -/
theorem Metric.IsNearMinkowskiChart.sqrt_neg_val_le (h : g.IsNearMinkowskiChart n δ ε φ) (hδ : δ * (d + 1) ≤ 1)
    (hx : x ∈ coordBox d ε) (X : CoordSpace d) :
    √(-g.val (φ.symm x) (chartVector φ x X) (chartVector φ x X)) ≤ chartSpeed d δ * |X 0| := by
  have hδ0 : 0 < δ := (abs_nonneg _).trans_lt (h.near x hx 0 0)
  rw [chartSpeed, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (h.neg_val_le hδ hx X)

/-! ## 3. The estimate for a curve -/

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- One end of a C^m piece of a curve, read in the chart: the coordinates have a derivative there, whose vector is the velocity. -/
theorem exists_hasDerivWithinAt_chart (hn : n ≠ 0) (hm : m ≠ 0)
    (h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) n φ φ.source)
    (h2 : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n φ.symm φ.target) {c : ℝ → M} {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) m c J) (hs : c t ∈ φ.source) : ∃ Y : CoordSpace d,
      HasDerivWithinAt (fun t ↦ φ (c t)) Y J t ∧
        (chartVector (E := E) φ (φ (c t)) Y : E) = Metric.velocityOn (E := E) c J t := by
  let A : E →L[ℝ] CoordSpace d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) φ (c t)
  let V : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c J t
  have h3 := ((h1.contMDiffAt (φ.open_source.mem_nhds hs)).mdifferentiableAt hn).hasMFDerivAt
  have h4 := ((h2.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hs))).mdifferentiableAt hn).hasMFDerivAt
  have h5 := ((hc t ht).mdifferentiableWithinAt hm).hasMFDerivWithinAt
  refine ⟨(A ∘L V) 1, ?_, ?_⟩
  · have h6 : HasFDerivWithinAt (fun t ↦ φ (c t)) (A ∘L V) J t := (h3.comp_hasMFDerivWithinAt t h5).hasFDerivWithinAt
    exact h6.hasDerivWithinAt
  · have h7 := h4.comp (c t) h3
    have h8 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm ∘ φ) (c t) (ContinuousLinearMap.id ℝ E) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ, E)) (c t)).congr_of_eventuallyEq
        (by filter_upwards [φ.open_source.mem_nhds hs] with z hz using φ.left_inv hz)
    exact congrArg (fun L : E →L[ℝ] E ↦ L (Metric.velocityOn (E := E) c J t)) (hasMFDerivAt_unique h7 h8)

namespace TimeOrientation

variable {τ : TimeOrientation g} {c : ℝ → M} {a b : ℝ}

/-- The comparison of the two integrals: if `√(-g(X, X)) ≤ k X₀` for the future-directed timelike vectors of the chart, a
future-directed timelike curve of `U` has length at most `k` times its increase of `x₀`. -/
private theorem lorentzLength_le_of_vectors (hn : n ≠ 0) (hm : m ≠ 0) (h : g.IsNearMinkowskiChart n δ ε φ) {k : ℝ}
    (hk : ∀ x ∈ coordBox d ε, ∀ X : CoordSpace d, τ.IsFutureTimelike (chartVector (E := E) φ x X) →
      √(-g.val (φ.symm x) (chartVector φ x X) (chartVector φ x X)) ≤ k * X 0)
    (hab : a < b) (hc : τ.IsPiecewiseTimelike m (Icc a b) c) (hU : MapsTo c (Icc a b) φ.source) :
    g.lorentzLength c a b ≤ k * (φ (c b) 0 - φ (c a) 0) := by
  have hint := Metric.intervalIntegrable_speedOn (g := g) hm hab.le hc.isPiecewiseContMDiff
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le] at hint
  have hR : ∀ t, ∃ Y : CoordSpace d, t ∈ Ioo a b → HasDerivWithinAt (fun t ↦ φ (c t)) Y (Ioi t) t ∧
      g.speedOn c (Icc a b) t ≤ k * Y 0 := by
    intro t
    by_cases ht : t ∈ Ioo a b
    swap; · exact ⟨0, fun h ↦ absurd h ht⟩
    obtain ⟨r, hr, h1⟩ := hc.right t (Ioo_subset_Icc_self ht) b (right_mem_Icc.2 hab.le) ht.2
    have htt : t ∈ Icc t r := left_mem_Icc.2 hr.1.le
    have hs := hU (Ioo_subset_Icc_self ht)
    obtain ⟨Y, hY, hYv⟩ := exists_hasDerivWithinAt_chart hn hm h.contMDiffOn h.contMDiffOn_symm htt h1.1 hs
    refine ⟨Y, fun _ ↦ ⟨hY.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hr.1), ?_⟩⟩
    have h2 := tangentBundle_mk_eq (E := E) (M := M) (φ.left_inv hs) hYv
    have h3 : τ.IsFutureTimelike (chartVector (E := E) φ (φ (c t)) Y) :=
      (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ τ.IsFutureTimelike p.2) h2).mpr (h1.2 t htt)
    have h4 := hk _ (h.mem_target.1 (φ.map_source hs)) Y h3
    have h5 : √(-g.val (φ.symm (φ (c t))) (chartVector φ (φ (c t)) Y) (chartVector φ (φ (c t)) Y)) =
        √(-g.val (c t) (Metric.velocityOn (E := E) c (Icc t r) t) (Metric.velocityOn (E := E) c (Icc t r) t)) :=
      congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ √(-g.val p.1 p.2 p.2)) h2
    rw [h5] at h4
    by_cases hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc a b) t
    · have h6 := Metric.velocityOn_subset (E := E) (Icc_subset_Icc ht.1.le hr.2) hd (uniqueDiffOn_Icc hr.1 t htt)
      rwa [Metric.speedOn_of_velocityOn h6.symm]
    · -- a corner: the integrand is `0`
      have h6 : (Metric.velocityOn (E := E) c (Icc a b) t : E) = (0 : E) := by
        unfold Metric.velocityOn
        rw [mfderivWithin_zero_of_not_mdifferentiableWithinAt hd]
        rfl
      rw [Metric.speedOn_of_velocityOn h6]
      refine le_trans (le_of_eq ?_) ((Real.sqrt_nonneg _).trans h4)
      have h7 : g.val (c t) (0 : TangentSpace 𝓘(ℝ, E) (c t)) (0 : TangentSpace 𝓘(ℝ, E) (c t)) = 0 := by simp
      exact (congrArg (fun r : ℝ ↦ √(-r)) h7).trans (by simp)
  choose Y hY using hR
  have h0 : ∀ (s : Set ℝ) (t : ℝ) (w : CoordSpace d), HasDerivWithinAt (fun t ↦ φ (c t)) w s t →
      HasDerivWithinAt (fun t ↦ k * φ (c t) 0) (k * w 0) s t := fun s t w h ↦
    ((EuclideanSpace.proj 0 : CoordSpace d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t h).const_mul k
  have h1 := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab.le (g := fun t ↦ k * φ (c t) 0)
    (g' := fun t ↦ k * Y t 0)
    (((EuclideanSpace.proj 0 : CoordSpace d →L[ℝ] ℝ).continuous.comp_continuousOn
      (φ.continuousOn.comp (hc.continuousOn hm) hU)).const_smul k)
    (fun t ht ↦ h0 _ _ _ (hY t ht).1) hint (fun t ht ↦ (hY t ht).2)
  unfold Metric.lorentzLength
  linarith

variable (hn : n ≠ 0) (hm : m ≠ 0) (h : g.IsNearMinkowskiChart n δ ε φ) (hδ : δ ≤ coneDelta d)
include hn hm h hδ

omit [IsManifold 𝓘(ℝ, E) 1 M] hn hm h in
private theorem mul_le_one : δ * (d + 1) ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_right hδ (by positivity : (0 : ℝ) ≤ d + 1)
  rw [coneDelta_mul] at h1
  linarith

/-- **Step 1.3, the bound on lengths** (`:554–558`): a future-directed timelike curve `σ` over `[a, b]` with values in the domain
`U` of a near-Minkowskian chart, `∂/∂x₀` future-directed, has length at most `√(1 + δ (d + 1)) (x₀(σ(b)) - x₀(σ(a)))`. The metric is
continuous, `σ` is piecewise of class C^m. -/
theorem lorentzLength_le_chart (hτ : τ.IsFutureChart φ) (hab : a < b) (hc : τ.IsPiecewiseTimelike m (Icc a b) c)
    (hU : MapsTo c (Icc a b) φ.source) : g.lorentzLength c a b ≤ chartSpeed d δ * (φ (c b) 0 - φ (c a) 0) :=
  lorentzLength_le_of_vectors hn hm h (fun x hx X hX ↦ by
    have h1 := h.sqrt_neg_val_le (mul_le_one hδ) hx X
    rwa [abs_of_pos (pos_of_isFutureCausal (h.of_le hδ) hτ hx hX.isFutureCausal)] at h1) hab hc hU

/-- The same if `∂/∂x₀` is past-directed. -/
theorem lorentzLength_le_chart_of_reverse (hτ : τ.reverse.IsFutureChart φ) (hab : a < b)
    (hc : τ.IsPiecewiseTimelike m (Icc a b) c) (hU : MapsTo c (Icc a b) φ.source) :
    g.lorentzLength c a b ≤ chartSpeed d δ * (φ (c a) 0 - φ (c b) 0) := by
  have h2 := lorentzLength_le_of_vectors (k := -chartSpeed d δ) hn hm h (fun x hx X hX ↦ by
    have h1 := h.sqrt_neg_val_le (mul_le_one hδ) hx X
    have h3 : τ.reverse.IsFutureTimelike (chartVector (E := E) φ x (-X)) := by
      rw [chartVector_neg, reverse_isFutureTimelike_iff_isPastTimelike]
      exact ⟨by simpa [Metric.IsTimelike] using hX.1, by simpa using hX.2⟩
    have h4 := pos_of_isFutureCausal (h.of_le hδ) hτ hx h3.isFutureCausal
    simp only [PiLp.neg_apply, Left.neg_pos_iff] at h4
    rw [abs_of_neg h4] at h1
    linarith) hab hc hU
  linarith

/-- For either direction of the chart: the length is at most `√(1 + δ (d + 1)) |x₀(σ(b)) - x₀(σ(a))|`. -/
theorem lorentzLength_le_chart_abs (hab : a < b) (hc : τ.IsPiecewiseTimelike m (Icc a b) c)
    (hU : MapsTo c (Icc a b) φ.source) : g.lorentzLength c a b ≤ chartSpeed d δ * |φ (c b) 0 - φ (c a) 0| := by
  have h0 := chartSpeed_nonneg d δ
  rcases isFutureChart_or_reverse τ hn (h.of_le hδ) with hτ | hτ
  · exact (lorentzLength_le_chart hn hm h hδ hτ hab hc hU).trans (mul_le_mul_of_nonneg_left (le_abs_self _) h0)
  · refine (lorentzLength_le_chart_of_reverse hn hm h hδ hτ hab hc hU).trans (mul_le_mul_of_nonneg_left ?_ h0)
    rw [abs_sub_comm]; exact le_abs_self _

end TimeOrientation

end Lorentz
