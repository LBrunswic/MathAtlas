import GX.Lorentz.MetricTimeSmooth

/-!
# BBS § 6.3: a continuous function that increases along the `C¹` causal arcs of a Lorentzian metric is a time function

Target `T-bbs-s6-metric-time-smooth` (`roadmap/roadmap.toml`, paper `bbs`), companion of `GX/Lorentz/MetricTimeSmooth.lean`,
written by its auditor. No label is marked here. `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. No `sorry`, standard
axioms only.

> maps $T: M \to \RR$ which are strictly increasing along any future oriented causal curve (l.2375–2376)

The class of the curves is not printed. The reading of record, DEC-340 (b), is large: `IsCausalCurveOn`, continuous curves. In
« time function ⇒ stably causal » a large class is, in form, a hypothesis stronger than with `C¹` curves. Here it is proved that
it is the same hypothesis.

## Main declarations

All is in `GX.MetricDomination.LorentzMetric`; `(g, V)` is a time-oriented metric on `X`, a Hausdorff, σ-compact manifold of finite
dimension, without boundary.
* `isTimeFunction_of_arcs`: `T` continuous, `T(x) < T(y)` when a `C¹` future causal arc goes from `x` to `y`; then `T` is a time
  function (`IsTimeFunction`). `isTimeFunction_iff_arcs`: the equivalence with `IsArcTimeFunction`.
* `bbsthm_stabletime_arcs`: the theorem of l.2394–2398 with the time functions of `IsArcTimeFunction`.
* `IsCapChart.curve_const_false`: a causal curve of a small box, not constant, on which no point is `≪` another, contains a `C¹`
  causal arc; it is stated with a `T` that increases along the arcs and is constant on the curve, which is impossible.
  `exists_deriv_of_second_diff`: a function whose second differences are `≤ M h^{3/2}` on `[a, b]` is `C¹` on the left half.
* Instances: `plane_isArcTimeFunction`, `plane_isTimeFunction_of_arcs`; `nullCylinder_no_isArcTimeFunction`.

## The proof

No geodesic and no normal coordinates; of `g` only this is used: in a chart it is Lipschitz.
* *`T` does not decrease along a causal curve* `c`. In a small box, for `l ∈ (0, 1)`, the map `(t, y) ↦ (t, (1 − l) y)` sends
  near points of `c` to points joined by a time-like segment, since `g` varies little on the box (`chron_shrink`); then `l → 0`.
* *`T` is not constant.* If it were, on a piece that is not a point, no point of the piece would be `≪` another for `g`. Write
  the piece `γ(t) = (t, y(t))`. The chord `b` of a time interval `h` has `g(b, b) ≤ A h³` (`curve_form`), and `≥ −A h³`, for
  else the segment would be time-like. By the parallelogram law with the chords `a`, `b` of `[t − h, t]`, `[t, t + h]`,
  `g(b − a, b − a) = 2 g(a, a) + 2 g(b, b) − g(a + b, a + b) ≤ A′ h³`; `b − a` has no time component, so `|b − a|² ≤ A″ h³`:
  the second differences of `y` are `O(h^{3/2})`, and `y` is `C¹`. Its velocity is causal, so `T` increases along it.

## SCOPE (disclosed)

* **(a) The manifold.** σ-compact and Hausdorff serve only to have one metric wider than `g` (`exists_dominates`).
* **(b)** `C¹` is `C¹` on `[0, 1]`, one-sided at the ends, with a velocity that is nowhere `0` (`IsCausalArc`). The piecewise `C¹`
  curves are between the two classes, so they give the same time functions. Not proved: that it is enough to be strict along
  the `C^∞` causal curves. By hand it is, the `C¹` arc of the proof being a light-like geodesic.
* **(c)** Not claimed: that two near points of a causal curve are joined by a `C¹` causal arc.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin.
-/

open Bundle Set TopologicalSpace Relation Filter Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace GX.MetricDomination.LorentzMetric

local notation "𝔼 " n => EuclideanSpace ℝ (Fin n)

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type w} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g g' m : LorentzMetric I X} {V : ∀ x : X, TangentSpace I x} {n : ℕ}

open scoped LorentzMetric

/-! ### § 1. Second differences -/

/-- **A function whose second differences are at most `M h^{3/2}` is `C¹`**: here on the left half of the interval. -/
theorem exists_deriv_of_second_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {y : ℝ → F}
    (hy : Continuous y) {a b M : ℝ} (hab : a < b)
    (hM : ∀ t h : ℝ, 0 < h → a ≤ t - h → t + h ≤ b → ‖y (t + h) + y (t - h) - (2 : ℝ) • y t‖ ≤ M * (h * √h)) :
    ∃ y' : ℝ → F, ContinuousOn y' (Ioo a ((a + b) / 2)) ∧ ∀ t ∈ Ioo a ((a + b) / 2), HasDerivAt y (y' t) t := by
  set h₀ := (b - a) / 2 with hh₀
  have h0 : 0 < h₀ := by simp only [hh₀]; linarith
  set r : ℝ := √(1 / 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r * r = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hr1 : r < 1 := by nlinarith
  set k : ℕ → ℝ := fun n => h₀ * (1 / 2) ^ n with hk
  have hk0 : ∀ n, 0 < k n := fun n => by positivity
  have hk1 : ∀ n, k (n + 1) = k n / 2 := fun n => by simp only [hk, pow_succ]; ring
  have hkle : ∀ n, k n ≤ h₀ := fun n =>
    mul_le_of_le_one_right h0.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hks : ∀ n, √(k n) = √h₀ * r ^ n := fun n => by
    show √(h₀ * (1 / 2) ^ n) = _
    rw [Real.sqrt_mul h0.le, show (1 / 2 : ℝ) ^ n = (r ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, sq, hr2],
      Real.sqrt_sq (by positivity)]
  have hkt : Tendsto k atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul h₀
    rwa [mul_zero] at this
  set D : ℕ → ℝ → F := fun n t => (k n)⁻¹ • (y (t + k n) - y t) with hD
  have hstep : ∀ t ∈ Ioo a ((a + b) / 2), ∀ n, dist (D n t) (D (n + 1) t) ≤ (|M| * √h₀) * r ^ n := fun t ht n => by
    have hkn := hk0 n
    have e1 : D n t - D (n + 1) t = (k n)⁻¹ • (y ((t + k n / 2) + k n / 2) + y ((t + k n / 2) - k n / 2) -
        (2 : ℝ) • y (t + k n / 2)) := by
      have e2 : (k n / 2)⁻¹ = (k n)⁻¹ * 2 := by field_simp
      have e3 : t + k n / 2 + k n / 2 = t + k n := by ring
      have e4 : t + k n / 2 - k n / 2 = t := by ring
      simp only [hD, hk1, e2, e3, e4, mul_smul, smul_sub, smul_add, two_smul]
      abel
    have h1 := hM (t + k n / 2) (k n / 2) (by linarith) (by linarith [ht.1]) (by
      have := hkle n; simp only [hh₀] at this; linarith [ht.2])
    have h2 : √(k n / 2) ≤ √(k n) := Real.sqrt_le_sqrt (by linarith)
    rw [dist_eq_norm, e1, norm_smul, norm_inv, Real.norm_of_nonneg hkn.le, inv_mul_le_iff₀ hkn]
    calc _ ≤ M * (k n / 2 * √(k n / 2)) := h1
      _ ≤ |M| * (k n * √(k n)) := by
        have := le_abs_self M
        have h3 : k n / 2 * √(k n / 2) ≤ k n * √(k n) := by gcongr; linarith
        have h4 : 0 ≤ k n / 2 * √(k n / 2) := by positivity
        nlinarith [abs_nonneg M, mul_le_mul_of_nonneg_left h3 (abs_nonneg M)]
      _ = _ := by rw [hks]; ring
  have hlim : ∀ t, ∃ L, t ∈ Ioo a ((a + b) / 2) → Tendsto (fun n => D n t) atTop (𝓝 L) := fun t => by
    by_cases ht : t ∈ Ioo a ((a + b) / 2)
    · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr1 (hstep t ht))
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose y' hy' using hlim
  have hunif : TendstoUniformlyOn D y' atTop (Ioo a ((a + b) / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun n => |M| * √h₀ * r ^ n / (1 - r)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (|M| * √h₀)).div_const (1 - r)
    filter_upwards [h1.eventually_lt_const hε] with n hn t ht
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto r _ hr1 (hstep t ht) (hy' t ht) n).trans_lt hn
  have hDc : ∀ n, Continuous (D n) := fun n => by simp only [hD]; fun_prop
  refine ⟨y', hunif.continuousOn (Frequently.of_forall fun n => (hDc n).continuousOn), fun t ht => ?_⟩
  -- the averages of `y`
  set Y : ℕ → ℝ → F := fun n t => (k n)⁻¹ • ((∫ s in (0 : ℝ)..(t + k n), y s) - ∫ s in (0 : ℝ)..t, y s) with hY
  have hYd : ∀ n t, HasDerivAt (Y n) (D n t) t := fun n t => by
    have h1 : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, y s) (y t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hy.intervalIntegrable _ _) hy.stronglyMeasurable.stronglyMeasurableAtFilter
        hy.continuousAt
    exact ((h1 (t + k n)).comp_add_const t (k n) |>.sub (h1 t)).const_smul _
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif (f := Y) (Eventually.of_forall fun n x _ => hYd n x) (fun x _ => ?_) ht
  have h1 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, y s) (y x) x :=
    intervalIntegral.integral_hasDerivAt_right (hy.intervalIntegrable _ _) hy.stronglyMeasurable.stronglyMeasurableAtFilter
      hy.continuousAt
  have h2 := h1.tendsto_slope_zero
  exact h2.comp (tendsto_nhdsWithin_iff.2 ⟨hkt, Eventually.of_forall fun n => (hk0 n).ne'⟩)

/-! ### § 2. The metric in the box of a chart -/

/-- The form `g` at the point `q` of the box, on the vectors of `ℝ × ℝⁿ`. -/
def boxForm (g : LorentzMetric I X) (z : X) (L : E ≃L[ℝ] ℝ × 𝔼 n) (ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n)) (q : ℝ × 𝔼 n) :
    (ℝ × 𝔼 n) →L[ℝ] (ℝ × 𝔼 n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (L.symm : (ℝ × 𝔼 n) →L[ℝ] E)).comp
    ((g.coordForm z (ψ.symm q)).comp (L.symm : (ℝ × 𝔼 n) →L[ℝ] E))

theorem boxForm_apply (z : X) (L : E ≃L[ℝ] ℝ × 𝔼 n) (ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n)) (q u v : ℝ × 𝔼 n) :
    g.boxForm z L ψ q u v = g.val (ψ.symm q) (ofE z (ψ.symm q) (L.symm u)) (ofE z (ψ.symm q) (L.symm v)) := rfl

theorem boxForm_comm (z : X) (L : E ≃L[ℝ] ℝ × 𝔼 n) (ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n)) (q u v : ℝ × 𝔼 n) :
    g.boxForm z L ψ q u v = g.boxForm z L ψ q v u := g.symm _ _ _

/-- Convexity on the slices `ṫ = cte` of a form that is not negative on the space vectors. -/
theorem slice_ineq {S : (ℝ × 𝔼 n) →L[ℝ] (ℝ × 𝔼 n) →L[ℝ] ℝ} (hs : ∀ u v, S u v = S v u)
    (h0 : ∀ y : 𝔼 n, 0 ≤ S (0, y) (0, y)) (u v : ℝ × 𝔼 n) :
    0 ≤ v.1 ^ 2 * S u u - 2 * (u.1 * v.1) * S u v + u.1 ^ 2 * S v v := by
  have h1 : v.1 • u - u.1 • v = (0, v.1 • u.2 - u.1 • v.2) := Prod.ext (by simp; ring) (by simp)
  have h2 := h0 (v.1 • u.2 - u.1 • v.2)
  rw [← h1] at h2
  have h3 : S (v.1 • u - u.1 • v) (v.1 • u - u.1 • v) =
      v.1 ^ 2 * S u u - 2 * (u.1 * v.1) * S u v + u.1 ^ 2 * S v v := by
    simp [hs v u]; ring
  rwa [h3] at h2

/-- The parallelogram law. -/
theorem parallelogram (S : (ℝ × 𝔼 n) →L[ℝ] (ℝ × 𝔼 n) →L[ℝ] ℝ) (a b : ℝ × 𝔼 n) :
    S (b - a) (b - a) + S (a + b) (a + b) = 2 * S a a + 2 * S b b := by
  simp only [map_sub, map_add, _root_.sub_apply, _root_.add_apply]; ring

/-- The contraction `(t, y) ↦ (t, (1 − l) y)` of the box. -/
def shrink (l : ℝ) : (ℝ × 𝔼 n) →L[ℝ] ℝ × 𝔼 n :=
  (ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).prod ((1 - l) • ContinuousLinearMap.snd ℝ ℝ (𝔼 n))

theorem shrink_apply (l : ℝ) (q : ℝ × 𝔼 n) : shrink l q = (q.1, (1 - l) • q.2) := rfl

theorem norm_shrink_le {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) (q : ℝ × 𝔼 n) : ‖shrink l q‖ ≤ ‖q‖ := by
  rw [shrink_apply, Prod.norm_def, Prod.norm_def, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hl.2.le)]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hl.1]))

theorem dist_shrink_le {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) (q : ℝ × 𝔼 n) : dist (shrink l q) q ≤ l * ‖q‖ := by
  have : shrink l q - q = (0, -(l • q.2)) := by
    rw [shrink_apply]; exact Prod.ext (by simp) (by simp [sub_smul])
  rw [dist_eq_norm, this, Prod.norm_def, norm_zero, norm_neg, norm_smul, Real.norm_of_nonneg hl.1.le]
  exact max_le (by have := hl.1; positivity) (mul_le_mul_of_nonneg_left (norm_snd_le q) hl.1.le)

/-- **The constants of a small box** of size `ρ`: `g` is Lipschitz, positive on the space vectors, negative on `∂_t`; `g′` is
bounded; the variation of `g` over the box is small against its value on `∂_t`. -/
structure IsSmallBox (g g' : LorentzMetric I X) (z : X) (L : E ≃L[ℝ] ℝ × 𝔼 n) (ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n))
    (C R ρ K c₀ c₁ M : ℝ) : Prop where
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ R
  K_pos : 0 < K
  c₀_pos : 0 < c₀
  c₁_pos : 0 < c₁
  M_pos : 0 < M
  small : K * ρ * (1 + C) ^ 2 ≤ c₁ / 4
  lip : ∀ q ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ, ∀ q' ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ, ∀ v,
    g.boxForm z L ψ q v v ≤ g.boxForm z L ψ q' v v + K * dist q q' * ‖v‖ ^ 2
  space : ∀ q ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ, ∀ y : 𝔼 n, c₀ * ‖y‖ ^ 2 ≤ g.boxForm z L ψ q (0, y) (0, y)
  time : ∀ q ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ, g.boxForm z L ψ q (1, 0) (1, 0) ≤ -c₁
  outer : ∀ q ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ, ∀ v, -(M * ‖v‖ ^ 2) ≤ g'.boxForm z L ψ q v v

/-! ### § 3. The causal curves in the box -/

namespace IsCapChart

variable {z : X} {L : E ≃L[ℝ] ℝ × 𝔼 n} {ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n)} {C R : ℝ}
  (hc : g.IsCapChart g' V z L ψ C R)
include hc

theorem mem_source_symm {q : ℝ × 𝔼 n} (hq : q ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R) : ψ.symm q ∈ (extChartAt I z).source :=
  hc.source_subset (ψ.map_target (hc.box hq))

/-- In the box, `g(v, v) ≤ 0` and `ṫ(v) > 0` say that `v` is in the closed future cone. -/
theorem inClosedCone_of_boxForm (h : g ≺ g') (hV : g.IsTimeOrientation V) {q : ℝ × 𝔼 n}
    (hq : q ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R) {v : ℝ × 𝔼 n} (hv : 0 < v.1) (hB : g.boxForm z L ψ q v v ≤ 0) :
    g.InClosedCone V z (ψ.symm q) (L.symm v) := by
  refine ⟨hB, ?_⟩
  by_contra hn
  push Not at hn
  have hv0 : v ≠ 0 := fun h0 => by rw [h0] at hv; exact hv.false
  have h1 : g.InClosedCone V z (ψ.symm q) (L.symm (-v)) := by
    refine ⟨?_, ?_⟩
    · have : g.boxForm z L ψ q (-v) (-v) ≤ 0 := by simpa using hB
      exact this
    · simp only [map_neg]; linarith
  have h2 := h.inCone hV (hc.mem_source_symm hq) (fun h0 => hv0 (by simpa using h0)) h1
  have h3 := (hc.outer_cone q hq (-v) (neg_ne_zero.2 hv0) ⟨le_of_lt h2.1, h2.2.le⟩).1
  simp only [Prod.fst_neg] at h3
  linarith

theorem inCone_of_boxForm (h : g ≺ g') (hV : g.IsTimeOrientation V) {q : ℝ × 𝔼 n}
    (hq : q ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R) {v : ℝ × 𝔼 n} (hv : 0 < v.1) (hB : g.boxForm z L ψ q v v < 0) :
    g.InCone V z (ψ.symm q) (L.symm v) :=
  ⟨hB, lt_of_le_of_ne (hc.inClosedCone_of_boxForm h hV hq hv hB.le).2
    ((hV.timelike _).val_ne_zero (IsTimelike.isCausal (g := g) hB))⟩

/-- A vector without time component is space-like. -/
theorem boxForm_space_pos (h : g ≺ g') (hV : g.IsTimeOrientation V) {q : ℝ × 𝔼 n}
    (hq : q ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R) {y : 𝔼 n} (hy : y ≠ 0) : 0 < g.boxForm z L ψ q (0, y) (0, y) := by
  by_contra hn
  push Not at hn
  have hv0 : ((0 : ℝ), y) ≠ 0 := fun h0 => hy (congrArg Prod.snd h0)
  have key : ∀ w : 𝔼 n, w ≠ 0 → g.InClosedCone V z (ψ.symm q) (L.symm ((0 : ℝ), w)) → False := fun w hw h1 => by
    have hw0 : ((0 : ℝ), w) ≠ 0 := fun h0 => hw (congrArg Prod.snd h0)
    have h2 := h.inCone hV (hc.mem_source_symm hq) (fun h0 => hw0 (by simpa using h0)) h1
    exact (hc.outer_cone q hq _ hw0 ⟨le_of_lt h2.1, h2.2.le⟩).1.false
  rcases le_total (g.val (ψ.symm q) (V (ψ.symm q)) (ofE z (ψ.symm q) (L.symm ((0 : ℝ), y)))) 0 with h1 | h1
  · exact key y hy ⟨hn, h1⟩
  · refine key (-y) (neg_ne_zero.2 hy) ?_
    have e : ((0 : ℝ), -y) = -((0 : ℝ), y) := by simp
    rw [e]
    refine ⟨?_, ?_⟩
    · have : g.boxForm z L ψ q (-((0 : ℝ), y)) (-((0 : ℝ), y)) ≤ 0 := by simp only [map_neg, _root_.neg_apply, neg_neg]; exact hn
      exact this
    · simp only [map_neg]; linarith

/-- The form is `C^∞` at the centre of the box. -/
theorem contDiffAt_boxForm [BoundarylessManifold I X] (m : LorentzMetric I X) : ContDiffAt ℝ ∞ (m.boxForm z L ψ) 0 := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × 𝔼 n) I ∞ (fun q => (extChartAt I z).symm (extChartAt I z z + L.symm q)) 0 := by
    have k1 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I z).symm (extChartAt I z z) :=
      (contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt (mem_interior_iff_mem_nhds.1
        ((I.isInteriorPoint_iff (x := z)).1 BoundarylessManifold.isInteriorPoint))
    refine ContMDiffAt.comp_of_eq (y := extChartAt I z z) k1 (ContDiff.contMDiff (by fun_prop)).contMDiffAt (by simp)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × 𝔼 n) I ∞ ψ.symm 0 := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_target.mem_nhds (hc.box (Metric.mem_closedBall_self hc.R_pos.le))] with q hq
    rw [← hc.extChartAt_symm hq, (extChartAt I z).left_inv (hc.source_subset (ψ.map_target hq))]
  have h3 : ContDiffAt ℝ ∞ (fun q => m.coordForm z (ψ.symm q)) 0 :=
    ((contMDiffAt_coordForm m z).comp_of_eq h2 hc.symm_zero).contDiffAt
  exact contDiffAt_const.clm_comp (h3.clm_comp contDiffAt_const)

/-- Every chart of § 2 of `GX/Lorentz/MetricCaps.lean` has a small box. -/
theorem exists_isSmallBox [BoundarylessManifold I X] (h : g ≺ g') (hV : g.IsTimeOrientation V) :
    ∃ ρ K c₀ c₁ M : ℝ, g.IsSmallBox g' z L ψ C R ρ K c₀ c₁ M := by
  have hR := hc.R_pos
  have hC := hc.C_pos
  have h0R : (0 : ℝ × 𝔼 n) ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R := Metric.mem_closedBall_self hR.le
  obtain ⟨K₀, t, ht, hK₀⟩ := ((hc.contDiffAt_boxForm g).of_le (m := 1) (by simp)).exists_lipschitzOnWith
  set K : ℝ := K₀ + 1 with hK
  have hKpos : 0 < K := by positivity
  -- the space vectors, at `0`
  obtain ⟨c, hc0, hcy⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y : 𝔼 n, c * ‖y‖ ^ 2 ≤ g.boxForm z L ψ 0 (0, y) (0, y) := by
    have hcont : Continuous fun y : 𝔼 n => g.boxForm z L ψ 0 ((0 : ℝ), y) ((0 : ℝ), y) :=
      ((g.boxForm z L ψ 0).continuous.comp (by fun_prop)).clm_apply (by fun_prop)
    have key : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Metric.sphere (0 : 𝔼 n) 1, c ≤ g.boxForm z L ψ 0 (0, y) (0, y) := by
      rcases (Metric.sphere (0 : 𝔼 n) 1).eq_empty_or_nonempty with h1 | h1
      · exact ⟨1, one_pos, fun y hy => by rw [h1] at hy; exact hy.elim⟩
      · obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : 𝔼 n) 1).exists_isMinOn h1 hcont.continuousOn
        exact ⟨_, hc.boxForm_space_pos h hV h0R (by rintro rfl; simp at hy₀), fun y hy => hmin hy⟩
    obtain ⟨c, hc0, hcs⟩ := key
    refine ⟨c, hc0, fun y => ?_⟩
    rcases eq_or_ne y 0 with rfl | hy
    · have : ((0 : ℝ), (0 : 𝔼 n)) = 0 := rfl
      simp [this]
    · have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
      have h1 := hcs (‖y‖⁻¹ • y) (by simp [norm_smul, hy'.ne'])
      have e : ((0 : ℝ), ‖y‖⁻¹ • y) = ‖y‖⁻¹ • ((0 : ℝ), y) := by simp
      rw [e] at h1
      simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h1
      have h2 : ‖y‖ ^ 2 * (‖y‖⁻¹ * (‖y‖⁻¹ * g.boxForm z L ψ 0 (0, y) (0, y))) = g.boxForm z L ψ 0 (0, y) (0, y) := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖y‖)]
  -- `∂_t`, at `0`
  have ht1 : g.boxForm z L ψ 0 (1, 0) (1, 0) < 0 := (hc.inner_cone 0 h0R (1, 0) one_pos (by simp)).1
  set c₁ : ℝ := -g.boxForm z L ψ 0 (1, 0) (1, 0) / 2 with hc₁
  have hc₁0 : 0 < c₁ := by simp only [hc₁]; linarith
  -- `g′`
  set M : ℝ := ‖g'.boxForm z L ψ 0‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  have hM1 : ∀ᶠ q in 𝓝 (0 : ℝ × 𝔼 n), ‖g'.boxForm z L ψ q‖ < M :=
    (hc.contDiffAt_boxForm g').continuousAt.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨ρ₀, hρ₀, hρt⟩ := Metric.mem_nhds_iff.1 (inter_mem ht hM1)
  set ρ : ℝ := min (min ρ₀ R) (min (c₁ / (4 * K * (1 + C) ^ 2)) (min (c / (2 * K)) (c₁ / K))) with hρ
  have hρ0 : 0 < ρ := by simp only [hρ, lt_min_iff]; exact ⟨⟨hρ₀, hR⟩, by positivity, by positivity, by positivity⟩
  have a1 : ρ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : ρ ≤ R := (min_le_left _ _).trans (min_le_right _ _)
  have a3 : ρ ≤ c₁ / (4 * K * (1 + C) ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have a4 : ρ ≤ c / (2 * K) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have a5 : ρ ≤ c₁ / K := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at a3 a4 a5
  have hlip : ∀ q ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ, ∀ q' ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ, ∀ v,
      g.boxForm z L ψ q v v ≤ g.boxForm z L ψ q' v v + K * dist q q' * ‖v‖ ^ 2 := fun q hq q' hq' v => by
    have h1 := hK₀.dist_le_mul q (hρt (Metric.ball_subset_ball a1 hq)).1 q' (hρt (Metric.ball_subset_ball a1 hq')).1
    rw [dist_eq_norm] at h1
    have h2 := (g.boxForm z L ψ q - g.boxForm z L ψ q').le_opNorm₂ v v
    have h3 : (g.boxForm z L ψ q - g.boxForm z L ψ q') v v = g.boxForm z L ψ q v v - g.boxForm z L ψ q' v v := rfl
    rw [h3, Real.norm_eq_abs] at h2
    have h4 := (le_abs_self _).trans h2
    have h5 : ‖g.boxForm z L ψ q - g.boxForm z L ψ q'‖ * ‖v‖ * ‖v‖ ≤ K * dist q q' * ‖v‖ ^ 2 := by
      rw [mul_assoc, ← sq]
      gcongr
      refine h1.trans ?_
      gcongr
      simp [hK]
    linarith
  have h00 : (0 : ℝ × 𝔼 n) ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ := Metric.mem_ball_self hρ0
  refine ⟨ρ, K, c / 2, c₁, M, hρ0, a2, hKpos, half_pos hc0, hc₁0, hM0, by nlinarith, hlip, fun q hq y => ?_, fun q hq => ?_,
    fun q hq v => ?_⟩
  · have h1 := hlip 0 h00 q hq (0, y)
    have h2 := hcy y
    have h3 : ‖((0 : ℝ), y)‖ = ‖y‖ := by simp [Prod.norm_def]
    rw [h3, dist_comm] at h1
    have h4 : K * dist q 0 ≤ c / 2 := by nlinarith [Metric.mem_ball.1 hq]
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖y‖)]
  · have h1 := hlip q hq 0 h00 (1, 0)
    have h3 : ‖((1 : ℝ), (0 : 𝔼 n))‖ = 1 := by simp [Prod.norm_def]
    rw [h3] at h1
    have h4 : K * dist q 0 ≤ c₁ := by nlinarith [Metric.mem_ball.1 hq]
    have h5 : g.boxForm z L ψ 0 (1, 0) (1, 0) = -(2 * c₁) := by simp only [hc₁]; ring
    linarith
  · have h1 := (g'.boxForm z L ψ q).le_opNorm₂ v v
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖g'.boxForm z L ψ q‖ < M := (hρt (Metric.ball_subset_ball a1 hq)).2
    have h3 := (abs_le.1 h1).1
    have h4 : ‖g'.boxForm z L ψ q‖ * ‖v‖ * ‖v‖ ≤ M * ‖v‖ ^ 2 := by
      rw [mul_assoc, ← sq]; gcongr
    linarith

/-- **The chord of a chain is in every constant cone that contains the velocities.** -/
theorem chord_form (hm : m ≺ g') (hVm : m.IsTimeOrientation V) {U : Set X} (hU : U ⊆ ψ.source ∩ ψ ⁻¹' Metric.closedBall 0 R)
    {x y : X} (h : m.Chron V U x y) {S : (ℝ × 𝔼 n) →L[ℝ] (ℝ × 𝔼 n) →L[ℝ] ℝ} (hs : ∀ u v, S u v = S v u)
    (h0 : ∀ y : 𝔼 n, 0 ≤ S (0, y) (0, y))
    (hS : ∀ q, ψ.symm q ∈ U → q ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R → ∀ v : ℝ × 𝔼 n, 0 < v.1 → ‖v.2‖ ≤ C * v.1 →
      m.boxForm z L ψ q v v < 0 → S v v < 0) : S (ψ y - ψ x) (ψ y - ψ x) ≤ 0 := by
  by_contra hn
  push Not at hn
  set b := ψ y - ψ x with hb
  have hb1 : 0 < b.1 := sub_pos.2 (hc.chord hm hVm hU h).1
  set Λ : (ℝ × 𝔼 n) →L[ℝ] ℝ := S b b • ContinuousLinearMap.fst ℝ ℝ (𝔼 n) - (2 * b.1) • S b with hΛ
  have hΛv : ∀ v, Λ v = S b b * v.1 - 2 * b.1 * S b v := fun v => rfl
  have h1 : Λ (ψ x) < Λ (ψ y) := by
    refine h.lt (f := fun x => Λ (ψ x)) (fun x hx => (hc.hasMFDerivAt_linear Λ (hU hx).1).mdifferentiableAt)
      fun x hx v hv hVv => ?_
    rw [dreal, (hc.hasMFDerivAt_linear Λ (hU hx).1).mfderiv]
    have k1 := hc.outer_vector hm hVm (hU hx).1 (hU hx).2 (IsTimelike.isCausal hv) hVv
    show 0 < Λ (L (toE z x v))
    set w := L (toE z x v) with hw
    have k2 : S w w < 0 := by
      refine hS (ψ x) (by rw [ψ.left_inv (hU hx).1]; exact hx) (hU hx).2 w k1.1 k1.2 ?_
      rw [boxForm_apply, ψ.left_inv (hU hx).1, hw, L.symm_apply_apply, ofE_toE (hc.source_subset (hU hx).1)]
      exact hv
    have k3 := slice_ineq hs h0 b w
    rw [hΛv]
    have k4 : 0 < w.1 * (S b b * w.1 - 2 * b.1 * S b w) := by nlinarith [mul_pos (mul_pos hb1 hb1) (neg_pos.2 k2)]
    exact (pos_iff_pos_of_mul_pos k4).1 k1.1
  have h2 : Λ b = Λ (ψ y) - Λ (ψ x) := by rw [hb, map_sub]
  rw [hΛv] at h2
  nlinarith [mul_pos hn hb1]

theorem norm_le_time {v : ℝ × 𝔼 n} (h1 : 0 < v.1) (h2 : ‖v.2‖ ≤ C * v.1) : ‖v‖ ≤ (1 + C) * v.1 := by
  have hC := hc.C_pos
  rw [Prod.norm_def, max_le_iff, Real.norm_of_nonneg h1.le]
  constructor <;> nlinarith [mul_pos hC h1]

theorem norm_sq_le_time {v : ℝ × 𝔼 n} (h1 : 0 < v.1) (h2 : ‖v.2‖ ≤ C * v.1) : ‖v‖ ^ 2 ≤ (1 + C) ^ 2 * v.1 ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc.norm_le_time h1 h2) 2

variable {ρ K c₀ c₁ M : ℝ}

/-- **The chord of a causal curve**: between two points of a causal curve that stays at distance `< δ` of `q₀`, the chord `b`
has `g_{q₀}(b, b) ≤ K (1 + C)² δ ṫ(b)²`. -/
theorem curve_form (hb : g.IsSmallBox g' z L ψ C R ρ K c₀ c₁ M) (h : g ≺ g') (hV : g.IsTimeOrientation V) {J : Set ℝ}
    {c : ℝ → X} (hcc : g.IsCausalCurveOn V J c) {q₀ : ℝ × 𝔼 n} (hq₀ : q₀ ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ) {δ s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t)
    (hm : ∀ r ∈ Icc s t, c r ∈ ψ.source ∧ ψ (c r) ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ ∧ dist (ψ (c r)) q₀ < δ) :
    c s = c t ∨ (0 < (ψ (c t) - ψ (c s)).1 ∧ ‖(ψ (c t) - ψ (c s)).2‖ ≤ C * (ψ (c t) - ψ (c s)).1 ∧
      g.boxForm z L ψ q₀ (ψ (c t) - ψ (c s)) (ψ (c t) - ψ (c s)) ≤ K * δ * (1 + C) ^ 2 * (ψ (c t) - ψ (c s)).1 ^ 2) := by
  by_cases heq : c s = c t
  · exact .inl heq
  refine .inr ?_
  have hKp := hb.K_pos
  have hMp := hb.M_pos
  have hC := hc.C_pos
  set U := ψ.source ∩ ψ ⁻¹' (Metric.ball 0 ρ ∩ Metric.ball q₀ δ) with hU
  have hUo : IsOpen U := ψ.isOpen_inter_preimage (Metric.isOpen_ball.inter Metric.isOpen_ball)
  have hUR : U ⊆ ψ.source ∩ ψ ⁻¹' Metric.closedBall 0 R := fun x hx =>
    ⟨hx.1, Metric.closedBall_subset_closedBall hb.ρ_le (Metric.ball_subset_closedBall hx.2.1)⟩
  have hδ : 0 < δ := dist_nonneg.trans_lt (hm s ⟨le_rfl, hst⟩).2.2
  set b := ψ (c t) - ψ (c s) with hbd
  have key : ∀ a : ℝ, 0 < a → a ≤ 1 / 2 → 0 < b.1 ∧ ‖b.2‖ ≤ C * b.1 ∧
      g.boxForm z L ψ q₀ b b ≤ (K * δ * (1 + C) ^ 2 + 2 * a * M * (1 + C) ^ 2) * b.1 ^ 2 := fun a ha0 ha1 => by
    have ha : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, by linarith⟩
    have hmg := mix_dominates_right h ha (by linarith : a < 1)
    have hVm := mix_isTimeOrientation h hV ha
    have hch := (hcc.eq_or_chron (dominates_mix h ha ha0) hUo hs ht hst fun r hr =>
      ⟨(hm r hr).1, (hm r hr).2.1, (hm r hr).2.2⟩).resolve_left heq
    have h1 := hc.chord hmg hVm hUR hch
    refine ⟨sub_pos.2 h1.1, h1.2, ?_⟩
    set κ := K * δ * (1 + C) ^ 2 + 2 * a * M * (1 + C) ^ 2 with hκ
    have h2 := hc.chord_form hmg hVm hUR hch (S := g.boxForm z L ψ q₀ - κ •
      (ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).smulRight (ContinuousLinearMap.fst ℝ ℝ (𝔼 n)))
      (fun u v => by
        show g.boxForm z L ψ q₀ u v - κ * (u.1 * v.1) = g.boxForm z L ψ q₀ v u - κ * (v.1 * u.1)
        rw [boxForm_comm, mul_comm u.1])
      (fun y => by
        show 0 ≤ g.boxForm z L ψ q₀ (0, y) (0, y) - κ * ((0 : ℝ) * 0)
        have := hb.space q₀ hq₀ y
        have := mul_nonneg hb.c₀_pos.le (sq_nonneg ‖y‖)
        linarith)
      fun q hq hqR v hv1 hv2 hvm => by
        show g.boxForm z L ψ q₀ v v - κ * (v.1 * v.1) < 0
        have k0 : ψ (ψ.symm q) = q := ψ.right_inv (hc.box hqR)
        have k1 : q ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ := by have := hq.2.1; rwa [k0] at this
        have k2 : dist q q₀ < δ := by have := hq.2.2; rwa [k0] at this
        have k3 : (1 - a) * g.boxForm z L ψ q v v + a * g'.boxForm z L ψ q v v < 0 := hvm
        have k4 := hb.outer q k1 v
        have k5 := hb.lip q₀ hq₀ q k1 v
        have k6 := hc.norm_sq_le_time hv1 hv2
        rw [dist_comm] at k5
        have k7 : K * dist q q₀ * ‖v‖ ^ 2 ≤ K * δ * ((1 + C) ^ 2 * v.1 ^ 2) := by gcongr
        have k8 : M * ‖v‖ ^ 2 ≤ M * ((1 + C) ^ 2 * v.1 ^ 2) := by gcongr
        have k9 : (1 - a) * g.boxForm z L ψ q v v < a * (M * ((1 + C) ^ 2 * v.1 ^ 2)) := by nlinarith
        have k10 : g.boxForm z L ψ q v v < 2 * a * M * (1 + C) ^ 2 * v.1 ^ 2 := by
          rcases le_or_gt (g.boxForm z L ψ q v v) 0 with h0 | h0
          · exact h0.trans_lt (by positivity)
          · nlinarith
        rw [hκ]; nlinarith
    have h3 : g.boxForm z L ψ q₀ b b - κ * (b.1 * b.1) ≤ 0 := h2
    nlinarith
  obtain ⟨h1, h2, -⟩ := key (1 / 2) (by norm_num) le_rfl
  refine ⟨h1, h2, le_of_forall_pos_le_add fun ε hε => ?_⟩
  have h3 : 0 < 2 * M * (1 + C) ^ 2 * b.1 ^ 2 := by positivity
  obtain ⟨-, -, h4⟩ := key (min (1 / 2) (ε / (2 * M * (1 + C) ^ 2 * b.1 ^ 2))) (lt_min (by norm_num) (by positivity))
    (min_le_left _ _)
  have h5 := min_le_right (1 / 2) (ε / (2 * M * (1 + C) ^ 2 * b.1 ^ 2))
  rw [le_div_iff₀ h3] at h5
  nlinarith

/-- Contracted, a causal curve is locally chronological for `g` itself. -/
theorem chron_shrink [BoundarylessManifold I X] (hb : g.IsSmallBox g' z L ψ C R ρ K c₀ c₁ M) (h : g ≺ g')
    (hV : g.IsTimeOrientation V) {J : Set ℝ}
    {c : ℝ → X} (hcc : g.IsCausalCurveOn V J c) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) {s₀ : ℝ} (hs₀ : s₀ ∈ J)
    (h0 : c s₀ ∈ ψ.source) (h0' : ψ (c s₀) ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ) :
    ∃ N ∈ 𝓝 s₀, ∀ s ∈ J ∩ N, ∀ t ∈ J ∩ N, s < t → c s = c t ∨
      g.Chron V univ (ψ.symm (shrink l (ψ (c s)))) (ψ.symm (shrink l (ψ (c t)))) := by
  have hKp := hb.K_pos
  have hC := hc.C_pos
  have hc1 := hb.c₁_pos
  have hρ := hb.ρ_pos
  have hl0 := hl.1
  set q₀ := ψ (c s₀) with hq₀
  set δ := l * c₁ / (8 * K * (1 + C) ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδe : 2 * (K * δ * (1 + C) ^ 2) = l * c₁ / 4 := by rw [hδ]; field_simp; ring
  set U := ψ.source ∩ ψ ⁻¹' (Metric.ball 0 ρ ∩ Metric.ball q₀ δ) with hU
  have hUo : IsOpen U := ψ.isOpen_inter_preimage (Metric.isOpen_ball.inter Metric.isOpen_ball)
  obtain ⟨ε, hε, hN⟩ := Metric.mem_nhdsWithin_iff.1
    (hcc.continuousOn s₀ hs₀ (hUo.mem_nhds ⟨h0, h0', Metric.mem_ball_self hδ0⟩))
  refine ⟨_, Metric.ball_mem_nhds s₀ hε, fun s hs t ht hst => ?_⟩
  have hmaps : ∀ r ∈ Icc s t, c r ∈ U := fun r hr =>
    hN ⟨(convex_ball s₀ ε).ordConnected.out hs.2 ht.2 hr, hcc.ordConnected.out hs.1 ht.1 hr⟩
  rcases hc.curve_form hb h hV hcc h0' hs.1 ht.1 hst.le (fun r hr => ⟨(hmaps r hr).1, (hmaps r hr).2.1, (hmaps r hr).2.2⟩)
    with h1 | ⟨h1, h2, h3⟩
  · exact .inl h1
  refine .inr ?_
  set b := ψ (c t) - ψ (c s) with hbd
  have hBb : shrink l b = (1 - l) • b + (l * b.1) • ((1 : ℝ), (0 : 𝔼 n)) := by
    rw [shrink_apply]; exact Prod.ext (by simp; ring) (by simp)
  -- the form at `q₀`
  have k1 : g.boxForm z L ψ q₀ (shrink l b) (shrink l b) ≤ (1 - l) * g.boxForm z L ψ q₀ b b - l * c₁ * b.1 ^ 2 := by
    have e1 := slice_ineq (S := g.boxForm z L ψ q₀) (g.boxForm_comm z L ψ q₀) (fun y =>
      (mul_nonneg hb.c₀_pos.le (sq_nonneg ‖y‖)).trans (hb.space q₀ h0' y)) b (1, 0)
    have e2 := hb.time q₀ h0'
    have e3 : g.boxForm z L ψ q₀ (shrink l b) (shrink l b) = (1 - l) ^ 2 * g.boxForm z L ψ q₀ b b +
        2 * ((1 - l) * (l * b.1)) * g.boxForm z L ψ q₀ b (1, 0) + (l * b.1) ^ 2 * g.boxForm z L ψ q₀ (1, 0) (1, 0) := by
      rw [hBb]
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [g.boxForm_comm z L ψ q₀ (1, 0) b]; ring
    rw [e3]
    simp only [one_pow, one_mul, mul_one] at e1
    have e4 : 0 ≤ (1 - l) * l := mul_nonneg (sub_nonneg.2 hl.2.le) hl0.le
    nlinarith [mul_nonneg e4 e1, mul_nonneg (mul_nonneg hl0.le (sq_nonneg b.1)) (sub_nonneg.2 e2)]
  have hin : ∀ r ∈ Icc s t, shrink l (ψ (c r)) ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ ∩ Metric.ball q₀ (δ + l * ρ) := fun r hr => by
    obtain ⟨-, e1, e2⟩ := hmaps r hr
    rw [mem_ball_zero_iff] at e1 h0'
    refine ⟨mem_ball_zero_iff.2 ((norm_shrink_le hl _).trans_lt e1), ?_⟩
    have e3 : dist (shrink l (ψ (c r))) (shrink l q₀) < δ := by
      rw [dist_eq_norm, ← map_sub]
      refine (norm_shrink_le hl _).trans_lt ?_
      rw [← dist_eq_norm]; exact e2
    have e4 := dist_shrink_le hl q₀
    have e5 := dist_triangle (shrink l (ψ (c r))) (shrink l q₀) q₀
    rw [Metric.mem_ball]
    nlinarith [mul_lt_mul_of_pos_left h0' hl0]
  have hbox : Metric.ball (0 : ℝ × 𝔼 n) ρ ⊆ Metric.closedBall 0 R :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hb.ρ_le)
  refine (hc.chron_segment (O := Metric.closedBall 0 R) hc.box fun p hp => ?_).mono (subset_univ _)
  have hp' := ((convex_ball (0 : ℝ × 𝔼 n) ρ).inter (convex_ball q₀ (δ + l * ρ))).segment_subset
    (hin s ⟨le_rfl, hst.le⟩) (hin t ⟨hst.le, le_rfl⟩) hp
  refine ⟨hbox hp'.1, hc.inCone_of_boxForm h hV (hbox hp'.1) ?_ ?_⟩
  · rw [← map_sub]; exact h1
  · rw [← map_sub]
    have e1 := hb.lip p hp'.1 q₀ h0' (shrink l b)
    have e2 : ‖shrink l b‖ ^ 2 ≤ (1 + C) ^ 2 * b.1 ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_shrink_le hl b) 2).trans (hc.norm_sq_le_time h1 h2)
    have e3 : K * dist p q₀ * ‖shrink l b‖ ^ 2 ≤ K * (δ + l * ρ) * ((1 + C) ^ 2 * b.1 ^ 2) := by
      have := (Metric.mem_ball.1 hp'.2).le
      gcongr
    have e4 : (1 - l) * g.boxForm z L ψ q₀ b b ≤ K * δ * (1 + C) ^ 2 * b.1 ^ 2 := by
      have a1 : 0 ≤ K * δ * (1 + C) ^ 2 * b.1 ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hl.2.le), mul_nonneg hl0.le a1]
    have e5 : K * (δ + l * ρ) * ((1 + C) ^ 2 * b.1 ^ 2) =
        K * δ * (1 + C) ^ 2 * b.1 ^ 2 + l * (K * ρ * (1 + C) ^ 2) * b.1 ^ 2 := by ring
    have hb2 : 0 < b.1 ^ 2 := by positivity
    have e6 : l * (K * ρ * (1 + C) ^ 2) * b.1 ^ 2 ≤ l * (c₁ / 4) * b.1 ^ 2 := by
      have := hb.small
      gcongr
    have e7 : 2 * (K * δ * (1 + C) ^ 2) * b.1 ^ 2 = l * c₁ / 4 * b.1 ^ 2 := by rw [hδe]
    have e8 : 0 < l * c₁ * b.1 ^ 2 := by positivity
    nlinarith

/-- **A continuous function that increases along the `C¹` arcs does not decrease along a causal curve of the box.** -/
theorem le_of_curve [BoundarylessManifold I X] (hb : g.IsSmallBox g' z L ψ C R ρ K c₀ c₁ M) (h : g ≺ g')
    (hV : g.IsTimeOrientation V) {T : X → ℝ} (hT : Continuous T) (hTc : ∀ x y, g.Chron V univ x y → T x < T y)
    {J : Set ℝ} {c : ℝ → X} (hcc : g.IsCausalCurveOn V J c) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t)
    (hm : ∀ r ∈ Icc s t, c r ∈ ψ.source ∧ ψ (c r) ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ) : T (c s) ≤ T (c t) := by
  have hJ : Icc s t ⊆ J := hcc.ordConnected.out hs ht
  have key : ∀ l ∈ Ioo (0 : ℝ) 1, T (ψ.symm (shrink l (ψ (c s)))) ≤ T (ψ.symm (shrink l (ψ (c t)))) := fun l hl => by
    rcases eq_or_rel_of_locally (R := fun x y => g.Chron V univ (ψ.symm (shrink l (ψ x))) (ψ.symm (shrink l (ψ y))))
      (fun h1 h2 => h1.trans h2) hst (fun s₀ h0 => by
        obtain ⟨N, hN, hN'⟩ := hc.chron_shrink hb h hV hcc hl (hJ h0) (hm s₀ h0).1 (hm s₀ h0).2
        exact ⟨N, hN, fun a ha b hb => hN' a ⟨hJ ha.1, ha.2⟩ b ⟨hJ hb.1, hb.2⟩⟩) with h1 | h1
    · rw [h1]
    · exact (hTc _ _ h1).le
  have hlim : ∀ r ∈ Icc s t, Tendsto (fun l : ℝ => T (ψ.symm (shrink l (ψ (c r))))) (𝓝[>] 0) (𝓝 (T (c r))) := fun r hr => by
    have h1 : Tendsto (fun l : ℝ => shrink l (ψ (c r))) (𝓝 0) (𝓝 (ψ (c r))) := by
      have : Continuous fun l : ℝ => shrink l (ψ (c r)) := by simp only [shrink_apply]; fun_prop
      have h2 := this.tendsto 0
      rwa [shrink_apply, sub_zero, one_smul] at h2
    have h2 := (ψ.continuousAt_symm (ψ.map_source (hm r hr).1)).tendsto.comp h1
    rw [ψ.left_inv (hm r hr).1] at h2
    exact ((hT.tendsto _).comp h2).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto (hlim s ⟨le_rfl, hst⟩) (hlim t ⟨hst, le_rfl⟩)
    (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) key)

/-- A `C¹` curve of the box with velocities in the closed future cones is a future causal arc. -/
theorem isCausalArc_box [BoundarylessManifold I X] (hV : g.IsTimeOrientation V) {e e' : ℝ → ℝ × 𝔼 n}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt e (e' s) s) (hc' : ContinuousOn e' (Icc 0 1))
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, e s ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, e' s ≠ 0 ∧ g.InClosedCone V z (ψ.symm (e s)) (L.symm (e' s))) :
    g.IsCausalArc V univ (fun s => ψ.symm (e s)) (ψ.symm (e 0)) (ψ.symm (e 1)) := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  set φ := extChartAt I z with hφ
  set γ : ℝ → E := fun s => φ z + L.symm (e s) with hγ
  have hsrc : ∀ s ∈ Icc (0 : ℝ) 1, ψ.symm (e s) ∈ φ.source := fun s hs => hc.mem_source_symm (hR s hs)
  have hγe : ∀ s ∈ Icc (0 : ℝ) 1, φ (ψ.symm (e s)) = γ s := fun s hs => hc.extChartAt_symm (hc.box (hR s hs))
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, ψ.symm (e s) = φ.symm (γ s) := fun s hs => by
    rw [← hγe s hs, φ.left_inv (hsrc s hs)]
  have ht : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ φ.target := fun s hs => by rw [← hγe s hs]; exact φ.map_source (hsrc s hs)
  have hγd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ (L.symm (e' s)) s := fun s hs =>
    ((L.symm : (ℝ × 𝔼 n) →L[ℝ] E).hasFDerivAt.comp_hasDerivAt s (hd s hs)).const_add (φ z)
  have hγ1 : ContDiffOn ℝ 1 γ (Icc 0 1) := by
    refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc one_pos)).2
      ⟨fun s hs => (hγd s hs).differentiableAt.differentiableWithinAt, ?_⟩
    refine ContinuousOn.congr (L.symm.continuous.comp_continuousOn hc') fun s hs => ?_
    exact (hγd s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos s hs)
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun s => φ.symm (γ s)) (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm (n := 1) z).comp hγ1.contMDiffOn ht
  have hvel : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (fun s => ψ.symm (e s)) (Icc 0 1) s (1 : ℝ) =
      ofE z (ψ.symm (e s)) (L.symm (e' s)) := fun s h => by
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) s
        (ContinuousLinearMap.toSpanSingleton ℝ (L.symm (e' s))) :=
      (hγd s h).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
    have h2 := (mdifferentiableWithinAt_extChartAt_symm (I := I) (x := z) (ht s h)).hasMFDerivWithinAt
    have h3 := ((h2.comp s h1 fun r hr => extChartAt_target_subset_range z (ht r hr)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun r hr => heq r hr) (heq s h)).mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc one_pos s h))
    have h4 := congrArg (fun L => L (1 : ℝ)) h3
    refine h4.trans ?_
    have hx : ψ.symm (e s) ∈ (chartAt H z).source := by rw [← extChartAt_source I z]; exact hsrc s h
    rw [ofE, TangentBundle.symmL_trivializationAt hx]
    show mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) (γ s) ((1 : ℝ) • (L.symm (e' s))) = _
    rw [one_smul, ← hγe s h]
    rfl
  have hcau : ∀ s ∈ Icc (0 : ℝ) 1, g.IsCausal (ofE z (ψ.symm (e s)) (L.symm (e' s))) := fun s hs =>
    ⟨ofE_ne_zero (hsrc s hs) fun h0 => (hv s hs).1 (by simpa using h0), (hv s hs).2.1⟩
  refine ⟨hsm.congr heq, rfl, rfl, mapsTo_univ _ _, fun s hs => ?_, fun s hs => ?_⟩
  · rw [hvel s hs]; exact hcau s hs
  · rw [hvel s hs]; exact lt_of_le_of_ne (hv s hs).2.2 ((hV.timelike _).val_ne_zero (hcau s hs))

/-- **A function that increases along the `C¹` arcs is not constant on a causal curve of the box that is not a point.** The proof:
if it were, no point of the curve would be `≪` another, and such a curve contains a `C¹` causal arc. -/
theorem curve_const_false [BoundarylessManifold I X] (hb : g.IsSmallBox g' z L ψ C R ρ K c₀ c₁ M) (h : g ≺ g')
    (hV : g.IsTimeOrientation V) {T : X → ℝ}
    (hTa : ∀ (c : ℝ → X) (x y : X), g.IsCausalArc V univ c x y → T x < T y) (hTc : ∀ x y, g.Chron V univ x y → T x < T y)
    {J : Set ℝ} {c : ℝ → X} (hcc : g.IsCausalCurveOn V J c) {a b : ℝ} (ha : a ∈ J) (hbJ : b ∈ J) (hab : a ≤ b)
    (hm : ∀ r ∈ Icc a b, c r ∈ ψ.source ∧ ψ (c r) ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ) (hne : c a ≠ c b)
    (hconst : ∀ r ∈ Icc a b, T (c r) = T (c a)) : False := by
  have hKp := hb.K_pos
  have hC := hc.C_pos
  have hc0 := hb.c₀_pos
  have hρ := hb.ρ_pos
  have hJ : Icc a b ⊆ J := hcc.ordConnected.out ha hbJ
  have hbox : Metric.ball (0 : ℝ × 𝔼 n) ρ ⊆ Metric.closedBall 0 R :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hb.ρ_le)
  -- the chords
  have hch : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → c s = c t ∨
      (0 < (ψ (c t) - ψ (c s)).1 ∧ ‖(ψ (c t) - ψ (c s)).2‖ ≤ C * (ψ (c t) - ψ (c s)).1) := fun s hs t ht hst =>
    (hc.curve_form hb h hV hcc (q₀ := 0) (δ := ρ) (Metric.mem_ball_self hρ) (hJ hs) (hJ ht) hst fun r hr =>
      ⟨(hm r (ordConnected_Icc.out hs ht hr)).1, (hm r (ordConnected_Icc.out hs ht hr)).2,
        (hm r (ordConnected_Icc.out hs ht hr)).2⟩).imp id fun h => ⟨h.1, h.2.1⟩
  -- the time along the curve
  set τ : ℝ → ℝ := fun s => (ψ (c s)).1 with hτ
  have hτm : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → τ s ≤ τ t := fun s hs t ht hst => by
    rcases hch s hs t ht hst with h1 | h1
    · simp only [hτ, h1]; exact le_rfl
    · exact (sub_pos.1 h1.1).le
  have hτc : ContinuousOn τ (Icc a b) := continuous_fst.comp_continuousOn
    (ψ.continuousOn.comp (hcc.continuousOn.mono hJ) fun s hs => (hm s hs).1)
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hαβ : τ a < τ b := sub_pos.1 ((hch a haI b hbI hab).resolve_left hne).1
  set α := τ a with hα
  set β := τ b with hβ
  have hivt : ∀ t ∈ Icc α β, ∃ s ∈ Icc a b, τ s = t := fun t ht => intermediate_value_Icc hab hτc ht
  choose! σ hσ hσ' using hivt
  have hσm : ∀ t ∈ Icc α β, ∀ t' ∈ Icc α β, t < t' → σ t < σ t' := fun t ht t' ht' htt => by
    by_contra hn
    have := hτm _ (hσ t' ht') _ (hσ t ht) (not_lt.1 hn)
    rw [hσ' t ht, hσ' t' ht'] at this
    linarith
  set γ : ℝ → ℝ × 𝔼 n := fun t => ψ (c (σ t)) with hγ
  have hγ1 : ∀ t ∈ Icc α β, (γ t).1 = t := fun t ht => hσ' t ht
  have hγρ : ∀ t ∈ Icc α β, γ t ∈ Metric.ball (0 : ℝ × 𝔼 n) ρ := fun t ht => (hm _ (hσ t ht)).2
  have hγT : ∀ t ∈ Icc α β, T (ψ.symm (γ t)) = T (c a) := fun t ht => by
    rw [hγ]; simp only
    rw [ψ.left_inv (hm _ (hσ t ht)).1]; exact hconst _ (hσ t ht)
  -- the distances along the curve
  have hdist : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → dist (ψ (c s)) (ψ (c t)) ≤ (1 + C) * (τ t - τ s) := fun s hs t ht hst => by
    rcases hch s hs t ht hst with h1 | h1
    · simp [hτ, h1]
    · rw [dist_comm, dist_eq_norm]; exact hc.norm_le_time h1.1 h1.2
  have hγd : ∀ t ∈ Icc α β, ∀ t' ∈ Icc α β, t ≤ t' → dist (γ t) (γ t') ≤ (1 + C) * (t' - t) := fun t ht t' ht' htt => by
    rcases htt.eq_or_lt with rfl | hlt
    · simp
    · have := hdist _ (hσ t ht) _ (hσ t' ht') (hσm t ht t' ht' hlt).le
      rwa [hσ' t ht, hσ' t' ht'] at this
  have hγs : ∀ t ∈ Icc α β, ∀ t' ∈ Icc α β, (γ t' - γ t).1 = t' - t := fun t ht t' ht' => by
    rw [Prod.fst_sub, hγ1 t ht, hγ1 t' ht']
  have hγC : ∀ t ∈ Icc α β, ∀ t' ∈ Icc α β, t < t' → ‖(γ t' - γ t).2‖ ≤ C * (t' - t) := fun t ht t' ht' htt => by
    rcases hch _ (hσ t ht) _ (hσ t' ht') (hσm t ht t' ht' htt).le with h1 | h1
    · have h2 := hγs t ht t' ht'
      simp only [hγ, h1, sub_self, Prod.fst_zero] at h2
      linarith
    · have h2 := hγs t ht t' ht'
      rw [← h2]; exact h1.2
  -- the upper bound
  have hup : ∀ t ∈ Icc α β, ∀ t' ∈ Icc α β, t < t' → ∀ m₀, m₀ = t ∨ m₀ = t' →
      g.boxForm z L ψ (γ m₀) (γ t' - γ t) (γ t' - γ t) ≤ 2 * K * (1 + C) ^ 3 * (t' - t) ^ 3 := fun t ht t' ht' htt m₀ hm₀ => by
    have hpos : 0 < t' - t := sub_pos.2 htt
    have hmI : m₀ ∈ Icc α β := by rcases hm₀ with rfl | rfl <;> assumption
    have hlt := hσm t ht t' ht' htt
    rcases hc.curve_form hb h hV hcc (q₀ := γ m₀) (δ := 2 * ((1 + C) * (t' - t))) (hγρ m₀ hmI) (hJ (hσ t ht)) (hJ (hσ t' ht'))
      hlt.le (fun r hr => by
        have hr' : r ∈ Icc a b := ordConnected_Icc.out (hσ t ht) (hσ t' ht') hr
        refine ⟨(hm r hr').1, (hm r hr').2, ?_⟩
        have e1 := hτm _ (hσ t ht) r hr' hr.1
        have e2 := hτm r hr' _ (hσ t' ht') hr.2
        rw [hσ' t ht] at e1
        rw [hσ' t' ht'] at e2
        have e3 : 0 < (1 + C) * (t' - t) := by positivity
        rcases hm₀ with rfl | rfl
        · have e4 := hdist _ (hσ _ ht) r hr' hr.1
          rw [hσ' _ ht] at e4
          rw [dist_comm]
          have : (1 + C) * (τ r - m₀) ≤ (1 + C) * (t' - m₀) := by gcongr
          exact (e4.trans this).trans_lt (by linarith)
        · have e4 := hdist r hr' _ (hσ _ ht') hr.2
          rw [hσ' _ ht'] at e4
          have : (1 + C) * (m₀ - τ r) ≤ (1 + C) * (m₀ - t) := by gcongr
          exact (e4.trans this).trans_lt (by linarith)) with h1 | ⟨-, -, h1⟩
    · have h2 := hγs t ht t' ht'
      simp only [hγ, h1, sub_self, Prod.fst_zero] at h2
      linarith
    · have h2 := hγs t ht t' ht'
      change _ ≤ K * (2 * ((1 + C) * (t' - t))) * (1 + C) ^ 2 * (γ t' - γ t).1 ^ 2 at h1
      rw [h2] at h1
      refine h1.trans (le_of_eq (by ring))
  -- the lower bound: no point is `≪` another
  have hlow : ∀ t ∈ Icc α β, ∀ t' ∈ Icc α β, t < t' → ∀ m₀ ∈ Icc t t',
      -(2 * K * (1 + C) ^ 3 * (t' - t) ^ 3) ≤ g.boxForm z L ψ (γ m₀) (γ t' - γ t) (γ t' - γ t) := fun t ht t' ht' htt m₀ hm₀ => by
    by_contra hn
    push Not at hn
    have hpos : 0 < t' - t := sub_pos.2 htt
    have hmI : m₀ ∈ Icc α β := ordConnected_Icc.out ht ht' hm₀
    have e0 := hγs t ht t' ht'
    have e3 : 0 < (1 + C) * (t' - t) := by positivity
    have hball : ∀ t₁ ∈ Icc t t', γ t₁ ∈ Metric.ball (γ m₀) (2 * ((1 + C) * (t' - t))) := fun t₁ ht₁ => by
      have hI : t₁ ∈ Icc α β := ordConnected_Icc.out ht ht' ht₁
      rw [Metric.mem_ball]
      rcases le_total t₁ m₀ with hle | hle
      · have e4 : (1 + C) * (m₀ - t₁) ≤ (1 + C) * (t' - t) := by gcongr; exacts [hm₀.2, ht₁.1]
        exact ((hγd _ hI _ hmI hle).trans e4).trans_lt (by linarith)
      · have e4 : (1 + C) * (t₁ - m₀) ≤ (1 + C) * (t' - t) := by gcongr; exacts [ht₁.2, hm₀.1]
        rw [dist_comm]
        exact ((hγd _ hmI _ hI hle).trans e4).trans_lt (by linarith)
    have hchr : g.Chron V univ (ψ.symm (γ t)) (ψ.symm (γ t')) := by
      refine (hc.chron_segment (O := Metric.closedBall 0 R) hc.box fun p hp => ?_).mono (subset_univ _)
      have hp' := ((convex_ball (0 : ℝ × 𝔼 n) ρ).inter (convex_ball (γ m₀) (2 * ((1 + C) * (t' - t))))).segment_subset
        ⟨hγρ t ht, hball t ⟨le_rfl, htt.le⟩⟩ ⟨hγρ t' ht', hball t' ⟨htt.le, le_rfl⟩⟩ hp
      refine ⟨hbox hp'.1, hc.inCone_of_boxForm h hV (hbox hp'.1) (by rw [e0]; exact hpos) ?_⟩
      have k1 := hb.lip p hp'.1 (γ m₀) (hγρ m₀ hmI) (γ t' - γ t)
      have k2 := hc.norm_sq_le_time (v := γ t' - γ t) (by rw [e0]; exact hpos) (by rw [e0]; exact hγC t ht t' ht' htt)
      rw [e0] at k2
      have k3 : K * dist p (γ m₀) * ‖γ t' - γ t‖ ^ 2 ≤ K * (2 * ((1 + C) * (t' - t))) * ((1 + C) ^ 2 * (t' - t) ^ 2) := by
        have := (Metric.mem_ball.1 hp'.2).le
        gcongr
      have k4 : K * (2 * ((1 + C) * (t' - t))) * ((1 + C) ^ 2 * (t' - t) ^ 2) = 2 * K * (1 + C) ^ 3 * (t' - t) ^ 3 := by ring
      linarith
    have := hTc _ _ hchr
    rw [hγT t ht, hγT t' ht'] at this
    exact this.false
  -- the second differences
  set A := 24 * K * (1 + C) ^ 3 / c₀ with hA
  have hA0 : 0 ≤ A := by positivity
  set y : ℝ → 𝔼 n := fun t => (γ (projIcc α β hαβ.le t)).2 with hy
  have hyI : ∀ t ∈ Icc α β, y t = (γ t).2 := fun t ht => by simp only [hy, projIcc_of_mem hαβ.le ht]
  have hγy : ∀ t ∈ Icc α β, γ t = (t, y t) := fun t ht => Prod.ext (hγ1 t ht) (hyI t ht).symm
  have hγc : ContinuousOn γ (Icc α β) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨1 + C, by positivity⟩) fun t ht t' ht' => ?_).continuousOn
    show _ ≤ (1 + C) * dist t t'
    rcases le_total t t' with hle | hle
    · rw [dist_comm t t', Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle)]; exact hγd t ht t' ht' hle
    · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle)]; exact hγd t' ht' t ht hle
  have hyc : Continuous y := continuous_snd.comp
    (hγc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc α β hαβ.le t).2)
  have hdiff : ∀ t k : ℝ, 0 < k → α ≤ t - k → t + k ≤ β → ‖y (t + k) + y (t - k) - (2 : ℝ) • y t‖ ≤ √A * (k * √k) :=
    fun t k hk h1 h2 => by
    have i1 : t - k ∈ Icc α β := ⟨h1, by linarith⟩
    have i2 : t ∈ Icc α β := ⟨by linarith, by linarith⟩
    have i3 : t + k ∈ Icc α β := ⟨by linarith, h2⟩
    have u1 := hup _ i1 _ i2 (by linarith) t (.inr rfl)
    have u2 := hup _ i2 _ i3 (by linarith) t (.inl rfl)
    have u3 := hlow _ i1 _ i3 (by linarith) t ⟨by linarith, by linarith⟩
    have u4 := parallelogram (g.boxForm z L ψ (γ t)) (γ t - γ (t - k)) (γ (t + k) - γ t)
    have e1 : γ (t + k) - γ t - (γ t - γ (t - k)) = (0, y (t + k) + y (t - k) - (2 : ℝ) • y t) := by
      rw [hγy _ i1, hγy _ i2, hγy _ i3]
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_sub, two_smul]; abel
    have e2 : γ t - γ (t - k) + (γ (t + k) - γ t) = γ (t + k) - γ (t - k) := by abel
    rw [e1, e2] at u4
    have u5 := hb.space _ (hγρ t i2) (y (t + k) + y (t - k) - (2 : ℝ) • y t)
    have e3 : t - (t - k) = k := by ring
    have e4 : t + k - t = k := by ring
    have e5 : t + k - (t - k) = 2 * k := by ring
    rw [e3] at u1
    rw [e4] at u2
    rw [e5] at u3
    have u6 : c₀ * ‖y (t + k) + y (t - k) - (2 : ℝ) • y t‖ ^ 2 ≤ 24 * K * (1 + C) ^ 3 * k ^ 3 := by nlinarith
    have u7 : ‖y (t + k) + y (t - k) - (2 : ℝ) • y t‖ ^ 2 ≤ (√A * (k * √k)) ^ 2 := by
      have : (√A * (k * √k)) ^ 2 = A * k ^ 3 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hk.le]; ring
      rw [this, hA, div_mul_eq_mul_div, le_div_iff₀ hc0]
      linarith
    exact le_of_sq_le_sq u7 (by positivity)
  obtain ⟨y', hy'c, hy'd⟩ := exists_deriv_of_second_diff hyc hαβ hdiff
  have hsub : Ioo α ((α + β) / 2) ⊆ Icc α β := fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩
  -- the velocity is causal
  have hvel : ∀ t ∈ Ioo α ((α + β) / 2), g.boxForm z L ψ (γ t) (1, y' t) (1, y' t) ≤ 0 := fun t ht => by
    have h1 := (hy'd t ht).tendsto_slope_zero_right
    have hf : Continuous fun w : 𝔼 n => g.boxForm z L ψ (γ t) (1, w) (1, w) :=
      ((g.boxForm z L ψ (γ t)).continuous.comp (by fun_prop)).clm_apply (by fun_prop)
    have h2 := (hf.tendsto _).comp h1
    have h3 : Tendsto (fun k : ℝ => 2 * K * (1 + C) ^ 3 * k) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun k : ℝ => 2 * K * (1 + C) ^ 3 * k := by fun_prop
      have h4 := this.tendsto 0
      rw [mul_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h2 h3 ?_
    have hpos : 0 < β - t := by linarith [ht.1, ht.2]
    filter_upwards [Ioo_mem_nhdsGT hpos] with k hk
    have i2 := hsub ht
    have i3 : t + k ∈ Icc α β := ⟨by linarith [ht.1, hk.1], by linarith [hk.2]⟩
    have u2 := hup _ i2 _ i3 (by linarith [hk.1]) t (.inl rfl)
    have hk0 := hk.1
    have e1 : ((1 : ℝ), k⁻¹ • (y (t + k) - y t)) = k⁻¹ • (γ (t + k) - γ t) := by
      rw [hγy _ i2, hγy _ i3]
      refine Prod.ext ?_ ?_ <;> simp [hk0.ne']
    show g.boxForm z L ψ (γ t) (1, k⁻¹ • (y (t + k) - y t)) (1, k⁻¹ • (y (t + k) - y t)) ≤ _
    rw [e1]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    rw [add_sub_cancel_left] at u2
    rw [← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (by positivity)]
    linarith [u2]
  -- the arc
  set t₀ := α + (β - α) / 8 with ht₀
  set k := (β - α) / 8 with hk
  have hk0 : 0 < k := by simp only [hk]; linarith
  have hpar : ∀ s ∈ Icc (0 : ℝ) 1, t₀ + s * k ∈ Ioo α ((α + β) / 2) := fun s hs => by
    have e1 := mul_nonneg hs.1 hk0.le
    have e2 := mul_le_mul_of_nonneg_right hs.2 hk0.le
    constructor <;> simp only [ht₀] <;> linarith
  have harc := hc.isCausalArc_box hV (e := fun s => (t₀ + s * k, y (t₀ + s * k))) (e' := fun s => k • ((1 : ℝ), y' (t₀ + s * k)))
    (fun s hs => by
      have e1 : HasDerivAt (fun s : ℝ => t₀ + s * k) k s := by simpa using ((hasDerivAt_id s).mul_const k).const_add t₀
      have e2 := (hy'd _ (hpar s hs)).scomp s e1
      have e3 := e1.prodMk e2
      have e4 : k • ((1 : ℝ), y' (t₀ + s * k)) = (k, k • y' (t₀ + s * k)) := Prod.ext (by simp) rfl
      rw [e4]
      exact e3)
    (by
      have e1 : ContinuousOn (fun s : ℝ => y' (t₀ + s * k)) (Icc 0 1) := hy'c.comp (by fun_prop) hpar
      exact (continuousOn_const.prodMk e1).const_smul k)
    (fun s hs => by
      show ((t₀ + s * k, y (t₀ + s * k)) : ℝ × 𝔼 n) ∈ _
      rw [← hγy _ (hsub (hpar s hs))]; exact hbox (hγρ _ (hsub (hpar s hs))))
    (fun s hs => by
      refine ⟨fun h0 => ?_, ?_⟩
      · have := congrArg Prod.fst h0
        simp at this
        exact hk0.ne' this
      · show g.InClosedCone V z (ψ.symm ((t₀ + s * k, y (t₀ + s * k)) : ℝ × 𝔼 n)) (L.symm (k • ((1 : ℝ), y' (t₀ + s * k))))
        rw [← hγy _ (hsub (hpar s hs)), map_smul]
        exact (hc.inClosedCone_of_boxForm h hV (hbox (hγρ _ (hsub (hpar s hs)))) one_pos (hvel _ (hpar s hs))).smul hk0.le)
  have := hTa _ _ _ harc
  change T (ψ.symm (t₀ + 0 * k, y (t₀ + 0 * k))) < T (ψ.symm (t₀ + 1 * k, y (t₀ + 1 * k))) at this
  rw [← hγy _ (hsub (hpar 0 (by simp))), ← hγy _ (hsub (hpar 1 (by simp))), hγT _ (hsub (hpar 0 (by simp))),
    hγT _ (hsub (hpar 1 (by simp)))] at this
  exact this.false

end IsCapChart

/-! ### § 4. The time functions, along the `C¹` arcs -/

/-- **Continuous, and increasing along the `C¹` future causal arcs: this is enough for a time function.** The hypothesis is only
on the `C¹` curves `c : [0, 1] → X` with a future causal velocity; the conclusion is on all the causal curves of
`IsCausalCurveOn`. -/
theorem isTimeFunction_of_arcs [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X] [SigmaCompactSpace X]
    (hV : g.IsTimeOrientation V) {T : X → ℝ} (hT : Continuous T)
    (hTa : ∀ (c : ℝ → X) (x y : X), g.IsCausalArc V univ c x y → T x < T y) : g.IsTimeFunction V T := by
  obtain ⟨g', h⟩ := exists_dominates hV
  have hTc : ∀ x y, g.Chron V univ x y → T x < T y := fun x y hxy => by
    induction hxy with
    | single h => obtain ⟨c, hc⟩ := h; exact hTa c _ _ hc.1
    | tail _ h ih => obtain ⟨c, hc⟩ := h; exact ih.trans (hTa c _ _ hc.1)
  refine ⟨hT, fun J c hcc r hr r' hr' ⟨s₁, hs₁, hne⟩ => ?_⟩
  have hloc : ∀ s₀ ∈ J, ∃ N ∈ 𝓝 s₀, ∀ s ∈ J ∩ N, ∀ t ∈ J ∩ N, s < t → c s = c t ∨ T (c s) < T (c t) := fun s₀ hs₀ => by
    haveI := g.nontrivial (c s₀)
    obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Module.finrank_pos).symm⟩
    obtain ⟨L, ψ, C, R, -, hc⟩ := exists_isCapChart hV h hn (c s₀) univ_mem
    obtain ⟨ρ, K, c₀, c₁, M, hb⟩ := hc.exists_isSmallBox h hV
    have hUo : IsOpen (ψ.source ∩ ψ ⁻¹' Metric.ball 0 ρ) := ψ.isOpen_inter_preimage Metric.isOpen_ball
    obtain ⟨ε, hε, hN⟩ := Metric.mem_nhdsWithin_iff.1 (hcc.continuousOn s₀ hs₀
      (hUo.mem_nhds ⟨hc.mem, by rw [mem_preimage, hc.apply_self]; exact Metric.mem_ball_self hb.ρ_pos⟩))
    refine ⟨_, Metric.ball_mem_nhds s₀ hε, fun s hs t ht hst => ?_⟩
    have hIJ : ∀ p ∈ Icc s t, p ∈ J ∩ Metric.ball s₀ ε := fun p hp =>
      ⟨hcc.ordConnected.out hs.1 ht.1 hp, (convex_ball s₀ ε).ordConnected.out hs.2 ht.2 hp⟩
    have hm : ∀ p ∈ Icc s t, c p ∈ ψ.source ∧ ψ (c p) ∈ Metric.ball 0 ρ := fun p hp => hN ⟨(hIJ p hp).2, (hIJ p hp).1⟩
    have hmono : ∀ p ∈ Icc s t, ∀ q ∈ Icc s t, p ≤ q → T (c p) ≤ T (c q) := fun p hp q hq hpq =>
      hc.le_of_curve hb h hV hT hTc hcc (hIJ p hp).1 (hIJ q hq).1 hpq fun o ho => hm o (ordConnected_Icc.out hp hq ho)
    by_cases heq : c s = c t
    · exact .inl heq
    refine .inr (lt_of_le_of_ne (hmono s ⟨le_rfl, hst.le⟩ t ⟨hst.le, le_rfl⟩ hst.le) fun hTe => ?_)
    exact hc.curve_const_false hb h hV hTa hTc hcc hs.1 ht.1 hst.le hm heq fun p hp =>
      le_antisymm (hTe ▸ hmono p hp t ⟨hst.le, le_rfl⟩ hp.2) (hmono s ⟨le_rfl, hst.le⟩ p hp hp.1)
  have hglob : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → c s = c t ∨ T (c s) < T (c t) := fun s hs t ht hst =>
    eq_or_rel_of_locally (R := fun x y => T x < T y) (fun h1 h2 => h1.trans h2) hst fun s₀ h0 => by
      have hJ := hcc.ordConnected.out hs ht
      obtain ⟨N, hN, hN'⟩ := hloc s₀ (hJ h0)
      exact ⟨N, hN, fun a ha b hb => hN' a ⟨hJ ha.1, ha.2⟩ b ⟨hJ hb.1, hb.2⟩⟩
  have hsJ := hcc.ordConnected.out hr hr' hs₁
  have h1 := (hglob r hr s₁ hsJ hs₁.1).resolve_left hne.symm
  rcases hglob s₁ hsJ r' hr' hs₁.2 with h2 | h2
  · rwa [← h2]
  · exact h1.trans h2

/-- A time function in the plainest reading of l.2375–2376: `T` is continuous, and strictly increasing along every `C¹` future
causal arc `c : [0, 1] → X`. -/
def IsArcTimeFunction (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (T : X → ℝ) : Prop :=
  Continuous T ∧ ∀ (c : ℝ → X) (x y : X), g.IsCausalArc V univ c x y → StrictMonoOn (T ∘ c) (Icc 0 1)

/-- **From the `C¹` arcs to `IsCausalCurveOn` the class of the curves does not matter**: strictly increasing along the `C¹` future
causal arcs, or along all the causal curves of `IsCausalCurveOn`, is the same for a continuous function. -/
theorem isTimeFunction_iff_arcs [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X] [SigmaCompactSpace X]
    (hV : g.IsTimeOrientation V) {T : X → ℝ} : g.IsTimeFunction V T ↔ g.IsArcTimeFunction V T := by
  refine ⟨fun hT => ⟨hT.1, fun c x y hc r hr r' hr' h => ?_⟩, fun hT => isTimeFunction_of_arcs hV hT.1 fun c x y hc => ?_⟩
  · exact hT.lt_of_arc hV (hc.piece (U' := univ) hr hr' h (mapsTo_univ _ _))
  · have := hT.2 c x y hc (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
    simpa [hc.left, hc.right] using this

/-- **The theorem of l.2394–2398 with the time functions of `IsArcTimeFunction`**: `bbsthm_stabletime`, the curves being the `C¹`
arcs only. -/
theorem bbsthm_stabletime_arcs [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X] [SecondCountableTopology X]
    (hV : g.IsTimeOrientation V) :
    (g.IsStablyCausal ↔ ∃ T : X → ℝ, g.IsArcTimeFunction V T) ∧
      ((∃ T : X → ℝ, g.IsArcTimeFunction V T) → ∃ S : X → ℝ, g.IsArcTimeFunction V S ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ S) := by
  haveI : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨h1, h2⟩ := bbsthm_stabletime hV
  simp only [← isTimeFunction_iff_arcs hV]
  exact ⟨h1, fun h => (h2 h).imp fun S hS => ⟨hS.1, hS.2.1⟩⟩

end GX.MetricDomination.LorentzMetric

namespace GX.MetricDomination

open LorentzMetric

/-! ### § 5. Instances -/

/-- All the hypotheses at once, checked on the arcs only: `t` on the plane `dx² − dt²`. -/
theorem plane_isArcTimeFunction : (plane 1 one_pos).IsArcTimeFunction (fun _ ↦ ((1 : ℝ), (0 : ℝ))) Prod.fst := by
  refine ⟨continuous_fst, fun c x y hc => strictMonoOn_along hc.contMDiffOn (fun s _ => ?_) fun s hs => ?_⟩
  · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.mdifferentiableAt
  · have h1 := hc.future s hs
    rw [plane_val] at h1
    have h2 : dreal (I := 𝓘(ℝ, ℝ × ℝ)) Prod.fst (c s) = ContinuousLinearMap.fst ℝ ℝ ℝ := by
      rw [dreal, mfderiv_eq_fderiv]; exact (ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv
    rw [h2]
    simp only [zero_mul, zero_sub] at h1
    show 0 < (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) c (Icc 0 1) s (1 : ℝ)).1
    linarith

/-- … so `t` increases along all the causal curves of `IsCausalCurveOn`. -/
theorem plane_isTimeFunction_of_arcs : (plane 1 one_pos).IsTimeFunction (fun _ ↦ ((1 : ℝ), (0 : ℝ))) Prod.fst :=
  (isTimeFunction_iff_arcs (plane_isTimeOrientation 1 one_pos)).2 plane_isArcTimeFunction

/-- On the null cylinder no continuous function increases along the `C¹` causal arcs. -/
theorem nullCylinder_no_isArcTimeFunction (T : ℝ × Circle → ℝ) : ¬ nullCylinder.IsArcTimeFunction nullOrientation T :=
  fun h => nullCylinder_isStablyCausal_false ((bbsthm_stabletime_arcs nullCylinder_isTimeOrientation).1.2 ⟨T, h⟩)

end GX.MetricDomination
