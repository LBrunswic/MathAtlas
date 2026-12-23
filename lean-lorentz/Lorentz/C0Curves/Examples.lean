import Lorentz.C0Curves.Results

/-!
# Sbierski's timelike curves in Minkowski space: Remarks 2.3 and 2.11, and tests of the definitions

Target T-loc-c0-timelike-curves (`programme/roadmap.toml`; layer 3, model C0). Certified (Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`), each remark by an example:

* **`schwrem:setting_above_definition_time_oriented`** — Remark 2.3, `:248–250`: `Lorentz.exists_curveGt_not_restrict`.
* **`schwrem:note_notion_future_past`** — Remark 2.11, `:365–367`: `Lorentz.exists_futureExtendible_not_timelike`.

Remark 2.3:

> In the setting of the above definition, where $(M,g)$ is a time-oriented Lorentzian manifold with a continuous
> metric, consider an open subset $U \subseteq M$. Note that $(U,g|_U)$ is a Lorentzian manifold in its own right,
> and in particular the future $I^+(p,U)$ of a point $p \in U$ is defined with respect to the causality structure of
> the manifold $(U,g|_U)$, and \emph{not} with respect to the causality structure of the ambient manifold $M$.
> Hence, there might be a point $q \in U$ which can be connected to $p$ via a past directed timelike curve lying in
> $M$, which, however, cannot be connected to $p$ via a past directed timelike curve lying entirely in $U$.

Remark 2.11:

> Note that the notion of future (past) extendibility of timelike curves only requires the extendibility of the
> timelike curve as a \emph{continuous} curve. It thus may well happen that a timelike curve is future extendible,
> but we can not extend it to the future as a \emph{timelike} curve.

In Minkowski space `ℝ × F` of any dimension at least two (`F ≠ 0`):

* `exists_curveGt_not_restrict`, Remark 2.3: `U` is the complement of `{1} × {|x| ≤ 2}`, `p = (0, 0)`, `q = (2, 0)`. `U`
  is connected.
* `exists_futureExtendible_not_timelike`, Remark 2.11: `t ↦ (t, t² e / 2)` over `[0, 1)`, whose tangent becomes null
  at `t = 1`. No timelike curve follows it and leaves it, whatever its parameter. For ETT it is extensible
  (`nullBend_futureExtensible`).
* `minkowski_isFutureOneConnected`: Minkowski space is future one-connected in Sbierski's sense, by convex
  combinations.
* Def 2.1: `minkowski_corner_isPiecewiseTimelikeCurve`, a timelike curve with a corner;
  `minkowski_zigzag_not_isPiecewiseTimelikeCurve`: `t ↦ (|t|, 0)` has two timelike one-sided derivatives at `0`, in
  different components, and is not a timelike curve.
* Def 2.14: `minkowski_timelikeSeparated`: the closed set `{1} × {|x| ≤ 2}` separates `(0, 0)` from `(2, 0)`, and `∅`
  does not.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| dimension `d + 1 ≥ 2` | ✓ carried: `F` nontrivial; ⚠ weakened: `F` may be infinite-dimensional |

## SCOPE (disclosed)

* The two remarks say that something may happen; each is an example, with a smooth metric.
* Remark 2.3: « `q` can be connected to `p` via a past directed curve » is read as a curve from `q` to `p`, so that `q` is in
  `I⁺(p, M)` and not in `I⁺(p, U)`. That `(U, g|_U)` is a Lorentzian manifold with its own `I⁺` is `TimeOrientation.restrict`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

/-- On a vector space the velocity is the derivative. -/
theorem velocityOn_eq_derivWithin {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (c : ℝ → G) (J : Set ℝ)
    (t : ℝ) : (Metric.velocityOn (E := G) c J t : G) = derivWithin c J t := by
  unfold Metric.velocityOn
  rw [mfderivWithin_eq_fderivWithin]
  rfl

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem minkowskiTime_isFutureTimelike_iff {x : ℝ × F} {v : ℝ × F} :
    (minkowskiTime F).IsFutureTimelike (x := x) v ↔ ‖v.2‖ < v.1 := by
  change minkowskiForm F v v < 0 ∧ minkowskiForm F (1, 0) v < 0 ↔ _
  simp only [minkowskiForm_apply, real_inner_self_eq_norm_mul_norm, inner_zero_left]
  have h1 := norm_nonneg v.2
  constructor
  · rintro ⟨h2, h3⟩
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith)
  · intro h2
    exact ⟨by nlinarith, by linarith⟩

variable {n : ℕ∞ω} {I : Set ℝ} {c : ℝ → ℝ × F} {a b : ℝ}

theorem minkowski_isTimelikeSegment_iff : (minkowskiTime F).IsTimelikeSegment n c a b ↔
    ContDiffOn ℝ n c (Icc a b) ∧
      ∀ t ∈ Icc a b, ‖(derivWithin c (Icc a b) t).2‖ < (derivWithin c (Icc a b) t).1 := by
  refine and_congr contMDiffOn_iff_contDiffOn (forall₂_congr fun t _ ↦ ?_)
  rw [← velocityOn_eq_derivWithin]
  exact minkowskiTime_isFutureTimelike_iff

/-- A smooth curve whose velocity is in the open cone at the times of `I`. -/
theorem minkowski_isPiecewiseTimelike (hc : ContDiff ℝ n c) (hn : n ≠ 0) (hI : I.OrdConnected)
    (h : ∀ t ∈ I, ‖(deriv c t).2‖ < (deriv c t).1) : (minkowskiTime F).IsPiecewiseTimelike n I c := by
  have key : ∀ r ∈ I, ∀ t ∈ I, r < t → (minkowskiTime F).IsTimelikeSegment n c r t := by
    refine fun r hr t ht hrt ↦ minkowski_isTimelikeSegment_iff.2 ⟨hc.contDiffOn, fun s hs ↦ ?_⟩
    rw [(hc.differentiable hn s).derivWithin (uniqueDiffOn_Icc hrt s hs)]
    exact h s (hI.out hr ht hs)
  exact ⟨hI, fun t ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, key r hr t ht hrt⟩,
    fun t ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, key t ht r hr hrt⟩⟩

theorem minkowski_isFutureDirectedCurve (hc : ContDiff ℝ n c) (hn : n ≠ 0) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (h : ∀ t ∈ I, ‖(deriv c t).2‖ < (deriv c t).1) :
    (minkowskiTime F).IsFutureDirectedCurve n I c :=
  (TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨hI', minkowski_isPiecewiseTimelike hc hn hI h⟩

private theorem nontrivial_Icc (hab : a < b) : (Icc a b).Nontrivial :=
  ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩

private theorem deriv_line (p v : ℝ × F) (t : ℝ) : deriv (fun s : ℝ ↦ p + s • v) t = v := by
  simpa using (((hasDerivAt_id t).smul_const v).const_add p).deriv

/-- The observer at rest goes from `(0, 0)` to `(2, 0)`. -/
private theorem curveLt_rest (hn : n ≠ 0) :
    (minkowskiTime F).CurveLt n ((0 : ℝ), (0 : F)) ((2 : ℝ), (0 : F)) := by
  refine ⟨0, 2, fun s ↦ 0 + s • ((1 : ℝ), (0 : F)), two_pos,
    minkowski_isFutureDirectedCurve (by fun_prop) hn ordConnected_Icc (nontrivial_Icc two_pos) fun t _ ↦ ?_,
    by simp only [zero_smul, add_zero]; rfl, by simp⟩
  rw [deriv_line]
  simp

/-! ## Remark 2.3 -/

variable (F) in
/-- The closed set `{1} × {|x| ≤ 2}`. -/
def slit : Set (ℝ × F) := {z | z.1 = 1 ∧ ‖z.2‖ ≤ 2}

omit [InnerProductSpace ℝ F] in
theorem isClosed_slit : IsClosed (slit F) :=
  (isClosed_eq continuous_fst continuous_const).inter (isClosed_le continuous_snd.norm continuous_const)

variable (F) in
/-- Minkowski space without `{1} × {|x| ≤ 2}`. -/
def slitSpace : Opens (ℝ × F) := ⟨(slit F)ᶜ, isClosed_slit.isOpen_compl⟩

/-- The complement of the slit is connected, in dimension at least two. -/
theorem isConnected_slitSpace [Nontrivial F] : IsConnected (slitSpace F : Set (ℝ × F)) := by
  have hL : IsPreconnected {z : ℝ × F | z.1 < 1} :=
    (convex_halfSpace_lt (LinearMap.isLinear (LinearMap.fst ℝ ℝ F)) 1).isPreconnected
  have hR : IsPreconnected {z : ℝ × F | 1 < z.1} :=
    (convex_halfSpace_gt (LinearMap.isLinear (LinearMap.fst ℝ ℝ F)) 1).isPreconnected
  have hl : ∀ w : F, IsPreconnected (range fun s : ℝ ↦ (s, w)) := fun w ↦
    isPreconnected_range (by fun_prop)
  have hLU : {z : ℝ × F | z.1 < 1} ⊆ slitSpace F := fun z hz h ↦ (ne_of_lt hz) h.1
  have hRU : {z : ℝ × F | 1 < z.1} ⊆ slitSpace F := fun z hz h ↦ (ne_of_gt hz) h.1
  have hlU : ∀ w : F, 2 < ‖w‖ → (range fun s : ℝ ↦ (s, w)) ⊆ slitSpace F := by
    rintro w hw _ ⟨s, rfl⟩ h
    exact absurd h.2 (not_le.2 hw)
  have h0 : ((0 : ℝ), (0 : F)) ∈ {z : ℝ × F | z.1 < 1} := by simp
  have hLl : ∀ w : F, IsPreconnected ({z : ℝ × F | z.1 < 1} ∪ range fun s : ℝ ↦ (s, w)) := fun w ↦
    hL.union (0, w) (by simp) ⟨0, rfl⟩ (hl w)
  refine ⟨⟨_, hLU h0⟩, isPreconnected_of_forall ((0 : ℝ), (0 : F)) fun y hy ↦ ?_⟩
  rcases lt_trichotomy y.1 1 with h1 | h1 | h1
  · exact ⟨_, hLU, h0, h1, hL⟩
  · have h2 : 2 < ‖y.2‖ := not_le.1 fun h ↦ hy ⟨h1, h⟩
    exact ⟨_, union_subset hLU (hlU _ h2), .inl h0, .inr ⟨y.1, rfl⟩, hLl y.2⟩
  · obtain ⟨w, hw⟩ := NormedSpace.exists_lt_norm ℝ F 2
    exact ⟨_, union_subset (union_subset hLU (hlU w hw)) hRU, .inl (.inl h0), .inr h1,
      (hLl w).union (2, w) (.inr ⟨2, rfl⟩) (by simp) hR⟩

/-- No timelike curve goes from `(0, 0)` to `(2, 0)` outside the slit: it is at time `1` inside the light cone. -/
theorem not_lt_slitSpace :
    ¬ (minkowskiTime F).causality.lt (slitSpace F) ((0 : ℝ), (0 : F)) ((2 : ℝ), (0 : F)) := by
  intro h
  obtain ⟨σ, h1, h2, h3, h4⟩ := (TimeOrientation.causality_lt_iff_exists_curveOn_Icc one_ne_zero zero_lt_one).1 h
  have h5 : ContinuousOn (fun s ↦ (σ s).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn (h1.continuousOn one_ne_zero)
  obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc zero_le_one h5
    (show (1 : ℝ) ∈ Icc (σ 0).1 (σ 1).1 by rw [h3, h4]; norm_num)
  simp only at hs1
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 ?_
    rintro rfl
    rw [h3] at hs1
    exact zero_ne_one hs1
  have h6 := minkowskiTime_norm_lt_of_lt (h1.lt_of_lt one_ne_zero h2 (left_mem_Icc.2 zero_le_one) hs hs0)
  rw [h3, hs1] at h6
  simp only [sub_zero] at h6
  exact h2 hs ⟨hs1, by linarith⟩

/-- **Sbierski 1507.00601, Remark 2.3**: an open connected `U` of Minkowski space and two points `p`, `q` of `U`, such
that a past-directed timelike curve of `M` goes from `q` to `p`, and none does in the Lorentzian manifold
`(U, g|_U)`. -/
theorem exists_curveGt_not_restrict (hn : n ≠ 0) [Nontrivial F] :
    ∃ (U : Opens (ℝ × F)) (p q : U), IsConnected (U : Set (ℝ × F)) ∧
      (minkowskiTime F).CurveGt n q.1 p.1 ∧ ¬ ((minkowskiTime F).restrict U).CurveGt n q p ∧
      q.1 ∈ (minkowskiTime F).timelikeFuture n p.1 ∧ q ∉ ((minkowskiTime F).restrict U).timelikeFuture n p := by
  have h1 := curveLt_rest (F := F) hn
  have h2 := not_lt_slitSpace (F := F)
  refine ⟨slitSpace F, ⟨(0, 0), fun h ↦ zero_ne_one h.1⟩, ⟨(2, 0), fun h ↦ by have := h.1; norm_num at this⟩,
    isConnected_slitSpace, (TimeOrientation.curveGt_iff_curveLt hn).2 h1,
    fun h ↦ h2 ((TimeOrientation.restrict_curveGt_iff hn).1 h), h1,
    fun h ↦ h2 ((TimeOrientation.restrict_curveLt_iff hn).1 h)⟩

/-- **A test of Definition 2.14**: the closed set `{1} × {|x| ≤ 2}` separates `(0, 0)` from `(2, 0)`, and `∅` does
not. -/
theorem minkowski_timelikeSeparated (hn : n ≠ 0) :
    (minkowski F).TimelikeSeparated n (slit F) {((0 : ℝ), (0 : F))} {((2 : ℝ), (0 : F))} ∧
      ¬ (minkowski F).TimelikeSeparated n ∅ {((0 : ℝ), (0 : F))} {((2 : ℝ), (0 : F))} := by
  constructor
  · rw [TimeOrientation.timelikeSeparated_iff_forall_not_lt (minkowskiTime F) hn isClosed_slit]
    rintro x rfl y rfl (h | h)
    · exact not_lt_slitSpace h
    · have := minkowskiTime_norm_lt_of_lt h
      norm_num at this
  · intro h
    obtain ⟨σ, h1, -, h2, h3⟩ := (TimeOrientation.exists_timelikeCurve_iff (minkowskiTime F) hn).2
      (.inl ((TimeOrientation.curveLt_iff hn).1 (curveLt_rest hn)))
    obtain ⟨s, -, hs⟩ := h σ h1 h2 h3
    exact hs

/-! ## Remark 2.11 -/

/-- The curve `t ↦ (t, t² e / 2)`. -/
def nullBend (e : F) (t : ℝ) : ℝ × F := (t, (t ^ 2 / 2) • e)

private theorem contDiff_nullBend (e : F) : ContDiff ℝ n (nullBend e) := by unfold nullBend; fun_prop

private theorem deriv_nullBend (e : F) (t : ℝ) : deriv (nullBend e) t = (1, t • e) := by
  have h : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    have := (hasDerivAt_pow 2 t).div_const 2
    simpa using this
  exact ((hasDerivAt_id t).prodMk (h.smul_const e)).deriv

/-- **No timelike curve follows the curve `nullBend e`, `|e| = 1`, over `[0, 1)` and leaves it**: a curve over `[a, b]`
with its values in that of `nullBend e` before `b`, and not at `b`, is not timelike, whatever its parameter: at `b` its
tangent is null. -/
theorem not_isPiecewiseTimelikeCurve_of_follows_nullBend (hn : n ≠ 0) {e : F} (he : ‖e‖ = 1) (hab : a < b)
    (h : ∀ s ∈ Ico a b, c s ∈ nullBend e '' Ico 0 1) (hb : c b ∉ nullBend e '' Ico 0 1) :
    ¬ (minkowski F).IsPiecewiseTimelikeCurve n (Icc a b) c := by
  intro hc
  have hseg : ∃ σ : TimeOrientation (minkowski F), σ.IsPiecewiseTimelike n (Icc a b) c := by
    rcases ((Metric.isPiecewiseTimelikeCurve_iff (minkowskiTime F) hn).1 hc).2 with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨σ, hσ⟩ := hseg
  -- the end point is `nullBend e 1`
  have hcb : c b = nullBend e 1 := by
    have h1 : ContinuousWithinAt c (Ico a b) b :=
      (hσ.continuousOn hn b (right_mem_Icc.2 hab.le)).mono Ico_subset_Icc_self
    have h2 : c b ∈ closure (nullBend e '' Icc 0 1) :=
      h1.mem_closure (by rw [closure_Ico hab.ne]; exact right_mem_Icc.2 hab.le)
        fun s hs ↦ image_mono Ico_subset_Icc_self (h s hs)
    rw [(isCompact_Icc.image (contDiff_nullBend (n := 1) e).continuous).isClosed.closure_eq] at h2
    obtain ⟨u, hu, hu'⟩ := h2
    rcases hu.2.eq_or_lt with rfl | h3
    · exact hu'.symm
    · exact absurd ⟨u, ⟨hu.1, h3⟩, hu'⟩ hb
  obtain ⟨r, hr, h1, h2⟩ := hσ.left b (right_mem_Icc.2 hab.le) a (left_mem_Icc.2 hab.le) hab
  have hbr : b ∈ Icc r b := right_mem_Icc.2 hr.2.le
  have hu := uniqueDiffOn_Icc hr.2 b hbr
  set w := derivWithin c (Icc r b) b with hw
  have hd : HasDerivWithinAt c w (Icc r b) b :=
    ((contMDiffOn_iff_contDiffOn.1 h1).differentiableOn hn b hbr).hasDerivWithinAt
  -- the curve is on the graph `x = t² e / 2`
  have hgraph : ∀ s ∈ Icc r b, (c s).2 = ((c s).1 ^ 2 / 2) • e := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | h3
    · rw [hcb]; rfl
    · obtain ⟨u, -, hu'⟩ := h s ⟨hr.1.trans hs.1, h3⟩
      rw [← hu']; rfl
  have hd1 : HasDerivWithinAt (fun s ↦ (c s).1) w.1 (Icc r b) b :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := c b)).comp_hasDerivWithinAt b hd
  have hd2 : HasDerivWithinAt (fun s ↦ (c s).2) w.2 (Icc r b) b :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := c b)).comp_hasDerivWithinAt b hd
  have hd3 : HasDerivWithinAt (fun s ↦ ((c s).1 ^ 2 / 2) • e) (w.1 • e) (Icc r b) b := by
    have h3 := ((hd1.pow 2).div_const 2).smul_const e
    have h4 : (c b).1 = 1 := by rw [hcb]; rfl
    have h5 : ((2 : ℕ) : ℝ) * (c b).1 ^ (2 - 1) * w.1 / 2 = w.1 := by rw [h4]; norm_num
    rw [h5] at h3
    exact h3
  have h3 : w.2 = w.1 • e := hu.eq_deriv _ hd2 (hd3.congr hgraph (hgraph b hbr))
  have h4 : (minkowski F).IsTimelike (x := c b) w := by
    have := (h2 b hbr).1
    rwa [velocityOn_eq_derivWithin] at this
  change minkowskiForm F w w < 0 at h4
  rw [minkowskiForm_apply, real_inner_self_eq_norm_sq, h3, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] at h4
  linarith [sq w.1]

/-- For ETT the curve of `exists_futureExtendible_not_timelike` is extensible: over `[0, 1]` it is a causal curve. So
Remark 2.11 is about piecewise smooth timelike extensions; it does not separate Definition 2.10 from ETT's
extensibility, which asks for a causal curve. -/
theorem nullBend_futureExtensible {e : F} (he : ‖e‖ = 1) :
    (minkowskiTime F).causality.FutureExtensible ⊤ (Ico 0 1) (nullBend e) := by
  have h1 : TimeOrientation.IsArc (fun v ↦ (minkowskiTime F).IsFutureCausal v) ⊤ (nullBend e) (nullBend e 0)
      (nullBend e 1) := by
    refine ⟨contMDiffOn_iff_contDiffOn.2 (contDiff_nullBend e).contDiffOn, fun _ _ ↦ trivial, fun t ht ↦ ?_,
      rfl, rfl⟩
    have h2 : (velocity (E := ℝ × F) (nullBend e) t : ℝ × F) = (1, t • e) := by
      rw [← Metric.velocityOn_Icc, velocityOn_eq_derivWithin,
        ((contDiff_nullBend (n := 1) e).differentiable one_ne_zero t).derivWithin (uniqueDiffOn_Icc_zero_one t ht),
        deriv_nullBend]
    rw [h2]
    refine ⟨⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), ?_⟩, ?_⟩
    · change minkowskiForm F (1, t • e) (1, t • e) ≤ 0
      rw [minkowskiForm_apply, real_inner_self_eq_norm_sq, norm_smul, he, Real.norm_eq_abs, mul_pow, sq_abs]
      change -((1 : ℝ) * 1) + t ^ 2 * 1 ^ 2 ≤ 0
      nlinarith [ht.1, ht.2]
    · change minkowskiForm F (1, 0) (1, t • e) < 0
      simp
  refine ⟨Icc 0 1, nullBend e, ⟨⟨0, by simp⟩, ordConnected_Icc, fun a ha b hb ↦
    Causal.CurveOn.restrict h1.causalCurveOn ha.1 hb.2 le_rfl fun _ _ ↦ trivial⟩,
    ⟨id, strictMonoOn_id, Ico_subset_Icc_self, by rw [image_id]; exact ordConnected_Ico, fun _ _ ↦ rfl,
      fun t ht t' ht' h ↦ by rw [image_id]; exact ⟨ht'.1, lt_of_le_of_lt h ht.2⟩⟩, 1, by simp, fun t ht h ↦ ?_⟩
  exact ht.2.ne' (congrArg Prod.fst h)

/-- **Sbierski 1507.00601, Remark 2.11**: a smooth future-directed timelike curve `γ` of Minkowski space over `[0, 1)`
that is future extendible, and that no timelike curve extends: neither a curve over an interval containing `[0, 1]`
that is equal to `γ` on `[0, 1)`, nor, with any other parameter, a curve that follows `γ` and leaves it. -/
theorem exists_futureExtendible_not_timelike [Nontrivial F] : ∃ γ : ℝ → ℝ × F,
    (minkowskiTime F).IsFutureDirectedCurve ∞ (Ico 0 1) γ ∧ FutureExtendible 1 (Ico 0 1) γ ∧
      (∀ n : ℕ∞ω, n ≠ 0 → ∀ (J : Set ℝ) (γ' : ℝ → ℝ × F), Icc 0 1 ⊆ J → EqOn γ' γ (Ico 0 1) →
        ¬ (minkowski F).IsPiecewiseTimelikeCurve n J γ') ∧
      ∀ n : ℕ∞ω, n ≠ 0 → ∀ (a b : ℝ) (γ' : ℝ → ℝ × F), a < b → (∀ s ∈ Ico a b, γ' s ∈ γ '' Ico 0 1) →
        γ' b ∉ γ '' Ico 0 1 → ¬ (minkowski F).IsPiecewiseTimelikeCurve n (Icc a b) γ' := by
  obtain ⟨e, he⟩ := exists_norm_eq F zero_le_one
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hcont : Continuous (nullBend e) := (contDiff_nullBend (n := 1) e).continuous
  refine ⟨nullBend e, minkowski_isFutureDirectedCurve (contDiff_nullBend e) hinf ordConnected_Ico
    ⟨0, by simp, 1 / 2, by norm_num, by norm_num⟩ fun t ht ↦ ?_, ⟨nullBend e, hcont.continuousOn, fun _ _ ↦ rfl⟩,
    fun n hn J γ' hJ heq hγ' ↦ ?_,
    fun n hn a b γ' hab h hb ↦ not_isPiecewiseTimelikeCurve_of_follows_nullBend hn he hab h hb⟩
  · rw [deriv_nullBend]
    simpa [norm_smul, he, abs_of_nonneg ht.1] using ht.2
  · -- restrict to `[0, 1]`
    have h1 : (minkowski F).IsPiecewiseTimelikeCurve n (Icc 0 1) γ' := by
      rw [Metric.isPiecewiseTimelikeCurve_iff (minkowskiTime F) hn] at hγ' ⊢
      exact ⟨nontrivial_Icc zero_lt_one, hγ'.2.imp (·.mono hJ ordConnected_Icc) (·.mono hJ ordConnected_Icc)⟩
    refine not_isPiecewiseTimelikeCurve_of_follows_nullBend hn he zero_lt_one
      (fun s hs ↦ ⟨s, hs, (heq hs).symm⟩) ?_ h1
    have h2 : ContinuousOn γ' (Icc 0 1) := by
      rcases ((Metric.isPiecewiseTimelikeCurve_iff (minkowskiTime F) hn).1 h1).2 with h | h
      exacts [h.continuousOn hn, h.continuousOn hn]
    haveI : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ico_neBot zero_lt_one
    have h3 : Tendsto γ' (𝓝[Ico 0 1] 1) (𝓝 (γ' 1)) :=
      (h2 1 (by simp)).mono Ico_subset_Icc_self
    have h4 : Tendsto γ' (𝓝[Ico 0 1] 1) (𝓝 (nullBend e 1)) :=
      (hcont.continuousAt.mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs using (heq hs).symm)
    rw [tendsto_nhds_unique h3 h4]
    rintro ⟨u, hu, h5⟩
    exact hu.2.ne (congrArg Prod.fst h5)

/-! ## Tests of Definitions 2.1 and 2.13 -/

/-- **Minkowski space is future one-connected** (Definition 2.13): two future-directed timelike curves with the same
ends are homotopic by their convex combinations. -/
theorem minkowski_isFutureOneConnected (hn : n ≠ 0) : (minkowskiTime F).IsFutureOneConnected n := by
  -- convex combinations of two segments
  have hseg : ∀ {γ₀ γ₁ : ℝ → ℝ × F} {a b s : ℝ}, a < b → s ∈ Icc (0 : ℝ) 1 →
      (minkowskiTime F).IsTimelikeSegment n γ₀ a b → (minkowskiTime F).IsTimelikeSegment n γ₁ a b →
      (minkowskiTime F).IsTimelikeSegment n (fun t ↦ (1 - s) • γ₀ t + s • γ₁ t) a b := by
    intro γ₀ γ₁ a b s hab hs h0 h1
    rw [minkowski_isTimelikeSegment_iff] at h0 h1 ⊢
    refine ⟨(h0.1.const_smul _).add (h1.1.const_smul _), fun t ht ↦ ?_⟩
    have h2 := (((h0.1.differentiableOn hn t ht).hasDerivWithinAt.const_smul (1 - s)).add
      ((h1.1.differentiableOn hn t ht).hasDerivWithinAt.const_smul s)).derivWithin (uniqueDiffOn_Icc hab t ht)
    have h3 : derivWithin (fun t ↦ (1 - s) • γ₀ t + s • γ₁ t) (Icc a b) t =
      (1 - s) • derivWithin γ₀ (Icc a b) t + s • derivWithin γ₁ (Icc a b) t := h2
    rw [h3, ← minkowskiTime_isFutureTimelike_iff (x := (0 : ℝ × F))]
    exact (minkowskiTime F).convex_isFutureTimelike (0 : ℝ × F)
      (minkowskiTime_isFutureTimelike_iff.2 (h0.2 t ht)) (minkowskiTime_isFutureTimelike_iff.2 (h1.2 t ht))
      (by linarith [hs.2]) hs.1 (by ring)
  rintro p q γ₀ γ₁ h0 h0p h0q h1 h1p h1q
  have h0' := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 h0).2
  have h1' := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 h1).2
  refine ⟨h0, h1, h0p.trans h1p.symm, h0q.trans h1q.symm, fun s t ↦ (1 - s) • γ₀ t + s • γ₁ t, ?_, fun s hs ↦ ?_,
    fun s _ ↦ ?_, fun s _ ↦ ?_, fun t _ ↦ by simp, fun t _ ↦ by simp⟩
  · have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ γ₀ z.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      (h0'.continuousOn hn).comp continuousOn_snd fun z hz ↦ hz.2
    have h3 : ContinuousOn (fun z : ℝ × ℝ ↦ γ₁ z.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      (h1'.continuousOn hn).comp continuousOn_snd fun z hz ↦ hz.2
    exact ((continuousOn_const.sub continuousOn_fst).smul h2).add (continuousOn_fst.smul h3)
  · refine (TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨nontrivial_Icc zero_lt_one, ordConnected_Icc,
      fun t ht r hr hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩
    · obtain ⟨a, ha, h2⟩ := h0'.left t ht r hr hrt
      obtain ⟨b, hb, h3⟩ := h1'.left t ht r hr hrt
      have h4 : max a b < t := max_lt ha.2 hb.2
      exact ⟨max a b, ⟨ha.1.trans (le_max_left _ _), h4⟩, hseg h4 hs (h2.mono hn (le_max_left _ _) h4 le_rfl)
        (h3.mono hn (le_max_right _ _) h4 le_rfl)⟩
    · obtain ⟨a, ha, h2⟩ := h0'.right t ht r hr hrt
      obtain ⟨b, hb, h3⟩ := h1'.right t ht r hr hrt
      have h4 : t < min a b := lt_min ha.1 hb.1
      exact ⟨min a b, ⟨h4, (min_le_left _ _).trans ha.2⟩, hseg h4 hs (h2.mono hn le_rfl h4 (min_le_left _ _))
        (h3.mono hn le_rfl h4 (min_le_right _ _))⟩
  · rw [h1p, h0p]; module
  · rw [h1q, h0q]; module

/-- The one-sided derivatives at `0` of a curve made of two half-lines. -/
private theorem oneSided_corner {v w : ℝ × F} (h1 : EqOn c (fun s ↦ 0 + s • v) (Iic 0))
    (h2 : EqOn c (fun s ↦ 0 + s • w) (Ici 0)) :
    (leftVelocity (E := ℝ × F) c (Icc (-1) 1) 0 : ℝ × F) = v ∧
      (rightVelocity (E := ℝ × F) c (Icc (-1) 1) 0 : ℝ × F) = w := by
  have hd : ∀ v : ℝ × F, HasDerivAt (fun s : ℝ ↦ (0 : ℝ × F) + s • v) v 0 := fun v ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add 0
  have e1 : Icc (-1 : ℝ) 1 ∩ Iic 0 = Icc (-1) 0 := by
    ext s; simp only [mem_inter_iff, mem_Icc, mem_Iic]; constructor
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, by linarith⟩, h'⟩
  have e2 : Icc (-1 : ℝ) 1 ∩ Ici 0 = Icc 0 1 := by
    ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]; constructor
    · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨by linarith, h'⟩, h⟩
  unfold leftVelocity rightVelocity
  rw [e1, e2, velocityOn_eq_derivWithin, velocityOn_eq_derivWithin]
  refine ⟨((hd v).hasDerivWithinAt.congr (fun s hs ↦ h1 hs.2) (h1 (by simp))).derivWithin ?_,
    ((hd w).hasDerivWithinAt.congr (fun s hs ↦ h2 hs.1) (h2 (by simp))).derivWithin ?_⟩
  · exact uniqueDiffOn_Icc (by norm_num) _ (by simp)
  · exact uniqueDiffOn_Icc (by norm_num) _ (by simp)

private theorem eqOn_abs_left (k l : ℝ) (e : F) :
    EqOn (fun t : ℝ ↦ (k * t + l * |t|, (|t| / 2) • e)) (fun s ↦ 0 + s • (k - l, (-1 / 2 : ℝ) • e)) (Iic 0) := by
  intro t ht
  simp only [abs_of_nonpos (mem_Iic.1 ht), zero_add, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨by ring, by rw [smul_smul]; congr 1; ring⟩

private theorem eqOn_abs_right (k l : ℝ) (e : F) :
    EqOn (fun t : ℝ ↦ (k * t + l * |t|, (|t| / 2) • e)) (fun s ↦ 0 + s • (k + l, (1 / 2 : ℝ) • e)) (Ici 0) := by
  intro t ht
  simp only [abs_of_nonneg (mem_Ici.1 ht), zero_add, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨by ring, by rw [smul_smul]; congr 1; ring⟩

/-- **A timelike curve with a corner**: `t ↦ (t, |t| e / 2)`, `|e| = 1`, is a timelike curve over `[-1, 1]`, and its
one-sided derivatives at `0` differ. -/
theorem minkowski_corner_isPiecewiseTimelikeCurve (hn : n ≠ 0) {e : F} (he : ‖e‖ = 1) :
    (minkowski F).IsPiecewiseTimelikeCurve n (Icc (-1) 1) (fun t : ℝ ↦ (1 * t + 0 * |t|, (|t| / 2) • e)) ∧
      leftVelocity (E := ℝ × F) (fun t : ℝ ↦ (1 * t + 0 * |t|, (|t| / 2) • e)) (Icc (-1) 1) 0 ≠
        rightVelocity (E := ℝ × F) (fun t : ℝ ↦ (1 * t + 0 * |t|, (|t| / 2) • e)) (Icc (-1) 1) 0 := by
  have hL := eqOn_abs_left 1 0 e
  have hR := eqOn_abs_right 1 0 e
  have hline : ∀ (v : ℝ × F) (a b : ℝ), ‖v.2‖ < v.1 →
      (minkowskiTime F).IsPiecewiseTimelike n (Icc a b) (fun s : ℝ ↦ 0 + s • v) := fun v a b hv ↦
    minkowski_isPiecewiseTimelike (by fun_prop) hn ordConnected_Icc fun t _ ↦ by rwa [deriv_line]
  constructor
  · refine (Metric.isPiecewiseTimelikeCurve_iff (minkowskiTime F) hn).2 ⟨nontrivial_Icc (by norm_num), .inl ?_⟩
    have h1 := (hline (1 - 0, (-1 / 2 : ℝ) • e) (-1) 0 (by rw [norm_smul, he]; norm_num)).congr
      (hL.mono fun s hs ↦ hs.2)
    have h2 := (hline (1 + 0, (1 / 2 : ℝ) • e) 0 1 (by rw [norm_smul, he]; norm_num)).congr
      (hR.mono fun s hs ↦ hs.1)
    have h3 := h1.union h2 (isGreatest_Icc (by norm_num)) (isLeast_Icc zero_le_one)
    rwa [Icc_union_Icc_eq_Icc (by norm_num) zero_le_one] at h3
  · obtain ⟨h1, h2⟩ := oneSided_corner hL hR
    intro h
    have h3 : ((1 - 0 : ℝ), (-1 / 2 : ℝ) • e) = ((1 + 0 : ℝ), (1 / 2 : ℝ) • e) := h1.symm.trans (h.trans h2)
    have h4 : (-1 / 2 : ℝ) • e = (1 / 2 : ℝ) • e := congrArg Prod.snd h3
    have h5 : e ≠ 0 := by rintro rfl; simp at he
    have := smul_left_injective ℝ h5 h4
    norm_num at this

/-- **The clause on components is needed in Definition 2.1**: `t ↦ (|t|, 0)` over `[-1, 1]` is piecewise smooth, its
one-sided derivatives at `0` are timelike, in different components of the double cone, and it is not a timelike
curve. -/
theorem minkowski_zigzag_not_isPiecewiseTimelikeCurve (hn : n ≠ 0) :
    IsPiecewiseContMDiff (ℝ × F) n (Icc (-1) 1) (fun t : ℝ ↦ (|t|, (0 : F))) ∧
      (minkowski F).IsTimelike (leftVelocity (E := ℝ × F) (fun t : ℝ ↦ (|t|, (0 : F))) (Icc (-1) 1) 0) ∧
      (minkowski F).IsTimelike (rightVelocity (E := ℝ × F) (fun t : ℝ ↦ (|t|, (0 : F))) (Icc (-1) 1) 0) ∧
      ¬ (minkowski F).IsPiecewiseTimelikeCurve n (Icc (-1) 1) (fun t : ℝ ↦ (|t|, (0 : F))) := by
  have hL : EqOn (fun t : ℝ ↦ (|t|, (0 : F))) (fun s ↦ 0 + s • ((-1 : ℝ), (0 : F))) (Iic 0) := fun t ht ↦ by
    simp [abs_of_nonpos (mem_Iic.1 ht)]
  have hR : EqOn (fun t : ℝ ↦ (|t|, (0 : F))) (fun s ↦ 0 + s • ((1 : ℝ), (0 : F))) (Ici 0) := fun t ht ↦ by
    simp [abs_of_nonneg (mem_Ici.1 ht)]
  obtain ⟨h1, h2⟩ := oneSided_corner hL hR
  refine ⟨(isPiecewiseContMDiff_Icc_iff (by norm_num)).2 ⟨2, fun i ↦ (i : ℝ) - 1, by simp, by norm_num, ?_⟩, ?_, ?_,
    fun h ↦ ?_⟩
  · intro i hi
    refine ⟨by simp, ?_⟩
    interval_cases i
    · refine (contMDiffOn_iff_contDiffOn.2 (ContDiff.contDiffOn (by fun_prop))).congr
        (hL.mono fun s hs ↦ ?_)
      simpa using hs.2
    · refine (contMDiffOn_iff_contDiffOn.2 (ContDiff.contDiffOn (by fun_prop))).congr
        (hR.mono fun s hs ↦ ?_)
      simpa using hs.1
  · rw [h1]
    change minkowskiForm F (-1, 0) (-1, 0) < 0
    simp
  · rw [h2]
    change minkowskiForm F (1, 0) (1, 0) < 0
    simp
  · have h0 : ∀ x y : ℝ × F, x.1 = 1 → y.1 = 0 → ¬ (minkowskiTime F).causality.lt ⊤ x y := by
      intro x y hx hy h
      have := minkowskiTime_norm_lt_of_lt h
      rw [hx, hy] at this
      linarith [norm_nonneg (y.2 - x.2)]
    rcases ((Metric.isPiecewiseTimelikeCurve_iff (minkowskiTime F) hn).1 h).2 with h3 | h3
    · exact h0 _ _ (by simp) (by simp) (h3.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) (s := -1) (s' := 0)
        (by simp) (by simp) (by norm_num))
    · have h4 := h3.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) (s := 0) (s' := 1) (by simp) (by simp) zero_lt_one
      rw [TimeOrientation.reverse_causality] at h4
      exact h0 _ _ (by simp) (by simp) h4

end Lorentz
