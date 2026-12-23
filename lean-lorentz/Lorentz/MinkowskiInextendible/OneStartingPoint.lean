import Lorentz.MinkowskiInextendible.General
import Lorentz.C0Extension

/-!
# The general form of Theorem 3.1 with one starting point is false

Target T-loc-minkowski-c0-inextendible (`programme/roadmap.toml`; layer 3, model C0), part 4. No label is marked. The general form
(`not_extends_of_tendsto_lorentzDist`) asks `d(γ(r), γ(s)) → ∞` as `s → 0` **for every** `r ∈ [-1, 0)`. In the proof of `schwthm:MinkInex`
(Sbierski, arXiv 1507.00601, `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:586, :606`) Step 2.2 is stated from the first point of a curve,

> Let $\lambda : [0, \infty) \to M_{\mathrm{Mink}}$ be a future directed and future inextendible timelike curve. Then $d\big(\lambda(0), \lambda(s)\big) \to
> \infty$ for $s \to \infty$.

and used from `γ(-s₀)`, with `s₀` small and given by the extension: it is applied to a restriction of `γ`. This file shows that the starting point matters.

The example: `N = {t < 3}` in `ℝ × ℝ` with `g = -e^{2y} dt² + dy²` (`funnelMetric`, `Lorentz.TimelikeDiameter.Examples`), and `γ` the vertical segment
from `(-2, 0)` to `(3, 0)`. A curve can go from `y = 0` to a large `y`, where the time counts for much, and come back to `y = 0`, in a time as near to `2` as one
likes, so `d((-2, 0), (t, 0)) = ∞` for every `t > 0`; the proof uses `t = 2`. But `γ` extends to `(3, 0)` in the smooth extension `ℝ × ℝ`. From a point near the end the distance is finite.

* `funnel_isFutureTimelike_iff`: with `u = e^{-y}` the future timelike vectors are those with `|u'| < t'`: `g = u^{-2} (-dt² + du²)`.
* `funnelPast_isFutureOneConnected`: `N` is future one-connected (Definition 2.13), by convex combinations in the coordinates `(t, u)`.
* `funnelPast_counterexample`: `N` is future one-connected, `ℝ × ℝ` is a C^∞-extension of `N`, `γ : [-1, 0) → N` is future-directed,
  `d(γ(-1), γ(s)) → ∞` as `s → 0`, and `γ` extends to `[-1, 0]` as a timelike curve of `ℝ × ℝ`, with its end outside `N`.
* `funnelPast_lorentzDist_le`: along every `γ` as above there is a bound `d(γ(r), γ(s)) ≤ C (s - r)` near the end, by the general form; so for the same
  curve the divergence holds from the first point and not from the points near the end.

## Hypothesis checklist

| hypothesis of `TimeOrientation.IsCkExtension.not_extends_of_tendsto_lorentzDist` | here |
|---|---|
| the extension of Definition 2.15 | ✓ holds, with a smooth metric |
| future one-connected; `γ` future-directed over `[-1, 0)` | ✓ hold |
| `d(γ(r), γ(s)) → ∞` for every `r ∈ [-1, 0)` | holds for `r = -1`, fails for the `r` near `0` |

## SCOPE (disclosed)

* The printed Theorem 3.1 is not concerned: in Minkowski space the distance diverges from every point of `γ`
  (`minkowski_tendsto_lorentzDist_of_futureInextendible`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff ENNReal
set_option maxSynthPendingDepth 3
noncomputable section
namespace Lorentz
variable {n : ℕ∞ω} {a b : ℝ} {c : ℝ → ℝ × ℝ}

/-- With `u = e^{-y}`, so `u' = -e^{-y} y'`: `v` is future timelike if and only if `|u'| < t'`. -/
theorem funnel_isFutureTimelike_iff {p v : ℝ × ℝ} :
    funnelTime.IsFutureTimelike (x := p) v ↔ |Real.exp (-p.2) * v.2| < v.1 := by
  change funnelForm p v v < 0 ∧ funnelForm p (1, 0) v < 0 ↔ _
  rw [funnelForm_apply, funnelForm_apply]
  have h0 := Real.exp_pos (-p.2)
  have h1 : Real.exp (2 * p.2) * Real.exp (-p.2) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h2 := Real.exp_pos (2 * p.2)
  set e := Real.exp (-p.2)
  set f := Real.exp (2 * p.2)
  constructor
  · rintro ⟨h3, h4⟩
    have h5 : 0 < v.1 := by
      have : 0 < f * v.1 := by simpa using h4
      exact (pos_iff_pos_of_mul_pos this).1 h2
    refine abs_lt_of_sq_lt_sq ?_ h5.le
    have h6 : e ^ 2 * (v.2 * v.2) < e ^ 2 * (f * (v.1 * v.1)) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    nlinarith
  · intro h3
    have h5 : 0 < v.1 := (abs_nonneg _).trans_lt h3
    have h6 := sq_lt_sq' (neg_lt_of_abs_lt h3) (lt_of_abs_lt h3)
    refine ⟨?_, by simpa using mul_pos h2 h5⟩
    have h7 : f * (e * v.2) ^ 2 < f * v.1 ^ 2 := by gcongr
    nlinarith

/-- The timelike segments of the plane, by the derivative of the curve. -/
theorem funnel_segment_iff : funnelTime.IsTimelikeSegment n c a b ↔
    ContDiffOn ℝ n c (Icc a b) ∧ ∀ t ∈ Icc a b, |Real.exp (-(c t).2) * (derivWithin c (Icc a b) t).2| < (derivWithin c (Icc a b) t).1 := by
  refine and_congr contMDiffOn_iff_contDiffOn (forall₂_congr fun t _ ↦ ?_)
  refine Iff.trans (iff_of_eq (congrArg (fun v : ℝ × ℝ ↦ funnelTime.IsFutureTimelike (x := c t) v)
    (velocityOn_eq_derivWithin c (Icc a b) t))) funnel_isFutureTimelike_iff

/-- The combination of two curves, straight in the coordinates `(t, e^{-y})`. -/
def funnelMix (s : ℝ) (p q : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - s) * p.1 + s * q.1, -Real.log ((1 - s) * Real.exp (-p.2) + s * Real.exp (-q.2)))

/-- A convex combination of `e^{-x}` and `e^{-y}` is positive. -/
theorem funnelMix_pos {s x y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < (1 - s) * Real.exp (-x) + s * Real.exp (-y) := by
  have h1 := Real.exp_pos (-x); have h2 := Real.exp_pos (-y)
  rcases hs.1.eq_or_lt with rfl | h
  · simpa using h1
  · nlinarith [mul_pos h h2, mul_nonneg (sub_nonneg.2 hs.2) h1.le]

/-- **The cones are convex in the coordinates `(t, e^{-y})`**: the combination of two timelike segments is one. -/
theorem funnel_segment_mix (hn : n ≠ 0) {c₀ c₁ : ℝ → ℝ × ℝ} {s : ℝ} (hab : a < b) (hs : s ∈ Icc (0 : ℝ) 1)
    (h0 : funnelTime.IsTimelikeSegment n c₀ a b) (h1 : funnelTime.IsTimelikeSegment n c₁ a b) :
    funnelTime.IsTimelikeSegment n (fun t ↦ funnelMix s (c₀ t) (c₁ t)) a b := by
  rw [funnel_segment_iff] at h0 h1 ⊢
  have hpos : ∀ t, (1 - s) * Real.exp (-(c₀ t).2) + s * Real.exp (-(c₁ t).2) ≠ 0 := fun t ↦ (funnelMix_pos hs).ne'
  obtain ⟨h0, h0'⟩ := h0
  obtain ⟨h1, h1'⟩ := h1
  refine ⟨?_, fun t ht ↦ ?_⟩
  · exact ((contDiffOn_const.mul h0.fst).add (contDiffOn_const.mul h1.fst)).prodMk
      ((((contDiffOn_const.mul h0.snd.neg.exp).add (contDiffOn_const.mul h1.snd.neg.exp)).log fun t _ ↦ hpos t).neg)
  · have d0 := (h0.differentiableOn hn t ht).hasDerivWithinAt
    have d1 := (h1.differentiableOn hn t ht).hasDerivWithinAt
    have e0 := h0' t ht
    have e1 := h1' t ht
    set v := derivWithin c₀ (Icc a b) t
    set w := derivWithin c₁ (Icc a b) t
    have f0 : HasDerivWithinAt (fun t ↦ (c₀ t).1) v.1 (Icc a b) t := d0.fst
    have f1 : HasDerivWithinAt (fun t ↦ (c₁ t).1) w.1 (Icc a b) t := d1.fst
    have g0 : HasDerivWithinAt (fun t ↦ (c₀ t).2) v.2 (Icc a b) t := d0.snd
    have g1 : HasDerivWithinAt (fun t ↦ (c₁ t).2) w.2 (Icc a b) t := d1.snd
    have h2 := ((f0.const_mul (1 - s)).add (f1.const_mul s)).prodMk
      (((g0.neg.exp.const_mul (1 - s)).add (g1.neg.exp.const_mul s)).log (hpos t)).neg
    have h3 := h2.derivWithin (uniqueDiffOn_Icc hab t ht)
    have h4 : derivWithin (fun t ↦ funnelMix s (c₀ t) (c₁ t)) (Icc a b) t = _ := h3
    rw [h4]
    have hp := funnelMix_pos (x := (c₀ t).2) (y := (c₁ t).2) hs
    simp only [funnelMix, neg_neg, Pi.add_apply, Pi.neg_apply]
    rw [Real.exp_log hp, mul_neg, abs_neg, mul_div_cancel₀ _ hp.ne']
    have h5 : |(1 - s) * (Real.exp (-(c₀ t).2) * -v.2) + s * (Real.exp (-(c₁ t).2) * -w.2)| ≤
        (1 - s) * |Real.exp (-(c₀ t).2) * v.2| + s * |Real.exp (-(c₁ t).2) * w.2| := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul (1 - s), abs_mul s, mul_neg, mul_neg, abs_neg, abs_neg, abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1]
    refine h5.trans_lt ?_
    rcases hs.1.eq_or_lt with rfl | h
    · simpa using e0
    · have := mul_lt_mul_of_pos_left e1 h
      have := mul_le_mul_of_nonneg_left e0.le (sub_nonneg.2 hs.2)
      linarith

/-- The half plane `{t < 3}` with the metric `-e^{2y} dt² + dy²`. -/
def funnelPast : Opens (ℝ × ℝ) := ⟨{p | p.1 < 3}, isOpen_lt continuous_fst continuous_const⟩

/-- **`{t < 3}` is future one-connected** (Definition 2.13): `(s, t) ↦ funnelMix s (γ₀ t) (γ₁ t)` is a timelike homotopy. -/
theorem funnelPast_isFutureOneConnected (hn : n ≠ 0) : (funnelTime.restrict funnelPast).IsFutureOneConnected n := by
  intro p q γ₀ γ₁ h0 h0p h0q h1 h1p h1q
  have k0 := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 ((TimeOrientation.restrict_isFutureDirectedCurve_iff hn).1 h0)).2
  have k1 := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 ((TimeOrientation.restrict_isFutureDirectedCurve_iff hn).1 h1)).2
  classical
  let G : ℝ → ℝ → funnelPast := fun s t ↦
    if h : funnelMix s (γ₀ t).1 (γ₁ t).1 ∈ funnelPast then ⟨_, h⟩ else p
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, funnelMix s (γ₀ t).1 (γ₁ t).1 ∈ funnelPast := fun s hs t ↦ by
    have a0 : (γ₀ t).1.1 < 3 := (γ₀ t).2
    have a1 : (γ₁ t).1.1 < 3 := (γ₁ t).2
    change (1 - s) * _ + s * _ < 3
    rcases hs.1.eq_or_lt with rfl | h
    · simpa using a0
    · nlinarith [mul_lt_mul_of_pos_left a1 h, mul_le_mul_of_nonneg_left a0.le (sub_nonneg.2 hs.2)]
  have hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (G s t).1 = funnelMix s (γ₀ t).1 (γ₁ t).1 := fun s hs t ↦ by
    simp only [G, dif_pos (hmem s hs t)]
  have hself : ∀ s, ∀ x : ℝ × ℝ, funnelMix s x x = x := fun s x ↦ by
    refine Prod.ext (by simp only [funnelMix]; ring) ?_
    simp only [funnelMix]
    rw [← add_mul, sub_add_cancel, one_mul, Real.log_exp, neg_neg]
  refine ⟨h0, h1, h0p.trans h1p.symm, h0q.trans h1q.symm, G, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [IsEmbedding.subtypeVal.continuousOn_iff]
    have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ (γ₀ z.2).1) (Icc 0 1 ×ˢ Icc 0 1) := (k0.continuousOn hn).comp continuousOn_snd fun z hz ↦ hz.2
    have h3 : ContinuousOn (fun z : ℝ × ℝ ↦ (γ₁ z.2).1) (Icc 0 1 ×ˢ Icc 0 1) := (k1.continuousOn hn).comp continuousOn_snd fun z hz ↦ hz.2
    have h4 : ContinuousOn (fun z : ℝ × ℝ ↦ funnelMix z.1 (γ₀ z.2).1 (γ₁ z.2).1) (Icc 0 1 ×ˢ Icc 0 1) := by
      refine ((((continuousOn_const.sub continuousOn_fst).mul h2.fst).add (continuousOn_fst.mul h3.fst))).prodMk
        (ContinuousOn.neg (ContinuousOn.log (((continuousOn_const.sub continuousOn_fst).mul h2.snd.neg.rexp).add
          (continuousOn_fst.mul h3.snd.neg.rexp)) fun z hz ↦ (funnelMix_pos hz.1).ne'))
    exact h4.congr fun z hz ↦ hG z.1 hz.1 z.2
  · refine (TimeOrientation.restrict_isFutureDirectedCurve_iff hn).2 ?_
    rw [show (fun t ↦ (G s t).1) = fun t ↦ funnelMix s (γ₀ t).1 (γ₁ t).1 from funext (hG s hs)]
    refine (TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, ordConnected_Icc,
      fun t ht r hr hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩
    · obtain ⟨a, ha, h2⟩ := k0.left t ht r hr hrt
      obtain ⟨b, hb, h3⟩ := k1.left t ht r hr hrt
      have h4 : max a b < t := max_lt ha.2 hb.2
      exact ⟨max a b, ⟨ha.1.trans (le_max_left _ _), h4⟩, funnel_segment_mix hn h4 hs (h2.mono hn (le_max_left _ _) h4 le_rfl)
        (h3.mono hn (le_max_right _ _) h4 le_rfl)⟩
    · obtain ⟨a, ha, h2⟩ := k0.right t ht r hr hrt
      obtain ⟨b, hb, h3⟩ := k1.right t ht r hr hrt
      have h4 : t < min a b := lt_min ha.1 hb.1
      exact ⟨min a b, ⟨h4, (min_le_left _ _).trans ha.2⟩, funnel_segment_mix hn h4 hs (h2.mono hn le_rfl h4 (min_le_left _ _))
        (h3.mono hn le_rfl h4 (min_le_right _ _))⟩
  · refine Subtype.ext ((hG s hs 0).trans ?_); rw [h1p, h0p, hself]
  · refine Subtype.ext ((hG s hs 1).trans ?_); rw [h1q, h0q, hself]
  · refine Subtype.ext ((hG 0 (by simp) t).trans ?_)
    refine Prod.ext (by simp [funnelMix]) (by simp [funnelMix])
  · refine Subtype.ext ((hG 1 (by simp) t).trans ?_)
    refine Prod.ext (by simp [funnelMix]) (by simp [funnelMix])

/-- The vertical lines `s ↦ (k s + l, 0)`, `k > 0`, are future-directed timelike curves. -/
theorem funnel_vertical (hn : n ≠ 0) {k : ℝ} (hk : 0 < k) (l : ℝ) {I : Set ℝ} (hI : I.OrdConnected) (hI' : I.Nontrivial) :
    funnelTime.IsFutureDirectedCurve n I fun s ↦ (k * s + l, 0) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ((k * s + l, 0) : ℝ × ℝ)) (k, 0) t := fun t ↦
    (by simpa using ((hasDerivAt_id t).const_mul k).add_const l : HasDerivAt (fun s : ℝ ↦ k * s + l) k t).prodMk (hasDerivAt_const t 0)
  have hs : ∀ {a b : ℝ}, a < b → funnelTime.IsTimelikeSegment n (fun s ↦ (k * s + l, 0)) a b := fun hab ↦
    funnel_segment_iff.2 ⟨by fun_prop, fun t ht ↦ by
      rw [(hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]; simpa using hk⟩
  exact (TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨hI', hI, fun t _ r _ hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hs hrt⟩,
    fun t _ r _ hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hs hrt⟩⟩

/-- **One starting point is not enough.** `N = {t < 3}` is future one-connected, `γ` is a future-directed timelike curve of `N` over
`[-1, 0)` with `d(γ(-1), γ(s)) → ∞` as `s → 0`, and `γ` extends as a timelike curve of the smooth extension `ℝ × ℝ`, with its end
outside `N`. -/
theorem funnelPast_counterexample (hn : n ≠ 0) : (funnelTime.restrict funnelPast).IsFutureOneConnected n ∧
    (funnelTime.restrict funnelPast).IsCkExtension funnelMetric ⊤ Subtype.val ∧
    ∃ γ : ℝ → funnelPast, (funnelTime.restrict funnelPast).IsFutureDirectedCurve n (Ico (-1) 0) γ ∧
      Tendsto (fun s ↦ (funnelTime.restrict funnelPast).lorentzDist n (γ (-1)) (γ s)) (𝓝[<] 0) (𝓝 ⊤) ∧
      ∃ γ' : ℝ → ℝ × ℝ, funnelMetric.IsPiecewiseTimelikeCurve n (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ (γ s).1) (Ico (-1) 0) ∧
        γ' 0 ∉ funnelPast := by
  classical
  let γ : ℝ → funnelPast := fun s ↦ if h : (5 * s + 3 : ℝ) < 3 then ⟨(5 * s + 3, 0), h⟩ else ⟨(0, 0), by change (0 : ℝ) < 3; norm_num⟩
  have hγ : ∀ s < 0, (γ s).1 = (5 * s + 3, 0) := fun s hs ↦ by simp only [γ, dif_pos (show 5 * s + 3 < 3 by linarith)]
  have hN : (Ico (-1 : ℝ) 0).Nontrivial := ⟨-1, by simp, -1 / 2, by norm_num, by norm_num⟩
  have h1 : (funnelTime.restrict funnelPast).IsFutureDirectedCurve n (Ico (-1) 0) γ := by
    refine (TimeOrientation.restrict_isFutureDirectedCurve_iff hn).2 ((TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨hN, ?_⟩)
    exact ((TimeOrientation.isFutureDirectedCurve_iff hn).1 (funnel_vertical hn (by norm_num : (0 : ℝ) < 5) 3 ordConnected_Ico hN)).2.congr
      fun s hs ↦ hγ s hs.2
  haveI : ConnectedSpace funnelPast := by
    refine Subtype.connectedSpace ⟨⟨(0, 0), by change (0 : ℝ) < 3; norm_num⟩, Convex.isPreconnected ?_⟩
    exact (convex_Iio (3 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  refine ⟨funnelPast_isFutureOneConnected hn, Metric.isCkExtension_opens (isSettingManifold_minkowski ℝ) funnelMetric_isCkMetric
    (funnelMetric_isCkMetric.restrict _) (fun h ↦ ?_) _, γ, h1, ?_, fun s ↦ (5 * s + 3, 0),
    (funnel_vertical hn (by norm_num : (0 : ℝ) < 5) 3 ordConnected_Icc ⟨-1, by simp, 0, by simp, by norm_num⟩).1,
    fun s hs ↦ (hγ s hs.2).symm, fun h ↦ ?_⟩
  · have : ((3, 0) : ℝ × ℝ) ∈ (funnelPast : Set (ℝ × ℝ)) := h ▸ mem_univ _
    exact lt_irrefl (3 : ℝ) this
  · -- `d = ∞` from `t = 2` on
    have hd : (funnelTime.restrict funnelPast).lorentzDist n (γ (-1)) (γ (-1 / 5)) = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      have h0 : 0 < Real.exp (-(4 * r)) := Real.exp_pos _
      have h1 : Real.exp (-(4 * r)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
      have h2 := TimeOrientation.ofReal_lorentzLength_le_restrict (U := funnelPast) hn (show (-2 : ℝ) < 2 by norm_num)
        ((TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨⟨-2, by simp, 2, by simp, by norm_num⟩,
          funnelCurve_isPiecewiseTimelike h0 h1 hn⟩) (fun t ht ↦ by change t < 3; linarith [ht.2])
      have e1 : (⟨funnelCurve (Real.exp (-(4 * r))) (-2), by change (-2 : ℝ) < 3; norm_num⟩ : funnelPast) = γ (-1) :=
        Subtype.ext ((funnelCurve_two (-2) (by norm_num)).trans (by rw [hγ _ (by norm_num)]; norm_num))
      have e2 : (⟨funnelCurve (Real.exp (-(4 * r))) 2, by change (2 : ℝ) < 3; norm_num⟩ : funnelPast) = γ (-1 / 5) :=
        Subtype.ext ((funnelCurve_two 2 (by norm_num)).trans (by rw [hγ _ (by norm_num)]; norm_num))
      rw [e1, e2] at h2
      refine le_trans ?_ h2
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (funnel_log_le_lorentzLength h0 h1))
      rw [Real.log_div two_ne_zero h0.ne', Real.log_exp]
      linarith [Real.log_pos one_lt_two]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 / 5 : ℝ) < 0 by norm_num)] with s hs
    have hc := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 h1).2
    have hlt : ∀ x ∈ Ico (-1 : ℝ) 0, ∀ y ∈ Ico (-1 : ℝ) 0, x < y → (funnelTime.restrict funnelPast).CurveLt n (γ x) (γ y) :=
      fun x hx y hy hxy ↦ (TimeOrientation.curveLt_iff hn).2 (hc.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hx hy hxy)
    have hm : (-1 / 5 : ℝ) ∈ Ico (-1 : ℝ) 0 := by norm_num
    have h3 := TimeOrientation.lorentzDist_add_le hn (hlt (-1) (by simp) _ hm (by norm_num))
      (hlt _ hm s ⟨by linarith [hs.1], hs.2⟩ hs.1)
    rw [hd, top_add] at h3
    exact (top_le_iff.1 h3).symm
  · have h2 : (5 * 0 + 3 : ℝ) < 3 := h
    norm_num at h2
/-- **From the points near the end the distance is finite**: along every future-directed timelike curve `γ : [-1, 0) → {t < 3}` that extends to `[-1, 0]` as a
timelike curve of the plane, `d(γ(r), γ(s)) ≤ C (s - r)` for `r₀ ≤ r < s < 0`, with some `r₀ < 0` and `C`. So for the curve of `funnelPast_counterexample`
`d(γ(r), γ(s)) → ∞` is true for `r = -1` and false for `r` near `0`. -/
theorem funnelPast_lorentzDist_le {γ : ℝ → funnelPast} (hγ : (funnelTime.restrict funnelPast).IsFutureDirectedCurve ∞ (Ico (-1) 0) γ)
    (hext : ∃ γ' : ℝ → ℝ × ℝ, funnelMetric.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ (γ s).1) (Ico (-1) 0)) :
    ∃ r₀ ∈ Ico (-1 : ℝ) 0, ∃ C > (0 : ℝ), ∀ r s, r₀ ≤ r → r < s → s < 0 →
      (funnelTime.restrict funnelPast).lorentzDist ∞ (γ r) (γ s) ≤ ENNReal.ofReal (C * (s - r)) :=
  exists_lorentzDist_le_of_extends (k := ⊤) (by simp) (funnelMetric.restrict_isIsometricMap funnelPast) contMDiff_subtype_val
    (funnelPast_isFutureOneConnected (by simp)) hγ hext

end Lorentz
