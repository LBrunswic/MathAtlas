import Lorentz.SpacelikeDiameter.Examples
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Why the coordinate diameter of `B` is taken by the curves in `B`

Target T-loc-spacelike-diameter-finite (`programme/roadmap.toml`; layer 3, model C0). No label is marked. Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`.

In Definition 5.2, `diam_e(B)` is « the diameter of $B \subseteq \R^d$ with respect to the standard Euclidean metric $e$ » (`:1129`; in the introduction, `:164`, «
$B \subseteq \R^d$ has finite diameter with respect to the Euclidean metric on $\R^d$ »). The paper means the diameter of `(B, e)` by the lengths of the curves in
`B`, as for `Σ` in Definition 5.1: the proof of Theorem 5.3 takes a curve **in `B_k`** of coordinate length at most `diam_e(B_k) + 1` (`:1221–1223`). The words
alone could also be taken as `sup ‖x - y‖`. This file shows that the difference matters: with `sup ‖x - y‖` the bound of the theorem would not hold.

* `spiralStrip`: `{ρ e^{iθ} | θ > 0, e^{-θ}/2 < ρ - 1 < e^{-θ}} ⊆ ℂ`: open, connected, bounded; the angle `θ` is unbounded on it and grows by at
  most the length of a curve, so `pathDiam_spiralStrip`: its diameter for curves is `∞`.
* `exists_subsetDiam_lt_top_spacelikeDiam_eq_top`: a globally hyperbolic open subset of `ℝ^{1+2}` with Cauchy hypersurface `{0} × P`, `P` the strip, covered by one
  chart that has the properties of Definition 5.2 with `sup ‖x - y‖` for `diam_e(B)`; `diam_s = ∞`.

## Hypothesis checklist

| hypothesis of Theorem 5.3 | here |
|---|---|
| connected, globally hyperbolic (Definition 2.12), continuous metric | ✓ proved; the metric is flat |
| a finite collection of regular flow charts that covers `N` | one chart, with `sup_{x, y ∈ B} ‖x - y‖ < ∞` |

## SCOPE (disclosed)

* `d = 2`. Nothing is proved with `sup ‖x - y‖` for `d = 1`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

/-! ## 1. A bounded, connected, open set of the plane of infinite diameter for its curves -/

/-- The logarithms of the points of the spiral strip, `w = log ρ + iθ`: `θ > 0`, `e^{-θ}/2 < ρ - 1 < e^{-θ}`. -/
def stripLog : Set ℂ := {w | 0 < w.im ∧ Real.exp (-w.im) / 2 < Real.exp w.re - 1 ∧ Real.exp w.re - 1 < Real.exp (-w.im)}

/-- **The spiral strip** `{ρ e^{iθ} | θ > 0, e^{-θ}/2 < ρ - 1 < e^{-θ}}`: it winds infinitely often round the unit circle. -/
def spiralStrip : Set ℂ := Complex.exp '' stripLog

theorem isOpen_stripLog : IsOpen stripLog :=
  have h1 : Continuous fun w : ℂ ↦ Real.exp (-w.im) := Real.continuous_exp.comp Complex.continuous_im.neg
  have h2 : Continuous fun w : ℂ ↦ Real.exp w.re - 1 := (Real.continuous_exp.comp Complex.continuous_re).sub continuous_const
  (isOpen_lt continuous_const Complex.continuous_im).inter ((isOpen_lt (h1.div_const 2) h2).inter (isOpen_lt h2 h1))

theorem isOpen_spiralStrip : IsOpen spiralStrip := by
  refine (?_ : IsOpenMap Complex.exp) _ isOpen_stripLog
  exact IsOpenMap.of_nhds_le fun w ↦ ((Complex.hasStrictDerivAt_exp w).map_nhds_eq (Complex.exp_ne_zero w)).ge

/-- The strip does not meet itself: the turns are disjoint. -/
theorem injOn_exp_stripLog : InjOn Complex.exp stripLog := by
  have key : ∀ w ∈ stripLog, ∀ w' ∈ stripLog, ∀ n : ℤ, w = w' + n * (2 * Real.pi * Complex.I) → n ≤ 0 := by
    rintro w ⟨h0, h1, h2⟩ w' ⟨h0', h1', h2'⟩ n hn
    by_contra hpos
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast not_le.1 hpos
    have hre : w.re = w'.re := by rw [hn]; simp
    have him : w.im = w'.im + n * (2 * Real.pi) := by rw [hn]; simp
    have h3 : w'.im + 1 ≤ w.im := by rw [him]; nlinarith [Real.pi_gt_three]
    have h4 : Real.exp (-w.im) ≤ Real.exp (-w'.im) * Real.exp (-1) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.exp_one_gt_d9; norm_num; linarith
    have h6 := Real.exp_pos (-w'.im)
    rw [hre] at h2
    nlinarith
  intro w hw w' hw' he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h1 := key w hw w' hw' n hn
  have h2 := key w' hw' w hw (-n) (by rw [hn]; push_cast; ring)
  have h3 : n = 0 := by omega
  rw [hn, h3]; simp

theorem one_lt_norm_of_mem_spiralStrip {z : ℂ} (hz : z ∈ spiralStrip) : 1 < ‖z‖ ∧ ‖z‖ < 2 := by
  obtain ⟨w, ⟨h0, h1, h2⟩, rfl⟩ := hz
  rw [Complex.norm_exp]
  have h3 := Real.exp_pos (-w.im)
  have h4 : Real.exp (-w.im) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact ⟨by linarith, by linarith⟩

theorem isConnected_spiralStrip : IsConnected spiralStrip := by
  -- the image of `(0, ∞) × (1/2, 1)`
  let Φ : ℝ × ℝ → ℂ := fun p ↦ ((1 + p.2 * Real.exp (-p.1) : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I)
  have h1 : IsConnected (Ioi (0 : ℝ) ×ˢ Ioo (1 / 2 : ℝ) 1) := isConnected_Ioi.prod (isConnected_Ioo (by norm_num))
  have h2 : Φ '' (Ioi (0 : ℝ) ×ˢ Ioo (1 / 2 : ℝ) 1) = spiralStrip := by
    ext z
    constructor
    · rintro ⟨⟨θ, u⟩, ⟨hθ, hu⟩, rfl⟩
      have hθ' : 0 < θ := hθ
      have h3 := Real.exp_pos (-θ)
      have h4 : 0 < 1 + u * Real.exp (-θ) := by have := hu.1; positivity [show (0 : ℝ) < u by linarith [hu.1]]
      refine ⟨⟨Real.log (1 + u * Real.exp (-θ)), θ⟩, ⟨hθ', ?_, ?_⟩, ?_⟩
      · change _ < Real.exp (Real.log _) - 1
        rw [Real.exp_log h4]; nlinarith [hu.1]
      · change Real.exp (Real.log _) - 1 < _
        rw [Real.exp_log h4]; nlinarith [hu.2]
      · have h5 : (⟨Real.log (1 + u * Real.exp (-θ)), θ⟩ : ℂ) = (Real.log (1 + u * Real.exp (-θ)) : ℝ) + θ * Complex.I := by
          apply Complex.ext <;> simp
        rw [h5, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h4]
    · rintro ⟨w, ⟨h0, h3, h4⟩, rfl⟩
      have h5 := Real.exp_pos (-w.im)
      refine ⟨(w.im, (Real.exp w.re - 1) * Real.exp w.im), ⟨h0, ?_⟩, ?_⟩
      · have h6 : Real.exp (-w.im) * Real.exp w.im = 1 := by rw [← Real.exp_add]; simp
        have h7 := Real.exp_pos w.im
        constructor
        · change 1 / 2 < (Real.exp w.re - 1) * Real.exp w.im; nlinarith
        · change (Real.exp w.re - 1) * Real.exp w.im < 1; nlinarith
      · change ((1 + (Real.exp w.re - 1) * Real.exp w.im * Real.exp (-w.im) : ℝ) : ℂ) * Complex.exp (w.im * Complex.I) = _
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, add_sub_cancel, Complex.ofReal_exp, ← Complex.exp_add,
          Complex.re_add_im]
  rw [← h2]
  exact h1.image Φ (by fun_prop : Continuous Φ).continuousOn

/-- The angle `θ > 0` along the strip, not reduced modulo `2π`. -/
def spiralAngle (z : ℂ) : ℝ := (invFunOn Complex.exp stripLog z).im

theorem spiralAngle_exp {w : ℂ} (hw : w ∈ stripLog) : spiralAngle (Complex.exp w) = w.im := by
  have h1 : Complex.exp w ∈ Complex.exp '' stripLog := mem_image_of_mem _ hw
  rw [spiralAngle, injOn_exp_stripLog (invFunOn_mem h1) hw (invFunOn_eq h1)]

/-- Near a point `z₀` of the strip the angle is the imaginary part of a branch of the logarithm. -/
theorem spiralAngle_eventuallyEq {w : ℂ} (hw : w ∈ stripLog) :
    spiralAngle =ᶠ[𝓝 (Complex.exp w)] fun z ↦ (w + Complex.log (z / Complex.exp w)).im := by
  have h0 := Complex.exp_ne_zero w
  have hcont : ContinuousAt (fun z ↦ w + Complex.log (z / Complex.exp w)) (Complex.exp w) := by
    refine continuousAt_const.add (ContinuousAt.clog (by fun_prop) ?_)
    rw [div_self h0]; exact Complex.one_mem_slitPlane
  have h1 : ∀ᶠ z in 𝓝 (Complex.exp w), w + Complex.log (z / Complex.exp w) ∈ stripLog := by
    refine hcont.eventually (p := fun z ↦ z ∈ stripLog) (isOpen_stripLog.mem_nhds ?_)
    change w + Complex.log (Complex.exp w / Complex.exp w) ∈ stripLog
    rw [div_self h0, Complex.log_one, add_zero]; exact hw
  filter_upwards [h1, isOpen_ne.mem_nhds h0] with z hz hz0
  have h2 : Complex.exp (w + Complex.log (z / Complex.exp w)) = z := by
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hz0 h0)]; field_simp
  have h3 := spiralAngle_exp hz
  rwa [h2] at h3

theorem contDiffAt_spiralAngle {w : ℂ} (hw : w ∈ stripLog) : ContDiffAt ℝ ∞ spiralAngle (Complex.exp w) := by
  have h0 := Complex.exp_ne_zero w
  refine ContDiffAt.congr_of_eventuallyEq ?_ (spiralAngle_eventuallyEq hw)
  have h1 : ContDiffAt ℂ ∞ (fun z ↦ w + Complex.log (z / Complex.exp w)) (Complex.exp w) := by
    refine contDiffAt_const.add (ContDiffAt.comp (g := Complex.log) (f := fun z ↦ z / Complex.exp w) _ ?_
      (contDiffAt_id.div_const _))
    refine Complex.contDiffAt_log ?_
    rw [div_self h0]; exact Complex.one_mem_slitPlane
  exact Complex.imCLM.contDiff.contDiffAt.comp _ (h1.restrict_scalars ℝ)

/-- The derivative of the angle is `v ↦ Im (v / z₀)`. -/
theorem hasFDerivAt_spiralAngle {w : ℂ} (hw : w ∈ stripLog) : ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt spiralAngle L (Complex.exp w) ∧ ∀ v, ‖L v‖ ≤ ‖v‖ := by
  have h0 := Complex.exp_ne_zero w
  have h1 : HasDerivAt (fun z ↦ w + Complex.log (z / Complex.exp w)) (1 / Complex.exp w) (Complex.exp w) := by
    have h2 : HasDerivAt (fun z : ℂ ↦ z / Complex.exp w) (1 / Complex.exp w) (Complex.exp w) := (hasDerivAt_id _).div_const _
    have h3 := (h2.clog (by rw [div_self h0]; exact Complex.one_mem_slitPlane)).const_add w
    rwa [div_self h0, div_one] at h3
  have h2 := (Complex.imCLM.hasFDerivAt.comp (Complex.exp w) (h1.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq (spiralAngle_eventuallyEq hw)
  refine ⟨_, h2, fun v ↦ ?_⟩
  have h3 := (one_lt_norm_of_mem_spiralStrip (mem_image_of_mem _ hw)).1
  change ‖(v • (1 / Complex.exp w)).im‖ ≤ ‖v‖
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_smul, norm_div, norm_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [div_le_one (by linarith)]; exact h3.le)

theorem image_spiralAngle : spiralAngle '' spiralStrip = Ioi 0 := by
  ext θ
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [spiralAngle_exp hw]; exact hw.1
  · intro hθ
    have hθ' : 0 < θ := hθ
    have h3 := Real.exp_pos (-θ)
    have h4 : 0 < 1 + 3 / 4 * Real.exp (-θ) := by positivity
    have hw : (⟨Real.log (1 + 3 / 4 * Real.exp (-θ)), θ⟩ : ℂ) ∈ stripLog := by
      refine ⟨hθ', ?_, ?_⟩
      · change _ < Real.exp (Real.log _) - 1
        rw [Real.exp_log h4]; linarith
      · change Real.exp (Real.log _) - 1 < _
        rw [Real.exp_log h4]; linarith
    exact ⟨_, mem_image_of_mem _ hw, spiralAngle_exp hw⟩

/-- **The curves of the strip that join its points have unbounded lengths.** -/
theorem pathDiam_spiralStrip : pathDiam (normSpeed ℂ) spiralStrip = ⊤ := by
  have h1 := pathDiam_image_le (K := 1) (f := spiralAngle) (ℓ := normSpeed ℂ) (ℓ' := normSpeed ℝ) one_ne_zero isOpen_spiralStrip
    (by
      rintro _ ⟨w, hw, rfl⟩
      exact (contDiffAt_spiralAngle hw).contMDiffAt.contMDiffWithinAt)
    (by
      rintro _ ⟨w, hw, rfl⟩ v
      obtain ⟨L, hL, hLv⟩ := hasFDerivAt_spiralAngle hw
      rw [NNReal.coe_one, one_mul]
      refine le_trans (le_of_eq ?_) (hLv v)
      exact congrArg (fun T : ℂ →L[ℝ] ℝ ↦ ‖T v‖) (hL.hasMFDerivAt.mfderiv))
  rw [image_spiralAngle, ENNReal.coe_one, one_mul] at h1
  refine top_le_iff.1 (le_trans ?_ (ediam_le_pathDiam.trans h1))
  by_contra hlt
  have h2 := _root_.Metric.isBounded_iff_ediam_ne_top.2 (fun h ↦ hlt (h ▸ le_rfl) : _root_.Metric.ediam (Ioi (0 : ℝ)) ≠ ⊤)
  exact not_bddAbove_Ioi (0 : ℝ) h2.bddAbove

/-- **A bounded, connected, open subset of `ℝ²` in which points are at arbitrarily large distances for the curves of the subset.** -/
theorem exists_bounded_pathDiam_eq_top : ∃ P : Opens (EuclideanSpace ℝ (Fin 2)), IsConnected (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
    _root_.Metric.ediam (P : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ ∧
    pathDiam (normSpeed (EuclideanSpace ℝ (Fin 2))) (P : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hPo : IsOpen (L '' spiralStrip) := L.toHomeomorph.isOpenMap _ isOpen_spiralStrip
  have himg : L.symm '' (L '' spiralStrip) = spiralStrip := by
    rw [← image_comp]; simp
  refine ⟨⟨L '' spiralStrip, hPo⟩, isConnected_spiralStrip.image _ L.continuous.continuousOn, ?_, ?_⟩
  · change _root_.Metric.ediam (L '' spiralStrip) < ⊤
    rw [L.isometry.ediam_image]
    refine lt_top_iff_ne_top.2 (Bornology.IsBounded.ediam_ne_top ((_root_.Metric.isBounded_ball (x := (0 : ℂ)) (r := 2)).subset fun z hz ↦ ?_))
    exact mem_ball_zero_iff.2 (one_lt_norm_of_mem_spiralStrip hz).2
  · have h1 := pathDiam_image_le (K := 1) (f := L.symm) (ℓ := normSpeed (EuclideanSpace ℝ (Fin 2))) (ℓ' := normSpeed ℂ) one_ne_zero hPo
      L.symm.contDiff.contMDiff.contMDiffOn fun x _ v ↦ by
        rw [NNReal.coe_one, one_mul]
        have h2 : HasFDerivAt L.symm (L.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) x :=
          L.symm.toContinuousLinearEquiv.hasFDerivAt
        exact (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ ↦ ‖T v‖) h2.hasMFDerivAt.mfderiv).trans_le (L.symm.norm_map v).le
    rw [himg, ENNReal.coe_one, one_mul, pathDiam_spiralStrip] at h1
    exact top_le_iff.1 h1

/-! ## 2. A spacetime over the strip -/

/-- **A bounded base `B` is not enough** (`d = 2`): with `sup ‖x - y‖` in place of `diam_e(B)` in Definition 5.2 the bound of Theorem 5.3 would not hold. A connected,
globally hyperbolic open subset `W` of the Minkowski space `ℝ^{1+2}`, with one chart that covers `W` and has all the properties of Definition 5.2 in
this form, and with infinite spacelike diameter. `W` is a development of the spiral strip `{0} × P`; its chart is the restriction of the standard
coordinates. -/
theorem exists_subsetDiam_lt_top_spacelikeDiam_eq_top : ∃ W : Opens (ℝ × EuclideanSpace ℝ (Fin 2)), ConnectedSpace W ∧
    ((minkowskiTime (EuclideanSpace ℝ (Fin 2))).restrict W).HasCauchyHypersurface ∧
    (∃ ψ : OpenPartialHomeomorph W (CoordSpace 2), ψ.source = univ ∧
      ((minkowski (EuclideanSpace ℝ (Fin 2))).restrict W).IsRegularFlowChartSubset ψ) ∧
    ((minkowskiTime (EuclideanSpace ℝ (Fin 2))).restrict W).spacelikeDiam = ⊤ := by
  obtain ⟨P, h1, h2, h3⟩ := exists_bounded_pathDiam_eq_top
  obtain ⟨W, h4, h5, ⟨ψ, I, h6, h7⟩, h8⟩ := exists_dev one_le_two P h1
  exact ⟨W, h4, h5, ⟨ψ, h6, P, I, h7, h2⟩, top_le_iff.1 (h3 ▸ h8)⟩

end Lorentz
