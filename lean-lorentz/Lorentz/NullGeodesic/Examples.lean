import Lorentz.NullGeodesic.Achronal
import Causal.Flat.Achronal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Null geodesics: the light cone of Minkowski space, a corner, a curve that stops

Target T-lor-null-geodesics (`programme/roadmap.toml`; layer 3), instances. No label is marked.

* `Lorentz.lightCone_isAchronal`: the future light cone `{(t, x) | t = |x|}` of the origin is achronal in `ℝ × F`.
  It is not open (not proved here).
* `Lorentz.lightCone_curve`: **a causal curve in the light cone, continuous only, runs along a straight null
  segment contained in the cone**, up to its parameter: `c(t) = c(a) + φ(t) (c(b) - c(a))`.
* `Lorentz.minkowski_corner`: the broken null line `(0, 0) → (1, 1) → (2, 0)` gives `(0, 0) ≪ (2, 0)`, by
  `TimeOrientation.lt_of_corner`.
* `Lorentz.stopping_null_curve`: `t ↦ (max t 0, max t 0)` over `[-1, 1]` is a causal curve in the light cone, a null
  geodesic up to its parameter, **not injective and not differentiable at `0`**: « up to its parameter » cannot
  be dropped, for the causal curves of ETT.
* `Lorentz.boundary_instance`: **two metrics that agree on the half-plane `t ≤ x` only**, `-dt² + dx²` and
  `-dt² + (1 + f) dx²`, with different cones for `t > x`; `O = {t < x}`, and `A = {t = x}` is in the closure of
  `O`: the causal curves of the first in `A` are causal curves of the second, and `t ↦ (t, t)` is a null geodesic
  of both.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `F` finite-dimensional | ✓ carried, for `≤` |

## SCOPE (disclosed)

* The metric is Minkowski's, except the second one of `boundary_instance`; there the curves are in `{t = x}`, where that
  metric and its first derivatives are Minkowski's. So the instances test the statements, not the curvature.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The velocity of an affine line of a vector space. -/
theorem velocityOn_affine {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] (a b : G) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (Metric.velocityOn (E := G) (fun s : ℝ ↦ a + s • b) (Icc 0 1) t : G) = b := by
  refine Metric.velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc_zero_one t ht) ?_
  have h := (((hasDerivAt_id t).smul_const b).const_add a).hasDerivWithinAt (s := Icc 0 1)
  rw [one_smul] at h
  exact h.hasFDerivWithinAt.hasMFDerivWithinAt

variable [FiniteDimensional ℝ F]

theorem minkowski_le_iff {x y : ℝ × F} : (minkowskiTime F).causality.le ⊤ x y ↔ ‖y.2 - x.2‖ ≤ y.1 - x.1 :=
  minkowski_convex_le_iff (V := ⊤) convex_univ trivial trivial

/-- `≪` of Minkowski space: the open light cone. -/
theorem minkowski_lt_iff {x y : ℝ × F} : (minkowskiTime F).causality.lt ⊤ x y ↔ ‖y.2 - x.2‖ < y.1 - x.1 := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  rw [(minkowski_isConvexNormal 1 (⊤ : Opens (ℝ × F)).isOpen convex_univ).lt_iff one_ne_zero
    (minkowski_isCkMetric F 2) trivial trivial]
  change minkowskiForm F (y - x) (y - x) < 0 ∧ minkowskiForm F (1, 0) (y - x) < 0 ↔ _
  simp only [minkowskiForm_apply, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_mul_norm,
    inner_zero_left]
  have h1 := norm_nonneg (y.2 - x.2)
  constructor
  · rintro ⟨h2, h3⟩
    nlinarith
  · intro h2
    exact ⟨by nlinarith, by linarith⟩

/-- A continuous curve of Minkowski space whose points are in the light cones of each other is a causal curve. -/
theorem minkowski_causalCurveOn {c : ℝ → ℝ × F} {a b : ℝ} (hc : ContinuousOn c (Icc a b))
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1) :
    (minkowskiTime F).causality.CausalCurveOn ⊤ c a b := by
  refine ⟨fun _ _ ↦ trivial, fun t ht N _ htN ↦ ?_⟩
  obtain ⟨r, hr, hrN⟩ := _root_.Metric.isOpen_iff.1 N.isOpen _ htN
  let V : Opens (ℝ × F) := ⟨_root_.Metric.ball (c t) r, _root_.Metric.isOpen_ball⟩
  obtain ⟨ε, hε, h1⟩ := _root_.Metric.mem_nhdsWithin_iff.1 (hc t ht (_root_.Metric.ball_mem_nhds _ hr))
  refine ⟨t - ε, t + ε, by linarith, by linarith, fun s hs s' hs' h2 h3 h4 ↦ ?_⟩
  have hV : ∀ q ∈ Icc a b, t - ε < q → q < t + ε → c q ∈ V := fun q hq h5 h6 ↦ h1 ⟨by
    rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩, hq⟩
  exact (minkowskiTime F).causality.le_mono (show V ≤ N from hrN)
    ((minkowski_convex_le_iff (convex_ball _ _) (hV s hs h2 (h3.trans h4)) (hV s' hs' (h2.trans h3) h4)).2
      (h s hs s' hs' h3.le))

/-! ### The light cone -/

variable (F) in
omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The future light cone of the origin. -/
def lightCone : Set (ℝ × F) := {p | p.1 = ‖p.2‖}

/-- **The light cone is achronal.** -/
theorem lightCone_isAchronal : (minkowskiTime F).causality.IsAchronal (lightCone F) := by
  intro x hx y hy h
  rw [minkowski_lt_iff, show x.1 = ‖x.2‖ from hx, show y.1 = ‖y.2‖ from hy] at h
  exact absurd (norm_sub_norm_le y.2 x.2) (not_le.2 h)

/-- **The causal curves in the light cone are null segments**: between two times where it is not constant, a
causal curve with values in the cone, assumed continuous only, is a monotone parametrisation of the segment
between its ends; this segment is null and contained in the cone. -/
theorem lightCone_curve {I : Set ℝ} {c : ℝ → ℝ × F} (hc : (minkowskiTime F).causality.CausalCurveIn ⊤ I c)
    (hcA : MapsTo c I (lightCone F)) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (hne : ∃ t ∈ Icc a b, c t ≠ c a) :
    ‖(c b).2 - (c a).2‖ = (c b).1 - (c a).1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, c a + s • (c b - c a) ∈ lightCone F) ∧
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc a b) ∧ MonotoneOn φ (Icc a b) ∧ φ a = 0 ∧ φ b = 1 ∧
        ∀ t ∈ Icc a b, c t = c a + φ t • (c b - c a) := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨γ, φ, hγ, -, hγA, -, h1, h2, h3, h4, e⟩ := TimeOrientation.exists_isNullGeodesicOn_of_achronal
    (minkowski_isCkMetric F 2) lightCone_isAchronal hc hcA ha hb hab hne
  obtain ⟨p, q, hpq⟩ := (minkowski_isGeodesicOn_iff ordConnected_Icc).1 hγ.1
  have ea : c a = p := by rw [e a (left_mem_Icc.2 hab), h3, hpq 0 (by simp), zero_smul, add_zero]
  have eb : c b = p + q := by rw [e b (right_mem_Icc.2 hab), h4, hpq 1 (by simp), one_smul]
  have eq : c b - c a = q := by rw [ea, eb, add_sub_cancel_left]
  have hle := minkowski_le_iff.1 ((hc.curve a ha b hb).le_of_le le_rfl hab le_rfl)
  have hnlt := fun h ↦ lightCone_isAchronal (F := F) _ (hcA ha) _ (hcA hb) (minkowski_lt_iff.2 h)
  refine ⟨le_antisymm hle (not_lt.1 hnlt), fun s hs ↦ ?_, φ, h1, h2, h3, h4, fun t ht ↦ ?_⟩
  · rw [eq, ea, ← hpq s hs]; exact hγA hs
  · have h5 : φ t ∈ Icc (0 : ℝ) 1 := by
      rw [← TimeOrientation.image_Icc_of_monotoneOn hab h1 h2 h3 h4]; exact mem_image_of_mem φ ht
    rw [eq, ea, ← hpq _ h5, e t ht]

/-! ### A corner -/

/-- **A broken null line gives `≪`**: from `(0, 0)` to `(1, 1)`, then to `(2, 0)`. An instance of
`TimeOrientation.lt_of_corner`. -/
theorem minkowski_corner : (minkowskiTime ℝ).causality.lt ⊤ ((0, 0) : ℝ × ℝ) (2, 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hv₁ := velocityOn_affine ((0, 0) : ℝ × ℝ) (1, 1) h1
  have hv₂ := velocityOn_affine ((1, 1) : ℝ × ℝ) (1, -1) h0
  have key := TimeOrientation.lt_of_corner (τ := minkowskiTime ℝ) (U := ⊤) (minkowski_isCkMetric ℝ 2)
    (γ₁ := fun s : ℝ ↦ ((0, 0) : ℝ × ℝ) + s • ((1, 1) : ℝ × ℝ))
    (γ₂ := fun s : ℝ ↦ ((1, 1) : ℝ × ℝ) + s • ((1, -1) : ℝ × ℝ))
    ((minkowski_isGeodesicOn_iff ordConnected_Icc).2 ⟨_, _, fun _ _ ↦ rfl⟩)
    ((minkowski_isGeodesicOn_iff ordConnected_Icc).2 ⟨_, _, fun _ _ ↦ rfl⟩)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (by simp) ?_ ?_ ?_
  · norm_num at key
    exact key
  · refine ⟨⟨fun h ↦ ?_, ?_⟩, ?_⟩
    · have := hv₁.symm.trans h
      exact one_ne_zero (congrArg Prod.fst this)
    · change minkowskiForm ℝ _ _ ≤ 0
      rw [hv₁]; simp
    · change minkowskiForm ℝ (1, 0) _ < 0
      rw [hv₁]; simp
  · refine ⟨⟨fun h ↦ ?_, ?_⟩, ?_⟩
    · have := hv₂.symm.trans h
      exact one_ne_zero (congrArg Prod.fst this)
    · change minkowskiForm ℝ _ _ ≤ 0
      rw [hv₂]; simp
    · change minkowskiForm ℝ (1, 0) _ < 0
      rw [hv₂]; simp
  · intro l hl h
    have h2 := eq_of_heq (TotalSpace.mk.inj h).2
    have h3 : ((1, -1) : ℝ × ℝ) = l • ((1, 1) : ℝ × ℝ) :=
      hv₂.symm.trans (h2.trans (congrArg (fun q : ℝ × ℝ ↦ l • q) hv₁))
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at h3
    linarith [h3.1, h3.2]

/-! ### A curve that stops -/

/-- **« Up to its parameter » cannot be dropped**: `t ↦ (max t 0, max t 0)` stays at the origin, then follows a null
line. It is a causal curve of ETT in the light cone, a null geodesic up to its parameter over `[-1, 1]`, neither
injective nor differentiable. -/
theorem stopping_null_curve :
    let c : ℝ → ℝ × ℝ := fun t ↦ (max t 0, max t 0)
    (minkowskiTime ℝ).causality.CausalCurveIn ⊤ (Icc (-1) 1) c ∧ MapsTo c (Icc (-1) 1) (lightCone ℝ) ∧
      (minkowskiTime ℝ).IsNullPregeodesicOn c (-1) 1 ∧ ¬ InjOn c (Icc (-1) 1) ∧ ¬ DifferentiableAt ℝ c 0 := by
  intro c
  have hcc : Continuous c := by fun_prop
  have hcurve : ∀ a b : ℝ, (minkowskiTime ℝ).causality.CausalCurveOn ⊤ c a b := fun a b ↦
    minkowski_causalCurveOn hcc.continuousOn fun s _ t _ hst ↦ by
      have h1 : max s 0 ≤ max t 0 := max_le_max_right _ hst
      change ‖max t 0 - max s 0‖ ≤ max t 0 - max s 0
      rw [Real.norm_of_nonneg (sub_nonneg.2 h1)]
  have hcone : MapsTo c (Icc (-1) 1) (lightCone ℝ) := fun t _ ↦ by
    change max t 0 = ‖max t 0‖
    rw [Real.norm_of_nonneg (le_max_right _ _)]
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have h1m : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have h0m : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨⟨⟨_, h0m⟩, ordConnected_Icc, fun a _ b _ ↦ hcurve a b⟩, hcone, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · refine TimeOrientation.isNullPregeodesicOn_of_not_lt (minkowski_isCkMetric ℝ 2) (by norm_num) (hcurve _ _) ?_
      (lightCone_isAchronal _ (hcone hm) _ (hcone h1m))
    simp [c]
  · have := h hm h0m (by simp [c])
    norm_num at this
  · have h2 : DifferentiableAt ℝ (fun t : ℝ ↦ max t 0) 0 := h.fst
    refine not_differentiableAt_abs_zero ?_
    have h3 : (abs : ℝ → ℝ) = fun t ↦ 2 * max t 0 - t := by
      funext t
      rcases le_total t 0 with h4 | h4
      · rw [abs_of_nonpos h4, max_eq_right h4]; ring
      · rw [abs_of_nonneg h4, max_eq_left h4]; ring
    rw [h3]
    exact (h2.const_mul 2).sub differentiableAt_id

/-! ### Two metrics that agree on one side of a null line -/

/-- The function of `(t, x)` that is `0` for `t ≤ x` and positive for `t > x`, smooth. -/
def sideFun (p : ℝ × ℝ) : ℝ := expNegInvGlue (p.1 - p.2)

theorem contDiff_sideFun : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) sideFun :=
  expNegInvGlue.contDiff.comp (contDiff_fst.sub contDiff_snd)

/-- The bilinear form `dx²` on `ℝ × ℝ`. -/
def dxSq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (.snd ℝ ℝ ℝ) (.snd ℝ ℝ ℝ)

/-- The form `-dt² + (1 + f) dx²` at a point, `f = sideFun`. -/
def sideForm (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := minkowskiForm ℝ + sideFun p • dxSq

theorem sideForm_apply (p v w : ℝ × ℝ) :
    sideForm p v w = -(v.1 * w.1) + (1 + sideFun p) * (v.2 * w.2) := by
  simp [sideForm, dxSq]; ring

theorem contDiff_sideForm : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) sideForm :=
  contDiff_const.add (contDiff_sideFun.smul contDiff_const)

/-- The metric `-dt² + (1 + f) dx²`, with `f = 0` for `t ≤ x` and `f > 0` for `t > x`: there its cones are strictly
inside those of Minkowski's metric, so the two metrics are not conformal. -/
def sideMetric : Metric (ℝ × ℝ) (ℝ × ℝ) where
  val x := sideForm x
  symm x v w := by
    change sideForm x v w = sideForm x w v
    rw [sideForm_apply, sideForm_apply]; ring
  signature x := by
    refine ⟨((1, 0) : ℝ × ℝ), ?_, fun v hv hv0 ↦ ?_⟩
    · change sideForm x (1, 0) (1, 0) < 0
      rw [sideForm_apply]; norm_num
    · change sideForm x (1, 0) v = 0 at hv
      change 0 < sideForm x v v
      rw [sideForm_apply] at hv ⊢
      have h1 : v.1 = 0 := by simpa using hv
      have h2 : v.2 ≠ 0 := fun h ↦ hv0 (Prod.ext h1 h)
      have h3 : 0 ≤ sideFun x := expNegInvGlue.nonneg _
      have h4 := mul_self_pos.2 h2
      rw [h1]; nlinarith
  contMDiff_zero := contMDiff_form (contDiff_sideForm.of_le (by simp))

theorem sideMetric_isCkMetric : sideMetric.IsCkMetric 1 :=
  contMDiff_form (contDiff_sideForm.of_le (by exact_mod_cast le_top))

/-- Its time orientation by `∂_t`. -/
def sideTime : TimeOrientation sideMetric where
  field _ := ((1, 0) : ℝ × ℝ)
  continuous_field := (minkowskiTime ℝ).continuous_field
  timelike x := by
    change sideForm x (1, 0) (1, 0) < 0
    rw [sideForm_apply]; norm_num

/-- **An instance of `TimeOrientation.causalCurveIn_of_mem_closure` and of
`TimeOrientation.IsNullGeodesicOn.of_mem_closure`** with two different metrics: `sideMetric` is Minkowski's metric on
`O = {t < x}`; at every point of `{t > x}` the null vector `(1, 1)` of Minkowski's metric is not causal for it, so the
transfer fails for curves in general. The null line `A = {t = x}` is in the closure of `O` and does not meet `O`. The
causal curves of Minkowski's metric in `A` are causal for `sideMetric`, and `t ↦ (t, t)` is a null geodesic of both. -/
theorem boundary_instance :
    let O : Set (ℝ × ℝ) := {p | p.1 < p.2}
    let A : Set (ℝ × ℝ) := {p | p.1 = p.2}
    (∀ x ∈ O, (minkowski ℝ).val x = sideMetric.val x) ∧
      (∀ x : ℝ × ℝ, x.2 < x.1 → ¬ sideTime.IsFutureCausal (x := x) ((1, 1) : ℝ × ℝ)) ∧
      A ⊆ closure O ∧ Disjoint A O ∧ (minkowskiTime ℝ).causality.IsAchronal A ∧
      (∀ (I : Set ℝ) (c : ℝ → ℝ × ℝ), (minkowskiTime ℝ).causality.CausalCurveIn ⊤ I c → MapsTo c I A →
        sideTime.causality.CausalCurveIn ⊤ I c) ∧
      (minkowskiTime ℝ).IsNullGeodesicOn (fun t : ℝ ↦ (0 : ℝ × ℝ) + t • ((1, 1) : ℝ × ℝ)) (Icc 0 1) ∧
      sideTime.IsNullGeodesicOn (fun t : ℝ ↦ (0 : ℝ × ℝ) + t • ((1, 1) : ℝ × ℝ)) (Icc 0 1) := by
  intro O A
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hval : ∀ x ∈ O, (minkowski ℝ).val x = sideMetric.val x := fun x hx ↦ by
    change minkowskiForm ℝ = minkowskiForm ℝ + expNegInvGlue (x.1 - x.2) • dxSq
    rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (le_of_lt hx)), zero_smul, add_zero]
  have hAO : A ⊆ closure O := fun p hp ↦ by
    have hp : p.1 = p.2 := hp
    refine mem_closure_of_tendsto (f := fun e : ℝ ↦ ((p.1 - e, p.2) : ℝ × ℝ)) (b := 𝓝[>] 0) ?_ ?_
    · have h1 : Continuous fun e : ℝ ↦ ((p.1 - e, p.2) : ℝ × ℝ) := by fun_prop
      have h2 := h1.tendsto 0
      simp only [sub_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he
      change p.1 - e < p.2
      rw [hp]; exact sub_lt_self _ he
  have hA : (minkowskiTime ℝ).causality.IsAchronal A := fun x hx y hy h ↦ by
    rw [minkowski_lt_iff, show x.1 = x.2 from hx, show y.1 = y.2 from hy] at h
    exact absurd (Real.le_norm_self _) (not_le.2 h)
  have hg := minkowski_isCkMetric ℝ 2
  have hg1 := minkowski_isCkMetric ℝ 1
  have hg₂ := sideMetric_isCkMetric
  have hτ : ∀ x : ℝ × ℝ, (minkowski ℝ).val x ((minkowskiTime ℝ).field x) (sideTime.field x) < 0 := fun x ↦
    (minkowskiTime ℝ).timelike x
  have hnull : (minkowskiTime ℝ).IsNullGeodesicOn (fun t : ℝ ↦ (0 : ℝ × ℝ) + t • ((1, 1) : ℝ × ℝ)) (Icc 0 1) := by
    refine ⟨(minkowski_isGeodesicOn_iff ordConnected_Icc).2 ⟨_, _, fun _ _ ↦ rfl⟩, fun t ht ↦ ?_⟩
    have hv := velocityOn_affine (0 : ℝ × ℝ) (1, 1) ht
    refine ⟨⟨⟨fun h ↦ one_ne_zero (congrArg Prod.fst (hv.symm.trans h)), ?_⟩, ?_⟩, ?_⟩
    · change minkowskiForm ℝ _ _ ≤ 0
      rw [hv]; simp
    · change minkowskiForm ℝ (1, 0) _ < 0
      rw [hv]; simp
    · change minkowskiForm ℝ _ _ = 0
      rw [hv]; simp
  refine ⟨hval, fun x hx h ↦ ?_, hAO, ?_, hA, fun I c hc hcA ↦ ?_, hnull, ?_⟩
  · have h1 : sideForm x (1, 1) (1, 1) ≤ 0 := h.1.2
    have h2 : 0 < sideFun x := expNegInvGlue.pos_of_pos (sub_pos.2 hx)
    rw [sideForm_apply] at h1
    linarith
  · exact Set.disjoint_left.2 fun p hp hp' ↦ ne_of_lt (show p.1 < p.2 from hp') hp
  · exact TimeOrientation.causalCurveIn_of_mem_closure hg hval hAO hA hc hcA (fun _ _ ↦ trivial)
      fun t _ ↦ hτ (c t)
  · refine hnull.of_mem_closure hg1 hg₂ hO hval (fun t _ ↦ hAO ?_) fun t _ ↦ hτ _
    change (0 : ℝ) + t * 1 = 0 + t * 1
    rfl

end Lorentz
