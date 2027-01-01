import Lorentz.RoughWaves.Lipschitz
import Lorentz.RoughWaves.ProfileWave
import Lorentz.Osgood.Equivalence
import Causal.Cone.Step.Strict
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Where Osgood's condition fails, the light cones may not dominate the wave equation

Programme target `T-lor-waves-below-osgood` (`programme/roadmap.toml`), the second half of result R13 of `programme/pde/atlas.toml`. **No label is marked**: there is no paper and no ledger.

> For each concave modulus ω with ∫₀ ds/ω finite, a metric of modulus ω and a continuous solution in W^{1,1} which begins at one event, for every causality along which the time increases.

* `tiltMetric`, `tiltTime`: the metric with the null directions `(1, f(x))` and `(1, f(x) - 2)`, `f(x) = sgn(x) min(ω(|x|), 1)`: `-dt² + (dx - (f - 1) dt)²` (`tiltForm_apply`, `tiltForm_self`).
  `tiltMetric_hasGlobalModulus`: it is of modulus `C ω` on the whole plane.
* `lateWave`: `u(t, x) = h(t - Φ(|x|))`, `Φ(r) = ∫₀^r ds/min(ω(s), 1)`, `h(s) = e^{-1/s}` for `s > 0` and `0` for `s ≤ 0`. `isWeakWaveOn_lateWave`: a weak solution on each bounded set, since `*du = du`.
* **`exists_wave_not_dominated`**: `u` is continuous, a weak solution with a weak derivative in `L¹_loc`, `0` for `t ≤ 0`, and begins at the origin (`lateWave_eventually_eq_zero`, `lateWave_not_eventually_zero`); no causality along which `t` increases determines the
  solution `0` by the past; `u` is not Lipschitz near the origin; and the same light cones dominate among the locally Lipschitz solutions. So the class of the solutions decides, and not only the metric.
* **`exists_wave_not_dominated_sobolev`**: the same in `H¹_loc`, if `∫₀ ds/ω² < ∞`, which implies `∫₀ ds/ω < ∞` (`not_osgood_of_sq`).
* `tiltTime_rpow`, `tiltTime_rpow_sobolev`: `ω(s) = s^b`, for `0 < b < 1`, and in `H¹` for `0 < b < 1/2`.

## Hypothesis checklist

| the target | here |
|---|---|
| `ω` a concave modulus | ✓ `IsConcaveModulus`; the concavity is used for the modulus of the metric only |
| `∫₀ ds/ω < ∞` | ✓ `¬ Osgood ω`, as in `Lorentz.Osgood` |
| `y ≤_U p`, `y ≠ p` ⟹ `t(y) < t(p)`, for the causality | ⚠ weakened: for `p = 0` and `U = ℝ²` only; for the light cones it is `fst_lt_of_le` |
| « continuous, in `W^{1,1}` » | `GermClass.all`: continuous, with near each point a weak derivative in `L¹` |

## SCOPE (disclosed)

* No claim on « determined by the future ».
* One metric for each modulus. Nothing is said of an arbitrary metric which does not satisfy Osgood's condition.
* The first half of R13 (under Osgood's condition the cones dominate in `W^{1,1}`) is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory TopologicalSpace
open scoped Manifold NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.RoughWaves

local notation "ℝ²" => ℝ × ℝ

open OsgoodBubble (profile profile_nonneg profile_le_one profile_pos profile_zero continuous_profile slideOf slideOf_zero)

/-! ### The metric with the null directions `(1, f)` and `(1, f - 2)` -/

open ContinuousLinearMap in
/-- The form `-dt² + (dx - (f - 1) dt)²` of the plane `(t, x)`. -/
def tiltForm (f : ℝ) : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ :=
  (f * (f - 2)) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (fst ℝ ℝ ℝ) (fst ℝ ℝ ℝ) +
    (-(f - 1)) • ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (fst ℝ ℝ ℝ) (snd ℝ ℝ ℝ) +
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (snd ℝ ℝ ℝ) (fst ℝ ℝ ℝ)) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (snd ℝ ℝ ℝ) (snd ℝ ℝ ℝ)

theorem tiltForm_apply (f : ℝ) (v w : ℝ²) :
    tiltForm f v w = -(v.1 * w.1) + (v.2 - (f - 1) * v.1) * (w.2 - (f - 1) * w.1) := by
  simp [tiltForm]; ring

/-- Its null vectors are the multiples of `(1, f)` and `(1, f - 2)`. -/
theorem tiltForm_self (f : ℝ) (v : ℝ²) : tiltForm f v v = (v.2 - f * v.1) * (v.2 - (f - 2) * v.1) := by
  rw [tiltForm_apply]; ring

theorem isLorentzForm_tiltForm (f : ℝ) : IsLorentzForm (tiltForm f) := by
  refine ⟨fun v w ↦ by simp only [tiltForm_apply]; ring, (1, f - 1), by simp [tiltForm_apply], ?_⟩
  rintro ⟨t, x⟩ h h0
  have h1 : t = 0 := by simp only [tiltForm_apply] at h; linarith
  subst h1
  have hx : x ≠ 0 := fun h2 ↦ h0 (by rw [h2]; rfl)
  have := mul_self_pos.2 hx
  simpa [tiltForm_apply] using this

theorem contDiff_tiltForm : ContDiff ℝ 1 tiltForm := by
  unfold tiltForm
  fun_prop

/-- On a form `α` which is zero on `(1, f)`, the operator `*` of this metric is the identity. -/
theorem apply_star_tiltForm {f : ℝ} {α : ℝ² →L[ℝ] ℝ} (hα : α (1, f) = 0) (z : ℝ²) : α (star (tiltForm f) z) = α z := by
  have hd : formDet (tiltForm f) = -1 := by simp only [formDet, tiltForm_apply]; ring
  have e1 : ∀ v : ℝ², α v = v.1 * α (1, 0) + v.2 * α (0, 1) := fun v ↦ by
    conv_lhs => rw [eq_smul_add v, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [e1] at hα
  rw [star_apply, hd, e1, e1 z, tiltForm_apply, tiltForm_apply]
  simp only [abs_neg, abs_one, Real.sqrt_one, inv_one, one_mul, mul_zero, mul_one] at hα ⊢
  linear_combination (-(z.2 - (f - 1) * z.1) - z.1) * hα

variable {ω : ℝ → ℝ}

/-- `f(x) = sgn(x) min(ω(|x|), 1)`. -/
def oddProfile (ω : ℝ → ℝ) (x : ℝ) : ℝ := if 0 ≤ x then profile ω x else -profile ω x

theorem abs_oddProfile (h : IsModulus ω) (x : ℝ) : |oddProfile ω x| = profile ω x := by
  unfold oddProfile
  split_ifs
  · exact abs_of_nonneg (profile_nonneg h x)
  · rw [abs_neg, abs_of_nonneg (profile_nonneg h x)]

/-- **`f` has the modulus `2 ω`**, for a concave modulus. -/
theorem abs_oddProfile_sub_le (h : IsConcaveModulus ω) (x y : ℝ) : |oddProfile ω x - oddProfile ω y| ≤ 2 * ω |x - y| := by
  have hm := h.isModulus
  have h1 : ∀ x y : ℝ, |profile ω x - profile ω y| ≤ ω |x - y| := fun x y ↦ by
    have := abs_min_sub_min_le_max (ω |x|) 1 (ω |y|) 1
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at this
    exact this.trans (h.abs_sub_le x y)
  have h2 : ∀ x : ℝ, profile ω x ≤ ω |x| := fun x ↦ min_le_left _ _
  have h3 := hm.nonneg (abs_nonneg (x - y))
  have h4 := profile_nonneg hm x
  have h5 := profile_nonneg hm y
  have h6 : ∀ a b : ℝ, |a| ≤ |b| → ω |a| ≤ ω |b| := fun a b hab ↦ h.monotoneOn (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 (abs_nonneg _)) hab
  unfold oddProfile
  split_ifs with hx hy hy
  · exact (h1 x y).trans (by linarith)
  · have e1 := (h2 x).trans (h6 x (x - y) (by rw [abs_of_nonneg hx, abs_of_nonneg (by linarith)]; linarith))
    have e2 := (h2 y).trans (h6 y (x - y) (by rw [abs_of_neg (not_le.1 hy), abs_of_nonneg (by linarith)]; linarith))
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
    linarith
  · have e1 := (h2 x).trans (h6 x (x - y) (by rw [abs_of_neg (not_le.1 hx), abs_of_neg (by linarith)]; linarith))
    have e2 := (h2 y).trans (h6 y (x - y) (by rw [abs_of_nonneg hy, abs_of_neg (by linarith)]; linarith))
    rw [abs_sub_comm, sub_neg_eq_add, abs_of_nonneg (by linarith)]
    linarith
  · rw [neg_sub_neg, abs_sub_comm]
    exact (h1 x y).trans (by linarith)

theorem continuous_oddProfile (h : IsModulus ω) : Continuous (oddProfile ω) := by
  refine Continuous.if_le (continuous_profile h) (continuous_profile h).neg continuous_const continuous_id fun x hx ↦ ?_
  rw [← hx, profile_zero h, neg_zero]

/-- **The metric**, with the null directions `(1, f(x))` and `(1, f(x) - 2)`. -/
def tiltMetric (h : IsModulus ω) : Metric ℝ² ℝ² :=
  Metric.ofFormSpace (fun p ↦ tiltForm (oddProfile ω p.2)) (fun _ ↦ isLorentzForm_tiltForm _)
    (contDiff_tiltForm.continuous.comp ((continuous_oddProfile h).comp continuous_snd))

theorem tiltMetric_form (h : IsModulus ω) (p : ℝ²) : (tiltMetric h).form p = tiltForm (oddProfile ω p.2) := rfl

/-- The future is the side of `(1, f - 1)`, on which `t` increases. -/
def tiltTime (h : IsModulus ω) : TimeOrientation (tiltMetric h) :=
  TimeOrientation.ofFieldSpace (fun p ↦ ((1, oddProfile ω p.2 - 1) : ℝ²)) (by have := continuous_oddProfile h; fun_prop) fun x ↦ by
    rw [tiltMetric_form, tiltForm_apply]; simp

/-- **The metric is of modulus `C ω` on the whole plane**, for a concave modulus `ω`. -/
theorem tiltMetric_hasGlobalModulus (h : IsConcaveModulus ω) : (tiltMetric h.isModulus).HasGlobalModulus ω := by
  obtain ⟨K, hK⟩ := (contDiff_tiltForm.locallyLipschitz.locallyLipschitzOn
    (s := Icc (-1 : ℝ) 1)).exists_lipschitzOnWith_of_compact isCompact_Icc
  have hmem : ∀ x, oddProfile ω x ∈ Icc (-1 : ℝ) 1 := fun x ↦ abs_le.1 ((abs_oddProfile h.isModulus x).trans_le (profile_le_one ω x))
  refine ⟨K * 2, fun p q ↦ ?_⟩
  have h1 := hK.dist_le_mul _ (hmem p.2) _ (hmem q.2)
  rw [dist_eq_norm, Real.dist_eq] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_oddProfile_sub_le h _ _).trans ?_) K.2
  exact mul_le_mul_of_nonneg_left (h.monotoneOn (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 (norm_nonneg _)) (norm_snd_le (p - q))) zero_le_two

/-- `t` increases strictly along the causal curves, for the closed light cones. -/
theorem fst_lt_of_le (h : IsModulus ω) {U : Opens ℝ²} {p q : ℝ²} (hpq : (tiltTime h).coneCausality.le U p q) (hne : p ≠ q) : p.1 < q.1 := by
  refine Causal.lt_of_coneLe_of_incAt (E := ℝ²) (C := (tiltTime h).conePair.causal) (f := fun p : ℝ² ↦ p.1) ?_ (fun z _ v hv ↦ ?_) hpq hne
  · exact contMDiff_iff_contDiff.2 contDiff_fst
  · have h1 : tiltForm (oddProfile ω z.2) (1, oddProfile ω z.2 - 1) (v : ℝ²) < 0 := hv.2
    have h2 : Causal.dAt (fun p : ℝ² ↦ p.1) (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ²) ℝ²) = (v : ℝ²).1 := by
      rw [Causal.dAt, mfderiv_eq_fderiv]
      exact congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L v) (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fderiv
    rw [h2]
    rw [tiltForm_apply] at h1
    simp only [mul_one, sub_self, zero_mul, one_mul, add_zero] at h1
    linarith

/-! ### The solution -/

/-- `Φ(|x|)`, with `Φ(r) = ∫₀^r ds / min(ω(s), 1)`. -/
def slideAbs (ω : ℝ → ℝ) (x : ℝ) : ℝ := slideOf ω |x|

/-- Its derivative, off `0`. -/
def slideAbs' (ω : ℝ → ℝ) (x : ℝ) : ℝ := (oddProfile ω x)⁻¹

/-- **The solution** `u(t, x) = h(t - Φ(|x|))`, with `h(s) = e^{-1/s}` for `s > 0` and `0` for `s ≤ 0`. -/
def lateWave (ω : ℝ → ℝ) : ℝ² → ℝ := profileWave expNegInvGlue (slideAbs ω)

theorem contDiff_expNegInvGlue : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff (n := 1)

theorem lateWave_zero_right (t : ℝ) : lateWave ω (t, 0) = expNegInvGlue t := by simp [lateWave, profileWave, slideAbs]

/-- It is not `0` near the origin. -/
theorem lateWave_not_eventually_zero : ¬ ∀ᶠ p in 𝓝 (0 : ℝ²), lateWave ω p = 0 := fun h ↦ by
  have hc : ContinuousAt (fun t : ℝ ↦ ((t, 0) : ℝ²)) 0 := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, lateWave ω (t, 0) = 0 := nhdsWithin_le_nhds (hc.eventually h)
  obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
  rw [lateWave_zero_right] at ht
  exact (expNegInvGlue.pos_of_pos ht0).ne' ht

section Solution

variable (h : IsModulus ω) (hO : ¬ Osgood ω)
include h hO

theorem slideAbs_nonneg (x : ℝ) : 0 ≤ slideAbs ω x := by
  have := (OsgoodBubble.strictMono_slideOf h hO).monotone (abs_nonneg x)
  rwa [slideOf_zero] at this

/-- **The solution is `0` for `t ≤ 0`.** -/
theorem lateWave_eq_zero {p : ℝ²} (hp : p.1 ≤ 0) : lateWave ω p = 0 :=
  expNegInvGlue.zero_of_nonpos (by have := slideAbs_nonneg h hO p.2; linarith)

theorem continuous_slideAbs : Continuous (slideAbs ω) := (OsgoodBubble.continuous_slideOf h hO).comp continuous_abs

theorem continuous_lateWave : Continuous (lateWave ω) := continuous_profileWave contDiff_expNegInvGlue (continuous_slideAbs h hO)

/-- **The solution begins at one event**: it is `0` near each point of `{t ≤ 0}` but the origin. -/
theorem lateWave_eventually_eq_zero {p : ℝ²} (hp : p.1 ≤ 0) (h0 : p ≠ 0) : ∀ᶠ q in 𝓝 p, lateWave ω q = 0 := by
  have key : p.1 < slideAbs ω p.2 := by
    rcases eq_or_ne p.2 0 with h2 | h2
    · exact (lt_of_le_of_ne hp fun h1 ↦ h0 (Prod.ext h1 h2)).trans_le (slideAbs_nonneg h hO _)
    · have := OsgoodBubble.strictMono_slideOf h hO (abs_pos.2 h2)
      rw [slideOf_zero] at this
      exact hp.trans_lt this
  filter_upwards [(isOpen_lt continuous_fst ((continuous_slideAbs h hO).comp continuous_snd)).mem_nhds key] with q hq
  exact expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (le_of_lt hq))

theorem hasDerivAt_slideAbs {x : ℝ} (hx : x ≠ 0) : HasDerivAt (slideAbs ω) (slideAbs' ω x) x := by
  have he : profile ω |x| = profile ω x := by simp [profile]
  have h1 := OsgoodBubble.hasDerivAt_slideOf h hO (abs_ne_zero.2 hx)
  rw [he] at h1
  rcases lt_or_gt_of_ne hx with h2 | h2
  · refine (h1.comp x (hasDerivAt_abs_neg h2)).congr_deriv ?_
    rw [slideAbs', oddProfile, if_neg (not_le.2 h2), inv_neg, mul_neg, mul_one]
  · refine (h1.comp x (hasDerivAt_abs_pos h2)).congr_deriv ?_
    rw [slideAbs', oddProfile, if_pos h2.le, mul_one]

omit hO in
theorem measurable_slideAbs' : Measurable (slideAbs' ω) := (continuous_oddProfile h).measurable.inv

theorem integrableOn_slideAbs' (r : ℝ) : IntegrableOn (slideAbs' ω) (Icc (-r) r) := by
  have h1 : IntegrableOn (fun s ↦ (profile ω s)⁻¹) (Icc (-r) r) := by
    rcases le_or_gt (-r) r with hr | hr
    · rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
      exact OsgoodBubble.intervalIntegrable_inv_profile h hO _ _
    · rw [Icc_eq_empty (not_le.2 hr)]; exact integrableOn_empty
  refine Integrable.mono h1 (measurable_slideAbs' h).aestronglyMeasurable (Eventually.of_forall fun x ↦ le_of_eq ?_)
  rw [slideAbs', norm_inv, norm_inv, Real.norm_eq_abs, abs_oddProfile h, Real.norm_of_nonneg (profile_nonneg h x)]

/-- **It is a weak solution on each bounded set**, with the weak derivative `h'(t - Φ(|x|)) (dt - dx/f(x))`, which is integrable. -/
theorem isWeakWaveOn_lateWave {W : Set ℝ²} (hW : Bornology.IsBounded W) :
    IsWeakWaveOn (tiltMetric h).form (lateWave ω) (profileDiff expNegInvGlue (slideAbs ω) (slideAbs' ω)) W := by
  have hc := continuous_slideAbs h hO
  refine isWeakWaveOn_of_star_eq (fun x _ ↦ isLorentzForm_tiltForm _) (continuous_lateWave h hO).continuousOn
    (isWeakDeriv_profileWave contDiff_expNegInvGlue hc (countable_singleton (0 : ℝ)) (fun x hx ↦ hasDerivAt_slideAbs h hO hx)
      (integrableOn_slideAbs' h hO) hW) ?_
  have hae : ∀ᵐ p : ℝ², p.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae (p := fun x ↦ x ≠ 0) (by simp [ae_iff])
  filter_upwards [hae] with p hp _ z
  refine apply_star_tiltForm ?_ z
  have hf : oddProfile ω p.2 ≠ 0 := fun hc ↦ by
    have := abs_oddProfile h p.2
    rw [hc, abs_zero] at this
    exact (profile_pos h hp).ne this
  rw [profileDiff_apply, slideAbs']
  simp [hf]

/-- **`u` is a weak solution on `ℝ²`**, in the class of the continuous functions of `W^{1,1}_loc`. -/
theorem lateWave_isSolution : (weakWaveEquation (tiltMetric h) .all).IsSolution (lateWave ω) :=
  weakWaveEquation_plane_iff.2 fun _ ↦ ⟨trivial, _, _, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
    isWeakWaveOn_lateWave h hO Metric.isBounded_ball⟩

/-- **It is not locally Lipschitz at the origin**: by the uniqueness of the locally Lipschitz solutions. -/
theorem lateWave_not_lipschitz : ¬ GermClass.lipschitz.mem (lateWave ω) 0 := fun hL ↦ by
  refine lateWave_not_eventually_zero (ω := ω) ?_
  refine WeakWaveAt.eventually_eq_zero (G := (tiltMetric h).form) (O := univ) univ_mem ?_ (fun x _ ↦ isLorentzForm_tiltForm _)
    ⟨hL, _, _, Metric.isOpen_ball, Metric.mem_ball_self one_pos, isWeakWaveOn_lateWave h hO Metric.isBounded_ball⟩
    (T := (1, oddProfile ω 0 - 1)) (l := ContinuousLinearMap.fst ℝ ℝ ℝ) ?_ (fun z _ _ hz ↦ ?_) (φ := Prod.fst) hasFDerivAt_fst
    (Eventually.of_forall fun x hx ↦ lateWave_eq_zero h hO (le_of_lt hx))
  · exact (contDiff_tiltForm.continuous.comp ((continuous_oddProfile h).comp continuous_snd)).continuousOn
  · rw [tiltMetric_form, tiltForm_apply]; simp
  · rw [tiltMetric_form, tiltForm_apply] at hz
    simp only [Prod.snd_zero, mul_one, sub_self, zero_mul, one_mul, add_zero] at hz
    change 0 < z.1
    linarith

end Solution

/-! ### `H¹` if `∫₀ ds/ω² < ∞` -/

section Square

variable (h : IsModulus ω) (h2 : IntegrableOn (fun s ↦ (ω s ^ 2)⁻¹) (Ioc 0 1))
include h h2

/-- `∫₀ ds/ω² < ∞` implies `∫₀ ds/ω < ∞`. -/
theorem not_osgood_of_sq : ¬ Osgood ω := not_not.2 <| by
  refine Integrable.mono' (h2.add (integrableOn_const (C := (1 : ℝ)) (by simp))) ?_ ?_
  · exact ContinuousOn.aestronglyMeasurable (fun s hs ↦
      (((h.continuousOn s hs.1.le).mono fun _ hs ↦ hs.1.le).inv₀ (h.pos s hs.1).ne')) measurableSet_Ioc
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦ ?_)
    have h3 := inv_pos.2 (h.pos s hs.1)
    rw [Real.norm_of_nonneg h3.le, Pi.add_apply, ← inv_pow]
    nlinarith [sq_nonneg ((ω s)⁻¹ - 1)]

theorem memLp_two_slideAbs' (r : ℝ) : MemLp (slideAbs' ω) 2 (volume.restrict (Icc (-r) r)) := by
  have hm : IsModulus fun s ↦ ω s ^ 2 := ⟨h.continuousOn.pow 2, fun a ha b hb hab ↦ pow_le_pow_left₀ (h.nonneg ha) (h.monotoneOn ha hb hab) 2,
    by simp [h.zero], fun s hs ↦ pow_pos (h.pos s hs) 2⟩
  have h3 : ∀ x, profile (fun s ↦ ω s ^ 2) x = profile ω x ^ 2 := fun x ↦ by
    have h4 := h.nonneg (abs_nonneg x)
    unfold profile
    rcases le_total (ω |x|) 1 with h5 | h5
    · rw [min_eq_left h5, min_eq_left (pow_le_one₀ h4 h5)]
    · rw [min_eq_right h5, min_eq_right (one_le_pow₀ h5), one_pow]
  refine (memLp_two_iff_integrable_sq_norm (measurable_slideAbs' h).aestronglyMeasurable).2 ?_
  have h4 := integrableOn_slideAbs' hm (not_not.2 h2) r
  refine (h4.norm).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [slideAbs', norm_inv, Real.norm_eq_abs, abs_oddProfile h, abs_oddProfile hm, h3, inv_pow]

/-- **`u` is in `H¹_loc` if `∫₀ ds/ω² < ∞`.** -/
theorem lateWave_isSolution_sobolev : (weakWaveEquation (tiltMetric h) (.sobolev 2)).IsSolution (lateWave ω) := by
  have hO := not_osgood_of_sq h h2
  refine weakWaveEquation_plane_iff.2 fun p ↦ ?_
  have h3 := isWeakWaveOn_lateWave h hO (Metric.isBounded_ball (x := p) (r := 1))
  exact ⟨⟨_, _, Metric.isOpen_ball, Metric.mem_ball_self one_pos, h3.2,
    memLp_profileDiff contDiff_expNegInvGlue (continuous_slideAbs h hO) (memLp_two_slideAbs' h h2) Metric.isBounded_ball⟩,
    _, _, Metric.isOpen_ball, Metric.mem_ball_self one_pos, h3⟩

end Square

/-! ### No causality along which `t` increases dominates -/

open Causal (Causality)

/-- **If `u` is a solution of a class `R`, no causality along which `t` increases determines the solution `0` by the past at the origin**: `u = 0` near each point before, and not near `0`. The
hypothesis on `C` is only asked at the origin. -/
theorem not_determinedByPast_of_lateWave (h : IsModulus ω) (hO : ¬ Osgood ω) {R : GermClass} (hu : (weakWaveEquation (tiltMetric h) R).IsSolution (lateWave ω))
    (C : Causality ℝ²) (hC : ∀ y, C.le ⊤ y 0 → y ≠ 0 → y.1 < 0) : ¬ C.DeterminedByPast (weakWaveEquation (tiltMetric h) R) fun _ ↦ 0 := by
  refine Causality.not_determinedByPast_of_eventuallyEq hu (p := 0) (fun y hy hne ↦ ?_) lateWave_not_eventually_zero
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (hC y hy hne)] with z hz
  exact lateWave_eq_zero h hO (le_of_lt hz)

/-- **Where Osgood's condition fails, the light cones of a continuous metric may not dominate its wave equation.** For each concave modulus `ω` with `∫₀ ds/ω < ∞` there is a metric on
`ℝ²` of modulus `C ω`, with a time orientation, and a continuous function `u` with a weak derivative in `L¹_loc`, which is a weak solution of `d * du = 0`, is `0` for `t ≤ 0`, and
begins at one event: it is `0` near each other point of `{t ≤ 0}`, and is not `0` near the origin. So no causality along which `t` increases determines the solution `0` by the past; in particular those of the light cones, by locally Lipschitz or by piecewise `C¹` curves.
The function `u` is not Lipschitz near the origin, and among the locally Lipschitz solutions the same light cones dominate. -/
theorem exists_wave_not_dominated (h : IsConcaveModulus ω) (hO : ¬ Osgood ω) : ∃ (g : Metric ℝ² ℝ²) (τ : TimeOrientation g) (u : ℝ² → ℝ), g.HasGlobalModulus ω ∧
    Continuous u ∧ (weakWaveEquation g .all).IsSolution u ∧ (∀ p : ℝ², p.1 ≤ 0 → u p = 0) ∧ (∀ p : ℝ², p.1 ≤ 0 → p ≠ 0 → ∀ᶠ q in 𝓝 p, u q = 0) ∧
    (¬ ∀ᶠ p in 𝓝 (0 : ℝ²), u p = 0) ∧ ¬ GermClass.lipschitz.mem u 0 ∧
    (weakWaveEquation g .all).IsSolution (fun _ ↦ 0) ∧
    (∀ C : Causality ℝ², (∀ y, C.le ⊤ y 0 → y ≠ 0 → y.1 < 0) → ¬ C.DeterminedByPast (weakWaveEquation g .all) fun _ ↦ 0) ∧
    (¬ τ.coneCausality.DeterminedByPast (weakWaveEquation g .all) fun _ ↦ 0) ∧ (¬ τ.causality.DeterminedByPast (weakWaveEquation g .all) fun _ ↦ 0) ∧
    τ.coneCausality.DominatesEquation (weakWaveEquation g .lipschitz) := by
  have hm := h.isModulus
  have key := not_determinedByPast_of_lateWave hm hO (lateWave_isSolution hm hO)
  have hcone : ∀ y, (tiltTime hm).coneCausality.le ⊤ y 0 → y ≠ 0 → y.1 < 0 := fun y hy hne ↦ fst_lt_of_le hm hy hne
  exact ⟨tiltMetric hm, tiltTime hm, lateWave ω, tiltMetric_hasGlobalModulus h, continuous_lateWave hm hO, lateWave_isSolution hm hO, fun p ↦ lateWave_eq_zero hm hO,
    fun p ↦ lateWave_eventually_eq_zero hm hO, lateWave_not_eventually_zero, lateWave_not_lipschitz hm hO, weakWaveEquation_const fun _ ↦ trivial, key, key _ hcone,
    key _ fun y hy ↦ hcone y (TimeOrientation.le_coneCausality hy), coneCausality_dominates_lipschitz _⟩

/-- **The same in `H¹`**, if `∫₀ ds/ω² < ∞`. -/
theorem exists_wave_not_dominated_sobolev (h : IsConcaveModulus ω) (h2 : IntegrableOn (fun s ↦ (ω s ^ 2)⁻¹) (Ioc 0 1)) :
    ∃ (g : Metric ℝ² ℝ²) (τ : TimeOrientation g) (u : ℝ² → ℝ), g.HasGlobalModulus ω ∧ Continuous u ∧ (weakWaveEquation g (.sobolev 2)).IsSolution u ∧
      (∀ p : ℝ², p.1 ≤ 0 → u p = 0) ∧ (¬ ∀ᶠ p in 𝓝 (0 : ℝ²), u p = 0) ∧
      (∀ C : Causality ℝ², (∀ y, C.le ⊤ y 0 → y ≠ 0 → y.1 < 0) → ¬ C.DeterminedByPast (weakWaveEquation g (.sobolev 2)) fun _ ↦ 0) ∧
      ¬ τ.coneCausality.DeterminedByPast (weakWaveEquation g (.sobolev 2)) fun _ ↦ 0 := by
  have hm := h.isModulus
  have hO := not_osgood_of_sq hm h2
  have hs := lateWave_isSolution_sobolev hm h2
  have key := not_determinedByPast_of_lateWave hm hO hs
  exact ⟨tiltMetric hm, tiltTime hm, lateWave ω, tiltMetric_hasGlobalModulus h, continuous_lateWave hm hO, hs, fun p ↦ lateWave_eq_zero hm hO,
    lateWave_not_eventually_zero, key, key _ fun y hy hne ↦ fst_lt_of_le hm hy hne⟩

/-! ### The Hölder moduli -/

/-- **`ω(s) = s^b`, `0 < b < 1`**: a Hölder metric whose light cones do not dominate, in `W^{1,1}`. -/
theorem tiltTime_rpow {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    (tiltMetric (isConcaveModulus_rpow hb hb1.le).isModulus).HasGlobalModulus (fun s ↦ s ^ b) ∧
    (¬ (tiltTime (isConcaveModulus_rpow hb hb1.le).isModulus).coneCausality.DeterminedByPast
      (weakWaveEquation (tiltMetric (isConcaveModulus_rpow hb hb1.le).isModulus) .all) fun _ ↦ 0) := by
  have h := isConcaveModulus_rpow hb hb1.le
  have hO : ¬ Osgood fun s ↦ s ^ b := fun hc ↦ absurd (osgood_rpow_iff.1 hc) (not_le.2 hb1)
  exact ⟨tiltMetric_hasGlobalModulus h, not_determinedByPast_of_lateWave h.isModulus hO (lateWave_isSolution h.isModulus hO) _
    fun y hy hne ↦ fst_lt_of_le h.isModulus hy hne⟩

/-- **For `b < 1/2` it fails in `H¹`.** -/
theorem tiltTime_rpow_sobolev {b : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) :
    ¬ (tiltTime (isConcaveModulus_rpow hb (by linarith : b ≤ 1)).isModulus).coneCausality.DeterminedByPast
      (weakWaveEquation (tiltMetric (isConcaveModulus_rpow hb (by linarith : b ≤ 1)).isModulus) (.sobolev 2)) fun _ ↦ 0 := by
  have h := isConcaveModulus_rpow hb (by linarith : b ≤ 1)
  have h2 : IntegrableOn (fun s : ℝ ↦ ((s ^ b) ^ 2)⁻¹) (Ioc 0 1) := by
    have h1 : ¬ Osgood fun s : ℝ ↦ s ^ (b * 2) := fun hc ↦ by have := osgood_rpow_iff.1 hc; linarith
    refine (not_not.1 h1).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    simp only [Real.rpow_mul hs.1.le, Real.rpow_ofNat]
  exact not_determinedByPast_of_lateWave h.isModulus (not_osgood_of_sq h.isModulus h2) (lateWave_isSolution_sobolev h.isModulus h2) _
    fun y hy hne ↦ fst_lt_of_le h.isModulus hy hne

end Lorentz.RoughWaves
