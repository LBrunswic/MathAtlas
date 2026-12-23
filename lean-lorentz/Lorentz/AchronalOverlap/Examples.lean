import Lorentz.AchronalOverlap.Basic
import Lorentz.QuasilinearEquation.Examples
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# ERS Lemma 4.72 and Remark 4.74 with `S` achronal: instances

Programme target T-loc-quasilinear-achronal-overlap (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**

The metric is `g(u, du) = -dt² + (1 + u² + (∂₀u)²) dx²` (`exG`), with the solution `u = t`, in the plane.

1. `graph_isTimelikeCauchyOn`: the graph of a bounded 1-Lipschitz function is a Cauchy surface of a band for the timelike curves
   of Minkowski's metric; `graph_isAchronal`.
2. `rampData`: `S = {t = ramp x}`, `ramp` smooth, bounded, of slope `1` on `[-1, 1]`. `S` is spacelike for `g(u, du)`, achronal and **not
   acausal** for Minkowski's metric. `instance_ers_lemma_4_72_printed`: every hypothesis of `WaveData.ers_lemma_4_72_printed` holds for
   two bands, neither of which contains the other; `Lorentz.Quasilinear.ers_lemma_4_72`, which asks `S` acausal, does not apply.
3. `instance_ers_remark_4_74`: every hypothesis of `ers_remark_4_74_isConnected_inter` for `m' = -dt² + (25/16) dx²` and the line `13 t = 15 x`, which
   is **not achronal** for Minkowski's metric: Lemma 4.72 does not apply.

## Hypothesis checklist

| theorem | here |
|---|---|
| all hypotheses of `ers_lemma_4_72_printed`, `ers_remark_4_74_isConnected_inter` | ✓ proved, none assumed |

## SCOPE (disclosed)

* In 2 the two solutions coincide, and in 3 the two domains are the plane, so the conclusions are evident: these instances test the
  hypotheses only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

namespace Quasilinear

/-! ## 1. The graph of a 1-Lipschitz bounded function is a Cauchy surface for the timelike curves -/

section Graph

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A timelike curve of the band without end point meets each `{t = p}`, `a < p < b`. -/
theorem exists_fst_eq_of_isInextendibleTimelike {n : ℕ∞ω} (hn : n ≠ 0) {a b p : ℝ} (ha : a < p) (hb : p < b) {I : Set ℝ}
    {c : ℝ → ℝ × F} (hc : (minkowskiTime F).IsInextendibleTimelike n (band F a b) I c) : ∃ t ∈ I, (c t).1 = p := by
  have hcont : Continuous fun z : ℝ × F ↦ (z.1 + p, z.2) := by fun_prop
  have e : ∀ s, ((c s).1 - p + p, (c s).2) = c s := fun s ↦ Prod.ext (by simp) rfl
  obtain ⟨_, ⟨⟨t, ht, rfl⟩, h0⟩, -⟩ := existsUnique_mem_of_no_end F (a := a - p) (b := b - p) (by linarith) (by linarith)
    (c := fun t ↦ ((c t).1 - p, (c t).2)) hc.nonempty hc.ordConnected
    ((by fun_prop : Continuous fun z : ℝ × F ↦ (z.1 - p, z.2)).comp_continuousOn (hc.continuousOn hn))
    (fun t ht ↦ ⟨sub_lt_sub_right (hc.mapsTo ht).1 p, sub_lt_sub_right (hc.mapsTo ht).2 p⟩)
    (fun s hs t ht hst ↦ by
      have := minkowskiTime_norm_le_of_le ((hc.causalCurveIn hn hc.mapsTo hc.nonempty).le_of_le hs ht hst)
      simpa using this)
    (fun y hy h ↦ hc.not_isFutureEnd (y.1 + p, y.2) ⟨by linarith [hy.1], by linarith [hy.2]⟩ fun O hO ↦ by
      obtain ⟨t, ht, h1⟩ := h _ (hcont.continuousAt.preimage_mem_nhds hO)
      exact ⟨t, ht, fun s hs hts ↦ by have h2 : ((c s).1 - p + p, (c s).2) ∈ O := h1 s hs hts; rwa [e] at h2⟩)
    (fun y hy h ↦ hc.not_isPastEnd (y.1 + p, y.2) ⟨by linarith [hy.1], by linarith [hy.2]⟩ fun O hO ↦ by
      obtain ⟨t, ht, h1⟩ := h _ (hcont.continuousAt.preimage_mem_nhds hO)
      exact ⟨t, ht, fun s hs hts ↦ by have h2 : ((c s).1 - p + p, (c s).2) ∈ O := h1 s hs hts; rwa [e] at h2⟩)
  exact ⟨t, ht, sub_eq_zero.1 h0⟩

/-- **The graph `t = φ(x)` of a 1-Lipschitz function with values in `[p, q]` is a Cauchy surface of the band `{a < t < b}`**,
`a < p`, `q < b`, for the timelike curves of Minkowski's metric. It may have null pieces. -/
theorem graph_isTimelikeCauchyOn {n : ℕ∞ω} (hn : n ≠ 0) {φ : F → ℝ} (hφ : LipschitzWith 1 φ) {a b p q : ℝ} (ha : a < p)
    (hb : q < b) (hp : ∀ x, p ≤ φ x) (hq : ∀ x, φ x ≤ q) :
    (minkowskiTime F).IsTimelikeCauchyOn n (band F a b) {z | z.1 = φ z.2} := by
  intro I c hc
  have hpq : p ≤ q := (hp 0).trans (hq 0)
  obtain ⟨t₁, ht₁, h1⟩ := exists_fst_eq_of_isInextendibleTimelike F hn ha (hpq.trans_lt hb) hc
  obtain ⟨t₂, ht₂, h2⟩ := exists_fst_eq_of_isInextendibleTimelike F hn (ha.trans_le hpq) hb hc
  let f : ℝ → ℝ := fun t ↦ (c t).1 - φ (c t).2
  have hf : ∀ s ∈ I, ∀ t ∈ I, s < t → f s < f t := fun s hs t ht h ↦ by
    have h1 := minkowskiTime_norm_lt_of_lt (hc.lt_of_lt hn hc.mapsTo hs ht h)
    have h2 := hφ.dist_le_mul (c t).2 (c s).2
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at h2
    have h3 := (abs_le.1 h2).2
    simp only [f]; linarith
  have hcf : ContinuousOn f I := (continuous_fst.comp_continuousOn (hc.continuousOn hn)).sub
    ((hφ.continuous.comp continuous_snd).comp_continuousOn (hc.continuousOn hn))
  obtain ⟨t, ht, ht0⟩ := hc.ordConnected.isPreconnected.intermediate_value ht₁ ht₂ hcf
    (show (0 : ℝ) ∈ Icc (f t₁) (f t₂) from ⟨by simp only [f]; linarith [hp (c t₁).2], by simp only [f]; linarith [hq (c t₂).2]⟩)
  refine ⟨c t, ⟨mem_image_of_mem c ht, sub_eq_zero.1 ht0⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hs0⟩
  have hs0 : f s = 0 := sub_eq_zero.2 hs0
  rcases lt_trichotomy s t with h | h | h
  · have := hf s hs t ht h; linarith
  · rw [h]
  · have := hf t ht s hs h; linarith

omit [FiniteDimensional ℝ F] in
/-- The graph of a 1-Lipschitz function is achronal for Minkowski's metric. -/
theorem graph_isAchronal {φ : F → ℝ} (hφ : LipschitzWith 1 φ) :
    (minkowskiTime F).causality.IsAchronal {z | z.1 = φ z.2} := by
  intro x hx y hy h
  have h1 := minkowskiTime_norm_lt_of_lt h
  have h2 := hφ.dist_le_mul y.2 x.2
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at h2
  rw [show x.1 = φ x.2 from hx, show y.1 = φ y.2 from hy] at h1
  linarith [(abs_le.1 h2).2]

end Graph

/-! ## 2. A smooth hypersurface, achronal and not acausal for Minkowski, spacelike for `g(u, du)` -/

/-- A smooth function with values in `[0, 1]`, `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
def rampBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- **A smooth bounded function of slope `1` on `[-1, 1]`**, of slope in `[0, 1]` everywhere: the primitive of `rampBump`. -/
def ramp (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, rampBump t

theorem hasDerivAt_ramp (x : ℝ) : HasDerivAt ramp (rampBump x) x :=
  (rampBump.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem contDiff_ramp : ContDiff ℝ ∞ ramp := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_ramp x).differentiableAt, ?_⟩
  rw [show deriv ramp = rampBump from funext fun x ↦ (hasDerivAt_ramp x).deriv]
  exact rampBump.contDiff

theorem lipschitzWith_ramp : LipschitzWith 1 ramp :=
  lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (hasDerivAt_ramp x).differentiableAt) fun x ↦ by
    rw [(hasDerivAt_ramp x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg rampBump.nonneg]
    exact rampBump.le_one

/-- A bound of `|ramp|`. -/
def rampBound : ℝ := ∫ t, rampBump t

theorem abs_ramp_le (x : ℝ) : |ramp x| ≤ rampBound := by
  have h1 : ∀ t, ‖rampBump t‖ = rampBump t := fun t ↦ by rw [Real.norm_eq_abs, abs_of_nonneg rampBump.nonneg]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun t ↦ rampBump t)).trans ?_
  simp only [h1]
  exact setIntegral_le_integral (rampBump.continuous.integrable_of_hasCompactSupport rampBump.hasCompactSupport)
    (Eventually.of_forall fun _ ↦ rampBump.nonneg)

theorem ramp_zero : ramp 0 = 0 := by simp [ramp]

theorem ramp_one : ramp 1 = 1 := by
  have : ramp 1 = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    refine rampBump.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2
  simpa using this

/-- **The data of `u = t` on `S = {t = ramp x}`** in the plane, for `g(u, du) = -dt² + (1 + u² + (∂₀u)²) dx²`. -/
def rampData : WaveData (exG ℝ) ℝ ℝ :=
  WaveData.ofSolution (exU_isSolution ℝ ⊤) (ι := fun x ↦ (ramp x, x))
    (IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd (contDiff_ramp.continuous.prodMk continuous_id))
    (contDiff_ramp.prodMk contDiff_id).contMDiff (by simp [finrank_prod]) (fun _ ↦ trivial) fun p v hv ↦ by
      have h1 : HasFDerivAt (fun x ↦ (ramp x, x)) (ContinuousLinearMap.toSpanSingleton ℝ ((rampBump p, 1) : ℝ × ℝ)) p :=
        ((hasDerivAt_ramp p).prodMk (hasDerivAt_id p)).hasFDerivAt
      have e : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x ↦ (ramp x, x)) p v : ℝ × ℝ) =
          ((show ℝ from v) * rampBump p, (show ℝ from v)) := by
        rw [mfderiv_eq_fderiv, h1.fderiv]
        refine (ContinuousLinearMap.toSpanSingleton_apply ℝ ((rampBump p, 1) : ℝ × ℝ) (show ℝ from v)).trans ?_
        simp
      have key : ∀ z : ℝ × ℝ, z = ((show ℝ from v) * rampBump p, (show ℝ from v)) →
          0 < field (exG ℝ) (exU ℝ) (ramp p, p) z z := by
        rintro _ rfl
        have h0 : (show ℝ from v) ≠ 0 := hv
        have h2 := rampBump.nonneg (x := p)
        have h3 := rampBump.le_one (x := p)
        have h4 : 0 < (show ℝ from v) ^ 2 := by positivity
        rw [field_exU, stretchForm_apply]
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        nlinarith [mul_nonneg h4.le (sub_nonneg.2 (mul_le_one₀ h3 h2 h3)), mul_nonneg h4.le (sq_nonneg (ramp p))]
      exact key _ e

theorem rampData_surface : rampData.surface = {z : ℝ × ℝ | z.1 = ramp z.2} := by
  ext z
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ rfl, fun hz ↦ ⟨z.2, Prod.ext (show ramp z.2 = z.1 from hz.symm) rfl⟩⟩

theorem rampData_isAchronal : (minkowskiTime ℝ).causality.IsAchronal rampData.surface := by
  rw [rampData_surface]; exact graph_isAchronal ℝ lipschitzWith_ramp

/-- `S` contains the null segment from `(0, 0)` to `(1, 1)`. -/
theorem rampData_not_isAcausal : ¬ (minkowskiTime ℝ).causality.IsAcausal rampData.surface := fun h ↦ by
  rw [rampData_surface] at h
  have h1 := h (0, 0) ramp_zero.symm (1, 1) ramp_one.symm (minkowskiTime_le_iff.2 (by simp))
  simpa using congrArg Prod.fst h1

theorem rampBound_nonneg : 0 ≤ rampBound := (abs_nonneg _).trans (abs_ramp_le 0)

/-- **`u = t` on the band is a GHD and an m-GHD of these data.** -/
theorem rampData_isMGHD {a b : ℝ} (ha : a < -rampBound) (hb : rampBound < b) :
    rampData.IsMGHD (fun _ _ ↦ 0) (band ℝ a b) (exU ℝ) := by
  have h0 := rampBound_nonneg
  have hC : (minkowskiTime ℝ).IsTimelikeCauchyOn ∞ (band ℝ a b) rampData.surface := by
    rw [rampData_surface]
    exact graph_isTimelikeCauchyOn ℝ (by simp) lipschitzWith_ramp ha hb (fun x ↦ (abs_le.1 (abs_ramp_le x)).1)
      fun x ↦ (abs_le.1 (abs_ramp_le x)).2
  have hs := (exG_isSubluminal ℝ).isSubluminalOn (exU_isHyperbolicOn ℝ (band ℝ a b))
  have hC' := hC.of_cones (by simp) (isFutureCausal_minkowski hs (σ := bandTime ℝ a b) fun _ ↦ one_pos) le_rfl
  have e : Causal.preimageOpens (continuous_subtype_val (p := (· ∈ band ℝ a b))) (band ℝ a b) = ⊤ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
  rw [e] at hC'
  refine ⟨⟨⟨exU_isSolution ℝ _, fun _ _ ↦ ⟨rfl, rfl⟩⟩, ?_, exU_isHyperbolicOn ℝ _, bandTime ℝ a b,
    bandTime_globallyHyperbolic ℝ a b, hC'⟩, (exData_isMGHD ℝ (by linarith) (by linarith)).2.1, hC⟩
  rw [rampData_surface]
  intro z hz
  have h1 := abs_le.1 (abs_ramp_le z.2)
  rw [← show z.1 = ramp z.2 from hz] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- **`ers_lemma_4_72_printed` applied where `Lorentz.Quasilinear.ers_lemma_4_72` does not apply**: a smooth hypersurface `S` of the plane, achronal and not acausal for
Minkowski, spacelike for `g(u, du) = -dt² + (1 + u² + (∂₀u)²) dx²`, `u₁ = u₂ = t`, on two bands neither of which contains the
other. -/
theorem instance_ers_lemma_4_72_printed :
    (minkowskiTime ℝ).causality.IsAchronal rampData.surface ∧ ¬ (minkowskiTime ℝ).causality.IsAcausal rampData.surface ∧
    rampData.IsMGHD (fun _ _ ↦ 0) (band ℝ (-rampBound - 1) (rampBound + 2)) (exU ℝ) ∧
    rampData.IsGHD (fun _ _ ↦ 0) (band ℝ (-rampBound - 2) (rampBound + 1)) (exU ℝ) ∧
    ¬ band ℝ (-rampBound - 1) (rampBound + 2) ≤ band ℝ (-rampBound - 2) (rampBound + 1) ∧
    ¬ band ℝ (-rampBound - 2) (rampBound + 1) ≤ band ℝ (-rampBound - 1) (rampBound + 2) ∧
    IsConnected ((band ℝ (-rampBound - 1) (rampBound + 2) : Set (ℝ × ℝ)) ∩ band ℝ (-rampBound - 2) (rampBound + 1)) := by
  have h0 := rampBound_nonneg
  have h1 : rampData.IsMGHD (fun _ _ ↦ 0) (band ℝ (-rampBound - 1) (rampBound + 2)) (exU ℝ) :=
    rampData_isMGHD (by linarith) (by linarith)
  have h2 : rampData.IsMGHD (fun _ _ ↦ 0) (band ℝ (-rampBound - 2) (rampBound + 1)) (exU ℝ) :=
    rampData_isMGHD (by linarith) (by linarith)
  refine ⟨rampData_isAchronal, rampData_not_isAcausal, h1, h2.1, fun h ↦ ?_, fun h ↦ ?_,
    rampData.ers_lemma_4_72_printed (exG_isSubluminal ℝ) rampData_isAchronal h1 h2.1⟩
  · have := (h (show ((rampBound + 1 : ℝ), (0 : ℝ)) ∈ band ℝ (-rampBound - 1) (rampBound + 2) from
      ⟨by simp only; linarith, by simp only; linarith⟩)).2
    simp only at this; linarith
  · have := (h (show ((-rampBound - 1 : ℝ), (0 : ℝ)) ∈ band ℝ (-rampBound - 2) (rampBound + 1) from
      ⟨by simp only; linarith, by simp only; linarith⟩)).1
    simp only at this; linarith

/-! ## 3. Remark 4.74 with a better bound: a hypersurface that is not achronal for Minkowski -/

/-- The form `-dt² + (25/16) dx²`. -/
abbrev slowForm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := stretchForm ℝ (9 / 16)

/-- **The metric `-dt² + (25/16) dx²` of the plane**, light speed `4/5`. -/
def slow : Metric (ℝ × ℝ) (ℝ × ℝ) :=
  Metric.ofFormSpace (fun _ ↦ slowForm) (fun _ ↦ isLorentzForm_stretchForm ℝ (by norm_num)) continuous_const

/-- Its time orientation by `∂₀`. -/
def slowTime : TimeOrientation slow where
  field _ := ((1, 0) : ℝ × ℝ)
  continuous_field := (minkowskiTime ℝ).continuous_field
  timelike _ := by
    change slowForm (1, 0) (1, 0) < 0
    simp

/-- The linear isometry `(t, x) ↦ ((13 t - 15 x)/5, (65 x - 48 t)/20)` from `-dt² + (25/16) dx²` to Minkowski's metric. -/
def slowIso : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((13 / 5 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - (3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((13 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ - (12 / 5 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Its inverse. -/
def slowInv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((13 / 5 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (12 / 5 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((48 / 25 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (52 / 25 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem slowIso_apply (v : ℝ × ℝ) : slowIso v = (13 / 5 * v.1 - 3 * v.2, 13 / 4 * v.2 - 12 / 5 * v.1) := rfl

theorem slowInv_apply (v : ℝ × ℝ) : slowInv v = (13 / 5 * v.1 + 12 / 5 * v.2, 48 / 25 * v.1 + 52 / 25 * v.2) := rfl

theorem slowIso_isMorOn (n : ℕ∞ω) : slowTime.IsMorOn (minkowskiTime ℝ) n ⊤ slowIso := by
  refine ⟨⟨slowIso.contDiff.contMDiff.contMDiffOn, fun x _ v w ↦ ?_⟩, fun x _ ↦ ?_⟩ <;>
    rw [mfderiv_eq_fderiv, slowIso.fderiv]
  · change minkowskiForm ℝ (slowIso v) (slowIso w) = slowForm v w
    simp only [slowIso_apply, minkowskiForm_apply, stretchForm_apply, RCLike.inner_apply, conj_trivial]
    ring
  · change minkowskiForm ℝ (1, 0) (slowIso (1, 0)) < 0
    rw [slowIso_apply, minkowskiForm_apply]; norm_num

theorem slowInv_isMorOn (n : ℕ∞ω) : (minkowskiTime ℝ).IsMorOn slowTime n ⊤ slowInv := by
  refine ⟨⟨slowInv.contDiff.contMDiff.contMDiffOn, fun x _ v w ↦ ?_⟩, fun x _ ↦ ?_⟩ <;>
    rw [mfderiv_eq_fderiv, slowInv.fderiv]
  · change slowForm (slowInv v) (slowInv w) = minkowskiForm ℝ v w
    simp only [slowInv_apply, minkowskiForm_apply, stretchForm_apply, RCLike.inner_apply, conj_trivial]
    ring
  · change slowForm (1, 0) (slowInv (1, 0)) < 0
    rw [slowInv_apply, stretchForm_apply]; norm_num

/-- The line `13 t = 15 x`, of speed `13/15 < 1`: timelike for Minkowski, spacelike for `-dt² + (25/16) dx²`. -/
def slowLine : Set (ℝ × ℝ) := {z | 13 * z.1 = 15 * z.2}

theorem isConnected_slowLine : IsConnected slowLine := by
  have : slowLine = range fun s : ℝ ↦ ((15 * s, 13 * s) : ℝ × ℝ) := by
    ext z
    constructor
    · intro hz
      have hz : 13 * z.1 = 15 * z.2 := hz
      exact ⟨z.2 / 13, Prod.ext (by simp only; linarith) (by simp only; ring)⟩
    · rintro ⟨s, rfl⟩
      simp only [slowLine, mem_setOf_eq]; ring
  rw [this]; exact isConnected_range (by fun_prop)

theorem slowLine_not_isAchronal : ¬ (minkowskiTime ℝ).causality.IsAchronal slowLine := fun h ↦
  h (0, 0) (by simp [slowLine]) (15, 13) (by simp only [slowLine, mem_setOf_eq]; norm_num) (minkowskiTime_lt_iff.2 (by norm_num))

theorem slowLine_isAchronal : slowTime.causality.IsAchronal slowLine := by
  intro x hx y hy hxy
  have h1 := ((slowIso_isMorOn 1).isEMorphismOn rfl one_ne_zero).map_lt ⊤ ⊤ le_rfl (fun _ _ ↦ trivial) hxy
  have h2 := minkowskiTime_norm_lt_of_lt h1
  have hx : 13 * x.1 = 15 * x.2 := hx
  have hy : 13 * y.1 = 15 * y.2 := hy
  have h3 := (norm_nonneg _).trans_lt h2
  simp only [slowIso_apply] at h3
  linarith

theorem slowLine_isTimelikeCauchyOn {n : ℕ∞ω} (hn : n ≠ 0) : slowTime.IsTimelikeCauchyOn n ⊤ slowLine := by
  have hl : ∀ v, slowInv (slowIso v) = v := fun v ↦ by
    rw [slowIso_apply, slowInv_apply]; exact Prod.ext (by simp only; ring) (by simp only; ring)
  have hr : ∀ v, slowIso (slowInv v) = v := fun v ↦ by
    rw [slowInv_apply, slowIso_apply]; exact Prod.ext (by simp only; ring) (by simp only; ring)
  have h0 : (minkowskiTime ℝ).IsTimelikeCauchyOn n ⊤ {z : ℝ × ℝ | z.1 = 0} :=
    TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn hn minkowskiTime_isCauchySurface
  have h1 := h0.image rfl hn (slowInv_isMorOn n) (fun v _ w _ h ↦ by rw [← hr v, h, hr w]) (V := ⊤)
    (by ext v; exact ⟨fun _ ↦ ⟨slowIso v, trivial, hl v⟩, fun _ ↦ trivial⟩) (fun _ _ ↦ trivial)
  have e : slowInv '' {z : ℝ × ℝ | z.1 = 0} = slowLine := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw : w.1 = 0 := hw
      simp only [slowLine, mem_setOf_eq, slowInv_apply, hw]; ring
    · intro hv
      have hv : 13 * v.1 = 15 * v.2 := hv
      exact ⟨slowIso v, by simp only [mem_setOf_eq, slowIso_apply]; linarith, hl v⟩
  rwa [e] at h1

/-- The cones of `g(u, du) = -dt² + (2 + t²) dx²`, `u = t`, are inside those of `-dt² + (25/16) dx²`. -/
theorem exG_cone_slow (x v : ℝ × ℝ) (hv : field (exG ℝ) (exU ℝ) x v v ≤ 0) : slowForm v v ≤ 0 := by
  rw [field_exU, stretchForm_apply] at hv
  rw [stretchForm_apply]
  have h1 : 0 ≤ inner ℝ v.2 v.2 := real_inner_self_nonneg
  nlinarith [mul_nonneg (sq_nonneg x.1) h1]

/-- **Remark 4.74 applied where Lemma 4.72 does not apply**: `g(u₂, du₂) = -dt² + (2 + t²) dx²`, `u₂ = t`, the bound
`m' = -dt² + (25/16) dx²`, and `S` the line `13 t = 15 x`, which is not achronal for Minkowski's metric. All the hypotheses of
`ers_remark_4_74_isConnected_inter` hold, with `U₁ = U₂ = W` the plane, for a time orientation of `g(u₂, du₂)`; the conclusion is
then evident. -/
theorem instance_ers_remark_4_74 : ¬ (minkowskiTime ℝ).causality.IsAchronal slowLine ∧
    (∀ (x : (⊤ : Opens (ℝ × ℝ))) (v : ℝ × ℝ), v ≠ 0 → field (exG ℝ) (exU ℝ) x v v ≤ 0 →
      (slow.restrict ⊤).form x v v ≤ 0) ∧
    (slowTime.restrict ⊤).causality.IsAchronal (Subtype.val ⁻¹' slowLine) ∧
    (slowTime.restrict ⊤).IsTimelikeCauchyOn ∞
      (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ (⊤ : Opens (ℝ × ℝ))))) ⊤) (Subtype.val ⁻¹' slowLine) ∧
    (∃ σ : TimeOrientation (metric (exU_isHyperbolicOn ℝ ⊤)), σ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' slowLine)) ∧
    IsConnected (((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) ∩ (⊤ : Opens (ℝ × ℝ))) := by
  have key : ∀ (x : (⊤ : Opens (ℝ × ℝ))) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      (slowTime.restrict ⊤).IsFutureCausal v → slowTime.IsFutureCausal (x := x.1) v := fun _ _ hv ↦ hv
  have hC := slowLine_isTimelikeCauchyOn (n := ∞) (by simp)
  let σ : TimeOrientation (metric (exU_isHyperbolicOn ℝ ⊤)) :=
    TimeOrientation.ofFieldOn (fun _ ↦ ((1, 0) : ℝ × ℝ)) continuousOn_const fun x ↦ by
      change field (exG ℝ) (exU ℝ) x _ _ < 0
      rw [field_exU, stretchForm_apply]; simp
  have hσ : ∀ (x : (⊤ : Opens (ℝ × ℝ))) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      σ.IsFutureCausal v → slowTime.IsFutureCausal (x := x.1) v := fun x v hv ↦ by
    refine ⟨⟨hv.1.1, exG_cone_slow x.1 v hv.1.2⟩, ?_⟩
    have h1 : field (exG ℝ) (exU ℝ) x.1 (1, 0) (show ℝ × ℝ from v) < 0 := hv.2
    rw [field_exU, stretchForm_apply] at h1
    change slowForm (1, 0) (show ℝ × ℝ from v) < 0
    rw [stretchForm_apply]
    simpa using h1
  have e : Causal.preimageOpens (continuous_subtype_val (p := (· ∈ (⊤ : Opens (ℝ × ℝ))))) ⊤ = ⊤ := rfl
  have hcone : ∀ (x : (⊤ : Opens (ℝ × ℝ))) (v : ℝ × ℝ), v ≠ 0 → field (exG ℝ) (exU ℝ) x v v ≤ 0 →
      (slow.restrict ⊤).form x v v ≤ 0 := fun x v _ hv ↦ exG_cone_slow x.1 v hv
  have hA := TimeOrientation.isAchronal_of_cones key slowLine_isAchronal
  have h1 := hC.of_cones (by simp) key le_top
  have h2 : σ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' slowLine) := e ▸ hC.of_cones (by simp) hσ le_top
  exact ⟨slowLine_not_isAchronal, hcone, hA, h1, ⟨σ, h2⟩,
    ers_remark_4_74_isConnected_inter (n := ⊤) (by simp) σ le_rfl le_rfl hcone isConnected_slowLine (subset_univ _)
      (subset_univ _) hA h1 h2⟩

end Quasilinear

end Lorentz
