import Lorentz.UniqueMaximalGhd.Examples
import Lorentz.NoUGHDFlat.Product

/-!
# Agreement on the overlaps and no unique maximal development, for a Lorentz metric valued `g`

Programme target T-loc-quasilinear-umghd (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:812`, `:847`, `:1047–1049`.

An equation (4.61) on `ℝ³ = ℂ × ℝ` with the printed properties, and one set of data, such that any two GHDs agree on the whole of `U₁ ∩ U₂` and there is no unique maximal GHD:
`coreData_no_isUMGHD`. So in Remark 4.78, for given data, the connectedness of the overlaps (`WaveData.exists_isUMGHD_iff`) cannot be replaced by the agreement of the values.

* `coreG`: `g(du) = |·|² - 2 ⟨n, ·⟩² / |n|²`, `n = (iζ, χ(ζ))`, `ζ` the gradient of `u` along `ℂ`, `χ` a bump function, `1` near `0` and `0` for `|ζ| ≥ 1`. It is a Lorentz form for every
  `du`: the timelike direction turns with `ζ`, and tilts to the third axis near `ζ = 0`. This needs three dimensions.
* `coreF`: the function `F` for which `u = |z|²/2 + w` is a solution on the whole space (`coreU_isSolution`); `F(0) = 0`.
* For `|z| ≥ 1` the metric is `dr² - r² dθ² + dw²`. `S = {θ = 0, r > 1}`. For `b - a ≤ 2π` the domain `{a < θ < b, |θ| < log r}` is a GHD (`coreData_isGHD`): a conformal image of a domain of dependence of
  the Minkowski plane, times a line.
* Every GHD is a restriction of `u` (`coreData_eqOn`). The domains for `(-π, π)` and `(-π/2, 3π/2)` meet also in the third quadrant, away from `S`.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, Lorentz metric valued; `F` smooth, `F(0, 0) = 0` (`:812`) | ✓ |
| `S` a connected hypersurface, spacelike, smooth data (`:814`) | ✓ a half-plane, not closed |
| global uniqueness (`:847`) | for these data only |

## SCOPE (disclosed)

* The data are special. Nothing is said of other data on `S`, whose GHDs may disagree on such an overlap.
* `ringDom`, `ringTime` repeat `sector`, `sectorTime` of `Examples` for another conformal factor and for a half-line `{x > 1}`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Quasilinear

/-! ### The metric function -/

/-- `1` for `|ζ| ≤ 1/2`, `0` for `|ζ| ≥ 1`. -/
def coreBump : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem coreBump_eq_zero {z : ℂ} (hz : 1 ≤ Complex.normSq z) : coreBump z = 0 :=
  coreBump.zero_of_le_dist (by
    rw [dist_zero_right]
    change (1 : ℝ) ≤ ‖z‖
    rw [Complex.normSq_eq_norm_sq] at hz
    nlinarith [norm_nonneg z])

/-- `|ζ|² + χ(ζ)²`. -/
def coreSq (z : ℂ) : ℝ := Complex.normSq z + coreBump z ^ 2

theorem coreSq_pos (z : ℂ) : 0 < coreSq z := by
  rcases eq_or_ne z 0 with rfl | h
  · have : coreBump (0 : ℂ) = 1 := coreBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [coreBump]))
    simp [coreSq, this]
  · have := Complex.normSq_pos.2 h
    unfold coreSq; positivity

theorem contDiff_normSqC : ContDiff ℝ ∞ (Complex.normSq : ℂ → ℝ) := by
  have h : (Complex.normSq : ℂ → ℝ) = fun z ↦ Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z := by
    ext z; simp [Complex.normSq_apply]
  rw [h]; fun_prop

theorem contDiff_coreSq : ContDiff ℝ ∞ coreSq := contDiff_normSqC.add (coreBump.contDiff.pow 2)

/-- `⟨iz, ·⟩` on `ℂ`. -/
def angForm (z : ℂ) : ℂ →L[ℝ] ℝ := z.re • Complex.imCLM - z.im • Complex.reCLM

theorem angForm_apply (z v : ℂ) : angForm z v = z.re * v.im - z.im * v.re := by simp [angForm]

theorem contDiff_angForm : ContDiff ℝ ∞ angForm :=
  (Complex.reCLM.contDiff.smul contDiff_const).sub (Complex.imCLM.contDiff.smul contDiff_const)

/-- `⟨(iζ, χ(ζ)), ·⟩` on `ℂ × ℝ`. -/
def coreForm (z : ℂ) : ℂ × ℝ →L[ℝ] ℝ := angForm z ∘L ContinuousLinearMap.fst ℝ ℂ ℝ + coreBump z • ContinuousLinearMap.snd ℝ ℂ ℝ

theorem coreForm_apply (z : ℂ) (v : ℂ × ℝ) : coreForm z v = angForm z v.1 + coreBump z * v.2 := by simp [coreForm]

theorem contDiff_coreForm : ContDiff ℝ ∞ coreForm :=
  (contDiff_angForm.clm_comp contDiff_const).add (coreBump.contDiff.smul contDiff_const)

/-- The gradient of `u` along `ℂ`. -/
def gradP : (ℂ × ℝ →L[ℝ] ℝ) →L[ℝ] ℂ := gradC ∘L (ContinuousLinearMap.compL ℝ ℂ (ℂ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℂ ℝ)

theorem gradP_apply (p : ℂ × ℝ →L[ℝ] ℝ) : gradP p = gradC (p ∘L ContinuousLinearMap.inl ℝ ℂ ℝ) := rfl

/-- The Euclidean form less twice the square of the unit form along `n = (iζ, χ)`. -/
def coreB (z : ℂ) : ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℝ :=
  euclProdForm (F := ℝ) (innerForm ℂ) - (2 / coreSq z) • (coreForm z).smulRight (coreForm z)

theorem coreB_apply (z : ℂ) (v w : ℂ × ℝ) : coreB z v w =
    v.1.re * w.1.re + v.1.im * w.1.im + v.2 * w.2 - 2 / coreSq z * (coreForm z v * coreForm z w) := by
  simp only [coreB, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, euclProdForm_apply, innerForm_apply,
    Complex.inner, RCLike.inner_apply, conj_trivial]
  simp; ring

/-- **`g(du)`**: a Lorentz form for every `du`. -/
def coreG (_ : ℝ) (p : ℂ × ℝ →L[ℝ] ℝ) : ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℝ := coreB (gradP p)

/-- `n = (iζ, χ(ζ))`. -/
def coreN (z : ℂ) : ℂ × ℝ := (⟨-z.im, z.re⟩, coreBump z)

theorem coreForm_coreN (z : ℂ) : coreForm z (coreN z) = coreSq z := by
  rw [coreForm_apply, angForm_apply, coreSq, Complex.normSq_apply]; simp only [coreN]; ring

theorem coreB_coreN (z : ℂ) (v : ℂ × ℝ) : coreB z (coreN z) v = -coreForm z v := by
  have h := (coreSq_pos z).ne'
  rw [coreB_apply, coreForm_coreN, ← mul_assoc, div_mul_cancel₀ _ h, coreForm_apply, angForm_apply]
  simp only [coreN]; ring

theorem coreB_isLorentzForm (z : ℂ) : IsLorentzForm (coreB z) := by
  refine ⟨fun v w ↦ by rw [coreB_apply, coreB_apply]; ring, coreN z, ?_, fun v hv hv0 ↦ ?_⟩
  · rw [coreB_coreN, coreForm_coreN]; exact neg_neg_of_pos (coreSq_pos z)
  · rw [coreB_coreN, neg_eq_zero] at hv
    rw [coreB_apply, hv]
    by_contra hn
    refine hv0 (Prod.ext (Complex.ext ?_ ?_) ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero, Complex.zero_re, Complex.zero_im] <;>
      nlinarith [mul_self_nonneg v.1.re, mul_self_nonneg v.1.im, mul_self_nonneg v.2]

theorem contDiff_coreB : ContDiff ℝ ∞ coreB := by
  have h1 : ContDiff ℝ ∞ fun z ↦ (coreForm z).smulRight (coreForm z) :=
    ((ContinuousLinearMap.smulRightL ℝ (ℂ × ℝ) (ℂ × ℝ →L[ℝ] ℝ)).contDiff.comp contDiff_coreForm).clm_apply contDiff_coreForm
  exact contDiff_const.sub ((contDiff_const.div contDiff_coreSq fun z ↦ (coreSq_pos z).ne').smul h1)

theorem contDiff_coreG : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℝ →L[ℝ] ℝ) ↦ coreG p.1 p.2) :=
  contDiff_coreB.comp (gradP.contDiff.comp contDiff_snd)

/-- **`F(du) = 2 χ² (|ζ|² + χ²)⁻¹ ∂_w u`**, with `F(0) = 0`. -/
def coreF (_ : ℝ) (p : ℂ × ℝ →L[ℝ] ℝ) : ℝ := 2 * coreBump (gradP p) ^ 2 / coreSq (gradP p) * p (0, 1)

theorem coreF_zero (a : ℝ) : coreF a 0 = 0 := by simp [coreF]

theorem contDiff_coreF : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℝ →L[ℝ] ℝ) ↦ coreF p.1 p.2) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ →L[ℝ] ℝ) ↦ gradP p.2 := gradP.contDiff.comp contDiff_snd
  exact ((contDiff_const.mul ((coreBump.contDiff.comp h).pow 2)).div (contDiff_coreSq.comp h) fun p ↦ (coreSq_pos _).ne').mul
    (contDiff_snd.clm_apply contDiff_const)

/-! ### The solution -/

/-- `u(z, w) = |z|²/2 + w`. -/
def coreU (v : ℂ × ℝ) : ℝ := turnU v.1 + v.2

theorem contDiff_coreU : ContDiff ℝ ∞ coreU := (contDiff_turnU.comp contDiff_fst).add contDiff_snd

theorem coreU_fderiv (v : ℂ × ℝ) : fderiv ℝ coreU v = (Complex.reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ v.1)) ∘L ContinuousLinearMap.fst ℝ ℂ ℝ +
    ContinuousLinearMap.snd ℝ ℂ ℝ :=
  (((turnU_hasFDerivAt v.1).comp v hasFDerivAt_fst).add hasFDerivAt_snd).fderiv

theorem gradP_coreU (v : ℂ × ℝ) : gradP (fderiv ℝ coreU v) = v.1 := by
  rw [gradP_apply, coreU_fderiv]; apply Complex.ext <;> simp

theorem field_coreU (v : ℂ × ℝ) : field coreG coreU v = coreB v.1 := by
  change coreB (gradP (fderiv ℝ coreU v)) = _
  rw [gradP_coreU]

theorem coreU_fderiv_fderiv (x v w : ℂ × ℝ) : fderiv ℝ (fderiv ℝ coreU) x v w = v.1.re * w.1.re + v.1.im * w.1.im := by
  let A : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) →L[ℝ] ℝ := euclProdForm (F := ℝ) (innerForm ℂ) - (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℂ ℝ)
  have e : fderiv ℝ coreU = fun v ↦ A v + ContinuousLinearMap.snd ℝ ℂ ℝ := by
    funext v
    rw [coreU_fderiv]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [A, add_apply, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, euclProdForm_apply, innerForm_apply, Complex.inner]
    simp
    ring
  rw [e, fderiv_add_const, A.fderiv]
  simp only [A, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, euclProdForm_apply, innerForm_apply, Complex.inner]
  simp
  ring

/-- **`u` solves the equation on the whole space.** -/
theorem coreU_isSolution : IsSolution coreG coreF ⊤ coreU := by
  refine ⟨contDiff_coreU.contDiffOn, fun v _ ↦ by rw [field_coreU]; exact coreB_isLorentzForm _, fun x _ ↦ ?_⟩
  have hi := (coreB_isLorentzForm x.1).isInvertible
  rw [field_coreU, formTrace]
  let P : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ := LinearMap.inl ℝ ℂ ℝ ∘ₗ LinearMap.fst ℝ ℂ ℝ
  let f : (ℂ × ℝ) →ₗ[ℝ] ℝ := (angForm x.1 : ℂ →ₗ[ℝ] ℝ) ∘ₗ LinearMap.fst ℝ ℂ ℝ
  have hR : (raise (coreB x.1) (fderiv ℝ (fderiv ℝ coreU) x) : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) = P - (2 / coreSq x.1) • LinearMap.smulRight f (coreN x.1) := by
    refine LinearMap.ext fun v ↦ (eq_raise hi fun w ↦ ?_).symm
    have h1 : (P - (2 / coreSq x.1) • LinearMap.smulRight f (coreN x.1)) v = (v.1, 0) - (2 / coreSq x.1 * angForm x.1 v.1) • coreN x.1 := by
      simp [P, f, mul_smul]
    rw [h1, map_sub, sub_apply, map_smul, smul_apply, coreB_coreN, coreU_fderiv_fderiv, coreB_apply, coreForm_apply x.1 (v.1, 0)]
    simp only [smul_eq_mul]; ring
  have hP : LinearMap.trace ℝ (ℂ × ℝ) P = 2 := by
    rw [LinearMap.trace_comp_comm']
    have : LinearMap.fst ℝ ℂ ℝ ∘ₗ LinearMap.inl ℝ ℂ ℝ = LinearMap.id := LinearMap.ext fun _ ↦ rfl
    rw [this, LinearMap.trace_id, Complex.finrank_real_complex]; norm_num
  have h1 : (fderiv ℝ coreU x) ((0 : ℂ), (1 : ℝ)) = 1 := by rw [coreU_fderiv]; simp
  rw [hR, map_sub, map_smul, LinearMap.trace_smulRight, hP, coreF, gradP_coreU, h1]
  have h2 : f (coreN x.1) = Complex.normSq x.1 := by
    change angForm x.1 (coreN x.1).1 = _
    rw [angForm_apply, Complex.normSq_apply]; simp only [coreN]; ring
  have h3 := (coreSq_pos x.1).ne'
  rw [h2, smul_eq_mul]
  field_simp
  rw [coreSq]; ring

/-! ### The sectors of the plane, outside the unit disc -/

/-- `{s > 0}`. -/
def posLine : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

/-- The metric `|dz|² - 2 (dθ)² r²` of the plane. -/
def ringB (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerForm ℂ - (2 / Complex.normSq z) • (angForm z).smulRight (angForm z)

theorem ringB_apply (z v w : ℂ) : ringB z v w = v.re * w.re + v.im * w.im - 2 / Complex.normSq z * (angForm z v * angForm z w) := by
  simp only [ringB, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, innerForm_apply, Complex.inner]
  simp; ring

theorem coreB_eq_ringB {z : ℂ} (hz : 1 ≤ Complex.normSq z) : coreB z = euclProdForm (F := ℝ) (ringB z) := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [coreB_apply, euclProdForm_apply, ringB_apply, coreForm_apply, coreForm_apply, coreSq, coreBump_eq_zero hz]
  simp; ring

theorem ringB_sector (p v w : ℝ × ℝ) : ringB (sectorMap p) (sectorMap p * sectorLog v) (sectorMap p * sectorLog w) =
    Complex.normSq (sectorMap p) * minkowskiForm ℝ v w := by
  have h := (Complex.normSq_pos.2 (Complex.exp_ne_zero (sectorLog p))).ne'
  change Complex.normSq (sectorMap p) ≠ 0 at h
  have e : ∀ v : ℝ × ℝ, angForm (sectorMap p) (sectorMap p * sectorLog v) = Complex.normSq (sectorMap p) * v.1 := fun v ↦ by
    rw [angForm_apply, Complex.normSq_apply]; simp [sectorLog]; ring
  rw [ringB_apply, e, e, show 2 / Complex.normSq (sectorMap p) * (Complex.normSq (sectorMap p) * v.1 * (Complex.normSq (sectorMap p) * w.1)) =
    2 * Complex.normSq (sectorMap p) * (v.1 * w.1) by field_simp, Complex.normSq_apply]
  simp [sectorLog]; ring

/-- The sector `{a < θ < b}` cut to the domain of dependence of the half-line `{x > 1}`: `|θ| < log |z|`. -/
def ringDom (a b : ℝ) : Opens ℂ := ⟨sectorMap '' depSlab posLine a b, isOpen_iff_mem_nhds.2 (by
  rintro _ ⟨p, hp, rfl⟩
  rw [← map_nhds_sectorMap]
  exact image_mem_map ((depSlab posLine a b).isOpen.mem_nhds hp))⟩

theorem normSq_sectorMap (p : ℝ × ℝ) : Complex.normSq (sectorMap p) = Real.exp p.2 ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, sectorMap, Complex.norm_exp]; rfl

theorem ringDom_one_le {a b : ℝ} {z : ℂ} (hz : z ∈ ringDom a b) : 1 ≤ Complex.normSq z := by
  obtain ⟨p, hp, rfl⟩ := hz
  have h : 0 < p.2 := hp.2 (Metric.mem_closedBall_self (abs_nonneg _))
  rw [normSq_sectorMap]
  exact one_le_pow₀ (Real.one_le_exp h.le)

section Ring

variable (a b : ℝ)

theorem ringB_isLorentzForm {z : ℂ} (hz : z ∈ ringDom a b) : IsLorentzForm (ringB z) := by
  have h1 := ringDom_one_le hz
  have hpos : 0 < Complex.normSq z := by linarith
  have hN : ∀ v, ringB z (z * Complex.I) v = -angForm z v := fun v ↦ by
    have e : angForm z (z * Complex.I) = Complex.normSq z := by rw [angForm_apply, Complex.normSq_apply]; simp
    rw [ringB_apply, e, ← mul_assoc, div_mul_cancel₀ _ hpos.ne', angForm_apply]; simp; ring
  refine ⟨fun v w ↦ by rw [ringB_apply, ringB_apply]; ring, z * Complex.I, ?_, fun v hv hv0 ↦ ?_⟩
  · rw [hN, angForm_apply]
    have : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
    simp; linarith
  · rw [hN, neg_eq_zero] at hv
    rw [ringB_apply, hv]
    by_contra hn
    refine hv0 (Complex.ext ?_ ?_) <;> simp only [Complex.zero_re, Complex.zero_im] <;> nlinarith [mul_self_nonneg v.re, mul_self_nonneg v.im]

theorem ringB_contDiffOn : ContDiffOn ℝ ∞ ringB (ringDom a b) := by
  have h1 : ContDiff ℝ ∞ fun z ↦ (angForm z).smulRight (angForm z) :=
    ((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).contDiff.comp contDiff_angForm).clm_apply contDiff_angForm
  exact contDiffOn_const.sub ((contDiffOn_const.div contDiff_normSqC.contDiffOn fun z hz ↦ by
    have := ringDom_one_le hz; positivity).smul h1.contDiffOn)

theorem ringField_neg (z : ringDom a b) : (Metric.ofFormOn (ringDom a b) ringB (fun _ h ↦ ringB_isLorentzForm a b h) (ringB_contDiffOn a b).continuousOn).form z
    ((z : ℂ) * sectorLog (1, 0)) ((z : ℂ) * sectorLog (1, 0)) < 0 := by
  obtain ⟨z, p, hp, rfl⟩ := z
  change ringB (sectorMap p) _ _ < 0
  rw [ringB_sector]
  exact mul_neg_of_pos_of_neg (Complex.normSq_pos.2 (Complex.exp_ne_zero _)) (by simp)

/-- The time orientation by `∂_θ`. -/
def ringTime : TimeOrientation (Metric.ofFormOn (ringDom a b) ringB (fun _ h ↦ ringB_isLorentzForm a b h) (ringB_contDiffOn a b).continuousOn) :=
  TimeOrientation.ofFieldOn (fun z ↦ z * sectorLog (1, 0)) (by fun_prop) (ringField_neg a b)

theorem ringFactor_pos (p : ℝ × ℝ) : 0 < Complex.normSq (sectorMap p) := Complex.normSq_pos.2 (Complex.exp_ne_zero _)

theorem continuous_ringFactor : Continuous fun p ↦ Complex.normSq (sectorMap p) := Complex.continuous_normSq.comp contDiff_sectorMap.continuous

/-- The map of the slab onto the domain. -/
def ringIso (p : depSlab posLine a b) : ringDom a b := ⟨sectorMap p, p, p.2, rfl⟩

theorem contMDiff_ringIso : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (ringIso a b) := fun q ↦ contMDiffAt_opens_val_comp_iff.1
  (contMDiffAt_subtype_iff.2 (contDiff_sectorMap.contMDiff.contMDiffAt (x := q.1)))

theorem mfderiv_ringIso (p : depSlab posLine a b) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ringIso a b) p v : ℂ) = sectorMap p * sectorLog v := by
  refine (mfderiv_opens_val_comp ((contMDiff_ringIso a b).mdifferentiable (by simp) p) v).symm.trans ?_
  refine (mfderiv_comp_opens_val (W := depSlab posLine a b) (f := sectorMap)
    (contDiff_sectorMap.contMDiff.mdifferentiable (by simp) p.1) v).trans ?_
  rw [mfderiv_eq_fderiv, (hasFDerivAt_sectorMap p.1).fderiv]
  rfl

theorem ringIso_isMorOn : (confTime ringFactor_pos continuous_ringFactor (depSlab posLine a b)).IsMorOn (ringTime a b) ∞ ⊤ (ringIso a b) := by
  refine ⟨⟨(contMDiff_ringIso a b).contMDiffOn, fun p _ v w ↦ ?_⟩, fun p _ ↦ ?_⟩
  · change ringB (sectorMap p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ringIso a b) p v : ℂ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ringIso a b) p w : ℂ) = Complex.normSq (sectorMap p) * minkowskiForm ℝ v w
    rw [mfderiv_ringIso, mfderiv_ringIso]
    exact ringB_sector p v w
  · change ringB (sectorMap p) (sectorMap p * sectorLog (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ringIso a b) p ((1, 0) : ℝ × ℝ) : ℂ) < 0
    rw [mfderiv_ringIso, ringB_sector]
    exact mul_neg_of_pos_of_neg (ringFactor_pos p) (by simp)

variable {a b}

/-- The half-line `{x > 1}`. -/
def ringLine : Set ℂ := sectorMap '' {z : ℝ × ℝ | z.1 = 0 ∧ z.2 ∈ posLine}

theorem ringTime_facts (h : b ≤ a + 2 * Real.pi) (ha : a < 0) (hb : 0 < b) : (ringTime a b).causality.GloballyHyperbolic ∧
    (ringTime a b).causality.IsCauchySurface (Subtype.val ⁻¹' ringLine) := by
  have hE := (ringIso_isMorOn a b).isEMorphismOn (by simp [finrank_prod, Complex.finrank_real_complex]) (by simp)
  have hinj : InjOn (ringIso a b) (⊤ : Opens (depSlab posLine a b)) := fun p _ q _ hpq ↦
    Subtype.ext (injOn_sectorMap h p.2.1 q.2.1 (congrArg Subtype.val hpq))
  have hU : ((⊤ : Opens (ringDom a b)) : Set (ringDom a b)) = ringIso a b '' (⊤ : Opens (depSlab posLine a b)) := by
    refine Eq.symm (eq_univ_of_forall ?_)
    rintro ⟨_, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, trivial, rfl⟩
  obtain ⟨f1, f2⟩ := confTime_depSlab (O := posLine) ringFactor_pos continuous_ringFactor ha hb
  refine ⟨Causal.Causality.globallyHyperbolicOn_top.1 (hE.globallyHyperbolicOn_image hinj hU
    ((ringTime a b).causality_absolutelyMinimalOn ⊤) (Causal.Causality.globallyHyperbolicOn_top.2 f1)), ?_⟩
  have hS : Subtype.val ⁻¹' ringLine = ringIso a b '' (Subtype.val ⁻¹' {z : ℝ × ℝ | z.1 = 0 ∧ z.2 ∈ posLine}) := by
    ext z
    constructor
    · rintro ⟨⟨t, x⟩, ⟨rfl, hx⟩, hz⟩
      exact ⟨⟨(0, x), zero_mem_depSlab ha hb hx⟩, ⟨rfl, hx⟩, Subtype.ext hz⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  rw [hS]
  exact (hE.isCauchySurfaceOn_image_iff hinj le_rfl hU (subset_univ _)).1 f2

end Ring

/-! ### The data -/

/-- `(σ, w) ↦ (e^{e^σ}, w)`. -/
def coreEmb (q : ℝ × ℝ) : ℂ × ℝ := (sectorMap (0, Real.exp q.1), q.2)

theorem coreEmb_isEmbedding : IsEmbedding coreEmb := by
  have h : IsEmbedding fun σ : ℝ ↦ sectorMap (0, Real.exp σ) := halfLine_isEmbedding.comp Real.isOpenEmbedding_exp.isEmbedding
  exact h.prodMap .id

theorem coreEmb_contDiff : ContDiff ℝ ∞ coreEmb :=
  (contDiff_sectorMap.comp (contDiff_const.prodMk (Real.contDiff_exp.comp contDiff_fst))).prodMk contDiff_snd

theorem coreEmb_fderiv (q v : ℝ × ℝ) : fderiv ℝ coreEmb q v = (sectorMap (0, Real.exp q.1) * sectorLog (0, Real.exp q.1 * v.1), v.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ ((0 : ℝ), Real.exp q.1))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (Real.exp q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_fst.exp)
  have h2 := ((hasFDerivAt_sectorMap (0, Real.exp q.1)).comp q h1).prodMk (hasFDerivAt_snd (p := q) (𝕜 := ℝ))
  have h3 : HasFDerivAt coreEmb _ q := h2
  rw [h3.fderiv]; rfl

/-- **The data of `u = |z|²/2 + w` on `S = {z = x > 1} × ℝ`.** -/
def coreData : WaveData coreG (ℝ × ℝ) (ℝ × ℝ) :=
  WaveData.ofSolution coreU_isSolution (ι := coreEmb) coreEmb_isEmbedding coreEmb_contDiff.contMDiff
    (by simp [finrank_prod, Complex.finrank_real_complex]) (fun _ ↦ trivial) fun q v hv ↦ by
      have e : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℝ) coreEmb q v : ℂ × ℝ) = (sectorMap (0, Real.exp q.1) * sectorLog (0, Real.exp q.1 * (show ℝ × ℝ from v).1),
          (show ℝ × ℝ from v).2) := by
        rw [mfderiv_eq_fderiv]; exact coreEmb_fderiv q v
      have h1 : 1 ≤ Complex.normSq (coreEmb q).1 := by
        change 1 ≤ Complex.normSq (sectorMap _)
        rw [normSq_sectorMap]; exact one_le_pow₀ (Real.one_le_exp (Real.exp_pos _).le)
      rw [e, field_coreU, coreB_eq_ringB h1, euclProdForm_apply]
      change 0 < ringB (sectorMap (0, Real.exp q.1)) _ _ + _
      rw [ringB_sector]
      have h2 := ringFactor_pos (0, Real.exp q.1)
      obtain ⟨α, β⟩ : ℝ × ℝ := v
      have hv0 : α ≠ 0 ∨ β ≠ 0 := by
        by_contra h; push Not at h; exact hv (Prod.ext h.1 h.2)
      have h3 := Real.exp_pos q.1
      simp only [minkowskiForm_apply, RCLike.inner_apply, conj_trivial]
      rcases hv0 with h | h
      · have : 0 < (Real.exp q.1 * α) * (Real.exp q.1 * α) := mul_self_pos.2 (mul_ne_zero h3.ne' h)
        nlinarith [mul_pos h2 this, mul_self_nonneg β]
      · have : 0 < β * β := mul_self_pos.2 h
        nlinarith [mul_nonneg h2.le (mul_self_nonneg (Real.exp q.1 * α))]

theorem coreData_surface : coreData.surface = {p : ℂ × ℝ | p.1 ∈ ringLine} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨(0, Real.exp q.1), ⟨rfl, Real.exp_pos _⟩, rfl⟩
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, h⟩
    have ht : t = 0 := ht
    subst ht
    have hs : 0 < s := hs
    refine ⟨(Real.log s, p.2), Prod.ext ?_ rfl⟩
    change sectorMap (0, Real.exp (Real.log s)) = p.1
    rw [Real.exp_log hs]; exact h

theorem coreData_solves (U : Opens (ℂ × ℝ)) : coreData.Solves coreF U coreU :=
  coreData.solves_solutionRestricts le_top ⟨coreU_isSolution, fun _ _ ↦ ⟨rfl, rfl⟩⟩

theorem coreField_eq (a b : ℝ) (k : IsHyperbolicOn coreG coreU (euclProdOpens ℝ (ringDom a b))) : metric k =
    euclProdMetric ℝ (fun _ h ↦ ringB_isLorentzForm a b h) (ringB_contDiffOn a b).continuousOn := Metric.ext_form fun x ↦ by
  change field coreG coreU x = euclProdForm (F := ℝ) (ringB x.1.1)
  rw [field_coreU, coreB_eq_ringB (ringDom_one_le x.2)]

/-- The product of `ringTime` with a line. -/
theorem ringProd_facts {a b : ℝ} (h : b ≤ a + 2 * Real.pi) (ha : a < 0) (hb : 0 < b) :
    ∃ σ : TimeOrientation (euclProdMetric ℝ (fun _ h ↦ ringB_isLorentzForm a b h) (ringB_contDiffOn a b).continuousOn),
      σ.causality.GloballyHyperbolic ∧ σ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' {p : ℂ × ℝ | p.1 ∈ ringLine}) := by
  obtain ⟨hG, hC⟩ := ringTime_facts h ha hb
  obtain ⟨f1, -, f3⟩ := euclProdTime_facts (F := ℝ) (T := fun z ↦ z * sectorLog (1, 0)) (fun _ h ↦ ringB_isLorentzForm a b h)
    (ringB_contDiffOn a b).continuousOn (by fun_prop) (ringField_neg a b) ((ringB_contDiffOn a b).of_le (by norm_cast)) hG hC
  exact ⟨_, f1, f3 ∞ (by simp)⟩

/-- **The domains `ringDom a b × ℝ` are GHDs**, `b - a ≤ 2π`. -/
theorem coreData_isGHD {a b : ℝ} (h : b ≤ a + 2 * Real.pi) (ha : a < 0) (hb : 0 < b) :
    coreData.IsGHD coreF (euclProdOpens ℝ (ringDom a b)) coreU := by
  have k : IsHyperbolicOn coreG coreU (euclProdOpens ℝ (ringDom a b)) := (coreData_solves _).1.isHyperbolicOn contDiff_coreG.continuous
  have hS : coreData.surface ⊆ euclProdOpens ℝ (ringDom a b) := by
    rw [coreData_surface]
    rintro p ⟨⟨t, s⟩, ⟨ht, hs⟩, h⟩
    have ht : t = 0 := ht
    subst ht
    exact ⟨_, zero_mem_depSlab ha hb hs, h⟩
  refine ⟨coreData_solves _, hS, k, ?_⟩
  rw [coreField_eq a b k, coreData_surface]
  exact ringProd_facts h ha hb

/-- **Every GHD of these data is a restriction of `|z|²/2 + w`.** -/
theorem coreData_eqOn {U : Opens (ℂ × ℝ)} {u : ℂ × ℝ → ℝ} (h : coreData.IsGHD coreF U u) : EqOn u coreU U := by
  obtain ⟨-, -, k, σ, -, -⟩ := id h
  obtain ⟨a, b⟩ := h.ambient contDiff_coreG σ le_rfl
  have e : coreData.surface ∩ U = coreData.surface := inter_eq_left.2 h.2.1
  exact WaveData.eqOn_of_solves (smoothUniqueNear _ coreG _ contDiff_coreG contDiff_coreF) contDiff_coreG σ h.1 (coreData_solves U) a
    (by rw [e]; exact b) (h.isPreconnected_domain contDiff_coreG)

/-- **Agreement on the overlaps does not give a unique maximal GHD, `g` being Lorentz metric valued.** In `ℝ³`, `g` and `F` smooth, `g(du)` a Lorentz form for every `du`,
`F(0) = 0`, `S` connected: the data `coreData` have a GHD, any two GHDs agree on the whole of `U₁ ∩ U₂`, and there is no unique maximal GHD. -/
theorem coreData_no_isUMGHD : (∀ a p, IsLorentzForm (coreG a p)) ∧ (∀ a, coreF a 0 = 0) ∧ (∃ U u, coreData.IsGHD coreF U u) ∧
    (∀ U₁ u₁ U₂ u₂, coreData.IsGHD coreF U₁ u₁ → coreData.IsGHD coreF U₂ u₂ → EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens (ℂ × ℝ))) ∧
    ¬ ∃ U u, coreData.IsUMGHD coreF U u := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have h₁ := coreData_isGHD (a := -Real.pi) (b := Real.pi) (by linarith) (by linarith) hpi
  have h₂ := coreData_isGHD (a := -(Real.pi / 2)) (b := 3 * Real.pi / 2) (by linarith) (by linarith) (by linarith)
  refine ⟨fun _ p ↦ coreB_isLorentzForm _, coreF_zero, ⟨_, _, h₁⟩, fun U₁ u₁ U₂ u₂ h h' x hx ↦
    (coreData_eqOn h hx.1).trans (coreData_eqOn h' hx.2).symm, fun H ↦ ?_⟩
  have hc := ((WaveData.exists_isUMGHD_iff contDiff_coreG contDiff_coreF).1 H).2 _ _ _ _ h₁ h₂
  have hre : ∀ p, (sectorMap p).re = Real.exp p.2 * Real.cos p.1 := fun p ↦ Complex.exp_re _
  have him : ∀ p, (sectorMap p).im = Real.exp p.2 * Real.sin p.1 := fun p ↦ Complex.exp_im _
  let A : Set (ℂ × ℝ) := {z | z.1.re < 0} ∩ {z | z.1.im < 0}
  let B : Set (ℂ × ℝ) := {z | 0 < z.1.re} ∪ {z | 0 < z.1.im}
  have c1 : Continuous fun z : ℂ × ℝ ↦ z.1.re := Complex.continuous_re.comp continuous_fst
  have c2 : Continuous fun z : ℂ × ℝ ↦ z.1.im := Complex.continuous_im.comp continuous_fst
  have hA : IsOpen A := (isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)
  have hB : IsOpen B := (isOpen_lt continuous_const c1).union (isOpen_lt continuous_const c2)
  have hcover : ((euclProdOpens ℝ (ringDom (-Real.pi) Real.pi) ⊓ euclProdOpens ℝ (ringDom (-(Real.pi / 2)) (3 * Real.pi / 2)) : Opens (ℂ × ℝ)) :
      Set (ℂ × ℝ)) ⊆ A ∪ B := by
    rintro ⟨z, w⟩ ⟨⟨p, ⟨⟨hp1, hp2⟩, -⟩, hpz⟩, q, ⟨⟨hq1, hq2⟩, -⟩, hqz⟩
    have hpz : sectorMap p = z := hpz
    have hqz : sectorMap q = z := hqz
    by_contra hn
    simp only [A, B, mem_union, mem_inter_iff, mem_setOf_eq, not_or, not_and, not_lt] at hn
    obtain ⟨n1, n2, n3⟩ := hn
    have ep := Real.exp_pos p.2
    have eq := Real.exp_pos q.2
    rcases n2.eq_or_lt with h0 | h0
    · rw [← hqz, hre] at h0
      rw [← hqz, him] at n3
      have c0 : Real.cos q.1 = 0 := (mul_eq_zero.1 h0).resolve_left eq.ne'
      have s0 : Real.sin q.1 ≤ 0 := by by_contra h; exact absurd (mul_pos eq (not_le.1 h)) (not_lt.2 n3)
      rcases lt_or_ge q.1 (Real.pi / 2) with h1 | h1
      · exact (Real.cos_pos_of_mem_Ioo ⟨hq1, h1⟩).ne' c0
      · rcases h1.eq_or_lt with h1 | h1
        · rw [← h1, Real.sin_pi_div_two] at s0; linarith
        · exact (Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)).ne c0
    · have h3 := le_antisymm n3 (n1 h0)
      rw [← hpz, him] at h3
      rw [← hpz, hre] at h0
      have s0 : Real.sin p.1 = 0 := (mul_eq_zero.1 h3).resolve_left ep.ne'
      have p0 : p.1 = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt hp1 hp2).1 s0
      rw [p0, Real.cos_zero, mul_one] at h0
      linarith
  have hball : ∀ t : ℝ, |t| < 10 → Metric.closedBall (10 : ℝ) |t| ⊆ posLine := fun t ht x hx ↦ by
    have := abs_le.1 (Real.dist_eq x 10 ▸ Metric.mem_closedBall.1 hx)
    change 0 < x
    linarith [this.1]
  have hneA : (((euclProdOpens ℝ (ringDom (-Real.pi) Real.pi) ⊓ euclProdOpens ℝ (ringDom (-(Real.pi / 2)) (3 * Real.pi / 2)) : Opens (ℂ × ℝ)) :
      Set (ℂ × ℝ)) ∩ A).Nonempty := by
    refine ⟨(sectorMap (-(3 * Real.pi / 4), 10), 0), ⟨⟨_, ⟨⟨by linarith, by linarith⟩, hball _ ?_⟩, rfl⟩, (5 * Real.pi / 4, 10),
      ⟨⟨by linarith, by linarith⟩, hball _ ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [abs_lt]; constructor <;> simp only <;> linarith
    · rw [abs_lt]; constructor <;> simp only <;> linarith
    · refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
      apply Complex.ext
      · simp [sectorLog]
      · simp [sectorLog]; ring
    · change (sectorMap _).re < 0
      rw [hre, Real.cos_neg]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
    · change (sectorMap _).im < 0
      rw [him]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
  have hneB : (((euclProdOpens ℝ (ringDom (-Real.pi) Real.pi) ⊓ euclProdOpens ℝ (ringDom (-(Real.pi / 2)) (3 * Real.pi / 2)) : Opens (ℂ × ℝ)) :
      Set (ℂ × ℝ)) ∩ B).Nonempty := by
    refine ⟨coreEmb 0, ⟨h₁.2.1 ⟨0, rfl⟩, h₂.2.1 ⟨0, rfl⟩⟩, .inl ?_⟩
    change 0 < (sectorMap _).re
    rw [hre]; simp; positivity
  obtain ⟨z, -, ⟨z1, z2⟩, z3⟩ := hc A B hA hB hcover hneA hneB
  rcases z3 with z3 | z3
  exacts [lt_asymm (show z.1.re < 0 from z1) z3, lt_asymm (show z.1.im < 0 from z2) z3]

end Lorentz.Quasilinear
