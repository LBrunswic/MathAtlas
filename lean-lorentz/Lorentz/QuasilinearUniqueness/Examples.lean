import Causal.UnionGloballyHyperbolic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Lorentz.QuasilinearLocal.Examples
import Lorentz.QuasilinearUniqueness

/-!
# ERS, Theorem 4.64, Remark 4.67, Corollaries 4.68, 4.69, 4.71: instances

Programme target T-loc-quasilinear-uniqueness (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:858–963`.

1. **`spiral_instance_corollary_4_68`: two GHDs of the same data that differ at a point of `U₁ ∩ U₂`**, so `U₁ ∩ U₂` is not connected. It is an instance of
   Corollary 4.68, and it shows that « `U₁ ∩ U₂` connected » cannot be dropped from Theorem 4.64.
2. `instance_theorem_4_64_remark_4_67`: `u₁ = t` on `{-1 < t < 2}`, `u₂ = cutU` on `{-2 < t < 1}`, for `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`; time orientations and a
   normal of `S` are given. `instance_corollary_4_71`: the same two developments.
3. `instance_corollary_4_69`: any solution of the wave equation on `ℝ × X`.

## The two developments of 1

The equation is `g^{μν}(u) ∂_μ ∂_ν u = 0` in the plane, `g(u)(v, w) = -Re (e^{-2iu} v w)` (`spiralG`): `g(u)` is Lorentzian for every `u`, smooth, and its time direction
makes the angle `u` with the first axis. A branch `u` of the polar angle is a solution, with the metric `-dr² + r² du²`. `S` is the logarithmic spiral
`exp ((π/6) (1 + 2i) x)`, `x ∈ ℝ`; it is spacelike. `exp ((π/6) ((2t + x) + i (2x + t)))` maps each band `{a < t < b}`, `b - a ≤ 4`, injectively and conformally
onto an open set `spiralDom a b`, which is therefore globally hyperbolic with Cauchy surface `S`. The bands `{-1 < t < 3}` and `{-3 < t < 1}` give the two
developments. The point `e^{(π/6)(4 + 2i)}`, `t = 2` in the first and `t = -2` in the second, has the angles `π/3` and `7π/3`.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, Lorentz metric valued; `F` smooth, `F(0, 0) = 0` (`:812`) | ✓ in 1: for all values of `u`, `du`; `F = 0` |
| two GHDs of the same data on a connected `S` (`:814`) | ✓ proved in every instance |
| `U₁ ∩ U₂` connected | ✓ proved in 2; false in 1 |

## SCOPE (disclosed)

* The paper says itself that `U₁ ∩ U₂` need not be connected and that uniqueness then fails (`:850`, `:974`). Its example is another one, which is not in Lean:
  Theorem 3.45, the subluminal Born–Infeld equation, made Lorentz metric valued by a cut-off (`:738`), with data on `{x⁰ = 0}`. It shows more than 1: the failure occurs
  for a subluminal equation and the simplest `S`. In 1 the equation is subluminal for no Minkowski metric, its cones turning with `u`, and `S` is a spiral.
* The equation of 1 has no field `T` as in (4.62): `spiralG (a + π/2) = -spiralG a` (`spiralG_not_isTimelikeField`). So Corollary 4.71 does not apply to it.
* In 2 the solutions are explicit, and equal on the overlap by inspection: it is an instance of the hypotheses. `exU_eqOn_of_isGHD` and 3 are about an
  arbitrary second development.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

/-! ### The equation -/

/-- `g(u, du)(v, w) = -Re (e^{-2iu} v w)` on `ℂ = ℝ²`: the time direction makes the angle `u` with the real axis. -/
def spiralG (a : ℝ) (_ : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  -((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM) ∘L
    ((ContinuousLinearMap.mul ℝ ℂ) ∘L (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-(2 * a * Complex.I))))))

@[simp] theorem spiralG_apply (a : ℝ) (p : ℂ →L[ℝ] ℝ) (v w : ℂ) :
    spiralG a p v w = -(Complex.exp (-(2 * a * Complex.I)) * v * w).re := by
  simp [spiralG]

theorem contDiff_spiralG : ContDiff ℝ ∞ (fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ spiralG p.1 p.2) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ Complex.exp (-(2 * (p.1 : ℂ) * Complex.I)) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ ((p.1 : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact ((contDiff_const.mul h1).mul contDiff_const).neg.cexp
  unfold spiralG
  exact ((contDiff_const (c := ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM)).clm_comp
    ((contDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)).clm_comp ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp h))).neg

/-- `spiralG` is Lorentz metric valued. -/
theorem spiralG_isLorentzForm (a : ℝ) (p : ℂ →L[ℝ] ℝ) : IsLorentzForm (spiralG a p) := by
  have e : Complex.exp (-(2 * a * Complex.I)) = Complex.exp (-(a * Complex.I)) * Complex.exp (-(a * Complex.I)) := by
    rw [← Complex.exp_add]; ring_nf
  have e' : Complex.exp (-(a * Complex.I)) * Complex.exp (a * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
  refine ⟨fun v w ↦ by rw [spiralG_apply, spiralG_apply]; ring_nf, Complex.exp (a * Complex.I), ?_, fun v hv h0 ↦ ?_⟩
  · rw [spiralG_apply, e, show Complex.exp (-(a * Complex.I)) * Complex.exp (-(a * Complex.I)) * Complex.exp (a * Complex.I) *
      Complex.exp (a * Complex.I) = (Complex.exp (-(a * Complex.I)) * Complex.exp (a * Complex.I)) ^ 2 by ring, e']
    norm_num
  · rw [spiralG_apply, e, show Complex.exp (-(a * Complex.I)) * Complex.exp (-(a * Complex.I)) * Complex.exp (a * Complex.I) * v =
      (Complex.exp (-(a * Complex.I)) * Complex.exp (a * Complex.I)) * (Complex.exp (-(a * Complex.I)) * v) by ring, e', one_mul,
      neg_eq_zero] at hv
    rw [spiralG_apply, e, show Complex.exp (-(a * Complex.I)) * Complex.exp (-(a * Complex.I)) * v * v =
      (Complex.exp (-(a * Complex.I)) * v) * (Complex.exp (-(a * Complex.I)) * v) by ring, Complex.mul_re, hv]
    have h1 : (Complex.exp (-(a * Complex.I)) * v).im ≠ 0 := fun h ↦
      (mul_ne_zero (Complex.exp_ne_zero _) h0) (Complex.ext hv h)
    have := mul_self_pos.2 h1
    linarith

/-- **No field is timelike for all values of `g`**, (4.62): a quarter turn of the time direction changes the sign of the metric. -/
theorem spiralG_not_isTimelikeField (T : ℂ → ℂ) : ¬ IsTimelikeField spiralG T := fun H ↦ by
  have h1 := H 0 0 (spiralG_isLorentzForm _ _) 0
  have h2 := H (Real.pi / 2) 0 (spiralG_isLorentzForm _ _) 0
  have e : Complex.exp (-(2 * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -1 := by
    rw [show -(2 * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [spiralG_apply] at h1 h2
  rw [e] at h2
  simp at h1 h2
  linarith

/-! ### The map -/

/-- `(t, x) ↦ (π/6) ((2t + x) + i (2x + t))`. -/
def spiralLog (p : ℝ × ℝ) : ℂ := ⟨Real.pi / 6 * (2 * p.1 + p.2), Real.pi / 6 * (2 * p.2 + p.1)⟩

/-- `(t, x) ↦ exp (spiralLog (t, x))`; the line `{t = 0}` goes to a logarithmic spiral. -/
def spiralMap (p : ℝ × ℝ) : ℂ := Complex.exp (spiralLog p)

/-- `spiralLog` as a linear equivalence. -/
def spiralLogL : (ℝ × ℝ) ≃L[ℝ] ℂ := LinearEquiv.toContinuousLinearEquiv
  { toFun := spiralLog
    map_add' := fun p q ↦ by apply Complex.ext <;> simp [spiralLog] <;> ring
    map_smul' := fun c p ↦ by apply Complex.ext <;> simp [spiralLog] <;> ring
    invFun := fun z ↦ (2 / Real.pi * (2 * z.re - z.im), 2 / Real.pi * (2 * z.im - z.re))
    left_inv := fun p ↦ by
      have := Real.pi_ne_zero
      refine Prod.ext ?_ ?_ <;> simp only [spiralLog] <;> field_simp <;> ring
    right_inv := fun z ↦ by
      have := Real.pi_ne_zero
      apply Complex.ext <;> simp only [spiralLog] <;> field_simp <;> ring }

@[simp] theorem spiralLogL_apply (p : ℝ × ℝ) : spiralLogL p = spiralLog p := rfl

theorem hasFDerivAt_spiralMap (p : ℝ × ℝ) :
    HasFDerivAt spiralMap ((ContinuousLinearMap.mul ℝ ℂ (spiralMap p)) ∘L (spiralLogL : (ℝ × ℝ) →L[ℝ] ℂ)) p := by
  have h1 : HasFDerivAt (fun p ↦ Complex.exp (spiralLog p)) (Complex.exp (spiralLog p) • (spiralLogL : (ℝ × ℝ) →L[ℝ] ℂ)) p :=
    HasFDerivAt.cexp (spiralLogL.hasFDerivAt (x := p))
  refine h1.congr_fderiv ?_
  ext <;> simp [spiralMap]

theorem contDiff_spiralMap : ContDiff ℝ ∞ spiralMap := (spiralLogL.contDiff (n := ∞)).cexp

/-- `spiralMap` is injective on a band of width 4. -/
theorem injOn_spiralMap {a b : ℝ} (h : b ≤ a + 4) : InjOn spiralMap (band ℝ a b) := by
  intro p hp q hq hpq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hpq
  have hpi := Real.pi_pos
  have h1 := congrArg Complex.re hn
  have h2 := congrArg Complex.im hn
  simp [spiralLog] at h1 h2
  have h1' : 2 * p.1 + p.2 = 2 * q.1 + q.2 := h1
  have h2' : 2 * p.2 + p.1 = 2 * q.2 + q.1 + 12 * n := by
    have : Real.pi * (2 * p.2 + p.1) = Real.pi * (2 * q.2 + q.1 + 12 * n) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have h3 : p.1 - q.1 = -4 * n := by linarith
  have hp : a < p.1 ∧ p.1 < b := hp
  have hq : a < q.1 ∧ q.1 < b := hq
  have h4 : (n : ℝ) < 1 := by linarith [hp.1, hq.2]
  have h5 : (-1 : ℝ) < n := by linarith [hp.2, hq.1]
  have h6 : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast h4
    have a2 : -1 < n := by exact_mod_cast h5
    omega
  rw [h6] at h3 h2'
  simp at h3 h2'
  exact Prod.ext (by linarith) (by linarith)

theorem map_nhds_spiralMap (p : ℝ × ℝ) : map spiralMap (𝓝 p) = 𝓝 (spiralMap p) := by
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := spiralLogL.trans (LinearEquiv.toContinuousLinearEquiv
    ((LinearEquiv.smulOfNeZero ℂ ℂ (spiralMap p) (Complex.exp_ne_zero _)).restrictScalars ℝ))
  have h : HasStrictFDerivAt spiralMap (e : (ℝ × ℝ) →L[ℝ] ℂ) p := by
    refine (contDiff_spiralMap.contDiffAt.hasStrictFDerivAt' (hasFDerivAt_spiralMap p) (by simp)).congr_fderiv ?_
    ext <;> simp [e]
  exact h.map_nhds_eq_of_equiv

/-- The image of a band. -/
def spiralDom (a b : ℝ) : Opens ℂ := ⟨spiralMap '' band ℝ a b, isOpen_iff_mem_nhds.2 (by
  rintro _ ⟨p, hp, rfl⟩
  rw [← map_nhds_spiralMap]
  exact image_mem_map ((band ℝ a b).isOpen.mem_nhds hp))⟩

/-- The angle, `u = arg` in the sheet of the band. -/
def spiralU (a b : ℝ) (z : ℂ) : ℝ := (spiralLog (Function.invFunOn spiralMap (band ℝ a b) z)).im

theorem spiralU_map {a b : ℝ} (h : b ≤ a + 4) {p : ℝ × ℝ} (hp : p ∈ band ℝ a b) : spiralU a b (spiralMap p) = (spiralLog p).im := by
  rw [spiralU, (injOn_spiralMap h).leftInvOn_invFunOn hp]

/-- Near a point of the domain the angle is a branch of the argument. -/
theorem spiralU_eventuallyEq {a b : ℝ} (h : b ≤ a + 4) {p : ℝ × ℝ} (hp : p ∈ band ℝ a b) :
    spiralU a b =ᶠ[𝓝 (spiralMap p)] fun z ↦ (Complex.log (z / spiralMap p)).im + (spiralLog p).im := by
  have hc : Continuous fun q ↦ (spiralLog q).im - (spiralLog p).im := by unfold spiralLog; fun_prop
  have h1 : ∀ᶠ q in 𝓝 p, (spiralLog q).im - (spiralLog p).im ∈ Ioo (-Real.pi) Real.pi :=
    hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  have h2 : ∀ᶠ q in 𝓝 p, q ∈ band ℝ a b := (band ℝ a b).isOpen.mem_nhds hp
  rw [Filter.EventuallyEq, ← map_nhds_spiralMap, eventually_map]
  filter_upwards [h1, h2] with q hq hqb
  rw [spiralU_map h hqb, spiralMap, spiralMap, ← Complex.exp_sub, Complex.log_exp (by simpa using hq.1) (by simpa using hq.2.le)]
  simp

theorem hasFDerivAt_angle {z₀ z : ℂ} (h0 : z₀ ≠ 0) (hz : z / z₀ ∈ Complex.slitPlane) (c : ℝ) :
    HasFDerivAt (fun z ↦ (Complex.log (z / z₀)).im + c) (Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ z⁻¹) z := by
  have h1 : HasDerivAt (fun z ↦ Complex.log (z / z₀)) (z⁻¹) z := by
    refine (((hasDerivAt_id z).div_const z₀).clog hz).congr_deriv ?_
    have : z ≠ 0 := fun h ↦ by rw [h, zero_div] at hz; simp at hz
    simp only [id]
    field_simp
  have h2 : HasFDerivAt (fun z ↦ Complex.log (z / z₀)) (ContinuousLinearMap.mul ℝ ℂ z⁻¹) z :=
    (h1.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  exact (Complex.imCLM.hasFDerivAt.comp z h2).add_const c

section Solution

variable {a b : ℝ} (h : b ≤ a + 4) {p : ℝ × ℝ} (hp : p ∈ band ℝ a b)
include h hp

theorem spiralU_fderiv_eventuallyEq :
    fderiv ℝ (spiralU a b) =ᶠ[𝓝 (spiralMap p)] fun z ↦ Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ z⁻¹ := by
  have h0 : spiralMap p ≠ 0 := Complex.exp_ne_zero _
  have h1 : ∀ᶠ z in 𝓝 (spiralMap p), z / spiralMap p ∈ Complex.slitPlane :=
    (continuousAt_id.div_const _).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [h0]))
  filter_upwards [(spiralU_eventuallyEq h hp).eventuallyEq_nhds, h1] with z hz hz1
  rw [hz.fderiv_eq]
  exact (hasFDerivAt_angle h0 hz1 _).fderiv

theorem spiralU_contDiffAt : ContDiffAt ℝ ∞ (spiralU a b) (spiralMap p) := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (spiralU_eventuallyEq h hp)
  have h0 : spiralMap p ≠ 0 := Complex.exp_ne_zero _
  have h1 : ContDiffAt ℝ ∞ (fun z ↦ Complex.log (z / spiralMap p)) (spiralMap p) := by
    have h2 : ContDiffAt ℂ ∞ (fun z ↦ Complex.log (z / spiralMap p)) (spiralMap p) :=
      ContDiffAt.comp (g := Complex.log) _ (Complex.contDiffAt_log (by simp [h0])) (contDiffAt_id.div_const _)
    exact h2.restrict_scalars ℝ
  exact (Complex.imCLM.contDiff.contDiffAt.comp _ h1).add contDiffAt_const

theorem spiralU_fderiv_fderiv (v w : ℂ) :
    fderiv ℝ (fderiv ℝ (spiralU a b)) (spiralMap p) v w = -(v * w / spiralMap p ^ 2).im := by
  have h0 : spiralMap p ≠ 0 := Complex.exp_ne_zero _
  rw [(spiralU_fderiv_eventuallyEq h hp).fderiv_eq]
  have h1 : HasFDerivAt (fun z : ℂ ↦ z⁻¹) (ContinuousLinearMap.mul ℝ ℂ (-(spiralMap p ^ 2)⁻¹)) (spiralMap p) :=
    ((hasDerivAt_inv h0).hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  have h2 := ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM) ∘L (ContinuousLinearMap.mul ℝ ℂ)).hasFDerivAt.comp _ h1
  have h3 : fderiv ℝ (fun z : ℂ ↦ Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ z⁻¹) (spiralMap p) = _ := h2.fderiv
  rw [h3]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.mul_apply', Complex.imCLM_apply]
  rw [← Complex.neg_im]
  congr 1
  field_simp

theorem field_spiral (v w : ℂ) : field spiralG (spiralU a b) (spiralMap p) (spiralMap p * v) (spiralMap p * w) =
    -(Complex.normSq (spiralMap p) * (v * w).re) := by
  have e : Complex.exp (-(2 * ((spiralLog p).im : ℂ) * Complex.I)) * (spiralMap p * spiralMap p) = (Complex.normSq (spiralMap p) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, spiralMap, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    apply Complex.ext
    · simp
    · simp; ring
  change spiralG (spiralU a b (spiralMap p)) _ _ _ = _
  rw [spiralG_apply, spiralU_map h hp, show ∀ A : ℂ, A * (spiralMap p * v) * (spiralMap p * w) =
    A * (spiralMap p * spiralMap p) * (v * w) from fun A ↦ by ring, e, Complex.re_ofReal_mul]

/-- **The angle solves `g^{μν}(u) ∂_μ ∂_ν u = 0`** at a point of the domain. -/
theorem spiralU_equation :
    formTrace (field spiralG (spiralU a b) (spiralMap p)) (fderiv ℝ (fderiv ℝ (spiralU a b)) (spiralMap p)) = 0 := by
  have h0 : spiralMap p ≠ 0 := Complex.exp_ne_zero _
  set ρ : ℝ := Complex.normSq (spiralMap p)
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 h0).ne'
  have hr : ∀ v, raise (field spiralG (spiralU a b) (spiralMap p)) (fderiv ℝ (fderiv ℝ (spiralU a b)) (spiralMap p)) v =
      -Complex.I / ρ * v := fun v ↦ by
    refine (eq_raise (spiralG_isLorentzForm _ _).isInvertible fun w ↦ ?_).symm
    rw [spiralU_fderiv_fderiv h hp]
    have e1 : -Complex.I / ρ * v = spiralMap p * (-Complex.I / ρ * (v / spiralMap p)) := by field_simp
    have e2 : w = spiralMap p * (w / spiralMap p) := by field_simp
    have e3 := field_spiral h hp (-Complex.I / ρ * (v / spiralMap p)) (w / spiralMap p)
    rw [← e1, ← e2] at e3
    refine e3.trans ?_
    rw [show v * w / spiralMap p ^ 2 = (v / spiralMap p) * (w / spiralMap p) by field_simp, ← Complex.re_ofReal_mul,
      show (ρ : ℂ) * (-Complex.I / ρ * (v / spiralMap p) * (w / spiralMap p)) = -Complex.I * ((v / spiralMap p) * (w / spiralMap p)) by
        field_simp]
    simp
  rw [formTrace, LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace, Fin.sum_univ_two]
  simp [LinearMap.toMatrix_apply, hr, Complex.div_re, Complex.div_im]

end Solution

theorem spiralU_isSolution {a b : ℝ} (h : b ≤ a + 4) : IsSolution spiralG (fun _ _ ↦ 0) (spiralDom a b) (spiralU a b) := by
  refine ⟨?_, fun _ _ ↦ spiralG_isLorentzForm _ _, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact (spiralU_contDiffAt h hp).contDiffWithinAt
  · rintro _ ⟨p, hp, rfl⟩; exact spiralU_equation h hp

/-! ### The causality -/

section Causality

variable {a b : ℝ} (h : b ≤ a + 4)

/-- The pulled back metric: Minkowski's times a function. -/
def spiralPullForm (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (Complex.normSq (spiralMap p) * (3 * (Real.pi / 6) ^ 2)) • minkowskiForm ℝ

theorem spiralPullFactor_pos (p : ℝ × ℝ) : 0 < Complex.normSq (spiralMap p) * (3 * (Real.pi / 6) ^ 2) :=
  mul_pos (Complex.normSq_pos.2 (Complex.exp_ne_zero _)) (by positivity)

theorem spiralLog_mul_re (v w : ℝ × ℝ) : -(spiralLog v * spiralLog w).re = 3 * (Real.pi / 6) ^ 2 * minkowskiForm ℝ v w := by
  simp [spiralLog]; ring

theorem spiralPullForm_isLorentzForm (p : ℝ × ℝ) : IsLorentzForm (spiralPullForm p) := by
  have hm := waveG_isLorentzForm ℝ 0 0
  have h0 := spiralPullFactor_pos p
  refine ⟨fun v w ↦ congrArg (_ * ·) (hm.symm v w), ?_⟩
  obtain ⟨t, h1, h2⟩ := hm.signature
  refine ⟨t, mul_neg_of_pos_of_neg h0 h1, fun v hv hv0 ↦ mul_pos h0 (h2 v ?_ hv0)⟩
  exact (mul_eq_zero.1 hv).resolve_left h0.ne'

theorem continuous_spiralPullForm : Continuous spiralPullForm :=
  ((Complex.continuous_normSq.comp contDiff_spiralMap.continuous).mul continuous_const).smul continuous_const

def spiralPullMetric (a b : ℝ) : Metric (ℝ × ℝ) (band ℝ a b) :=
  Metric.ofFormOn (band ℝ a b) spiralPullForm (fun p _ ↦ spiralPullForm_isLorentzForm p) continuous_spiralPullForm.continuousOn

def spiralPullTime (a b : ℝ) : TimeOrientation (spiralPullMetric a b) :=
  TimeOrientation.ofFieldOn (fun _ ↦ ((1, 0) : ℝ × ℝ)) continuousOn_const fun x ↦
    mul_neg_of_pos_of_neg (spiralPullFactor_pos x) (by simp)

theorem spiralPullTime_le_iff {N : Opens (ℝ × ℝ)} (hN : N ≤ band ℝ a b) (x y : ℝ × ℝ) :
    (spiralPullTime a b).ambientCausality.le N x y ↔ (minkowskiTime ℝ).causality.le N x y := by
  have key : ∀ (z : ℝ × ℝ) (hz : z ∈ band ℝ a b) (v : ℝ × ℝ), (spiralPullTime a b).IsFutureCausal (x := ⟨z, hz⟩) v ↔
      ((minkowskiTime ℝ).restrict (band ℝ a b)).IsFutureCausal (x := ⟨z, hz⟩) v := fun z hz v ↦ by
    have h0 := spiralPullFactor_pos z
    refine and_congr (and_congr Iff.rfl ?_) ?_
    · change _ * minkowskiForm ℝ v v ≤ 0 ↔ minkowskiForm ℝ v v ≤ 0
      exact ⟨fun h ↦ not_lt.1 fun h' ↦ absurd (mul_pos h0 h') (not_lt.2 h), fun h ↦ mul_nonpos_of_nonneg_of_nonpos h0.le h⟩
    · change _ * minkowskiForm ℝ (1, 0) v < 0 ↔ minkowskiForm ℝ (1, 0) v < 0
      exact ⟨fun h ↦ not_le.1 fun h' ↦ absurd (mul_nonneg h0.le h') (not_le.2 h), fun h ↦ mul_neg_of_pos_of_neg h0 h⟩
  have h1 : (spiralPullTime a b).ambientCausality.le N x y ↔ ((minkowskiTime ℝ).restrict (band ℝ a b)).ambientCausality.le N x y :=
    ⟨TimeOrientation.ambientCausality_le_of_cones hN hN fun z hz _ _ v ↦ (key z hz v).1,
      TimeOrientation.ambientCausality_le_of_cones hN hN fun z hz _ _ v ↦ (key z hz v).2⟩
  rw [h1]
  constructor
  · intro H
    exact ((minkowskiTime ℝ).restrict_ambientCausality_iff hN ⟨x, hN (Causal.Precausality.le_mem_left _ H)⟩
      ⟨y, hN (Causal.Precausality.le_mem_right _ H)⟩).1.1 H
  · intro H
    exact ((minkowskiTime ℝ).restrict_ambientCausality_iff hN ⟨x, hN (Causal.Precausality.le_mem_left _ H)⟩
      ⟨y, hN (Causal.Precausality.le_mem_right _ H)⟩).1.2 H

theorem spiralPullTime_globallyHyperbolic : (spiralPullTime a b).causality.GloballyHyperbolic := by
  have hconv : (minkowskiTime ℝ).causality.CausallyConvexIn (band ℝ a b : Set (ℝ × ℝ)) ⊤ :=
    ⟨subset_univ _, fun p hp q hq z hz ↦ by
      obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
      have h1 := (norm_nonneg _).trans (minkowskiTime_le_iff.1 h1)
      have h2 := (norm_nonneg _).trans (minkowskiTime_le_iff.1 h2)
      exact ⟨by linarith [hp.1], by linarith [hq.2]⟩⟩
  refine (spiralPullTime a b).ambientCausality_globallyHyperbolicOn_iff.1
    (Causal.Causality.globallyHyperbolicOn_of_agree (fun x y ↦ (spiralPullTime_le_iff le_rfl x y).symm) ?_)
  exact .of_causallyConvexIn (minkowskiTime ℝ).causality_causallyArcConnected
    (Causal.Causality.globallyHyperbolicOn_top.2 (minkowskiTime_globallyHyperbolic (F := ℝ))) hconv

theorem spiralPullTime_isCauchySurface (ha : a < 0) (hb : 0 < b) :
    (spiralPullTime a b).causality.IsCauchySurface (Subtype.val ⁻¹' {z : ℝ × ℝ | z.1 = 0}) :=
  (spiralPullTime a b).ambientCausality_isCauchySurfaceOn_iff.1 (Causal.Causality.isCauchySurfaceOn_of_agree
    (fun _ hN x y ↦ (spiralPullTime_le_iff hN x y).symm) (minkowskiTime_isCauchySurfaceOn_band ℝ ha hb))

include h

/-- `g(u, du)` on the domain. -/
theorem spiral_isHyperbolicOn : IsHyperbolicOn spiralG (spiralU a b) (spiralDom a b) :=
  (spiralU_isSolution h).isHyperbolicOn contDiff_spiralG.continuous

theorem field_spiral_log {p : ℝ × ℝ} (hp : p ∈ band ℝ a b) (v w : ℝ × ℝ) :
    field spiralG (spiralU a b) (spiralMap p) (spiralMap p * spiralLog v) (spiralMap p * spiralLog w) = spiralPullForm p v w := by
  rw [field_spiral h hp, ← mul_neg, spiralLog_mul_re]
  exact (mul_assoc _ _ _).symm

/-- The time orientation of the domain by the image of `∂_t`. -/
def spiralTime : TimeOrientation (metric (spiral_isHyperbolicOn h)) :=
  TimeOrientation.ofFieldOn (fun z ↦ z * spiralLog (1, 0)) (by fun_prop) fun ⟨z, hz⟩ ↦ by
    obtain ⟨p, hp, rfl⟩ := hz
    change field spiralG (spiralU a b) (spiralMap p) _ _ < 0
    rw [field_spiral_log h hp]
    exact (spiralPullTime a b).timelike ⟨p, hp⟩

/-- The map of the band onto the domain. -/
def spiralIso (a b : ℝ) (p : band ℝ a b) : spiralDom a b := ⟨spiralMap p, p, p.2, rfl⟩

omit h in
theorem contMDiff_spiralIso : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (spiralIso a b) := fun q ↦ contMDiffAt_opens_val_comp_iff.1
  (contMDiffAt_subtype_iff.2 (contDiff_spiralMap.contMDiff.contMDiffAt (x := q.1)))

omit h in
theorem mfderiv_spiralIso (p : band ℝ a b) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (spiralIso a b) p v : ℂ) = spiralMap p * spiralLog v := by
  refine (mfderiv_opens_val_comp (contMDiff_spiralIso.mdifferentiable (by simp) p) v).symm.trans ?_
  refine (mfderiv_comp_opens_val (W := band ℝ a b) (f := spiralMap)
    (contDiff_spiralMap.contMDiff.mdifferentiable (by simp) p.1) v).trans ?_
  rw [mfderiv_eq_fderiv, (hasFDerivAt_spiralMap p.1).fderiv]
  rfl

theorem spiralIso_isMorOn : (spiralPullTime a b).IsMorOn (spiralTime h) ∞ ⊤ (spiralIso a b) := by
  refine ⟨⟨contMDiff_spiralIso.contMDiffOn, fun p _ v w ↦ ?_⟩, fun p _ ↦ ?_⟩
  · change field spiralG (spiralU a b) (spiralMap p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (spiralIso a b) p v : ℂ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (spiralIso a b) p w : ℂ) = spiralPullForm p v w
    rw [mfderiv_spiralIso, mfderiv_spiralIso]
    exact field_spiral_log h p.2 v w
  · change field spiralG (spiralU a b) (spiralMap p) (spiralMap p * spiralLog (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (spiralIso a b) p ((1, 0) : ℝ × ℝ) : ℂ) < 0
    rw [mfderiv_spiralIso, field_spiral_log h p.2]
    exact (spiralPullTime a b).timelike p

/-- **The domain is globally hyperbolic, and the spiral is a Cauchy surface of it.** -/
theorem spiralTime_facts (ha : a < 0) (hb : 0 < b) : (spiralTime h).causality.GloballyHyperbolic ∧
    (spiralTime h).causality.IsCauchySurface (Subtype.val ⁻¹' range fun x : ℝ ↦ spiralMap (0, x)) := by
  have hE := (spiralIso_isMorOn h).isEMorphismOn (by simp [finrank_prod, Complex.finrank_real_complex]) (by simp)
  have hinj : InjOn (spiralIso a b) (⊤ : Opens (band ℝ a b)) := fun p _ q _ hpq ↦
    Subtype.ext (injOn_spiralMap h p.2 q.2 (congrArg Subtype.val hpq))
  have hU : ((⊤ : Opens (spiralDom a b)) : Set (spiralDom a b)) = spiralIso a b '' (⊤ : Opens (band ℝ a b)) := by
    refine Eq.symm (eq_univ_of_forall ?_)
    rintro ⟨_, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, trivial, rfl⟩
  refine ⟨Causal.Causality.globallyHyperbolicOn_top.1 (hE.globallyHyperbolicOn_image hinj hU
    ((spiralTime h).causality_absolutelyMinimalOn ⊤) (Causal.Causality.globallyHyperbolicOn_top.2 spiralPullTime_globallyHyperbolic)), ?_⟩
  have hS : Subtype.val ⁻¹' (range fun x : ℝ ↦ spiralMap (0, x)) =
      spiralIso a b '' (Subtype.val ⁻¹' {z : ℝ × ℝ | z.1 = 0}) := by
    ext z
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⟨(0, x), ha, hb⟩, rfl, Subtype.ext hx⟩
    · rintro ⟨⟨⟨t, x⟩, hp⟩, ht, rfl⟩
      have ht : t = 0 := ht
      subst ht
      exact ⟨x, rfl⟩
  rw [hS]
  exact (hE.isCauchySurfaceOn_image_iff hinj le_rfl hU (subset_univ _)).1 (spiralPullTime_isCauchySurface ha hb)

end Causality

/-! ### The two developments -/

theorem spiral_isEmbedding : IsEmbedding fun x : ℝ ↦ spiralMap (0, x) := by
  have hc : Continuous fun x : ℝ ↦ spiralMap (0, x) := contDiff_spiralMap.continuous.comp (by fun_prop)
  let f : ℝ → {z : ℂ // z ≠ 0} := fun x ↦ ⟨spiralMap (0, x), Complex.exp_ne_zero _⟩
  have hf : IsEmbedding f := by
    refine IsEmbedding.of_leftInverse (f := fun z : {z : ℂ // z ≠ 0} ↦ Real.log ‖z.1‖ * (6 / Real.pi)) (fun x ↦ ?_) ?_
      (hc.subtype_mk _)
    · have := Real.pi_ne_zero
      simp only [f, spiralMap, Complex.norm_exp, Real.log_exp, spiralLog]
      field_simp
      ring
    · exact ((continuous_norm.comp continuous_subtype_val).log fun z ↦ norm_ne_zero_iff.2 z.2).mul continuous_const
  exact IsEmbedding.subtypeVal.comp hf

/-- **The data on the spiral** `S = {exp (π/6 (1 + 2i) x)}`: the angle and its differential. -/
def spiralData : WaveData spiralG ℝ ℝ :=
  WaveData.ofSolution (spiralU_isSolution (a := -1) (b := 3) (by norm_num)) (ι := fun x : ℝ ↦ spiralMap (0, x)) spiral_isEmbedding
    (contDiff_spiralMap.comp (by fun_prop)).contMDiff (by simp [Complex.finrank_real_complex]) (fun x ↦ ⟨(0, x), by constructor <;> norm_num, rfl⟩) fun x v hv ↦ by
      have hd : HasFDerivAt (fun x : ℝ ↦ spiralMap (0, x)) (((ContinuousLinearMap.mul ℝ ℂ (spiralMap (0, x))) ∘L
          (spiralLogL : (ℝ × ℝ) →L[ℝ] ℂ)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) x :=
        (hasFDerivAt_spiralMap (0, x)).comp x (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
      have e : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun x : ℝ ↦ spiralMap (0, x)) x v : ℂ) = spiralMap (0, x) * spiralLog (0, v) := by
        rw [mfderiv_eq_fderiv, hd.fderiv]; rfl
      have hv0 : ∀ w : ℝ, w ≠ 0 → 0 < minkowskiForm ℝ (0, w) (0, w) := fun w hw ↦ by simp; positivity
      rw [e, field_spiral_log (by norm_num) (by constructor <;> norm_num)]
      exact mul_pos (spiralPullFactor_pos _) (hv0 v hv)

theorem spiralData_surface : spiralData.surface = range fun x : ℝ ↦ spiralMap (0, x) := rfl

/-- **The angle on every band is a GHD of these data.** -/
theorem spiralData_isGHD {a b : ℝ} (h : b ≤ a + 4) (ha : a < 0) (hb : 0 < b) :
    spiralData.IsGHD (fun _ _ ↦ 0) (spiralDom a b) (spiralU a b) := by
  have hS : spiralData.surface ⊆ spiralDom a b := by rintro _ ⟨x, rfl⟩; exact ⟨(0, x), ⟨ha, hb⟩, rfl⟩
  have hs : spiralData.Solves (fun _ _ ↦ 0) (spiralDom a b) (spiralU a b) := by
    refine ⟨spiralU_isSolution h, fun x _ ↦ ?_⟩
    have h0 : ((0, x) : ℝ × ℝ) ∈ band ℝ a b := ⟨ha, hb⟩
    have h1 : ((0, x) : ℝ × ℝ) ∈ band ℝ (-1) 3 := by constructor <;> norm_num
    constructor
    · change spiralU a b (spiralMap (0, x)) = spiralU (-1) 3 (spiralMap (0, x))
      rw [spiralU_map h h0, spiralU_map (by norm_num) h1]
    · change fderiv ℝ (spiralU a b) (spiralMap (0, x)) = fderiv ℝ (spiralU (-1) 3) (spiralMap (0, x))
      rw [(spiralU_fderiv_eventuallyEq h h0).self_of_nhds, (spiralU_fderiv_eventuallyEq (by norm_num) h1).self_of_nhds]
  obtain ⟨hG, hC⟩ := spiralTime_facts h ha hb
  exact ⟨hs, hS, spiral_isHyperbolicOn h, spiralTime h, hG, (spiralData.isTimelikeCauchyOn_iff contDiff_spiralG hs hS (spiralTime h) hG).2
    ((spiralTime h).ambientCausality_isCauchySurfaceOn_iff.2 hC)⟩

/-- **Corollary 4.68 applied: two GHDs of the same data that differ on their overlap.** -/
theorem spiral_instance_corollary_4_68 :
    spiralData.IsGHD (fun _ _ ↦ 0) (spiralDom (-1) 3) (spiralU (-1) 3) ∧
      spiralData.IsGHD (fun _ _ ↦ 0) (spiralDom (-3) 1) (spiralU (-3) 1) ∧
      (∃ z ∈ spiralDom (-1) 3 ⊓ spiralDom (-3) 1, spiralU (-1) 3 z ≠ spiralU (-3) 1 z) ∧
      ¬ IsConnected ((spiralDom (-1) 3 ⊓ spiralDom (-3) 1 : Opens ℂ) : Set ℂ) := by
  have h₁ := spiralData_isGHD (a := -1) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := spiralData_isGHD (a := -3) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have m₁ : ((2, 0) : ℝ × ℝ) ∈ band ℝ (-1) 3 := by constructor <;> norm_num
  have m₂ : ((-2, 8) : ℝ × ℝ) ∈ band ℝ (-3) 1 := by constructor <;> norm_num
  have e : spiralMap (-2, 8) = spiralMap (2, 0) := by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    apply Complex.ext
    · simp [spiralLog]; ring
    · simp [spiralLog]; ring
  have hx : ∃ z ∈ spiralDom (-1) 3 ⊓ spiralDom (-3) 1, spiralU (-1) 3 z ≠ spiralU (-3) 1 z := by
    refine ⟨spiralMap (2, 0), ⟨⟨_, m₁, rfl⟩, _, m₂, e⟩, ?_⟩
    rw [spiralU_map (by norm_num) m₁, ← e, spiralU_map (by norm_num) m₂]
    intro H
    have := Real.pi_pos
    simp only [spiralLog] at H
    linarith
  exact ⟨h₁, h₂, hx, WaveData.ers_corollary_4_68 contDiff_spiralG contDiff_const h₁ h₂ hx⟩

/-! ### Theorem 4.64, Remark 4.67 and Corollaries 4.69, 4.71 -/

section Band

universe u

variable (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Theorem 4.64 and Remark 4.67 applied**: `u₁ = t` on `U₁ = {-1 < t < 2}`, `u₂ = cutU` on `U₂ = {-2 < t < 1}`, the normal `∂₀`. The overlap is
the maximal common GHD, and a point of the overlap that is chronologically after `S` in `U₁` is so in `U₂`. -/
theorem instance_theorem_4_64_remark_4_67 :
    EqOn (exU X) (cutU X) (band X (-1) 2 ⊓ band X (-2) 1 : Opens (ℝ × X)) ∧
      IsGreatest {O : Opens (ℝ × X) | ∃ v, (exData X).IsGHD (fun _ _ ↦ 0) O v ∧ O ≤ band X (-1) 2 ⊓ band X (-2) 1 ∧ EqOn v (exU X) O ∧
        EqOn v (cutU X) O} (band X (-1) 2 ⊓ band X (-2) 1) ∧
      ∃ (k₂ : IsHyperbolicOn (exG X) (cutU X) (band X (-2) 1)) (σ₂ : TimeOrientation (metric k₂)),
        (∀ p, σ₂.IsFutureTimelike (x := ⟨(exData X).emb p, (exData_common X).2.1.2.1 ⟨p, rfl⟩⟩) ((1, 0) : ℝ × X)) ∧
        ∀ x ∈ band X (-1) 2 ⊓ band X (-2) 1, x ∈ (bandTime X (-1) 2).ambientCausality.Iplus (band X (-1) 2) (exData X).surface →
          x ∈ σ₂.ambientCausality.Iplus (band X (-2) 1) (exData X).surface := by
  haveI : PreconnectedSpace X := inferInstance
  obtain ⟨h₁, h₂, -⟩ := exData_common X
  have e : band X (-1) 2 ⊓ band X (-2) 1 = band X (-1) 1 := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith, h2⟩
  have hconn : IsPreconnected ((band X (-1) 2 ⊓ band X (-2) 1 : Opens (ℝ × X)) : Set (ℝ × X)) := by
    rw [e]; exact isPreconnected_band X _ _
  have key := WaveData.ers_remark_4_67 (contDiff_exG X ∞) contDiff_const h₁ h₂ hconn
  refine ⟨WaveData.ers_theorem_4_64 (contDiff_exG X ∞) contDiff_const h₁ h₂ hconn, key.1, ?_⟩
  have k₂ : IsHyperbolicOn (exG X) (cutU X) (band X (-2) 1) := (exU_isHyperbolicOn X _).congr (exU_eqOn_cutU X)
  let σ₂ : TimeOrientation (metric k₂) := TimeOrientation.ofFieldOn (fun _ ↦ ((1, 0) : ℝ × X)) continuousOn_const fun x ↦ by
    change field (exG X) (cutU X) x _ _ < 0
    rw [← field_eqOn (exU_eqOn_cutU X) x.2]
    exact (bandTime X (-2) 1).timelike x
  have hσ₂ : ∀ p, σ₂.IsFutureTimelike (x := ⟨(exData X).emb p, h₂.2.1 ⟨p, rfl⟩⟩) ((1, 0) : ℝ × X) := fun p ↦ σ₂.isFutureTimelike_field _
  refine ⟨k₂, σ₂, hσ₂, fun x hx hxI ↦ ?_⟩
  exact (key.2 (bandTime X (-1) 2) σ₂ (fun _ ↦ (1, 0)) (fun p ↦ (bandTime X (-1) 2).isFutureTimelike_field _) hσ₂ x hx).2.2.1 hxI

/-- **Corollary 4.69 applied** to the wave equation: `u₁` a solution on `ℝ × X`; every GHD of its data on `{t = 0}` is a restriction of it. -/
theorem instance_corollary_4_69 {u₁ : ℝ × X → ℝ} (h : IsSolution (waveG X) (fun _ _ ↦ 0) ⊤ u₁) :
    (waveDataOf X h).IsGHD (fun _ _ ↦ 0) ⊤ u₁ ∧
      ∀ {U₂ : Opens (ℝ × X)} {u₂ : ℝ × X → ℝ}, (waveDataOf X h).IsGHD (fun _ _ ↦ 0) U₂ u₂ → EqOn u₁ u₂ U₂ := by
  haveI : PreconnectedSpace X := inferInstance
  have h₁ := (waveDataOf_isGHD X h h (a := -1) (b := 1) (by norm_num) one_pos fun _ _ ↦ rfl).1
  exact ⟨h₁, fun h₂ ↦ WaveData.ers_corollary_4_69 (contDiff_waveG X ∞) contDiff_const h₁ h₂⟩

/-- **Corollary 4.71 applied** to the two developments of `exData_common`. -/
theorem instance_corollary_4_71 : ∀ x ∈ band X (-1) 2 ⊓ band X (-2) 1, exU X x = cutU X x :=
  exU_eqOn_of_isGHD X (by norm_num) (by norm_num) (exData_common X).2.1

end Band

end Quasilinear

end Lorentz
