import Lorentz.NoUGHDLine.Equation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Data on a straight line: an infinite family of developments that come back to it, and no UGHD

Programme target T-loc-quasilinear-no-ughd-closed (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1053`, `:1077–1088`.

The equation is that of `Lorentz.NoUGHDLine.Equation`. The data are on the whole line `S = {y = 0}`: `u = 0`, `du = x / (1 + x²) dy` (`lineData`).

* The solution: `u = arg cosh ζ`, `z = sinh ζ` (`lineU`), so `u = arg √(1 + z²)`. With `ζ = s + iθ` the metric `g(u)` is `|cosh ζ|² (ds² - dθ²)` (`field_line_log`), `u = Im H`
  with `H = log cosh ζ`, `H' = z / (1 + z²)`, and `H'' + 2 H'² = 1 / (1 + z²)`, which times `e^{2iu}` is real: that is the equation (`lineU_equation`).
* **`lineData_isGHD`: for every `δ` in `]0, π/2[`, `u` on `lineDom`, the image by `sinh` of `lineBand δ`, is a GHD of the data.** The causality is
  that of the Minkowski plane `(θ, s)`, in which the region is causally convex and `{θ = 0}` is a Cauchy surface of it. The domain leaves `S` on the side `x > 0`, turns round the point `i` and comes down
  over `x < 0`, above the thin part of it that
  contains `S`. At each `x < -sinh (π/2)` the distance from `S` to the part that comes down tends to 0 with `δ` (`lineData_exists_ne`); for `-sinh (π/2) < x < 0` it does not.
* **`lineData_exists_ne`: every GHD `u₁ : U₁ → ℝ` of the data differs from one of these**, at points above `S` as near as one likes to `-sinh s`, `s > π/2`: there `u₁` is near 0 and `u` near `π`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

/-! ### The angle of `cosh` -/

/-- `e^{-2i arg c} c² = |c|²`. -/
theorem exp_arg_mul_sq (c : ℂ) : Complex.exp (-(2 * c.arg * Complex.I)) * (c * c) = (Complex.normSq c : ℂ) := by
  have e : c = ‖c‖ * Complex.exp (c.arg * Complex.I) := (Complex.norm_mul_exp_arg_mul_I c).symm
  nth_rewrite 2 3 [e]
  rw [show Complex.exp (-(2 * c.arg * Complex.I)) * (‖c‖ * Complex.exp (c.arg * Complex.I) * (‖c‖ * Complex.exp (c.arg * Complex.I))) =
      ‖c‖ ^ 2 * (Complex.exp (-(2 * c.arg * Complex.I)) * Complex.exp (c.arg * Complex.I) * Complex.exp (c.arg * Complex.I)) by ring,
      ← Complex.exp_add, ← Complex.exp_add, Complex.normSq_eq_norm_sq]
  ring_nf; simp

/-- The inverse of `lineMap` on the region, as a complex number: a branch of `arsinh`. -/
def lineInv (δ : ℝ) (z : ℂ) : ℂ := lineLog (Function.invFunOn lineMap (lineBand δ) z)

/-- **The function `u`**: the argument of `cosh ζ`, `z = sinh ζ`, `ζ` in the region; so `u = arg √(1 + z²)`, the root being continued along the region. -/
def lineU (δ : ℝ) (z : ℂ) : ℝ := (Complex.cosh (lineInv δ z)).arg

section Solution

variable {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi / 2)

/-- The image of the region. -/
def lineDom : Opens ℂ := ⟨lineMap '' lineBand δ, isOpen_iff_mem_nhds.2 (by
  rintro _ ⟨p, hp, rfl⟩
  rw [← map_nhds_lineMap (cosh_ne_zero h0 h1 hp)]
  exact image_mem_map ((lineBand δ).isOpen.mem_nhds hp))⟩

include h0 h1

theorem lineInv_map {p : ℝ × ℝ} (hp : p ∈ lineBand δ) : lineInv δ (lineMap p) = lineLog p := by
  rw [lineInv, (injOn_lineMap h0 h1).leftInvOn_invFunOn hp]

theorem lineU_map {p : ℝ × ℝ} (hp : p ∈ lineBand δ) : lineU δ (lineMap p) = (Complex.cosh (lineLog p)).arg := by
  rw [lineU, lineInv_map h0 h1 hp]

theorem sinh_lineInv {z : ℂ} (hz : z ∈ lineDom h0 h1) : Complex.sinh (lineInv δ z) = z := by
  obtain ⟨p, hp, rfl⟩ := hz
  rw [lineInv_map h0 h1 hp]; rfl

theorem cosh_lineInv_mem {z : ℂ} (hz : z ∈ lineDom h0 h1) : Complex.cosh (lineInv δ z) ∈ Complex.slitPlane := by
  obtain ⟨p, hp, rfl⟩ := hz
  rw [lineInv_map h0 h1 hp]; exact cosh_mem_slitPlane h0 h1 hp

theorem cosh_lineInv_sq {z : ℂ} (hz : z ∈ lineDom h0 h1) : Complex.cosh (lineInv δ z) ^ 2 = 1 + z ^ 2 := by
  rw [Complex.cosh_sq, sinh_lineInv h0 h1 hz]; ring

theorem one_add_sq_ne_zero {z : ℂ} (hz : z ∈ lineDom h0 h1) : 1 + z ^ 2 ≠ 0 := by
  rw [← cosh_lineInv_sq h0 h1 hz]
  exact pow_ne_zero 2 (Complex.slitPlane_ne_zero (cosh_lineInv_mem h0 h1 hz))

theorem hasDerivAt_lineInv {z : ℂ} (hz : z ∈ lineDom h0 h1) : HasDerivAt (lineInv δ) (Complex.cosh (lineInv δ z))⁻¹ z := by
  refine HasDerivAt.of_local_left_inverse (f := Complex.sinh) ?_ (Complex.hasDerivAt_sinh _)
    (Complex.slitPlane_ne_zero (cosh_lineInv_mem h0 h1 hz)) ?_
  · obtain ⟨p, hp, rfl⟩ := hz
    rw [ContinuousAt, ← map_nhds_lineMap (cosh_ne_zero h0 h1 hp), tendsto_map'_iff, lineInv_map h0 h1 hp]
    refine Tendsto.congr' ?_ (lineLogL.continuous.tendsto p)
    filter_upwards [(lineBand δ).isOpen.mem_nhds hp] with q hq
    exact (lineInv_map h0 h1 hq).symm
  · filter_upwards [(lineDom h0 h1).isOpen.mem_nhds hz] with y hy
    exact sinh_lineInv h0 h1 hy

/-- `log cosh ζ` has the derivative `z / (1 + z²)`. -/
theorem hasDerivAt_log_cosh {z : ℂ} (hz : z ∈ lineDom h0 h1) :
    HasDerivAt (fun z ↦ Complex.log (Complex.cosh (lineInv δ z))) (z / (1 + z ^ 2)) z := by
  refine (((Complex.hasDerivAt_cosh _).comp z (hasDerivAt_lineInv h0 h1 hz)).clog (cosh_lineInv_mem h0 h1 hz)).congr_deriv ?_
  have h := Complex.slitPlane_ne_zero (cosh_lineInv_mem h0 h1 hz)
  rw [← cosh_lineInv_sq h0 h1 hz]
  simp only [sinh_lineInv h0 h1 hz, Function.comp]
  field_simp

omit h0 h1 in
theorem lineU_eq : lineU δ = fun z ↦ (Complex.log (Complex.cosh (lineInv δ z))).im := by
  funext z; rw [Complex.log_im]; rfl

/-- `du = Im (z / (1 + z²) dz)`. -/
theorem hasFDerivAt_lineU {z : ℂ} (hz : z ∈ lineDom h0 h1) :
    HasFDerivAt (lineU δ) (Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (z / (1 + z ^ 2))) z := by
  rw [lineU_eq]
  exact Complex.imCLM.hasFDerivAt.comp z
    (((hasDerivAt_log_cosh h0 h1 hz).hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm]))

theorem lineU_contDiffOn : ContDiffOn ℝ ∞ (lineU δ) (lineDom h0 h1) := by
  have h : DifferentiableOn ℂ (fun z ↦ Complex.log (Complex.cosh (lineInv δ z))) (lineDom h0 h1) :=
    fun z hz ↦ (hasDerivAt_log_cosh h0 h1 hz).differentiableAt.differentiableWithinAt
  rw [lineU_eq]
  exact Complex.imCLM.contDiff.comp_contDiffOn ((h.contDiffOn (n := ∞) (lineDom h0 h1).isOpen).restrict_scalars ℝ)

theorem lineU_fderiv_fderiv {z : ℂ} (hz : z ∈ lineDom h0 h1) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ (lineU δ)) z v w = ((1 - z ^ 2) / (1 + z ^ 2) ^ 2 * v * w).im := by
  have e : fderiv ℝ (lineU δ) =ᶠ[𝓝 z] fun z ↦ Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (z / (1 + z ^ 2)) := by
    filter_upwards [(lineDom h0 h1).isOpen.mem_nhds hz] with y hy using (hasFDerivAt_lineU h0 h1 hy).fderiv
  have hne := one_add_sq_ne_zero h0 h1 hz
  have h2 : HasDerivAt (fun z : ℂ ↦ z / (1 + z ^ 2)) ((1 - z ^ 2) / (1 + z ^ 2) ^ 2) z :=
    ((hasDerivAt_id z).div ((hasDerivAt_pow 2 z).const_add 1) hne).congr_deriv (by simp; ring)
  have h3 : HasFDerivAt (fun z : ℂ ↦ z / (1 + z ^ 2)) (ContinuousLinearMap.mul ℝ ℂ ((1 - z ^ 2) / (1 + z ^ 2) ^ 2)) z :=
    (h2.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  have h4 : fderiv ℝ (fun z : ℂ ↦ Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (z / (1 + z ^ 2))) z = _ :=
    (((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM) ∘L (ContinuousLinearMap.mul ℝ ℂ)).hasFDerivAt.comp _ h3).fderiv
  rw [e.fderiv_eq, h4]
  rfl

omit h0 h1 in
/-- The metric of the solution in the frame `cosh ζ`: `|cosh ζ|² Re (v w)`. -/
theorem field_line {z : ℂ} (v w : ℂ) : field lineG (lineU δ) z (Complex.cosh (lineInv δ z) * v) (Complex.cosh (lineInv δ z) * w) =
    Complex.normSq (Complex.cosh (lineInv δ z)) * (v * w).re := by
  change lineG (Complex.cosh (lineInv δ z)).arg _ _ _ = _
  set c := Complex.cosh (lineInv δ z)
  rw [lineG_apply, show ∀ A : ℂ, A * (c * v) * (c * w) = A * (c * c) * (v * w) from fun A ↦ by ring, exp_arg_mul_sq, Complex.re_ofReal_mul]

/-- **`u` solves the equation.** -/
theorem lineU_equation {z : ℂ} (hz : z ∈ lineDom h0 h1) :
    formTrace (field lineG (lineU δ) z) (fderiv ℝ (fderiv ℝ (lineU δ)) z) = lineF (lineU δ z) (fderiv ℝ (lineU δ) z) := by
  have hne := one_add_sq_ne_zero h0 h1 hz
  have hc := Complex.slitPlane_ne_zero (cosh_lineInv_mem h0 h1 hz)
  have hsq := cosh_lineInv_sq h0 h1 hz
  change formTrace (lineG (lineU δ z) (fderiv ℝ (lineU δ) z)) _ = _
  rw [formTrace_lineG _ _ _ (lineU_fderiv_fderiv h0 h1 hz), lineF_im _ (z / (1 + z ^ 2)) fun v ↦ by
    rw [(hasFDerivAt_lineU h0 h1 hz).fderiv]; rfl]
  have hu : lineU δ z = (Complex.cosh (lineInv δ z)).arg := rfl
  rw [hu]
  set c := Complex.cosh (lineInv δ z)
  have hρ : (Complex.normSq c : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hc).ne'
  have e : Complex.exp (2 * c.arg * Complex.I) = (1 + z ^ 2) / Complex.normSq c := by
    rw [eq_div_iff hρ, ← exp_arg_mul_sq, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul, ← sq, hsq]
  rw [e]
  have key : (1 - z ^ 2) / (1 + z ^ 2) ^ 2 * ((1 + z ^ 2) / Complex.normSq c) + 2 * ((z / (1 + z ^ 2)) ^ 2 * ((1 + z ^ 2) / Complex.normSq c)) =
      (((Complex.normSq c)⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  have := congrArg Complex.im key
  rw [Complex.add_im, Complex.ofReal_im, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul] at this
  linarith

theorem lineU_isSolution : IsSolution lineG lineF (lineDom h0 h1) (lineU δ) :=
  ⟨lineU_contDiffOn h0 h1, fun _ _ ↦ lineG_isLorentzForm _ _, fun _ hz ↦ lineU_equation h0 h1 hz⟩

end Solution

/-! ### The causality -/

section Causality

/-- The pulled back metric: Minkowski's times `|cosh ζ|²`. -/
def linePullForm (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := Complex.normSq (Complex.cosh (lineLog p)) • minkowskiForm ℝ

theorem lineLog_mul_re (v w : ℝ × ℝ) : (lineLog v * lineLog w).re = minkowskiForm ℝ v w := by
  simp [lineLog]; ring

theorem continuous_linePullForm : Continuous linePullForm :=
  (Complex.continuous_normSq.comp (Complex.continuous_cosh.comp lineLogL.continuous)).smul continuous_const

theorem lineBand_causallyConvexIn (δ : ℝ) : (minkowskiTime ℝ).causality.CausallyConvexIn (lineBand δ : Set (ℝ × ℝ)) ⊤ := by
  refine ⟨subset_univ _, fun p hp q hq z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
  have h1 := (norm_nonneg _).trans (minkowskiTime_le_iff.1 h1)
  have h2 := minkowskiTime_le_iff.1 h2
  have h3 := lineHeight_le_add δ q.2 z.2
  rw [Real.norm_eq_abs] at h2
  have hq2 : q.1 < lineHeight δ q.2 := hq.2
  exact ⟨by linarith [hp.1], by linarith⟩

variable {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi / 2)
include h0 h1

theorem linePullFactor_pos {p : ℝ × ℝ} (hp : p ∈ lineBand δ) : 0 < Complex.normSq (Complex.cosh (lineLog p)) :=
  Complex.normSq_pos.2 (cosh_ne_zero h0 h1 hp)

theorem linePullForm_isLorentzForm {p : ℝ × ℝ} (hp : p ∈ lineBand δ) : IsLorentzForm (linePullForm p) := by
  have hm := waveG_isLorentzForm ℝ 0 0
  have h := linePullFactor_pos h0 h1 hp
  refine ⟨fun v w ↦ congrArg (_ * ·) (hm.symm v w), ?_⟩
  obtain ⟨t, a1, a2⟩ := hm.signature
  exact ⟨t, mul_neg_of_pos_of_neg h a1, fun v hv hv0 ↦ mul_pos h (a2 v ((mul_eq_zero.1 hv).resolve_left h.ne') hv0)⟩

def linePullMetric : Metric (ℝ × ℝ) (lineBand δ) :=
  Metric.ofFormOn (lineBand δ) linePullForm (fun _ hp ↦ linePullForm_isLorentzForm h0 h1 hp) continuous_linePullForm.continuousOn

def linePullTime : TimeOrientation (linePullMetric h0 h1) :=
  TimeOrientation.ofFieldOn (fun _ ↦ ((1, 0) : ℝ × ℝ)) continuousOn_const fun x ↦
    mul_neg_of_pos_of_neg (linePullFactor_pos h0 h1 x.2) (by simp)

theorem linePullTime_le_iff {N : Opens (ℝ × ℝ)} (hN : N ≤ lineBand δ) (x y : ℝ × ℝ) :
    (linePullTime h0 h1).ambientCausality.le N x y ↔ (minkowskiTime ℝ).causality.le N x y := by
  have key : ∀ (z : ℝ × ℝ) (hz : z ∈ lineBand δ) (v : ℝ × ℝ), (linePullTime h0 h1).IsFutureCausal (x := ⟨z, hz⟩) v ↔
      ((minkowskiTime ℝ).restrict (lineBand δ)).IsFutureCausal (x := ⟨z, hz⟩) v := fun z hz v ↦ by
    have h := linePullFactor_pos h0 h1 hz
    refine and_congr (and_congr Iff.rfl ?_) ?_
    · change _ * minkowskiForm ℝ v v ≤ 0 ↔ minkowskiForm ℝ v v ≤ 0
      exact ⟨fun a ↦ not_lt.1 fun h' ↦ absurd (mul_pos h h') (not_lt.2 a), fun a ↦ mul_nonpos_of_nonneg_of_nonpos h.le a⟩
    · change _ * minkowskiForm ℝ (1, 0) v < 0 ↔ minkowskiForm ℝ (1, 0) v < 0
      exact ⟨fun a ↦ not_le.1 fun h' ↦ absurd (mul_nonneg h.le h') (not_le.2 a), fun a ↦ mul_neg_of_pos_of_neg h a⟩
  have e : (linePullTime h0 h1).ambientCausality.le N x y ↔ ((minkowskiTime ℝ).restrict (lineBand δ)).ambientCausality.le N x y :=
    ⟨TimeOrientation.ambientCausality_le_of_cones hN hN fun z hz _ _ v ↦ (key z hz v).1,
      TimeOrientation.ambientCausality_le_of_cones hN hN fun z hz _ _ v ↦ (key z hz v).2⟩
  rw [e]
  constructor
  · intro H
    exact ((minkowskiTime ℝ).restrict_ambientCausality_iff hN ⟨x, hN (Causal.Precausality.le_mem_left _ H)⟩
      ⟨y, hN (Causal.Precausality.le_mem_right _ H)⟩).1.1 H
  · intro H
    exact ((minkowskiTime ℝ).restrict_ambientCausality_iff hN ⟨x, hN (Causal.Precausality.le_mem_left _ H)⟩
      ⟨y, hN (Causal.Precausality.le_mem_right _ H)⟩).1.2 H

theorem linePullTime_globallyHyperbolic : (linePullTime h0 h1).causality.GloballyHyperbolic := by
  refine (linePullTime h0 h1).ambientCausality_globallyHyperbolicOn_iff.1
    (Causal.Causality.globallyHyperbolicOn_of_agree (fun x y ↦ (linePullTime_le_iff h0 h1 le_rfl x y).symm) ?_)
  exact .of_causallyConvexIn (minkowskiTime ℝ).causality_causallyArcConnected
    (Causal.Causality.globallyHyperbolicOn_top.2 (minkowskiTime_globallyHyperbolic (F := ℝ))) (lineBand_causallyConvexIn δ)

theorem linePullTime_isCauchySurface :
    (linePullTime h0 h1).causality.IsCauchySurface (Subtype.val ⁻¹' {z : ℝ × ℝ | z.1 = 0}) := by
  refine (linePullTime h0 h1).ambientCausality_isCauchySurfaceOn_iff.1 (Causal.Causality.isCauchySurfaceOn_of_agree
    (fun _ hN x y ↦ (linePullTime_le_iff h0 h1 hN x y).symm) ?_)
  refine Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn_of_related (B := ⊤) minkowskiTime_isCauchySurface (lineBand_causallyConvexIn δ) ?_
  rintro ⟨t, y⟩ (rfl : t = 0) x - -
  exact zero_mem_lineBand h0 y

/-- `g(u, du)` on the domain. -/
theorem line_isHyperbolicOn : IsHyperbolicOn lineG (lineU δ) (lineDom h0 h1) :=
  (lineU_isSolution h0 h1).isHyperbolicOn contDiff_lineG.continuous

theorem field_line_log {p : ℝ × ℝ} (hp : p ∈ lineBand δ) (v w : ℝ × ℝ) :
    field lineG (lineU δ) (lineMap p) (Complex.cosh (lineLog p) * lineLog v) (Complex.cosh (lineLog p) * lineLog w) = linePullForm p v w := by
  have h := field_line (δ := δ) (z := lineMap p) (lineLog v) (lineLog w)
  rw [lineInv_map h0 h1 hp, lineLog_mul_re] at h
  exact h

/-- The time orientation of the domain by the image of `∂_θ`. -/
def lineTime : TimeOrientation (metric (line_isHyperbolicOn h0 h1)) :=
  TimeOrientation.ofFieldOn (fun z ↦ Complex.cosh (lineInv δ z) * lineLog (1, 0))
    (fun z hz ↦ ((Complex.continuous_cosh.continuousAt.comp (hasDerivAt_lineInv h0 h1 hz).continuousAt).mul continuousAt_const).continuousWithinAt)
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨p, hp, rfl⟩ := hz
      change field lineG (lineU δ) (lineMap p) _ _ < 0
      rw [lineInv_map h0 h1 hp, field_line_log h0 h1 hp]
      exact (linePullTime h0 h1).timelike ⟨p, hp⟩

/-- The map of the region onto the domain. -/
def lineIso (p : lineBand δ) : lineDom h0 h1 := ⟨lineMap p, p, p.2, rfl⟩

theorem contMDiff_lineIso : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (lineIso h0 h1) := fun q ↦ contMDiffAt_opens_val_comp_iff.1
  (contMDiffAt_subtype_iff.2 (contDiff_lineMap.contMDiff.contMDiffAt (x := q.1)))

theorem mfderiv_lineIso (p : lineBand δ) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (lineIso h0 h1) p v : ℂ) = Complex.cosh (lineLog p) * lineLog v := by
  refine (mfderiv_opens_val_comp (contMDiff_lineIso h0 h1 |>.mdifferentiable (by simp) p) v).symm.trans ?_
  refine (mfderiv_comp_opens_val (W := lineBand δ) (f := lineMap)
    (contDiff_lineMap.contMDiff.mdifferentiable (by simp) p.1) v).trans ?_
  rw [mfderiv_eq_fderiv, (hasFDerivAt_lineMap p.1).fderiv]
  rfl

theorem lineIso_isMorOn : (linePullTime h0 h1).IsMorOn (lineTime h0 h1) ∞ ⊤ (lineIso h0 h1) := by
  refine ⟨⟨(contMDiff_lineIso h0 h1).contMDiffOn, fun p _ v w ↦ ?_⟩, fun p _ ↦ ?_⟩
  · change field lineG (lineU δ) (lineMap p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (lineIso h0 h1) p v : ℂ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (lineIso h0 h1) p w : ℂ) = linePullForm p v w
    rw [mfderiv_lineIso, mfderiv_lineIso]
    exact field_line_log h0 h1 p.2 v w
  · change field lineG (lineU δ) (lineMap p) (Complex.cosh (lineInv δ (lineMap p)) * lineLog (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (lineIso h0 h1) p ((1, 0) : ℝ × ℝ) : ℂ) < 0
    rw [mfderiv_lineIso, lineInv_map h0 h1 p.2, field_line_log h0 h1 p.2]
    exact (linePullTime h0 h1).timelike p

omit h0 h1 in
theorem lineMap_zero (s : ℝ) : lineMap (0, s) = ((Real.sinh s : ℝ) : ℂ) := by
  rw [lineMap_eq]; apply Complex.ext <;> simp [-Complex.ofReal_sinh]

/-- **The domain is globally hyperbolic, and the real line is a Cauchy surface of it.** -/
theorem lineTime_facts : (lineTime h0 h1).causality.GloballyHyperbolic ∧
    (lineTime h0 h1).causality.IsCauchySurface (Subtype.val ⁻¹' range fun x : ℝ ↦ (x : ℂ)) := by
  have hE := (lineIso_isMorOn h0 h1).isEMorphismOn (by simp [finrank_prod, Complex.finrank_real_complex]) (by simp)
  have hinj : InjOn (lineIso h0 h1) (⊤ : Opens (lineBand δ)) := fun p _ q _ hpq ↦
    Subtype.ext (injOn_lineMap h0 h1 p.2 q.2 (congrArg Subtype.val hpq))
  have hU : ((⊤ : Opens (lineDom h0 h1)) : Set (lineDom h0 h1)) = lineIso h0 h1 '' (⊤ : Opens (lineBand δ)) := by
    refine Eq.symm (eq_univ_of_forall ?_)
    rintro ⟨_, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, trivial, rfl⟩
  refine ⟨Causal.Causality.globallyHyperbolicOn_top.1 (hE.globallyHyperbolicOn_image hinj hU
    ((lineTime h0 h1).causality_absolutelyMinimalOn ⊤) (Causal.Causality.globallyHyperbolicOn_top.2 (linePullTime_globallyHyperbolic h0 h1))), ?_⟩
  have hS : Subtype.val ⁻¹' (range fun x : ℝ ↦ (x : ℂ)) = lineIso h0 h1 '' (Subtype.val ⁻¹' {z : ℝ × ℝ | z.1 = 0}) := by
    ext z
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨⟨(0, Real.arsinh x), zero_mem_lineBand h0 _⟩, rfl, Subtype.ext ?_⟩
      rw [← hx]
      exact (lineMap_zero _).trans (by rw [Real.sinh_arsinh])
    · rintro ⟨⟨⟨t, x⟩, hp⟩, ht, rfl⟩
      have ht : t = 0 := ht
      subst ht
      exact ⟨Real.sinh x, (lineMap_zero x).symm⟩
  rw [hS]
  exact (hE.isCauchySurfaceOn_image_iff hinj le_rfl hU (subset_univ _)).1 (linePullTime_isCauchySurface h0 h1)

end Causality

/-! ### The data, and the developments -/

theorem ofReal_mem_lineDom {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi / 2) (x : ℝ) : (x : ℂ) ∈ lineDom h0 h1 :=
  ⟨(0, Real.arsinh x), zero_mem_lineBand h0 _, by rw [lineMap_zero, Real.sinh_arsinh]⟩

/-- **The data on the line `S = {y = 0}`**: `u = 0`, `du = x / (1 + x²) dy`. -/
def lineData : WaveData lineG ℝ ℝ where
  emb x := x
  val _ := 0
  form x := (x / (1 + x ^ 2)) • Complex.imCLM
  isEmbedding := Complex.isometry_ofReal.isEmbedding
  contMDiff_emb := Complex.ofRealCLM.contDiff.contMDiff
  contMDiff_val := contMDiff_const
  contMDiff_form := by
    have h : ContDiff ℝ ∞ fun x : ℝ ↦ x / (1 + x ^ 2) :=
      contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun x ↦ by positivity
    exact (h.smul (contDiff_const (c := Complex.imCLM))).contMDiff
  finrank_add_one := by simp [Complex.finrank_real_complex]
  compatible x X := by
    have h : HasFDerivAt (fun x : ℝ ↦ (x : ℂ)) Complex.ofRealCLM x := Complex.ofRealCLM.hasFDerivAt
    rw [mfderiv_const, mfderiv_eq_fderiv, h.fderiv]
    change (0 : ℝ) = x / (1 + x ^ 2) * (Complex.ofRealCLM X).im
    simp
  lorentz _ := lineG_isLorentzForm _ _
  spacelike x X hX := by
    have h : HasFDerivAt (fun x : ℝ ↦ (x : ℂ)) Complex.ofRealCLM x := Complex.ofRealCLM.hasFDerivAt
    rw [mfderiv_eq_fderiv, h.fderiv]
    change 0 < lineG 0 _ (Complex.ofRealCLM X) (Complex.ofRealCLM X)
    rw [lineG_apply]
    have h2 : 0 < (show ℝ from X) * (show ℝ from X) := mul_self_pos.2 hX
    simpa using h2

theorem lineData_surface : lineData.surface = {z : ℂ | z.im = 0} := by
  ext z
  exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx]; exact Complex.ofReal_im x, fun h ↦ ⟨z.re, Complex.ext rfl h.symm⟩⟩

theorem lineData_surface_isClosed : IsClosed lineData.surface := by
  rw [lineData_surface]; exact isClosed_eq Complex.continuous_im continuous_const

/-- **For every `δ`, `0 < δ < π/2`, the function `lineU δ` on `lineDom` is a GHD of these data.** -/
theorem lineData_isGHD {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi / 2) : lineData.IsGHD lineF (lineDom h0 h1) (lineU δ) := by
  have hS : lineData.surface ⊆ lineDom h0 h1 := by rintro _ ⟨x, rfl⟩; exact ofReal_mem_lineDom h0 h1 x
  have hs : lineData.Solves lineF (lineDom h0 h1) (lineU δ) := by
    refine ⟨lineU_isSolution h0 h1, fun x _ ↦ ?_⟩
    have hx := ofReal_mem_lineDom h0 h1 x
    constructor
    · change lineU δ (x : ℂ) = 0
      have e : (x : ℂ) = lineMap (0, Real.arsinh x) := by rw [lineMap_zero, Real.sinh_arsinh]
      rw [e, lineU_map h0 h1 (zero_mem_lineBand h0 _), cosh_lineLog, Complex.arg_eq_zero_iff]
      simp
    · change fderiv ℝ (lineU δ) (x : ℂ) = (x / (1 + x ^ 2)) • Complex.imCLM
      rw [(hasFDerivAt_lineU h0 h1 hx).fderiv]
      ext v
      change ((x : ℂ) / (1 + (x : ℂ) ^ 2) * v).im = x / (1 + x ^ 2) * v.im
      rw [show (x : ℂ) / (1 + (x : ℂ) ^ 2) = ((x / (1 + x ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]
  obtain ⟨hG, hC⟩ := lineTime_facts h0 h1
  exact ⟨hs, hS, line_isHyperbolicOn h0 h1, lineTime h0 h1, hG, (lineData.isTimelikeCauchyOn_iff contDiff_lineG hs hS (lineTime h0 h1) hG).2
    ((lineTime h0 h1).ambientCausality_isCauchySurfaceOn_iff.2 hC)⟩

/-! ### No UGHD -/

/-- The point of the domain near `-sinh s`, from above: the parameter `(π - η, s)`. -/
theorem lineMap_pi_sub (η s : ℝ) : lineMap (Real.pi - η, s) = ⟨-(Real.sinh s * Real.cos η), Real.cosh s * Real.sin η⟩ := by
  rw [lineMap_eq]; simp [Real.cos_pi_sub, Real.sin_pi_sub]

/-- **Every GHD of these data differs from one of the GHDs `lineU δ`, at points of its domain above `S` and arbitrarily near `-sinh s`, for every `s > π/2`.** -/
theorem lineData_exists_ne {U : Opens ℂ} {u : ℂ → ℝ} (hu : lineData.IsGHD lineF U u) {s : ℝ} (hs : Real.pi / 2 < s) {N : Set ℂ}
    (hN : N ∈ 𝓝 ((-Real.sinh s : ℝ) : ℂ)) :
    ∃ (δ : ℝ) (h0 : 0 < δ) (h1 : δ < Real.pi / 2), lineData.IsGHD lineF (lineDom h0 h1) (lineU δ) ∧
      ∃ z ∈ N, 0 < z.im ∧ z ∈ U ⊓ lineDom h0 h1 ∧ u z < 1 ∧ 1 < lineU δ z := by
  have hpi := Real.pi_gt_three
  have hxU : ((-Real.sinh s : ℝ) : ℂ) ∈ U := hu.2.1 ⟨_, rfl⟩
  have hv : u ((-Real.sinh s : ℝ) : ℂ) = 0 := (hu.1.2 (-Real.sinh s) hxU).1
  have hc : ContinuousAt u ((-Real.sinh s : ℝ) : ℂ) := hu.1.1.contDiffOn.continuousOn.continuousAt (U.isOpen.mem_nhds hxU)
  have a1 : ∀ᶠ z in 𝓝 ((-Real.sinh s : ℝ) : ℂ), z ∈ N ∧ z ∈ U ∧ u z < 1 :=
    Filter.Eventually.and hN ((show ∀ᶠ z in 𝓝 ((-Real.sinh s : ℝ) : ℂ), z ∈ U from U.isOpen.mem_nhds hxU).and
      (hc.eventually (gt_mem_nhds (by rw [hv]; exact one_pos))))
  have hm : Tendsto (fun η : ℝ ↦ lineMap (Real.pi - η, s)) (𝓝[>] 0) (𝓝 ((-Real.sinh s : ℝ) : ℂ)) := by
    have : Continuous fun η : ℝ ↦ lineMap (Real.pi - η, s) := contDiff_lineMap.continuous.comp (by fun_prop)
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [lineMap_pi_sub, Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at h
  obtain ⟨η, ⟨hzN, hzU, hz⟩, hη⟩ := ((hm.eventually a1).and (Ioo_mem_nhdsGT one_pos)).exists
  have h0 : 0 < η / 2 := by linarith [hη.1]
  have h1 : η / 2 < Real.pi / 2 := by linarith [hη.2]
  have hs0 : 0 < s := by linarith
  have hsin : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη.1 (by linarith [hη.2])
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hb : ((Real.pi - η, s) : ℝ × ℝ) ∈ lineBand (η / 2) := by
    refine ⟨by change -(Real.pi / 2) < Real.pi - η; linarith [hη.2], ?_⟩
    change Real.pi - η < lineHeight (η / 2) s
    rw [lineHeight_of_le h1 (by linarith)]; linarith [hη.1]
  refine ⟨η / 2, h0, h1, lineData_isGHD h0 h1, _, hzN, ?_, ⟨hzU, _, hb, rfl⟩, hz, ?_⟩
  · rw [lineMap_pi_sub]; exact mul_pos (Real.cosh_pos _) hsin
  · rw [lineU_map h0 h1 hb, cosh_lineLog]
    have h2 : ¬ (Complex.arg ⟨Real.cosh s * Real.cos (Real.pi - η), Real.sinh s * Real.sin (Real.pi - η)⟩ < Real.pi / 2) := by
      have e1 : Real.cosh s * Real.cos (Real.pi - η) < 0 := by
        rw [Real.cos_pi_sub, mul_neg]; exact neg_neg_of_pos (mul_pos (Real.cosh_pos _) hcos)
      have e2 : 0 < Real.sinh s * Real.sin (Real.pi - η) := by
        rw [Real.sin_pi_sub]; exact mul_pos (Real.sinh_pos_iff.2 hs0) hsin
      rw [Complex.arg_lt_pi_div_two_iff]
      rintro (h | h | h)
      · exact absurd h (not_lt.2 e1.le)
      · exact absurd h (not_lt.2 e2.le)
      · exact e2.ne' (congrArg Complex.im h)
    linarith [not_lt.1 h2]

end Quasilinear

end Lorentz
