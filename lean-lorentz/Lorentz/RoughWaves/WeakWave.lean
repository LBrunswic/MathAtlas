import Lorentz.Osgood.PushUp
import Lorentz.Osgood.Modulus
import Lorentz.MetricCone.Pair
import Lorentz.QuasilinearNesting
import Lorentz.IsometricEmbedding
import Causal.Dominating
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The equation `d * du = 0` in the weak sense, for a continuous metric in dimension `1 + 1`

Programme targets `T-lor-waves-lipschitz` and `T-lor-waves-below-osgood` (`programme/roadmap.toml`), result R13 of `programme/pde/atlas.toml`: the one definition of the equation. **No label is
marked**: there is no paper and no ledger.

For a Lorentzian metric which is only continuous, `□_g u` has no meaning: its coefficients contain the derivatives of `g`. The equation `∂_i (√|g| g^{ij} ∂_j u) = 0` has one in the weak sense.

* `IsTest ψ W`: a test function, `C^∞`, with compact support in `W`. `IsWeakDeriv u D W`: **`D` is integrable on `W`**, and `∫ ψ D(v) = -∫ u dψ(v)`.
* `fluxForm B α β = √|det B| α(B⁻¹ β)`: the density `√|g| g^{ij} α_i β_j`. `star B`: the operator `S` of the vectors with `*α = α ∘ S`; `star_star`: `S² = 1`; `null_add_star`: for `T` timelike the vectors
  `T ± S T` are null, not zero, on the side of `T`; `fluxForm_eq`: `√|g| g⁻¹(α, β) = α(S e₂) β(e₁) - α(S e₁) β(e₂)`.
* `IsWeakWaveOn G u D W`: **`u` is continuous on `W`, with the weak derivative `D`, and `∫ √|g| g⁻¹(D, dψ) = 0` for each test function on `W`.** The integral is that of an integrable function
  (`integrable_flux`).
* `GermClass`: a class of functions, given by a condition on germs: `all`, `lipschitz`, `contDiff k`, `sobolev q`.
* **`weakWaveEquation g R : Causal.Equation M ℝ`**: on a surface `M`, the functions which satisfy near each point, in each chart of the atlas, the weak equation, and the condition `R`. It is a
  `Causal.localEquation`, so it is a sheaf; no partition of unity is used, as the condition is asked near each point.
* `mem_weakWaveEquation_plane_iff`, `weakWaveEquation_plane_iff`, `weakWaveEquation_opens_iff`: on `ℝ²` and on an open set of `ℝ²`, where the only chart is the inclusion.
* `IsWeakWaveOn.sub`: the equation is linear. `isWeakWaveOn_of_star_eq`: if `*du = du`, `u` is a solution. `weakWaveEquation_const`: the constants are solutions.

## Hypothesis checklist

| the target | here |
|---|---|
| a continuous Lorentzian metric | ✓ `Lorentz.Metric`, which is continuous |
| on an open set of `ℝ²` | ⚠ weakened: on a surface `M`, a `C¹` manifold modelled on `ℝ²` |
| test functions `C^∞` or `C¹` | `C^∞`: the larger set of solutions |
| solutions in `W^{1,1}_loc`, locally Lipschitz, `C¹`, `H¹_loc` | `all`, `lipschitz`, `contDiff 1`, `sobolev 2` |

## SCOPE (disclosed)

* **The form of `W^{1,1}`**: the solutions are maps, not classes of maps, so `u` is asked to be continuous, with near each point a weak derivative in `L¹`. It is unique almost everywhere
  (`IsWeakDeriv.ae_eq`, in `Mollify`). Solutions of `W^{1,1}_loc` which are not continuous are not treated.
* `sobolev q` asks the weak derivative to be in `L^q` near the point, and nothing on `u`, which is continuous in the equation.
* On a surface the equation is asked in each chart of the atlas given with `M`. That it does not depend on the atlas is not proved, for a metric which is only continuous; on an open set of `ℝ²` there
  is one chart. For a metric of class `C¹` and solutions of class `C²` it is `□_g u = 0` (`Comparison`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.RoughWaves

local notation "ℝ²" => ℝ × ℝ

/-! ### Weak derivatives -/

/-- A test function on `W`: of class `C^∞`, with compact support in `W`. -/
structure IsTest (ψ : ℝ² → ℝ) (W : Set ℝ²) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  subset : tsupport ψ ⊆ W

/-- **`D` is a weak derivative of `u` on `W`**: `D` is integrable on `W`, with values in the linear forms, and `∫ ψ D(v) = - ∫ u dψ(v)` for each
vector `v` and each test function `ψ` on `W`. -/
structure IsWeakDeriv (u : ℝ² → ℝ) (D : ℝ² → ℝ² →L[ℝ] ℝ) (W : Set ℝ²) : Prop where
  integrableOn : IntegrableOn D W
  integral_eq : ∀ ψ, IsTest ψ W → ∀ v : ℝ², ∫ x, ψ x * D x v = -∫ x, u x * fderiv ℝ ψ x v

/-! ### The density `√|det g| g⁻¹`, and the operator `*` -/

/-- The determinant of the matrix of the form `B` on `ℝ²`. -/
def formDet (B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) : ℝ := B (1, 0) (1, 0) * B (0, 1) (0, 1) - B (1, 0) (0, 1) * B (0, 1) (1, 0)

/-- **`√|det B| B⁻¹(α, β)`**, for two linear forms `α`, `β`: the density `√|g| g^{ij} α_i β_j`. Here `B⁻¹ β` is the vector `v` with `B(v, ·) = β`. -/
def fluxForm (B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (α β : ℝ² →L[ℝ] ℝ) : ℝ := √|formDet B| * α (B.inverse β)

/-- The operator `S` of the vectors of `ℝ²` with `*α = α ∘ S` for the linear forms `α`: `S e₁ = (-b, a)/δ`, `S e₂ = (-c, b)/δ`, if `B` has the matrix `a, b, b, c` and
`δ² = b² - a c`. -/
def star (B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) : ℝ² →L[ℝ] ℝ² :=
  (√|formDet B|)⁻¹ • ((B.flip (1, 0)).smulRight ((0, 1) : ℝ²) - (B.flip (0, 1)).smulRight ((1, 0) : ℝ²))

theorem star_apply (B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (z : ℝ²) :
    star B z = (-((√|formDet B|)⁻¹ * B z (0, 1)), (√|formDet B|)⁻¹ * B z (1, 0)) := by
  simp [star]

theorem eq_smul_add (z : ℝ²) : z = z.1 • ((1, 0) : ℝ²) + z.2 • ((0, 1) : ℝ²) := by simp

/-- A vector in the basis, for a form. -/
theorem form_eq (B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (z w : ℝ²) : B z w =
    z.1 * w.1 * B (1, 0) (1, 0) + z.1 * w.2 * B (1, 0) (0, 1) + z.2 * w.1 * B (0, 1) (1, 0) + z.2 * w.2 * B (0, 1) (0, 1) := by
  conv_lhs => rw [eq_smul_add z, eq_smul_add w]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

section Linear

variable {B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} (hB : IsLorentzForm B)
include hB

/-- A Lorentzian form of `ℝ²` has a negative determinant. -/
theorem formDet_neg : formDet B < 0 := by
  obtain ⟨t, ht, hpos⟩ := hB.signature
  have hs := hB.symm (0, 1) (1, 0)
  have key : ∀ v w : ℝ², B v v * B w w - B v w * B v w = (v.1 * w.2 - v.2 * w.1) ^ 2 * formDet B := fun v w ↦ by
    rw [form_eq B v v, form_eq B w w, form_eq B v w, formDet, hs]; ring
  -- the vector orthogonal to `t`
  set n : ℝ² := (-B t (0, 1), B t (1, 0)) with hn
  have h1 : B t n = 0 := by
    conv_lhs => rw [eq_smul_add n]
    simp only [hn, map_add, map_smul, smul_eq_mul]; ring
  have h2 : n ≠ 0 := fun h ↦ by
    have h3 : B t (0, 1) = 0 := by simpa [hn] using congrArg Prod.fst h
    have h4 : B t (1, 0) = 0 := by simpa [hn] using congrArg Prod.snd h
    have : B t t = 0 := by
      conv_lhs => rw [eq_smul_add t, map_add, map_smul, map_smul, ← eq_smul_add t, h3, h4]
      simp
    linarith
  have h3 := hpos n h1 h2
  have h4 := key t n
  rw [h1] at h4
  nlinarith [mul_neg_of_neg_of_pos ht h3, sq_nonneg (t.1 * n.2 - t.2 * n.1)]

theorem sqrt_formDet_pos : 0 < √|formDet B| := Real.sqrt_pos.2 (abs_pos.2 (formDet_neg hB).ne)

theorem sq_sqrt_formDet : √|formDet B| * √|formDet B| = -formDet B := by
  rw [Real.mul_self_sqrt (abs_nonneg _), abs_of_neg (formDet_neg hB)]

/-- `S² = 1`. -/
theorem star_star (z : ℝ²) : star B (star B z) = z := by
  have h0 := (sqrt_formDet_pos hB).ne'
  have h1 := sq_sqrt_formDet hB
  have hs := hB.symm (0, 1) (1, 0)
  rw [star_apply B (star B z), form_eq B (star B z), form_eq B (star B z), star_apply B z, form_eq B z, form_eq B z]
  set d := √|formDet B| with hd
  rw [formDet, hs] at h1
  refine Prod.ext ?_ ?_
  · simp only [hs]; field_simp; linear_combination (-z.1) * h1
  · simp only [hs]; field_simp; linear_combination (-z.2) * h1

omit hB in
/-- `B(z, S z) = 0`. -/
theorem form_star_self (z : ℝ²) : B z (star B z) = 0 := by
  rw [star_apply]
  conv_lhs => rw [eq_smul_add (_, _)]
  simp only [map_add, map_smul, smul_eq_mul]; ring

/-- **`√|det B| B⁻¹(α, β) = (*α ∧ β)(e₂, e₁)`**, with `*α = α ∘ S`. -/
theorem fluxForm_eq (α β : ℝ² →L[ℝ] ℝ) :
    fluxForm B α β = α (star B (0, 1)) * β (1, 0) - α (star B (1, 0)) * β (0, 1) := by
  have h0 := (sqrt_formDet_pos hB).ne'
  have h1 := sq_sqrt_formDet hB
  have hs := hB.symm (0, 1) (1, 0)
  have hinv := hB.isInvertible
  obtain ⟨v, rfl⟩ : ∃ v, B v = β := hinv.bijective.2 β
  have hv : B.inverse (B v) = v := hinv.inverse_apply_eq.2 rfl
  have e : ∀ α : ℝ² →L[ℝ] ℝ, ∀ z : ℝ², α z = z.1 * α (1, 0) + z.2 * α (0, 1) := fun α z ↦ by
    conv_lhs => rw [eq_smul_add z, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [fluxForm, hv, e α (star B _), e α (star B (1, 0)), e α v, star_apply, star_apply, form_eq B v, form_eq B v]
  set d := √|formDet B| with hd
  rw [formDet, hs] at h1
  simp only [hs]
  field_simp
  linear_combination (v.1 * α (1, 0) + v.2 * α (0, 1)) * h1

/-- The vector `T ± S T` is null, and not zero, if `T` is timelike; it is on the side of `T`. -/
theorem null_add_star {T : ℝ²} (hT : B T T < 0) {σ : ℝ} (hσ : σ * σ = 1) :
    B (T + σ • star B T) (T + σ • star B T) = 0 ∧ B T (T + σ • star B T) = B T T ∧ T + σ • star B T ≠ 0 ∧
      σ • star B (T + σ • star B T) = T + σ • star B T := by
  have h1 := form_star_self (B := B) T
  have h3 : B (star B T) T = 0 := (hB.symm _ _).trans h1
  have h4 : σ • star B (T + σ • star B T) = T + σ • star B T := by
    rw [map_add, map_smul, star_star hB, smul_add, smul_smul, hσ, one_smul, add_comm]
  have h5 : B T (T + σ • star B T) = B T T := by rw [map_add, map_smul, h1, smul_zero, add_zero]
  have h6 : B (T + σ • star B T) (T + σ • star B T) = 0 := by
    have := form_star_self (B := B) (T + σ • star B T)
    have h7 := congrArg (B (T + σ • star B T)) h4
    rw [map_smul, this, smul_zero] at h7
    exact h7.symm
  exact ⟨h6, h5, fun h ↦ by rw [h, map_zero] at h5; exact hT.ne h5.symm, h4⟩

end Linear

theorem continuousOn_star {G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} {W : Set ℝ²} (hG : ContinuousOn G W) (hL : ∀ x ∈ W, IsLorentzForm (G x)) :
    ContinuousOn (fun x ↦ star (G x)) W := by
  refine continuousOn_clm_apply.2 fun z ↦ ?_
  simp only [star_apply, formDet]
  have h : ∀ v w : ℝ², ContinuousOn (fun x ↦ G x v w) W := fun v w ↦ (hG.clm_apply continuousOn_const).clm_apply continuousOn_const
  have h1 : ContinuousOn (fun x ↦ (√|G x (1, 0) (1, 0) * G x (0, 1) (0, 1) - G x (1, 0) (0, 1) * G x (0, 1) (1, 0)|)⁻¹) W :=
    ((((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))).abs.sqrt).inv₀ fun x hx ↦ (sqrt_formDet_pos (hL x hx)).ne'
  exact (h1.mul (h _ _)).neg.prodMk (h1.mul (h _ _))

/-! ### The weak equation near a point of the plane -/

theorem IsTest.mono {ψ : ℝ² → ℝ} {W W' : Set ℝ²} (h : IsTest ψ W') (hW : W' ⊆ W) : IsTest ψ W := ⟨h.1, h.2, h.3.trans hW⟩

theorem IsTest.eq_zero {ψ : ℝ² → ℝ} {W : Set ℝ²} (h : IsTest ψ W) {x : ℝ²} (hx : x ∉ W) : ψ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hc ↦ hx (h.subset hc)

theorem IsTest.fderiv_eq_zero {ψ : ℝ² → ℝ} {W : Set ℝ²} (h : IsTest ψ W) {x : ℝ²} (hx : x ∉ W) : fderiv ℝ ψ x = 0 := by
  by_contra hc
  exact hx (h.subset (support_fderiv_subset ℝ hc))

theorem IsWeakDeriv.mono {u : ℝ² → ℝ} {D : ℝ² → ℝ² →L[ℝ] ℝ} {W W' : Set ℝ²} (h : IsWeakDeriv u D W) (hW : W' ⊆ W) : IsWeakDeriv u D W' :=
  ⟨h.1.mono_set hW, fun ψ hψ v ↦ h.2 ψ (hψ.mono hW) v⟩

theorem IsWeakDeriv.congr {u v : ℝ² → ℝ} {D : ℝ² → ℝ² →L[ℝ] ℝ} {W : Set ℝ²} (h : IsWeakDeriv u D W) (huv : EqOn u v W) : IsWeakDeriv v D W := by
  refine ⟨h.1, fun ψ hψ z ↦ (h.2 ψ hψ z).trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))⟩
  by_cases hx : x ∈ W
  · simp only [huv hx]
  · simp only [hψ.fderiv_eq_zero hx, zero_apply, mul_zero]

/-- **The weak equation `d * du = 0` on `W`**, for the metric with the coefficients `G`: `u` is continuous on `W`, with the weak derivative `D`, integrable on `W`, and
`∫ √|det G| G⁻¹(D, dψ) = 0` for each test function `ψ` on `W`. -/
structure IsWeakWaveOn (G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (u : ℝ² → ℝ) (D : ℝ² → ℝ² →L[ℝ] ℝ) (W : Set ℝ²) : Prop where
  continuousOn : ContinuousOn u W
  weakDeriv : IsWeakDeriv u D W
  integral_eq : ∀ ψ, IsTest ψ W → ∫ x, fluxForm (G x) (D x) (fderiv ℝ ψ x) = 0

theorem IsWeakWaveOn.mono {G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} {u : ℝ² → ℝ} {D : ℝ² → ℝ² →L[ℝ] ℝ} {W W' : Set ℝ²} (h : IsWeakWaveOn G u D W) (hW : W' ⊆ W) :
    IsWeakWaveOn G u D W' := ⟨h.1.mono hW, h.2.mono hW, fun ψ hψ ↦ h.3 ψ (hψ.mono hW)⟩

theorem fluxForm_zero_right (B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (α : ℝ² →L[ℝ] ℝ) : fluxForm B α 0 = 0 := by simp [fluxForm]

theorem IsWeakWaveOn.congr {G G' : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} {u v : ℝ² → ℝ} {D : ℝ² → ℝ² →L[ℝ] ℝ} {W : Set ℝ²} (h : IsWeakWaveOn G u D W)
    (hG : EqOn G G' W) (huv : EqOn u v W) : IsWeakWaveOn G' v D W := by
  refine ⟨h.1.congr huv.symm, h.2.congr huv, fun ψ hψ ↦ Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)) (h.3 ψ hψ)⟩
  by_cases hx : x ∈ W
  · simp only [hG hx]
  · simp only [hψ.fderiv_eq_zero hx, fluxForm_zero_right]

/-! ### The equation is linear -/

theorem integral_fderiv_eq_zero {ψ : ℝ² → ℝ} {W : Set ℝ²} (hψ : IsTest ψ W) (v : ℝ²) : ∫ x, fderiv ℝ ψ x v = 0 := by
  obtain ⟨L, hL⟩ := (hψ.contDiff.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)).lipschitzWith_of_hasCompactSupport hψ.compact one_ne_zero
  have h1 := (LipschitzWith.const (1 : ℝ) : LipschitzWith 0 fun _ : ℝ² ↦ (1 : ℝ)).integral_lineDeriv_mul_eq (μ := volume) hL hψ.compact (-v)
  have h2 : ∀ x, lineDeriv ℝ ψ x (- -v) * 1 = fderiv ℝ ψ x v := fun x ↦ by
    rw [neg_neg, mul_one, ((hψ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]
  simp only [h2] at h1
  rw [← h1]
  simp [lineDeriv]

/-- A function which is integrable on `W`, multiplied by a continuous function with support in a compact subset of `W`. -/
theorem integrable_mul_of_compact {F : ℝ² → ℝ} {χ : ℝ² → ℝ} {k : Set ℝ²} (hk : IsCompact k) (hF : IntegrableOn F k) (hχ : Continuous χ)
    (h0 : ∀ x ∉ k, χ x = 0) : Integrable fun x ↦ F x * χ x := by
  refine (integrableOn_iff_integrable_of_support_subset (s := k) fun x hx ↦ ?_).1 ?_
  · by_contra hc; exact hx (by simp only [h0 x hc, mul_zero])
  · exact hF.mul_continuousOn hχ.continuousOn hk

theorem IsTest.continuous_fderiv {ψ : ℝ² → ℝ} {W : Set ℝ²} (h : IsTest ψ W) (v : ℝ²) : Continuous fun x ↦ fderiv ℝ ψ x v :=
  (h.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const

theorem IsTest.fderiv_eq_zero_of_notMem {ψ : ℝ² → ℝ} {W : Set ℝ²} (_ : IsTest ψ W) (v : ℝ²) (x : ℝ²) (hx : x ∉ tsupport ψ) : fderiv ℝ ψ x v = 0 := by
  by_contra hc
  exact hx (support_fderiv_subset ℝ fun h ↦ hc (by rw [h]; rfl))

/-- The derivative of a test function along a vector is a test function. -/
theorem IsTest.fderiv_apply {ψ : ℝ² → ℝ} {W : Set ℝ²} (h : IsTest ψ W) (v : ℝ²) : IsTest (fun x ↦ fderiv ℝ ψ x v) W := by
  have h1 : tsupport (fun x ↦ fderiv ℝ ψ x v) ⊆ tsupport ψ := closure_minimal (fun x hx ↦ by
    by_contra hc; exact hx (h.fderiv_eq_zero_of_notMem v x hc)) (isClosed_tsupport ψ)
  exact ⟨(h.contDiff.fderiv_right (by norm_cast)).clm_apply contDiff_const, h.compact.mono' (subset_closure.trans h1), h1.trans h.subset⟩

section Integrable

variable {G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} {u v : ℝ² → ℝ} {D D' : ℝ² → ℝ² →L[ℝ] ℝ} {W : Set ℝ²} {ψ : ℝ² → ℝ}

theorem IsWeakDeriv.integrable_mul (h : IsWeakDeriv u D W) (hψ : IsTest ψ W) (v : ℝ²) : Integrable fun x ↦ ψ x * D x v := by
  have h1 : IntegrableOn (fun x ↦ D x v) (tsupport ψ) := (h.1.mono_set hψ.subset).apply_continuousLinearMap v
  refine (integrable_mul_of_compact hψ.compact h1 hψ.contDiff.continuous fun x hx ↦ image_eq_zero_of_notMem_tsupport hx).congr
    (Eventually.of_forall fun x ↦ mul_comm _ _)

theorem integrable_mul_fderiv (h : ContinuousOn u W) (hψ : IsTest ψ W) (v : ℝ²) : Integrable fun x ↦ u x * fderiv ℝ ψ x v :=
  integrable_mul_of_compact hψ.compact ((h.mono hψ.subset).integrableOn_compact hψ.compact) (hψ.continuous_fderiv v) (hψ.fderiv_eq_zero_of_notMem v)

theorem integrable_flux (hG : ContinuousOn G W) (hL : ∀ x ∈ W, IsLorentzForm (G x)) (hD : IntegrableOn D W) (hψ : IsTest ψ W) :
    Integrable fun x ↦ fluxForm (G x) (D x) (fderiv ℝ ψ x) := by
  have hS := (continuousOn_star hG hL).mono hψ.subset
  have hm : MeasurableSet (tsupport ψ) := hψ.compact.measurableSet
  have hD' := hD.mono_set hψ.subset
  have key : ∀ z : ℝ², IntegrableOn (fun x ↦ D x (star (G x) z)) (tsupport ψ) := fun z ↦ by
    have h1 : ContinuousOn (fun x ↦ star (G x) z) (tsupport ψ) := hS.clm_apply continuousOn_const
    obtain ⟨C, hC⟩ := hψ.compact.exists_bound_of_continuousOn h1
    refine Integrable.mono' (g := fun x ↦ ‖D x‖ * C) (hD'.norm.mul_const C) ?_ ?_
    · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hD'.aestronglyMeasurable.prodMk (h1.aestronglyMeasurable hm))
    · exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun x hx ↦
        ((D x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)))
  have h1 := (integrable_mul_of_compact hψ.compact (key (0, 1)) (hψ.continuous_fderiv (1, 0)) (hψ.fderiv_eq_zero_of_notMem _)).sub
    (integrable_mul_of_compact hψ.compact (key (1, 0)) (hψ.continuous_fderiv (0, 1)) (hψ.fderiv_eq_zero_of_notMem _))
  refine h1.congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ W
  · exact (fluxForm_eq (hL x hx) _ _).symm
  · simp only [Pi.sub_apply, hψ.fderiv_eq_zero hx, fluxForm_zero_right, zero_apply, mul_zero, sub_self]

/-- **The difference of two weak solutions is a weak solution.** -/
theorem IsWeakWaveOn.sub (hG : ContinuousOn G W) (hL : ∀ x ∈ W, IsLorentzForm (G x)) (hu : IsWeakWaveOn G u D W) (hv : IsWeakWaveOn G v D' W) :
    IsWeakWaveOn G (fun x ↦ u x - v x) (fun x ↦ D x - D' x) W := by
  refine ⟨hu.1.sub hv.1, ⟨hu.2.1.sub hv.2.1, fun ψ hψ z ↦ ?_⟩, fun ψ hψ ↦ ?_⟩
  · simp only [sub_apply, mul_sub, sub_mul]
    rw [integral_sub (hu.2.integrable_mul hψ z) (hv.2.integrable_mul hψ z), integral_sub (integrable_mul_fderiv hu.1 hψ z) (integrable_mul_fderiv hv.1 hψ z),
      hu.2.2 ψ hψ z, hv.2.2 ψ hψ z]
    ring
  · have h1 : ∀ x, fluxForm (G x) (D x - D' x) (fderiv ℝ ψ x) = fluxForm (G x) (D x) (fderiv ℝ ψ x) - fluxForm (G x) (D' x) (fderiv ℝ ψ x) := fun x ↦ by
      simp only [fluxForm, sub_apply, mul_sub]
    simp only [h1]
    rw [integral_sub (integrable_flux hG hL hu.2.1 hψ) (integrable_flux hG hL hv.2.1 hψ), hu.3 ψ hψ, hv.3 ψ hψ, sub_zero]

/-- **The waves which go in one direction**: if `*du = du` almost everywhere, `u` is a weak solution, for `d(du) = 0` in the weak sense. -/
theorem isWeakWaveOn_of_star_eq (hL : ∀ x ∈ W, IsLorentzForm (G x)) (hu : ContinuousOn u W) (hD : IsWeakDeriv u D W)
    (h : ∀ᵐ x, x ∈ W → ∀ z, D x (star (G x) z) = D x z) : IsWeakWaveOn G u D W := by
  refine ⟨hu, hD, fun ψ hψ ↦ ?_⟩
  have h1 : ∀ᵐ x, fluxForm (G x) (D x) (fderiv ℝ ψ x) = fderiv ℝ ψ x (1, 0) * D x (0, 1) - fderiv ℝ ψ x (0, 1) * D x (1, 0) := by
    filter_upwards [h] with x hx
    by_cases hxW : x ∈ W
    · rw [fluxForm_eq (hL x hxW), hx hxW, hx hxW]; ring
    · simp [hψ.fderiv_eq_zero hxW, fluxForm_zero_right]
  have h2 := hψ.fderiv_apply (1, 0)
  have h3 := hψ.fderiv_apply (0, 1)
  rw [integral_congr_ae h1, integral_sub (hD.integrable_mul h2 _) (hD.integrable_mul h3 _), hD.2 _ h2, hD.2 _ h3, sub_eq_zero]
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  have h4 : ∀ a b : ℝ², fderiv ℝ (fun y ↦ fderiv ℝ ψ y a) x b = fderiv ℝ (fderiv ℝ ψ) x b a := fun a b ↦ by
    have h5 : DifferentiableAt ℝ (fderiv ℝ ψ) x := ((hψ.contDiff.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)) x
    rw [fderiv_clm_apply h5 (differentiableAt_const _)]
    simp
  have h6 : IsSymmSndFDerivAt ℝ ψ x := (hψ.contDiff.contDiffAt).isSymmSndFDerivAt (by simpa using (show ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) from WithTop.coe_le_coe.2 le_top))
  simp only [h4]
  rw [h6 (0, 1) (1, 0)]

end Integrable

/-- A class of functions, given by a condition on the germ at each point. -/
structure GermClass where
  mem : (ℝ² → ℝ) → ℝ² → Prop
  congr : ∀ f g p, f =ᶠ[𝓝 p] g → mem f p → mem g p

namespace GermClass

/-- No condition: with the weak equation, the continuous functions of `W^{1,1}_loc`. -/
def all : GermClass := ⟨fun _ _ ↦ True, fun _ _ _ _ _ ↦ trivial⟩

/-- The locally Lipschitz functions. -/
def lipschitz : GermClass where
  mem f p := ∃ K : ℝ≥0, ∃ s ∈ 𝓝 p, LipschitzOnWith K f s
  congr := by
    rintro f g p h ⟨K, s, hs, hK⟩
    refine ⟨K, s ∩ {x | f x = g x}, inter_mem hs h, fun x hx y hy ↦ ?_⟩
    rw [← hx.2, ← hy.2]; exact hK hx.1 hy.1

/-- The functions of class `C^k`. -/
def contDiff (k : ℕ∞ω) : GermClass := ⟨fun f p ↦ ContDiffAt ℝ k f p, fun _ _ _ h hf ↦ hf.congr_of_eventuallyEq h.symm⟩

/-- The functions whose weak derivative is locally in `L^q`; for `q = 2` and a continuous function this is `H¹_loc`. -/
def sobolev (q : ENNReal) : GermClass where
  mem f p := ∃ W D, IsOpen W ∧ p ∈ W ∧ IsWeakDeriv f D W ∧ MemLp D q (volume.restrict W)
  congr := by
    rintro f g p h ⟨W, D, hW, hp, h1, h2⟩
    obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 h
    exact ⟨W ∩ O, D, hW.inter hOo, ⟨hp, hpO⟩, (h1.mono inter_subset_left).congr fun x hx ↦ hO hx.2, h2.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)⟩

end GermClass

/-- **The weak equation near `p`**, in the class `R`: `u` is a weak solution on an open set which contains `p`, and its germ at `p` is in `R`. -/
def WeakWaveAt (G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (R : GermClass) (u : ℝ² → ℝ) (p : ℝ²) : Prop :=
  R.mem u p ∧ ∃ W D, IsOpen W ∧ p ∈ W ∧ IsWeakWaveOn G u D W

theorem WeakWaveAt.congr {G G' : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} {R : GermClass} {u v : ℝ² → ℝ} {p : ℝ²} (hG : G =ᶠ[𝓝 p] G') (h : u =ᶠ[𝓝 p] v)
    (hu : WeakWaveAt G R u p) : WeakWaveAt G' R v p := by
  obtain ⟨hR, W, D, hW, hp, h1⟩ := hu
  obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 (hG.and h)
  exact ⟨R.congr u v p h hR, W ∩ O, D, hW.inter hOo, ⟨hp, hpO⟩, (h1.mono inter_subset_left).congr (fun x hx ↦ (hO hx.2).1) fun x hx ↦ (hO hx.2).2⟩

/-! ### The equation on a surface -/

section Equation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ² M] [IsManifold 𝓘(ℝ, ℝ²) 1 M]

open Causal (Equation localEquation mem_localEquation_iff localEquation_isSolution_iff zeroExt zeroExt_of_mem)

omit [ChartedSpace ℝ² M] [IsManifold 𝓘(ℝ, ℝ²) 1 M] in
theorem eventuallyEq_comp_symm (e : OpenPartialHomeomorph M ℝ²) {f g : M → ℝ} {p : M} (hp : p ∈ e.source) (h : f =ᶠ[𝓝 p] g) :
    f ∘ e.symm =ᶠ[𝓝 (e p)] g ∘ e.symm := by
  have h1 : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    have := e.continuousAt_symm (e.map_source hp)
    rwa [ContinuousAt, e.left_inv hp] at this
  exact h1.eventually h

/-- **The equation `d * du = 0` in the weak sense**, for a continuous Lorentzian metric `g` on a surface `M`, and the solutions of the class `R`: near each point, in each chart
of the atlas of `M`. On an open set of `ℝ²` the only chart is the inclusion (`weakWaveEquation_opens_iff`, `weakWaveEquation_plane_iff`). -/
def weakWaveEquation (g : Metric ℝ² M) (R : GermClass) : Equation M ℝ :=
  localEquation (fun u p ↦ ∀ e ∈ atlas ℝ² M, p ∈ e.source → WeakWaveAt (g.coordIn e) R (u ∘ e.symm) (e p))
    fun _ _ _ h hf e he hp ↦ (hf e he hp).congr .rfl (eventuallyEq_comp_symm e hp h)

theorem weakWaveEquation_isSolution_iff {g : Metric ℝ² M} {R : GermClass} {u : M → ℝ} : (weakWaveEquation g R).IsSolution u ↔
    ∀ p, ∀ e ∈ atlas ℝ² M, p ∈ e.source → WeakWaveAt (g.coordIn e) R (u ∘ e.symm) (e p) := localEquation_isSolution_iff

/-- With a smaller class there are fewer solutions. -/
theorem weakWaveEquation_sol_mono {g : Metric ℝ² M} {R R' : GermClass} (h : ∀ f p, R.mem f p → R'.mem f p) (U : Opens M) :
    (weakWaveEquation g R).Sol U ⊆ (weakWaveEquation g R').Sol U :=
  fun _ hu p hp e he hpe ↦ ⟨h _ _ (hu p hp e he hpe).1, (hu p hp e he hpe).2⟩

/-- **The constants are solutions**, in every class which contains them. -/
theorem weakWaveEquation_const {g : Metric ℝ² M} {R : GermClass} {c : ℝ} (hR : ∀ p, R.mem (fun _ ↦ c) p) : (weakWaveEquation g R).IsSolution fun _ ↦ c := by
  refine weakWaveEquation_isSolution_iff.2 fun p e _ _ ↦ ⟨hR _, _, 0, isOpen_univ, trivial, continuousOn_const, ⟨integrableOn_zero, fun ψ hψ v ↦ ?_⟩, fun ψ _ ↦ ?_⟩
  · have h0 : ∫ x, fderiv ℝ ψ x v = 0 := integral_fderiv_eq_zero hψ v
    have h1 : ∀ x, ((fun _ : M ↦ c) ∘ e.symm) x * fderiv ℝ ψ x v = c * fderiv ℝ ψ x v := fun x ↦ rfl
    simp only [h1, integral_const_mul, h0, Pi.zero_apply, zero_apply, mul_zero, integral_zero, neg_zero]
  · simp [fluxForm]

theorem coordIn_refl (g : Metric ℝ² ℝ²) : g.coordIn (OpenPartialHomeomorph.refl ℝ²) = g.form := by
  funext y
  have h : Metric.dsymm (OpenPartialHomeomorph.refl ℝ²) y = .id ℝ ℝ² := mfderiv_id
  rw [Metric.coordIn, h]
  rfl

/-- **On `ℝ²`**, the restriction to `U` of a function is a solution iff it satisfies the weak equation near each point of `U`. -/
theorem mem_weakWaveEquation_plane_iff {g : Metric ℝ² ℝ²} {R : GermClass} {U : Opens ℝ²} {u : ℝ² → ℝ} :
    (fun x : U ↦ u x) ∈ (weakWaveEquation g R).Sol U ↔ ∀ p ∈ U, WeakWaveAt g.form R u p := by
  refine mem_localEquation_iff.trans (forall₂_congr fun p _ ↦ ?_)
  simp only [chartedSpaceSelf_atlas, forall_eq, coordIn_refl]
  exact ⟨fun h ↦ h trivial, fun h _ ↦ h⟩

theorem weakWaveEquation_plane_iff {g : Metric ℝ² ℝ²} {R : GermClass} {u : ℝ² → ℝ} :
    (weakWaveEquation g R).IsSolution u ↔ ∀ p, WeakWaveAt g.form R u p :=
  mem_weakWaveEquation_plane_iff.trans ⟨fun h p ↦ h p trivial, fun h p _ ↦ h p⟩

/-- The charts of an open set of `ℝ²`: the inclusion. -/
theorem atlas_opens {Ω : Opens ℝ²} {e : OpenPartialHomeomorph Ω ℝ²} (he : e ∈ atlas ℝ² Ω) :
    e.source = univ ∧ (∀ x : Ω, e x = x) ∧ e.target = Ω ∧ ∀ y (hy : y ∈ Ω), e.symm y = ⟨y, hy⟩ := by
  obtain ⟨z, hz⟩ := mem_iUnion.1 he
  have hz : e = (chartAt ℝ² z.1).subtypeRestr ⟨z⟩ := hz
  have h1 : e.source = univ := by
    rw [hz, OpenPartialHomeomorph.subtypeRestr_source, chartAt_self_eq]; rfl
  have h2 : ∀ x : Ω, e x = x := fun x ↦ by rw [hz, chartAt_self_eq]; rfl
  have h3 : ∀ y (hy : y ∈ Ω), y ∈ e.target ∧ e.symm y = ⟨y, hy⟩ := fun y hy ↦ by
    have h4 : (⟨y, hy⟩ : Ω) ∈ e.source := h1 ▸ mem_univ _
    have h5 := e.map_source h4
    have h6 := e.left_inv h4
    rw [h2] at h5 h6
    exact ⟨h5, h6⟩
  refine ⟨h1, h2, Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ (h3 y hy).1, fun y hy ↦ (h3 y hy).2⟩
  have h4 := e.right_inv hy
  rw [h2] at h4
  exact h4 ▸ (e.symm y).2

/-- **On an open set `Ω` of `ℝ²`**, with the metric of a continuous function `G`. -/
theorem weakWaveEquation_opens_iff {Ω : Opens ℝ²} {G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} {hL : ∀ x ∈ Ω, IsLorentzForm (G x)} {hG : ContinuousOn G Ω}
    {R : GermClass} {u : Ω → ℝ} : (weakWaveEquation (Metric.ofFormOn Ω G hL hG) R).IsSolution u ↔ ∀ p ∈ Ω, WeakWaveAt G R (zeroExt Ω u) p := by
  have key : ∀ e ∈ atlas ℝ² Ω, ∀ p ∈ Ω, (Metric.ofFormOn Ω G hL hG).coordIn e =ᶠ[𝓝 p] G ∧ u ∘ e.symm =ᶠ[𝓝 p] zeroExt Ω u := fun e he p hp ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := atlas_opens he
    constructor
    · filter_upwards [Ω.isOpen.mem_nhds hp] with y hy
      have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ²) 1 Ω := IsManifold.subset_maximalAtlas he
      have hv : ∀ v : ℝ², mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) e.symm y v = v := fun v ↦ by
        have hd := (contMDiffAt_symm_of_mem_maximalAtlas hem (h3 ▸ hy : y ∈ e.target)).mdifferentiableAt one_ne_zero
        have hd' : MDifferentiableAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) (Subtype.val : Ω → ℝ²) (e.symm y) :=
          (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
        have h5 := mfderiv_comp y hd' hd
        have h6 : (Subtype.val : Ω → ℝ²) ∘ e.symm =ᶠ[𝓝 y] id := by
          filter_upwards [Ω.isOpen.mem_nhds hy] with w hw
          simp only [Function.comp_apply, h4 w hw, id]
        rw [h6.mfderiv_eq, mfderiv_id] at h5
        have h7 := congrArg (fun L : ℝ² →L[ℝ] ℝ² ↦ L v) h5
        exact ((mfderiv_opens_val Ω _ _).symm.trans h7.symm)
      refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
      refine (Metric.coordIn_apply _ e y v w).trans ?_
      change G (e.symm y) (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) e.symm y v) (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) e.symm y w) = G y v w
      have h8 : ((e.symm y : Ω) : ℝ²) = y := by rw [h4 y hy]
      rw [h8]
      exact congrArg₂ (fun a b : ℝ² ↦ G y a b) (hv v) (hv w)
    · filter_upwards [Ω.isOpen.mem_nhds hp] with y hy
      rw [Function.comp_apply, h4 y hy, zeroExt_of_mem hy]
  rw [weakWaveEquation_isSolution_iff]
  constructor
  · intro h p hp
    have he := chart_mem_atlas ℝ² (⟨p, hp⟩ : Ω)
    have h1 := h ⟨p, hp⟩ _ he (mem_chart_source _ _)
    rw [(atlas_opens he).2.1] at h1
    obtain ⟨h2, h3⟩ := key _ he p hp
    exact h1.congr h2 h3
  · intro h p e he _
    rw [(atlas_opens he).2.1]
    obtain ⟨h2, h3⟩ := key _ he p p.2
    exact (h p p.2).congr h2.symm h3.symm

end Equation

end Lorentz.RoughWaves
