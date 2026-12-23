import Lorentz.BornInfeldCausal.Conformal
import Lorentz.BornInfeldCausal.StablyCausal
import Lorentz.BornInfeld

/-!
# The spacetime of a Born–Infeld solution and the flat one, in the coordinates `(ρ, σ)`

Programme target T-loc-born-infeld-causal (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked here**; the statements of
Lemmas 3.29, 3.31 and 3.39 are in `Theorems`.
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/labeled/ghd_02_19.tex` (same line numbers as `legacy/orig`).

* `IsProfile.solutionMetric`: the spacetime `(U, g)`, `g` the metric (3.9) of the solution; smooth. `flatMetric`: `(V, m̂)`, `m̂ = c dρ dσ` (`:368`).
* `IsProfile.hodographDiffeo`: `Ψ : V → U` as a diffeomorphism of manifolds. `IsProfile.isConformalMap_hodographDiffeo`: `Ψ^* g = (1 + Φ₁'Φ₂')² m̂` with
  `1 + Φ₁'Φ₂' ≠ 0`, so `Ψ` is conformal (« causally equivalent metrics », `:373`).
* `IsProfile.IsStandard τ`: the time orientation of `(U, g)` that the paper chooses: for `c > 0` it points to increasing `x⁰` (`:108`, `:354`), for `c < 0` it
  is the one of `∂/∂x¹` (`:356`). It exists (`IsProfile.exists_isStandard`) and determines the future cones (`IsStandard.isFutureCausal_iff`).
* `dRho`, `dSigma`: the vector fields `∂/∂ρ`, `∂/∂σ` at the points of `U`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace BornInfeld

variable {Φ₁ Φ₂ : ℝ → ℝ} {V U : Opens (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ} {c : ℝ}

/-! ### The flat spacetime `(V, m̂)` -/

/-- **The flat spacetime `(V, m̂)`**, `m̂ = c dρ dσ` (`ghd_02_19.tex:368`). -/
def flatMetric (hc : c ≠ 0) (V : Opens (ℝ × ℝ)) : Metric (ℝ × ℝ) V :=
  Metric.ofFormOn V (fun _ ↦ mhat c) (fun _ _ ↦ mhat_isLorentzForm hc) continuousOn_const

/-- A time orientation of `(V, m̂)`, by `∂_ρ - c ∂_σ`. -/
def flatTime (hc : c ≠ 0) (V : Opens (ℝ × ℝ)) : TimeOrientation (flatMetric hc V) :=
  TimeOrientation.ofFieldOn (fun _ ↦ (1, -c)) continuousOn_const fun x ↦ by
    change mhat c (1, -c) (1, -c) < 0
    rw [mhat_self]; have := mul_self_pos.2 hc; linarith

/-! ### `Ψ` as a diffeomorphism of manifolds -/

theorem IsProfile.contDiff_hodographPt (h : IsProfile Φ₁ Φ₂) : ContDiff ℝ ∞ (hodographPt Φ₁ Φ₂) :=
  nullCoord.symm.contDiff.comp h.contDiff_hodograph

namespace IsProfile

variable (h : IsProfile Φ₁ Φ₂)
include h

/-- **`Ψ : V → U`, a diffeomorphism between the manifolds `V` and `U`**, `U` in the coordinates `(x⁰, x¹)`. -/
def hodographDiffeo (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) : V ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (inMink U) where
  toFun p := ⟨hodographPt Φ₁ Φ₂ p, mem_inMink_hodographPt hd p.2⟩
  invFun x := ⟨hd.2.2.choose (nullCoord x), hd.2.2.choose_spec.2.1 x.2⟩
  left_inv p := Subtype.ext (by
    change hd.2.2.choose (nullCoord (nullCoord.symm (hodograph Φ₁ Φ₂ p))) = p
    rw [nullCoord.apply_symm_apply]; exact hd.2.2.choose_spec.2.2.1 p.2)
  right_inv x := Subtype.ext (by
    change nullCoord.symm (hodograph Φ₁ Φ₂ (hd.2.2.choose (nullCoord x))) = x
    rw [hd.2.2.choose_spec.2.2.2 x.2, nullCoord.symm_apply_apply])
  contMDiff_toFun p := contMDiffAt_opens_val_comp_iff.1 (contMDiffAt_subtype_iff.2 h.contDiff_hodographPt.contMDiff.contMDiffAt)
  contMDiff_invFun x := contMDiffAt_opens_val_comp_iff.1 (contMDiffAt_subtype_iff (f := fun x ↦ hd.2.2.choose (nullCoord x)) (x := x) |>.2
    (contMDiffAt_iff_contDiffAt.2 (ContDiffAt.comp x.1 (hd.2.2.choose_spec.1.contDiffAt (U.isOpen.mem_nhds x.2))
      nullCoord.contDiff.contDiffAt)))

@[simp] theorem coe_hodographDiffeo (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (p : V) :
    (h.hodographDiffeo hd p : ℝ × ℝ) = hodographPt Φ₁ Φ₂ p := rfl

theorem fderiv_hodographPt (p : ℝ × ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (hodographPt Φ₁ Φ₂) p v = nullCoord.symm (jac (deriv Φ₁ p.1) (deriv Φ₂ p.2) v) := by
  rw [(h.hasFDerivAt_hodographPt p).fderiv]; rfl

theorem mfderiv_hodographDiffeo (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (p : V) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (h.hodographDiffeo hd) p v : ℝ × ℝ) = fderiv ℝ (hodographPt Φ₁ Φ₂) p v := by
  have h1 := mfderiv_opens_val_comp ((h.hodographDiffeo hd).contMDiff.mdifferentiable (by simp) p) v
  have h2 := mfderiv_comp_opens_val (x := p) (f := hodographPt Φ₁ Φ₂)
    (h.contDiff_hodographPt.differentiable (by simp) p.1).mdifferentiableAt v
  rw [mfderiv_eq_fderiv] at h2
  exact h1.symm.trans h2

/-! ### The spacetime `(U, g)` -/

/-- The metric (3.9) of the solution is Lorentzian and continuous on `U`. -/
theorem isHyperbolicOn (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) (hc : c ≠ 0) :
    IsHyperbolicOn (biForm c) Φ (inMink U) :=
  ⟨(h.isSolution_of_isHodographSolution hd hΦ hc).lorentz,
    continuousOn_field (contDiff_biForm c 0).continuous ((h.contDiffOn_solution hd hΦ).of_le (by simp))⟩

/-- **The spacetime `(U, g)` of the Born–Infeld solution** of Theorem 3.22, `g` the metric (3.9), `g_{μν} = m_{μν} + c ∂_μΦ ∂_νΦ`. -/
def solutionMetric (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) (hc : c ≠ 0) :
    Metric (ℝ × ℝ) (inMink U) := metric (h.isHyperbolicOn hd hΦ hc)

variable (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) (hc : c ≠ 0)

theorem form_solutionMetric (x : inMink U) : (h.solutionMetric hd hΦ hc).form x = biForm c (Φ x) (fderiv ℝ Φ x) := rfl

theorem solutionMetric_isCkMetric : (h.solutionMetric hd hΦ hc).IsCkMetric ∞ :=
  metric_isCkMetric _ (contDiff_biForm c ∞) (h.contDiffOn_solution hd hΦ)

/-- **`Ψ^* g = (1 + Φ₁'Φ₂')² m̂`** on the manifolds `V` and `U`: Lemma 3.27. -/
theorem solutionMetric_apply (p : V) (v w : ℝ × ℝ) :
    (h.solutionMetric hd hΦ hc).form (h.hodographDiffeo hd p) (fderiv ℝ (hodographPt Φ₁ Φ₂) p v) (fderiv ℝ (hodographPt Φ₁ Φ₂) p w) =
      (1 + deriv Φ₁ p.1.1 * deriv Φ₂ p.1.2) ^ 2 * mhat c v w :=
  congrArg (fun B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ ↦ B v w) (h.ers_lemma_3_27 hd hΦ c p.2)

/-- **`g` and `m̂` are conformal, by `Ψ`** (`ghd_02_19.tex:373`). -/
theorem isConformalMap_hodographDiffeo :
    (flatMetric hc V).IsConformalMap (h.solutionMetric hd hΦ hc) (h.hodographDiffeo hd) := by
  refine ⟨(h.hodographDiffeo hd).contMDiff.of_le (by simp), fun p ↦ ⟨(1 + deriv Φ₁ p.1.1 * deriv Φ₂ p.1.2) ^ 2,
    sq_pos_of_ne_zero (h.one_sub_ne_zero hd p.2).2, fun v w ↦ ?_⟩⟩
  have h1 := h.solutionMetric_apply hd hΦ hc p v w
  rw [← h.mfderiv_hodographDiffeo hd, ← h.mfderiv_hodographDiffeo hd] at h1
  exact h1

/-! ### `∂/∂ρ` and `∂/∂σ` -/

omit h in
/-- **`∂/∂ρ` at `Ψ(ρ, σ)`**, a tangent vector of `U`. -/
def _root_.Lorentz.Quasilinear.BornInfeld.dRho (Φ₁ Φ₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := fderiv ℝ (hodographPt Φ₁ Φ₂) p (1, 0)

omit h in
/-- **`∂/∂σ` at `Ψ(ρ, σ)`**. -/
def _root_.Lorentz.Quasilinear.BornInfeld.dSigma (Φ₁ Φ₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := fderiv ℝ (hodographPt Φ₁ Φ₂) p (0, 1)

/-- `∂x⁰/∂ρ = -(1 + Φ₁'²)/2 < 0` and `∂x⁰/∂σ = (1 + Φ₂'²)/2 > 0` (`ghd_02_19.tex:354`). -/
theorem dRho_dSigma_fst (p : ℝ × ℝ) : (dRho Φ₁ Φ₂ p).1 = -(1 + deriv Φ₁ p.1 ^ 2) / 2 ∧ (dSigma Φ₁ Φ₂ p).1 = (1 + deriv Φ₂ p.2 ^ 2) / 2 := by
  rw [dRho, dSigma, h.fderiv_hodographPt, h.fderiv_hodographPt, jac_apply, jac_apply, nullCoord_symm_apply, nullCoord_symm_apply]
  constructor <;> simp only <;> ring

/-- **`∂/∂ρ` and `∂/∂σ` are null** for `g` (`ghd_02_19.tex:347`), and not zero. -/
theorem dRho_dSigma_null (p : V) :
    ((h.solutionMetric hd hΦ hc).form (h.hodographDiffeo hd p) (dRho Φ₁ Φ₂ p) (dRho Φ₁ Φ₂ p) = 0 ∧ dRho Φ₁ Φ₂ p ≠ 0) ∧
      (h.solutionMetric hd hΦ hc).form (h.hodographDiffeo hd p) (dSigma Φ₁ Φ₂ p) (dSigma Φ₁ Φ₂ p) = 0 ∧ dSigma Φ₁ Φ₂ p ≠ 0 := by
  obtain ⟨h1, h2⟩ := h.dRho_dSigma_fst p
  refine ⟨⟨?_, fun h0 ↦ ?_⟩, ?_, fun h0 ↦ ?_⟩
  · exact (h.solutionMetric_apply hd hΦ hc p _ _).trans (by simp)
  · rw [h0] at h1; have := sq_nonneg (deriv Φ₁ p.1.1); simp only [Prod.fst_zero] at h1; linarith
  · exact (h.solutionMetric_apply hd hΦ hc p _ _).trans (by simp)
  · rw [h0] at h2; have := sq_nonneg (deriv Φ₂ p.1.2); simp only [Prod.fst_zero] at h2; linarith

/-- **`∂/∂x¹` in the coordinates `(ρ, σ)`** (`ghd_02_19.tex:357–359`): `(1 - Φ₁'²Φ₂'²)⁻¹ ((1 + Φ₂'²) ∂_ρ + (1 + Φ₁'²) ∂_σ)`. -/
theorem fderiv_hodographPt_dx1 (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) {p : ℝ × ℝ} (hp : p ∈ V) :
    fderiv ℝ (hodographPt Φ₁ Φ₂) p ((1 - deriv Φ₁ p.1 ^ 2 * deriv Φ₂ p.2 ^ 2)⁻¹ * (1 + deriv Φ₂ p.2 ^ 2),
      (1 - deriv Φ₁ p.1 ^ 2 * deriv Φ₂ p.2 ^ 2)⁻¹ * (1 + deriv Φ₁ p.1 ^ 2)) = (0, 1) := by
  have hj := h.jacobian_ne_zero hd hp
  rw [h.fderiv_hodographPt, jac_apply, nullCoord_symm_apply]
  ext <;> simp only <;> field_simp <;> ring

/-! ### The time orientation -/

/-- **The time orientation of the paper**: in the subluminal case `c > 0` the one of `T^μ = -g^{0μ}` (`ghd_02_19.tex:108`), for which a causal vector is
future-directed when `x⁰` increases along it; in the superluminal case `c < 0` the one of `∂/∂x¹` (`ghd_02_19.tex:356`). -/
structure IsStandard (τ : TimeOrientation (h.solutionMetric hd hΦ hc)) : Prop where
  sub : 0 < c → ∀ x : inMink U, 0 < (τ.field x : ℝ × ℝ).1
  super : c < 0 → ∀ x : inMink U, τ.IsFutureTimelike (x := x) ((0, 1) : ℝ × ℝ)

/-- For `c < 0` the vector `∂/∂x¹` is timelike. -/
theorem dx1_timelike (hc' : c < 0) (x : inMink U) : (h.solutionMetric hd hΦ hc).form x (0, 1) (0, 1) < 0 := by
  rw [form_solutionMetric, biForm_apply]
  nlinarith [mul_nonneg (neg_nonneg.2 hc'.le) (mul_self_nonneg (fderiv ℝ Φ x (0, 1)))]

/-- **The time orientation exists.** For `c > 0` its field can be taken `T^μ = -g^{0μ}`, that is `g(T, w) = -w⁰`; for `c < 0`, `∂/∂x¹`. -/
theorem exists_isStandard : ∃ τ : TimeOrientation (h.solutionMetric hd hΦ hc), h.IsStandard hd hΦ hc τ ∧
    (0 < c → ∀ (x : inMink U) (w : ℝ × ℝ), (h.solutionMetric hd hΦ hc).form x (τ.field x) w = -w.1) ∧
    (c < 0 → ∀ x : inMink U, (τ.field x : ℝ × ℝ) = (0, 1)) := by
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · refine ⟨TimeOrientation.ofFieldOn (fun _ ↦ (0, 1)) continuousOn_const (h.dx1_timelike hd hΦ hc hc'),
      ⟨fun h0 ↦ absurd h0 hc'.not_gt, fun _ x ↦ ⟨h.dx1_timelike hd hΦ hc hc' x, h.dx1_timelike hd hΦ hc hc' x⟩⟩,
      fun h0 ↦ absurd h0 hc'.not_gt, fun _ _ ↦ rfl⟩
  · obtain ⟨σ, h1, h2⟩ := exists_timeOrientation (h.isHyperbolicOn hd hΦ hc)
      ((biForm_isSubluminal hc').isSubluminalOn (h.isHyperbolicOn hd hΦ hc))
    exact ⟨σ, ⟨fun _ ↦ h1, fun h0 ↦ absurd h0 hc'.not_gt⟩, fun _ ↦ h2, fun h0 ↦ absurd h0 hc'.not_gt⟩

variable {h hd hΦ hc} {τ : TimeOrientation (h.solutionMetric hd hΦ hc)}

/-- **The future causal vectors, `c > 0`**: the causal vectors along which `x⁰` increases. -/
theorem IsStandard.isFutureCausal_iff_sub (hτ : h.IsStandard hd hΦ hc τ) (hc' : 0 < c) {x : inMink U}
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x} (hv : (h.solutionMetric hd hΦ hc).IsCausalVector v) : τ.IsFutureCausal v ↔ 0 < (v : ℝ × ℝ).1 := by
  have key : ∀ w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x, τ.IsFutureCausal w → 0 < (w : ℝ × ℝ).1 := fun w hw ↦ by
    have h1 := (isFutureCausal_minkowski ((biForm_isSubluminal hc').isSubluminalOn (h.isHyperbolicOn hd hΦ hc)) (hτ.sub hc') x w hw).2
    change minkowskiForm ℝ (1, 0) (w : ℝ × ℝ) < 0 at h1
    simpa using h1
  refine ⟨key v, fun hpos ↦ ⟨hv, ?_⟩⟩
  rcases lt_or_gt_of_ne (τ.val_field_ne_zero hv) with h1 | h1
  · exact h1
  · exfalso
    have h2 := key (-v) ⟨⟨neg_ne_zero.2 hv.1, by simpa using hv.2⟩, by simpa using h1⟩
    have h3 : ((-v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) : ℝ × ℝ).1 = -(v : ℝ × ℝ).1 := rfl
    rw [h3] at h2; linarith

/-- **The future causal vectors, `c < 0`**: the causal vectors `v` with `g(∂/∂x¹, v) < 0`. -/
theorem IsStandard.isFutureCausal_iff_super (hτ : h.IsStandard hd hΦ hc τ) (hc' : c < 0) {x : inMink U}
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x} (hv : (h.solutionMetric hd hΦ hc).IsCausalVector v) :
    τ.IsFutureCausal v ↔ (h.solutionMetric hd hΦ hc).form x (0, 1) (v : ℝ × ℝ) < 0 := by
  have h1 := hτ.super hc' x
  refine ⟨fun H ↦ ?_, fun H ↦ ⟨hv, ?_⟩⟩
  · exact (h.solutionMetric hd hΦ hc).val_neg_of_val_neg (τ.timelike x) h1.1 h1.2 hv H.2
  · refine (h.solutionMetric hd hΦ hc).val_neg_of_val_neg h1.1 (τ.timelike x) ?_ hv H
    rw [(h.solutionMetric hd hΦ hc).symm]; exact h1.2

/-- `Ψ` applied to a vector `w` of the plane `(ρ, σ)`, `c < 0`: it is future-directed when it is causal and
`(1 - Φ₁'²Φ₂'²) ((1 + Φ₁'²) w_ρ + (1 + Φ₂'²) w_σ) > 0`. -/
theorem IsStandard.isFutureCausal_fderiv_iff (hτ : h.IsStandard hd hΦ hc τ) (hc' : c < 0) (p : V) {w : ℝ × ℝ}
    (hw : (h.solutionMetric hd hΦ hc).IsCausalVector (x := h.hodographDiffeo hd p) (fderiv ℝ (hodographPt Φ₁ Φ₂) p w)) :
    τ.IsFutureCausal (x := h.hodographDiffeo hd p) (fderiv ℝ (hodographPt Φ₁ Φ₂) p w) ↔
      0 < (1 - deriv Φ₁ p.1.1 ^ 2 * deriv Φ₂ p.1.2 ^ 2) * ((1 + deriv Φ₁ p.1.1 ^ 2) * w.1 + (1 + deriv Φ₂ p.1.2 ^ 2) * w.2) := by
  rw [hτ.isFutureCausal_iff_super hc' hw, ← h.fderiv_hodographPt_dx1 hd p.2]
  have h1 := h.solutionMetric_apply hd hΦ hc p ((1 - deriv Φ₁ p.1.1 ^ 2 * deriv Φ₂ p.1.2 ^ 2)⁻¹ * (1 + deriv Φ₂ p.1.2 ^ 2),
      (1 - deriv Φ₁ p.1.1 ^ 2 * deriv Φ₂ p.1.2 ^ 2)⁻¹ * (1 + deriv Φ₁ p.1.1 ^ 2)) w
  refine (iff_of_eq (congrArg (· < 0) h1)).trans ?_
  have hj := h.jacobian_ne_zero hd p.2
  have h2 := sq_pos_of_ne_zero (h.one_sub_ne_zero hd p.2).2
  rw [mhat_apply]
  generalize 1 - deriv Φ₁ p.1.1 ^ 2 * deriv Φ₂ p.1.2 ^ 2 = D at hj ⊢
  generalize (1 + deriv Φ₁ p.1.1 * deriv Φ₂ p.1.2) ^ 2 = O at h2 ⊢
  generalize 1 + deriv Φ₁ p.1.1 ^ 2 = A
  generalize 1 + deriv Φ₂ p.1.2 ^ 2 = B
  have e : O * (c / 2 * (D⁻¹ * B * w.2 + D⁻¹ * A * w.1)) = O * (-c) / 2 / D ^ 2 * -(D * (A * w.1 + B * w.2)) := by field_simp; ring
  simp only
  rw [e]
  have h3 : 0 < O * (-c) / 2 / D ^ 2 := by have := sq_pos_of_ne_zero hj; have := neg_pos.2 hc'; positivity
  exact ⟨fun H ↦ neg_neg_iff_pos.1 (not_le.1 fun h' ↦ absurd (mul_nonneg h3.le h') (not_le.2 H)),
    fun H ↦ mul_neg_of_pos_of_neg h3 (neg_neg_iff_pos.2 H)⟩

end IsProfile

end BornInfeld

end Quasilinear

end Lorentz
