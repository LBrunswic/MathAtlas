import Causal.Model.CouplingHull.Series
import Causal.Model.DominatingConverse

/-!
# Two transports coupled by constants: the equation, and its solutions in closed form

Target `T-loc-coupling-hull` (`programme/roadmap.toml`); layer 3: a model. **No label is marked**: no label of `ETT.tex`. Results R12 and Q9 of the author's catalogue of
equations, in dimension 1+1.

> *∂ₜu + c₁∂ₓu = αv, ∂ₜv + c₂∂ₓv = βu on ℝ × ℝ.*

* `CoupledAt`, `equation n c₁ c₂ α β`: the equation, for the pairs of functions of class `C^n`, `n ≤ ∞`. `equation_linear`. `CoupledAt.translate`, `.reflect`
  (`(t,x) ↦ (-t,-x)`, `(α,β) ↦ (-α,-β)`), `.mirror` (`x ↦ -x`, `u` and `v` exchanged).
* `wFun`, `vFun`: for `h` of class `C^∞` on `ℝ`, `k = αβ` and `c_θ = c₁ + θ(c₂-c₁)`,
  `W(t,x) = ∫₀¹ t Φ₀(kt²θ(1-θ)) h(x - t c_θ) dθ` and `V(t,x) = h(x - c₂t) + k ∫₀¹ t²θ Φ₁(kt²θ(1-θ)) h(x - t c_θ) dθ`.
  **`fderiv_wFun`, `fderiv_vFun`**: `(∂ₜ+c₁∂ₓ)W = V` and `(∂ₜ+c₂∂ₓ)V = kW`.
* **`sol₂_isSolution`, `sol₁_isSolution`**: `(αW, V)` and `(V*, βW)` are solutions on the whole plane, for all `α`, `β`, with the initial conditions `(0, h)` and
  `(h, 0)` (`sol₂_slice`, `sol₁_slice`); `V*` is `V` with the speeds exchanged.

## The proof

The roadmap has a solution with a source, a double integral. Here there is no source, and one integral. Under the integral, the derivative is a term without derivative of `h`
plus a derivative in `θ`.

## Hypothesis checklist

| the roadmap | here |
|---|---|
| `c₁ < c₂` | ⚠ weakened: not used in this file |
| solutions of class `C^∞` or `C^k` | ✓ both: the class is a parameter, and the explicit solutions are of class `C^∞` |

## SCOPE (disclosed)

* `α` and `β` are constants.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace
open scoped ContDiff

noncomputable section

namespace Causal.CouplingHull

variable {n : ℕ∞} {c₁ c₂ α β k : ℝ} {h : ℝ → ℝ} {w w' : ℝ × ℝ → ℝ × ℝ} {p q : ℝ × ℝ}

/-! ### The system -/

/-- **The system at `p`**: `w = (u, v)` is of class `C^n` near `p`, and `∂ₜu + c₁∂ₓu = αv`, `∂ₜv + c₂∂ₓv = βu` at `p`. -/
def CoupledAt (n : ℕ∞) (c₁ c₂ α β : ℝ) (w : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  ContDiffAt ℝ n w p ∧ (fderiv ℝ w p (1, c₁)).1 = α * (w p).2 ∧ (fderiv ℝ w p (1, c₂)).2 = β * (w p).1

theorem CoupledAt.congr (f g : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) (h : f =ᶠ[𝓝 p] g) (hf : CoupledAt n c₁ c₂ α β f p) :
    CoupledAt n c₁ c₂ α β g p :=
  ⟨hf.1.congr_of_eventuallyEq h.symm, by rw [h.symm.fderiv_eq, h.symm.eq_of_nhds]; exact hf.2⟩

/-- **The equation of the two coupled transports** on `ℝ × ℝ`, for the pairs of functions of class `C^n`. -/
def equation (n : ℕ∞) (c₁ c₂ α β : ℝ) : Equation (ℝ × ℝ) (ℝ × ℝ) := localEquation (CoupledAt n c₁ c₂ α β) CoupledAt.congr

theorem equation_isSolution_iff : (equation n c₁ c₂ α β).IsSolution w ↔ ∀ p, CoupledAt n c₁ c₂ α β w p :=
  localEquation_isSolution_iff

theorem equation_linear (hn : 1 ≤ n) : (equation n c₁ c₂ α β).IsLinear := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by
    have : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
    exact_mod_cast this
  refine localEquation_isLinear (fun p ↦ ⟨contDiffAt_const, by simp, by simp⟩) (fun f g p hf hg ↦ ?_) fun c f p hf ↦ ?_
  · have h1 := fderiv_fun_add (hf.1.differentiableAt hn') (hg.1.differentiableAt hn')
    refine ⟨hf.1.add hg.1, ?_, ?_⟩
    · rw [h1, add_apply, Prod.fst_add, hf.2.1, hg.2.1, Prod.snd_add]; ring
    · rw [h1, add_apply, Prod.snd_add, hf.2.2, hg.2.2, Prod.fst_add]; ring
  · have h1 := fderiv_fun_const_smul (hf.1.differentiableAt hn') c
    refine ⟨hf.1.const_smul c, ?_, ?_⟩
    · rw [h1, smul_apply, Prod.smul_fst, hf.2.1, Prod.smul_snd, smul_eq_mul, smul_eq_mul]; ring
    · rw [h1, smul_apply, Prod.smul_snd, hf.2.2, Prod.smul_fst, smul_eq_mul, smul_eq_mul]; ring

/-- What satisfies the system in the class `C^∞` satisfies it in each class `C^n`. -/
theorem CoupledAt.of_top (h : CoupledAt ⊤ c₁ c₂ α β w p) : CoupledAt n c₁ c₂ α β w p :=
  ⟨h.1.of_le (by exact_mod_cast le_top), h.2⟩

/-- Translations. -/
theorem CoupledAt.translate (a : ℝ × ℝ) (h : CoupledAt n c₁ c₂ α β w (p + a)) : CoupledAt n c₁ c₂ α β (fun z ↦ w (z + a)) p := by
  refine ⟨ContDiffAt.comp p (f := fun z ↦ z + a) h.1 (by fun_prop), ?_, ?_⟩
  · rw [fderiv_comp_add_right]; exact h.2.1
  · rw [fderiv_comp_add_right]; exact h.2.2

/-- **The point reflection** `(t, x) ↦ (-t, -x)` changes the sign of the coupling, and not the speeds. -/
theorem CoupledAt.reflect (h : CoupledAt n c₁ c₂ α β w (-p)) : CoupledAt n c₁ c₂ (-α) (-β) (fun z ↦ w (-z)) p := by
  have h1 : fderiv ℝ (fun z ↦ w (-z)) p = -fderiv ℝ w (-p) := by
    have h2 := fderiv_comp_smul (𝕜 := ℝ) (f := w) (c := (-1 : ℝ)) (x := p)
    simpa only [neg_smul, one_smul] using h2
  refine ⟨ContDiffAt.comp p (f := fun z ↦ -z) h.1 (by fun_prop), ?_, ?_⟩
  · rw [h1, neg_apply, Prod.fst_neg, h.2.1]; ring
  · rw [h1, neg_apply, Prod.snd_neg, h.2.2]; ring

/-- **The mirror** `(t, x) ↦ (t, -x)`, with `u` and `v` exchanged: the speeds become `-c₂` and `-c₁`. -/
theorem CoupledAt.mirror (hn : 1 ≤ n) (h : CoupledAt n c₁ c₂ α β w (p.1, -p.2)) :
    CoupledAt n (-c₂) (-c₁) β α (fun z ↦ ((w (z.1, -z.2)).2, (w (z.1, -z.2)).1)) p := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by
    have : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
    exact_mod_cast this
  have h0 : ContDiffAt ℝ n (fun z : ℝ × ℝ ↦ w (z.1, -z.2)) p := ContDiffAt.comp p (f := fun z : ℝ × ℝ ↦ (z.1, -z.2)) h.1 (by fun_prop)
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1, -z.2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
  have h2 := HasFDerivAt.comp p (f := fun z : ℝ × ℝ ↦ (z.1, -z.2)) (h.1.differentiableAt hn').hasFDerivAt h1
  have h3 := (h2.snd.prodMk h2.fst).fderiv
  refine ⟨h0.snd.prodMk h0.fst, ?_, ?_⟩
  · have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ (L (1, -c₂)).1) h3
    refine Eq.trans h4 ?_
    simp [h.2.2]
  · have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ (L (1, -c₁)).2) h3
    refine Eq.trans h4 ?_
    simp [h.2.1]

/-! ### The explicit solution -/

/-- The integrand of `W`. -/
def wInt (k c₁ c₂ : ℝ) (h : ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  z.1.1 * ser 0 (k * z.1.1 ^ 2 * z.2 * (1 - z.2)) * h (z.1.2 - z.1.1 * (c₁ + z.2 * (c₂ - c₁)))

/-- The integrand of `V`. -/
def vInt (k c₁ c₂ : ℝ) (h : ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  z.1.1 ^ 2 * z.2 * ser 1 (k * z.1.1 ^ 2 * z.2 * (1 - z.2)) * h (z.1.2 - z.1.1 * (c₁ + z.2 * (c₂ - c₁)))

/-- **`W(t,x) = ∫₀¹ t Φ₀(k t²θ(1-θ)) h(x - t(c₁ + θ(c₂-c₁))) dθ`.** -/
def wFun (k c₁ c₂ : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ θ in (0 : ℝ)..1, wInt k c₁ c₂ h (p, θ)

/-- **`V(t,x) = h(x - c₂t) + k ∫₀¹ t²θ Φ₁(k t²θ(1-θ)) h(x - t(c₁ + θ(c₂-c₁))) dθ`.** -/
def vFun (k c₁ c₂ : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  h (p.2 - c₂ * p.1) + k * ∫ θ in (0 : ℝ)..1, vInt k c₁ c₂ h (p, θ)

theorem contDiff_wInt (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (wInt k c₁ c₂ h) :=
  (contDiff_fst.fst.mul ((contDiff_ser 0).comp (by fun_prop))).mul (hh.comp (by fun_prop))

theorem contDiff_vInt (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (vInt k c₁ c₂ h) :=
  (((contDiff_fst.fst.pow 2).mul contDiff_snd).mul ((contDiff_ser 1).comp (by fun_prop))).mul (hh.comp (by fun_prop))

theorem contDiff_wFun (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (wFun k c₁ c₂ h) := contDiff_integral (contDiff_wInt hh)

theorem contDiff_vFun (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (vFun k c₁ c₂ h) :=
  (hh.comp (by fun_prop)).add (contDiff_const.mul (contDiff_integral (contDiff_vInt hh)))

section Derivatives

variable (hh : ContDiff ℝ ∞ h)
include hh

private theorem hasDerivAt_h (x : ℝ) : HasDerivAt h (deriv h x) x := (hh.differentiable (by simp) x).hasDerivAt

omit hh in
private theorem hasDerivAt_ser_comp (m : ℕ) {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun s ↦ ser m (f s)) (ser (m + 1) (f s) * f') s := (hasDerivAt_ser m (f s)).comp s hf

/-- **`(∂ₜ + c₁∂ₓ) W = V`.** -/
theorem fderiv_wFun (p : ℝ × ℝ) : fderiv ℝ (wFun k c₁ c₂ h) p (1, c₁) = vFun k c₁ c₂ h p := by
  obtain ⟨t, x⟩ := p
  have hd : Continuous (deriv h) := hh.continuous_deriv (by simp)
  have hs := fun m ↦ (contDiff_ser m).continuous
  have hc := hh.continuous
  have := fderiv_integral_eq (F := wInt k c₁ c₂ h) (contDiff_wInt hh) (p := (t, x)) (d := (1, c₁))
    (A := fun θ ↦ k * vInt k c₁ c₂ h ((t, x), θ))
    (B := fun θ ↦ θ * ser 0 (k * t ^ 2 * θ * (1 - θ)) * h (x - t * (c₁ + θ * (c₂ - c₁))))
    (B' := fun θ ↦ (ser 0 (k * t ^ 2 * θ * (1 - θ)) + θ * (ser 1 (k * t ^ 2 * θ * (1 - θ)) * (k * t ^ 2 * (1 - 2 * θ)))) *
      h (x - t * (c₁ + θ * (c₂ - c₁))) + θ * ser 0 (k * t ^ 2 * θ * (1 - θ)) * (deriv h (x - t * (c₁ + θ * (c₂ - c₁))) * (-(t * (c₂ - c₁)))))
    (continuous_const.mul ((contDiff_vInt hh).continuous.comp (by fun_prop))) (by fun_prop) (fun θ ↦ ?_) (fun θ ↦ ?_)
  · rw [show wFun k c₁ c₂ h = fun q ↦ ∫ θ in (0 : ℝ)..1, wInt k c₁ c₂ h (q, θ) from rfl, this, vFun, intervalIntegral.integral_const_mul]
    have e1 : x - t * (c₁ + 1 * (c₂ - c₁)) = x - c₂ * t := by ring
    simp only [e1, sub_self, mul_zero, zero_mul, ser_zero]
    ring
  · have h1 : HasDerivAt (fun θ : ℝ ↦ k * t ^ 2 * θ * (1 - θ)) (k * t ^ 2 * (1 - 2 * θ)) θ :=
      (((hasDerivAt_id θ).const_mul (k * t ^ 2)).mul ((hasDerivAt_id θ).const_sub 1)).congr_deriv (by simp; ring)
    have h2 : HasDerivAt (fun θ : ℝ ↦ x - t * (c₁ + θ * (c₂ - c₁))) (-(t * (c₂ - c₁))) θ :=
      ((((hasDerivAt_id θ).mul_const (c₂ - c₁)).const_add c₁).const_mul t).const_sub x |>.congr_deriv (by simp)
    exact ((((hasDerivAt_id θ).mul (hasDerivAt_ser_comp 0 h1))).mul ((hasDerivAt_h hh _).comp θ h2)).congr_deriv (by simp)
  · have h1 : HasDerivAt (fun s : ℝ ↦ k * (t + s) ^ 2 * θ * (1 - θ)) (k * (2 * t) * θ * (1 - θ)) 0 :=
      (((((hasDerivAt_id (0 : ℝ)).const_add t).pow 2).const_mul k).mul_const θ).mul_const (1 - θ) |>.congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ x + s * c₁ - (t + s) * (c₁ + θ * (c₂ - c₁))) (-(θ * (c₂ - c₁))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add x).sub (((hasDerivAt_id (0 : ℝ)).const_add t).mul_const _) |>.congr_deriv
        (by simp)
    have h3 := (((hasDerivAt_id (0 : ℝ)).const_add t).mul (hasDerivAt_ser_comp 0 h1)).mul ((hasDerivAt_h hh _).comp 0 h2)
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    · simp [vInt]; ring
    · simp [wInt]

/-- **`(∂ₜ + c₂∂ₓ) V = k W`.** -/
theorem fderiv_vFun (p : ℝ × ℝ) : fderiv ℝ (vFun k c₁ c₂ h) p (1, c₂) = k * wFun k c₁ c₂ h p := by
  obtain ⟨t, x⟩ := p
  have hd : Continuous (deriv h) := hh.continuous_deriv (by simp)
  have hs := fun m ↦ (contDiff_ser m).continuous
  have hc := hh.continuous
  have := fderiv_integral_eq (F := vInt k c₁ c₂ h) (contDiff_vInt hh) (p := (t, x)) (d := (1, c₂))
    (A := fun θ ↦ wInt k c₁ c₂ h ((t, x), θ))
    (B := fun θ ↦ -(t * (θ * (1 - θ)) * ser 1 (k * t ^ 2 * θ * (1 - θ)) * h (x - t * (c₁ + θ * (c₂ - c₁)))))
    (B' := fun θ ↦ -((t * (1 - 2 * θ) * ser 1 (k * t ^ 2 * θ * (1 - θ)) +
      t * (θ * (1 - θ)) * (ser 2 (k * t ^ 2 * θ * (1 - θ)) * (k * t ^ 2 * (1 - 2 * θ)))) *
      h (x - t * (c₁ + θ * (c₂ - c₁))) +
        t * (θ * (1 - θ)) * ser 1 (k * t ^ 2 * θ * (1 - θ)) * (deriv h (x - t * (c₁ + θ * (c₂ - c₁))) * (-(t * (c₂ - c₁))))))
    ((contDiff_wInt hh).continuous.comp (by fun_prop)) (by fun_prop) (fun θ ↦ ?_) (fun θ ↦ ?_)
  · have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 - c₂ * q.1) (ContinuousLinearMap.snd ℝ ℝ ℝ - c₂ • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, x) :=
      hasFDerivAt_snd.sub (hasFDerivAt_fst.const_mul c₂)
    have h2 := (hasDerivAt_h hh (x - c₂ * t)).comp_hasFDerivAt (t, x) h1
    have h3 := ((contDiff_integral (contDiff_vInt (k := k) (c₁ := c₁) (c₂ := c₂) hh)).differentiable (by simp) (t, x)).hasFDerivAt
    have h4 := (h2.add (h3.const_mul k)).fderiv
    have h5 : fderiv ℝ (vFun k c₁ c₂ h) (t, x) = _ := h4
    rw [h5, add_apply, smul_apply, smul_apply, this]
    simp [wFun]
  · have h1 : HasDerivAt (fun θ : ℝ ↦ k * t ^ 2 * θ * (1 - θ)) (k * t ^ 2 * (1 - 2 * θ)) θ :=
      (((hasDerivAt_id θ).const_mul (k * t ^ 2)).mul ((hasDerivAt_id θ).const_sub 1)).congr_deriv (by simp; ring)
    have h2 : HasDerivAt (fun θ : ℝ ↦ x - t * (c₁ + θ * (c₂ - c₁))) (-(t * (c₂ - c₁))) θ :=
      ((((hasDerivAt_id θ).mul_const (c₂ - c₁)).const_add c₁).const_mul t).const_sub x |>.congr_deriv (by simp)
    have h3 : HasDerivAt (fun θ : ℝ ↦ t * (θ * (1 - θ))) (t * (1 - 2 * θ)) θ :=
      (((hasDerivAt_id θ).mul ((hasDerivAt_id θ).const_sub 1)).const_mul t).congr_deriv (by simp; left; ring)
    exact ((h3.mul (hasDerivAt_ser_comp 1 h1)).mul ((hasDerivAt_h hh _).comp θ h2)).neg
  · have h1 : HasDerivAt (fun s : ℝ ↦ k * (t + s) ^ 2 * θ * (1 - θ)) (k * (2 * t) * θ * (1 - θ)) 0 :=
      (((((hasDerivAt_id (0 : ℝ)).const_add t).pow 2).const_mul k).mul_const θ).mul_const (1 - θ) |>.congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ x + s * c₂ - (t + s) * (c₁ + θ * (c₂ - c₁))) ((1 - θ) * (c₂ - c₁)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const c₂).const_add x).sub (((hasDerivAt_id (0 : ℝ)).const_add t).mul_const _) |>.congr_deriv
        (by simp; ring)
    have h0 : HasDerivAt (fun s : ℝ ↦ (t + s) ^ 2 * θ) (2 * t * θ) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add t).pow 2).mul_const θ |>.congr_deriv (by simp)
    have h3 := (h0.mul (hasDerivAt_ser_comp 1 h1)).mul ((hasDerivAt_h hh _).comp 0 h2)
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    · simp only [wInt, ← ser_ode (k * t ^ 2 * θ * (1 - θ))]
      simp; ring
    · simp [vInt]

end Derivatives

/-- `W` does not change when the two speeds are exchanged. -/
theorem wFun_swap : wFun k c₂ c₁ h = wFun k c₁ c₂ h := by
  funext p
  rw [wFun, wFun]
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun θ ↦ wInt k c₁ c₂ h (p, θ)) 1
  rw [sub_self, sub_zero] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [wInt]
  congr 2
  · congr 1; ring
  · ring

/-- **The first solution**, with the initial condition `(0, h)`: `(αW, V)`. -/
def sol₂ (c₁ c₂ α β : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (α * wFun (α * β) c₁ c₂ h p, vFun (α * β) c₁ c₂ h p)

/-- **The second solution**, with the initial condition `(h, 0)`: `(V*, βW)`. -/
def sol₁ (c₁ c₂ α β : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (vFun (α * β) c₂ c₁ h p, β * wFun (α * β) c₁ c₂ h p)

theorem coupledAt_prod {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h1 : fderiv ℝ f p (1, c₁) = α * g p)
    (h2 : fderiv ℝ g p (1, c₂) = β * f p) : CoupledAt n c₁ c₂ α β (fun z ↦ (f z, g z)) p := by
  refine CoupledAt.of_top ⟨(hf.prodMk hg).contDiffAt, ?_⟩
  rw [(hf.differentiable (by simp) p).fderiv_prodMk (hg.differentiable (by simp) p)]
  exact ⟨h1, h2⟩

theorem sol₂_isSolution (hh : ContDiff ℝ ∞ h) : (equation n c₁ c₂ α β).IsSolution (sol₂ c₁ c₂ α β h) := by
  refine equation_isSolution_iff.2 fun p ↦ coupledAt_prod (contDiff_const.mul (contDiff_wFun hh)) (contDiff_vFun hh) ?_ ?_
  · rw [fderiv_const_mul ((contDiff_wFun hh).differentiable (by simp) p), smul_apply, fderiv_wFun hh, smul_eq_mul]
  · rw [fderiv_vFun hh]; ring

theorem sol₁_isSolution (hh : ContDiff ℝ ∞ h) : (equation n c₁ c₂ α β).IsSolution (sol₁ c₁ c₂ α β h) := by
  refine equation_isSolution_iff.2 fun p ↦ coupledAt_prod (contDiff_vFun hh) (contDiff_const.mul (contDiff_wFun hh)) ?_ ?_
  · rw [fderiv_vFun hh, wFun_swap]; ring
  · rw [fderiv_const_mul ((contDiff_wFun hh).differentiable (by simp) p), smul_apply, ← wFun_swap, fderiv_wFun hh,
      smul_eq_mul]

/-- The initial conditions. -/
theorem sol₂_slice (x : ℝ) : sol₂ c₁ c₂ α β h (0, x) = (0, h x) := by simp [sol₂, wFun, vFun, wInt, vInt]

theorem sol₁_slice (x : ℝ) : sol₁ c₁ c₂ α β h (0, x) = (h x, 0) := by simp [sol₁, wFun, vFun, wInt, vInt]

end Causal.CouplingHull
