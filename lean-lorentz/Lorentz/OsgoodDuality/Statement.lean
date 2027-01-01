import Lorentz.Osgood.Modulus
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Second order equations whose coefficients satisfy Osgood's condition in time: the setting

Programme target `T-lor-osgood-duality`. Pure analysis: no manifold and no metric. No label is marked.

## The setting, and what it is for the wave equation

`H` is a real Hilbert space, `𝒱` a real vector space with two linear maps `J, D : 𝒱 → H`. For the equation
`∂_i (G^{ij} ∂_j w) = 0` on `ℝ × B`, `B` open in `ℝⁿ`: `H = L²(B; ℝ^{1+n})`, `𝒱 = C_c^∞(B)`, `J e = (e, 0)`, `D e = (0, ∇e)`. A function
`w(t,x)` is a curve `w : ℝ → H`, `w t = (w(t,·), 0)`; its gradient is a curve `W : ℝ → H`, `W t = (∂_t w(t,·), ∇w(t,·))`; for
`v(t,x) = ∑ c_i(t) e_i(x)` the gradient is `∑ c_i'(t) J e_i + c_i(t) D e_i`. The matrix `G(t,x)` is a curve `G : ℝ → (H →L[ℝ] H)`
of operators of multiplication, whose norm is the essential supremum in `x`.

* `OsgoodDuality.Coefficients ω T c J D G`: on `[0, T]`, `‖G t - G s‖ ≤ ω |t - s|`, `G t` is symmetric, `⟪G t (J e), J e⟫ ≤ -c ‖J e‖²`
  (`dt` is time-like) and `c ‖D e‖² ≤ ⟪G t (D e), D e⟫` (`∂_t` is time-like). The mixed terms are free. Nothing is asked in `x`.
* `OsgoodDuality.IsWeakSolution J D G T τ W`: `∫_0^T ⟪G t (W t), c'(t) J e + c(t) D e⟫ dt = 0` for each `e : 𝒱` and each `c` of
  class `C²` on `ℝ` with `c = 0` outside `]-τ, T[`. The functions `c` do not vanish at `0`: for a given `W` on `]0, T]` this is the equation on
  `]0, T[` and the vanishing of the conormal derivative `G^{0j} ∂_j w` at `t = 0` (the condition on the derivative in time). The condition `w = 0` at `t = 0`
  is not in it: it is in `IsEnergyLimit`. Both hold for a weak solution on `]-τ, T[ × B` which is `0` for `t < 0`.
* `OsgoodDuality.IsEnergyLimit J D T w W`: on `[0, T]` the pair `(w, W)` is, in `L²(0,T; H)`, a limit of pairs
  `(∑ c_i J e_i, ∑ c_i' J e_i + c_i D e_i)`, finite sums, with `c_i` of class `C¹` and `c_i 0 = 0`. This contains the condition `w = 0` at `t = 0`. The number of
  terms is not bounded.

**The theorem** is `OsgoodDuality.ae_eq_zero` (file `Main`): if `ω` satisfies Osgood's condition, a weak solution `(w, W)` which is an energy limit
is `0` almost everywhere on `[0, T]`. `T` is not small. `OsgoodDuality.ae_eq_zero_lower`: the same with terms of lower order
(`OsgoodDuality.LowerOrder`, `OsgoodDuality.IsWeakSolutionLower`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Lorentz.OsgoodDuality

variable {𝒱 H : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Coefficients of Lorentzian type with the modulus `ω` in time**, on `[0, T]`. -/
structure Coefficients (ω : ℝ → ℝ) (T c : ℝ) (J D : 𝒱 →ₗ[ℝ] H) (G : ℝ → H →L[ℝ] H) : Prop where
  modulus : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖G t - G s‖ ≤ ω |t - s|
  symm : ∀ t ∈ Icc 0 T, ∀ x y, ⟪G t x, y⟫ = ⟪x, G t y⟫
  time : ∀ t ∈ Icc 0 T, ∀ e, ⟪G t (J e), J e⟫ ≤ -c * ‖J e‖ ^ 2
  space : ∀ t ∈ Icc 0 T, ∀ e, c * ‖D e‖ ^ 2 ≤ ⟪G t (D e), D e⟫

/-- **Weak solutions**: the gradient `W` pairs to zero with the gradients of the functions `c(t) e`, for `e : 𝒱` and `c` of class `C²` with
`c = 0` outside `]-τ, T[`. Only the values of `W` on `]0, T]` play a role. It contains the condition on the derivative in time at `t = 0`, and not `w = 0`. -/
def IsWeakSolution (J D : 𝒱 →ₗ[ℝ] H) (G : ℝ → H →L[ℝ] H) (T τ : ℝ) (W : ℝ → H) : Prop :=
  ∀ (e : 𝒱) (c : ℝ → ℝ), ContDiff ℝ 2 c → (∀ t ≤ -τ, c t = 0) → (∀ t, T ≤ t → c t = 0) →
    ∫ t in (0 : ℝ)..T, ⟪G t (W t), deriv c t • J e + c t • D e⟫ = 0

/-- **Energy limits**: `(w, W)` is a limit in `L²(0,T; H)` of functions with separated variables, `0` at `t = 0`, and of their gradients. -/
def IsEnergyLimit (J D : 𝒱 →ₗ[ℝ] H) (T : ℝ) (w W : ℝ → H) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (e : Fin n → 𝒱) (c : Fin n → ℝ → ℝ), (∀ i, ContDiff ℝ 1 (c i)) ∧ (∀ i, c i 0 = 0) ∧
    ∫ t in (0 : ℝ)..T, ‖w t - ∑ i, c i t • J (e i)‖ ^ 2 ≤ ε ∧
    ∫ t in (0 : ℝ)..T, ‖W t - ∑ i, (deriv (c i) t • J (e i) + c i t • D (e i))‖ ^ 2 ≤ ε

/-- **Terms of lower order**: `B` has the modulus `ω` in time; `C` is bounded by `γ`, and only measurable in time (strongly: `t ↦ C t x` is measurable for
each `x`; for the multiplication by a function of `(t,x)` the curve `C` is in general not measurable for the norm of the operators). -/
structure LowerOrder (ω : ℝ → ℝ) (T γ : ℝ) (B C : ℝ → H →L[ℝ] H) : Prop where
  modulus : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖B t - B s‖ ≤ ω |t - s|
  bound : ∀ t ∈ Ioc 0 T, ‖C t‖ ≤ γ
  measurable : ∀ x, AEStronglyMeasurable (fun t ↦ C t x) (volume.restrict (Ioc 0 T))

/-- **Weak solutions with terms of lower order.** For `∂_i (G^{ij} ∂_j w) + b^i ∂_i w + k w = 0`: `B t (e, ·) = (b^0 e, b^a e)`, so that
`⟪W, B (J φ)⟫ = ∫ b^i (∂_i w) φ dx`, and `C t` is the multiplication by `k`. The terms in `∂_i (b^i w)` are not in this form. -/
def IsWeakSolutionLower (J D : 𝒱 →ₗ[ℝ] H) (G B C : ℝ → H →L[ℝ] H) (T τ : ℝ) (w W : ℝ → H) : Prop :=
  ∀ (e : 𝒱) (c : ℝ → ℝ), ContDiff ℝ 2 c → (∀ t ≤ -τ, c t = 0) → (∀ t, T ≤ t → c t = 0) →
    ∫ t in (0 : ℝ)..T, (⟪G t (W t), deriv c t • J e + c t • D e⟫ - ⟪W t, B t (c t • J e)⟫ - ⟪C t (w t), c t • J e⟫) = 0

end Lorentz.OsgoodDuality
