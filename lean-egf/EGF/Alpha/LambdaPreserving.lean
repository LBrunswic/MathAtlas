import EGF.Alpha.Invariance
import EGF.SpectralGap.Relations

/-!
# The λ-preserving class of state-dependent weights: `π_α = c π_w + (1 − c) π_β`, and every gap of the constant-weight operator transfers to the transfer operator of `π_α` on `L²₀(λ)`

`def:summably_mixing` — `main.tex:262` (not marked here: the definition is certified in
`EGF/Defs.lean`; this file proves that a class of EGF policies with **state-dependent** weights
satisfies it with `λ̂ = λ`, see SCOPE)

Target `T-egf-alpha-preserving` (DEC-305 (1); SYNTHESIS "Q5–Q8", Q6 "Better constants in three
classes" 1, "For the α Lean plan" B3–B4, D's first row). It instantiates C-30's criterion in its
applied form (v2 at `c48e1dd`, l.307: "$\lambda$ is invariant, $\lambda\pi=\lambda$, and ... some power
$Q^N$ has norm $<1$ there"), which the library proves (`isSummablyL2Mixing_of_spectralRadiusLt`).

> A Markov kernel $\pi$ on $(\Statespace,\lambda)$ is summably $L^2$-mixing if $\pi$ admits an
> invariant measure $\widehat \lambda$ equivalent to $\lambda$ and such that the $L^2$-mixing
> coefficients given by, $\gamma_n := \sup_{\varphi \in H} \int_{s\in \Statespace}
> \left(\varphi\pi^n(s)\right)^2 d\widehat \lambda(s)$, with $H = \{\varphi \in L^2(\lambda)~|~
> \|\varphi\|_2 = 1 \text{ and } \int_{s\in \Statespace} \varphi(s)=0\}$ are summable:
> $\sum_{n\geq 0} \gamma_n < +\infty$. (`main.tex:262–269`)

> This property is in particular satisfied if the policy $\pi$ induces a Koopman operator
> $\phi \mapsto \frac{d (\phi\lambda)\pi}{d\lambda}$ on $L^2(\Statespace)$, which has a so-called
> {\it spectral gap} \cite{conze2013ergodicity}. (`main.tex:273`)

Notation (SYNTHESIS Q5–Q8): `π_α` the EGF policy `x ↦ ∑ᵢ αᵢ(x) δ_{Φᵢ x}` of invertible
`λ`-preserving moves, `T_α = transferOp₀ π_α λ _` its transfer `φ ↦ d((φλ)π_α)/dλ` on `L²₀(λ)`,
`w` a constant probability vector, `P_w = markovOp₀ ℝ w hΦ` (so `T_w = P_w*`),
`β = (α − cw)/(1 − c)` (`residualWeights`), `S_α = ∑ᵢ αᵢ∘Φᵢ⁻¹` (`weightPushSum`).

## What is proved (no `sorry`)

| | |
|---|---|
| `residualWeights` and its lemmas, `IsEGFPolicy.apply_eq_add_residual`, `IsEGFPolicy.bind_eq_add_residual`, `…_egfKernelConst_add_residual` | (1) F1: `π_α(x) = c π_w(x) + (1 − c) π_β(x)` and `νπ_α = c νπ_w + (1 − c) νπ_β` for every `ν` |
| `isLambdaPreserving_residualWeights`, `IsEGFPolicy.bind_residual_eq` | (2) `S_β = (S_α − c)/(1 − c)`: `β` is `λ`-preserving, `λπ_β = λ` (σ-finite `λ`) |
| `IsEGFPolicy.transferOp₀_eq_add_residual`, `IsEGFPolicy.transferOp₀_eq_adjoint_add_residual` | (3) `T_α = c T_w + (1 − c) T_β = c P_w* + (1 − c) T_β` on `L²₀(λ)` |
| `norm_convexComb_pow_sub_le`, `OneSidedGap.convexComb`, `NormGap.convexComb`, `PowContraction.convexComb` | (4) the operator lemmas |
| `IsEGFPolicy.oneSidedGap_transferOp₀_of_oneSidedGap`, `…normGap…`, `…powContraction…`, `…spectralRadiusLt…`, `…hasOneSidedGap…` | (5) `c g + 1 − c`, `c ρ + 1 − c`, `1 − cᵐ(1 − θ)` for `c ∈ [0, 1]`; Gelfand radius `< 1` and `HasOneSidedGap` for `c ∈ (0, 1]` |
| `IsEGFPolicy.mixingCoeff_le_of_powContraction`, `IsEGFPolicy.isSummablyL2Mixing_of_constPowContraction`, `IsEGFPolicy.integral_cesaro_transfer_sq_le_of_oneSidedGap` | (6) `γₙ ≤ (1 − cᵐ(1 − θ))^{2⌊n/m⌋}`; summable mixing with `λ̂ = λ` and exponential decay; the Cesàro rate `(2/(n c (1 − g)))²` |
| `IsEGFPolicy.isUniversalPolicy_of_constPowContraction`, `IsEGFPolicy.mixing_universal_of_isLambdaPreserving` | (7) universality and ergodicity; the bundle under `S_α = 1` a.e. |
| `LambdaPreservingZMod3.witness` and the `LambdaPreservingZMod3.*` it uses | non-vacuity of (1)–(7): `ZMod 3`, moves `x, x ± 1`, state-dependent doubly stochastic weights `α ≥ 1/5`, `w` uniform, `c = 3/5`, `P_w = 0` on `L²₀`, `‖T_α‖ ≤ 2/5`, `γₙ ≤ (2/5)^{2n}` |

## Hypothesis checklist

| paper | here |
|---|---|
| `π` Markov on `(𝒮, λ)` (`:262`) | ⚠ strengthened: an EGF policy of `λ`-preserving moves (`IsEGFPolicy`, C-27) with `[IsMarkovKernel π]` (implied by it); `λ` finite, where the paper's volume may be infinite (`:225`, Lebesgue measure on ℝ^d) (σ-finite for (2), any measure for (1)) |
| `λ̂` invariant, `λ̂ ~ λ` (`:262`) | ✓ produced with `λ̂ = λ`, from `λπ = λ` (or `S_α = 1` a.e., equivalent for σ-finite `λ`) |
| `Φᵢ` diffeomorphisms (`:217`) | ⚠ strengthened: measurable equivalences preserving `λ` (the torus and sphere setting, `:284`, `:303`); (1) needs only measurable maps |
| a spectral gap of `φ ↦ d((φλ)π)/dλ` (`:273`) | ⚠ weakened: derived, not assumed: (5) gives it for `T_α` from a gap of the constant-weight `P_w` (`OneSidedGap`, `NormGap`, `PowContraction`, Gelfand radius `< 1`) when `αᵢ ≥ c wᵢ`, `c ∈ [0, 1]` (`c > 0` for the Gelfand radius); the summable mixing of (6) and (7) need `c > 0` and a power contraction (C-30); a one-sided gap with `c > 0` gives only the Cesàro rate of (6) |

## SCOPE (disclosed)

`def:summably_mixing` is not marked: it is a definition, certified in `EGF/Defs.lean`; this file
proves sufficient conditions for it, not a printed statement, and corrects none (DEC-303: no
corrections entry waits on it). The comparison constants are SYNTHESIS `[D]` items, proved here;
`dyer2006markov` Obs. 13 (the case `w = δ_id`) is not used as an input. The operator lemmas (4)
are stated for real spaces, where `transferOp₀` lives; the library's complex gaps of `markovOp₀`
reach them through `norm_markovOp₀_pow_complex`, `oneSidedGap_markovOp₀_complex_iff` and
`spectralRadiusLt_markovOp₀_complex_iff` (`EGF/SpectralGap/Bridges.lean`). Nothing about `λ̂ ≠ λ`, nor the 𝕋²
corollary (`T-egf-alpha-torus`). Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-alpha-preserving` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

/-! ## (1) The residual weights and F1 -/

section ResidualF1

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- **The residual weights** `β := (α − c w)/(1 − c)` (SYNTHESIS Q6, F1). -/
def residualWeights (α : Fin p → X → ℝ) (w : Fin p → ℝ) (c : ℝ) : Fin p → X → ℝ :=
  fun i x => (α i x - c * w i) / (1 - c)

/-- The residual weights are measurable. -/
theorem measurable_residualWeights {α : Fin p → X → ℝ} (hα : ∀ i, Measurable (α i))
    (w : Fin p → ℝ) (c : ℝ) : ∀ i, Measurable (residualWeights α w c i) := fun i =>
  ((hα i).sub measurable_const).div_const _

omit [MeasurableSpace X] in
/-- `β ≥ 0` when `c < 1` and `αᵢ ≥ c wᵢ`. -/
theorem residualWeights_nonneg {α : Fin p → X → ℝ} {w : Fin p → ℝ} {c : ℝ} (hc1 : c < 1)
    (hc : ∀ i x, c * w i ≤ α i x) : ∀ i x, 0 ≤ residualWeights α w c i x := fun i x =>
  div_nonneg (sub_nonneg.2 (hc i x)) (sub_nonneg.2 hc1.le)

omit [MeasurableSpace X] in
/-- `∑ᵢ βᵢ = 1` when `∑ᵢ αᵢ = ∑ᵢ wᵢ = 1` and `c ≠ 1`. -/
theorem sum_residualWeights {α : Fin p → X → ℝ} {w : Fin p → ℝ} {c : ℝ} (hc1 : c ≠ 1)
    (hα1 : ∀ x, ∑ i, α i x = 1) (hw1 : ∑ i, w i = 1) (x : X) :
    ∑ i, residualWeights α w c i x = 1 := by
  have h : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  simp only [residualWeights]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hα1 x, hw1, mul_one,
    div_self h]

omit [MeasurableSpace X] in
/-- **F1 on the weights**: `αᵢ = c wᵢ + (1 − c) βᵢ` (`c ≠ 1`). -/
theorem eq_add_residualWeights {α : Fin p → X → ℝ} {w : Fin p → ℝ} {c : ℝ} (hc1 : c ≠ 1)
    (i : Fin p) (x : X) : α i x = c * w i + (1 - c) * residualWeights α w c i x := by
  have h : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  simp only [residualWeights]
  rw [mul_div_cancel₀ _ h]
  ring

/-- **The residual policy** `π_β = egfKernel Φ β` is an EGF policy (C-27's conditions). -/
theorem IsEGFPolicy.isEGFPolicy_residual {π : Kernel X X} {Φ : Fin p → X → X}
    {α : Fin p → X → ℝ} (hπ : IsEGFPolicy π Φ α) {w : Fin p → ℝ} {c : ℝ} (hw1 : ∑ i, w i = 1)
    (hc1 : c < 1) (hc : ∀ i x, c * w i ≤ α i x) :
    IsEGFPolicy (egfKernel Φ (residualWeights α w c) hπ.measurable_map
      (measurable_residualWeights hπ.measurable_weight w c)) Φ (residualWeights α w c) :=
  isEGFPolicy_egfKernel _ _ _ _ (residualWeights_nonneg hc1 hc)
    (sum_residualWeights hc1.ne hπ.weight_sum hw1)

/-- **F1, pointwise on measures**, for `w ≥ 0`, `0 ≤ c < 1`, `αᵢ ≥ c wᵢ`. -/
theorem IsEGFPolicy.apply_eq_add_residual {π : Kernel X X} {Φ : Fin p → X → X}
    {α : Fin p → X → ℝ} (hπ : IsEGFPolicy π Φ α) {w : Fin p → ℝ} {c : ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hc : ∀ i x, c * w i ≤ α i x) (x : X) :
    π x = ENNReal.ofReal c • egfKernel Φ (fun i _ => w i) hπ.measurable_map
        (fun _ => measurable_const) x
      + ENNReal.ofReal (1 - c) • egfKernel Φ (residualWeights α w c) hπ.measurable_map
        (measurable_residualWeights hπ.measurable_weight w c) x := by
  have hβ0 := residualWeights_nonneg hc1 hc
  rw [hπ.apply_eq x]
  change ∑ i, ENNReal.ofReal (α i x) • Measure.dirac (Φ i x) =
    ENNReal.ofReal c • ∑ i, ENNReal.ofReal (w i) • Measure.dirac (Φ i x)
      + ENNReal.ofReal (1 - c) • ∑ i, ENNReal.ofReal (residualWeights α w c i x) •
        Measure.dirac (Φ i x)
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, ← add_smul, ← ENNReal.ofReal_mul hc0,
    ← ENNReal.ofReal_mul (sub_nonneg.2 hc1.le),
    ← ENNReal.ofReal_add (mul_nonneg hc0 (hw0 i)) (mul_nonneg (sub_nonneg.2 hc1.le) (hβ0 i x)),
    ← eq_add_residualWeights hc1.ne]

/-- **F1 on the image measures**, same hypotheses, any `ν`. -/
theorem IsEGFPolicy.bind_eq_add_residual {π : Kernel X X} {Φ : Fin p → X → X}
    {α : Fin p → X → ℝ} (hπ : IsEGFPolicy π Φ α) {w : Fin p → ℝ} {c : ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hc : ∀ i x, c * w i ≤ α i x) (ν : Measure X) :
    ν.bind π = ENNReal.ofReal c • ν.bind (egfKernel Φ (fun i _ => w i) hπ.measurable_map
        (fun _ => measurable_const))
      + ENNReal.ofReal (1 - c) • ν.bind (egfKernel Φ (residualWeights α w c) hπ.measurable_map
        (measurable_residualWeights hπ.measurable_weight w c)) := by
  set πw := egfKernel Φ (fun i _ => w i) hπ.measurable_map (fun _ => measurable_const)
  set πβ := egfKernel Φ (residualWeights α w c) hπ.measurable_map
    (measurable_residualWeights hπ.measurable_weight w c)
  ext s hs
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.bind_apply hs π.aemeasurable, Measure.bind_apply hs πw.aemeasurable,
    Measure.bind_apply hs πβ.aemeasurable, ← lintegral_const_mul _ (πw.measurable_coe hs),
    ← lintegral_const_mul _ (πβ.measurable_coe hs),
    ← lintegral_add_left ((πw.measurable_coe hs).const_mul _)]
  refine lintegral_congr fun x => ?_
  rw [hπ.apply_eq_add_residual hw0 hc0 hc1 hc x]
  rfl

/-- **F1 in the evidence's form**: for `λ`-preserving moves the constant-weight part is
`egfKernelConst w hΦ` (`EGF/SpectralGap/Bridges.lean:90`), definitionally. -/
theorem IsEGFPolicy.apply_eq_egfKernelConst_add_residual {μ : Measure X} {π : Kernel X X}
    {Φ : Fin p → X → X} {α : Fin p → X → ℝ} (hπ : IsEGFPolicy π Φ α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) {w : Fin p → ℝ} {c : ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hc : ∀ i x, c * w i ≤ α i x) (x : X) :
    π x = ENNReal.ofReal c • egfKernelConst w hΦ x
      + ENNReal.ofReal (1 - c) • egfKernel Φ (residualWeights α w c) hπ.measurable_map
        (measurable_residualWeights hπ.measurable_weight w c) x :=
  hπ.apply_eq_add_residual hw0 hc0 hc1 hc x

/-- **F1 on image measures, in the evidence's form**: `νπ_α = c νπ_w + (1 − c) νπ_β`. -/
theorem IsEGFPolicy.bind_eq_egfKernelConst_add_residual {μ : Measure X} {π : Kernel X X}
    {Φ : Fin p → X → X} {α : Fin p → X → ℝ} (hπ : IsEGFPolicy π Φ α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) {w : Fin p → ℝ} {c : ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hc : ∀ i x, c * w i ≤ α i x) (ν : Measure X) :
    ν.bind π = ENNReal.ofReal c • ν.bind (egfKernelConst w hΦ)
      + ENNReal.ofReal (1 - c) • ν.bind (egfKernel Φ (residualWeights α w c) hπ.measurable_map
        (measurable_residualWeights hπ.measurable_weight w c)) :=
  hπ.bind_eq_add_residual hw0 hc0 hc1 hc ν

end ResidualF1

/-! ## (2) The residual policy is λ-preserving -/

section ResidualPreserving

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {μ : Measure X}

/-- `S_β = (S_α − c)/(1 − c)` (`∑ᵢ wᵢ = 1`). -/
theorem weightPushSum_residualWeights {Φ : Fin p → X ≃ᵐ X} {α : Fin p → X → ℝ}
    {w : Fin p → ℝ} {c : ℝ} (hw1 : ∑ i, w i = 1) (x : X) :
    weightPushSum Φ (residualWeights α w c) x = (weightPushSum Φ α x - c) / (1 - c) := by
  simp only [weightPushSum, residualWeights]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, mul_one]

/-- **(2) `β` is `λ`-preserving** when `α` is (`S_β = 1` a.e.), for any `λ`. -/
theorem isLambdaPreserving_residualWeights {Φ : Fin p → X ≃ᵐ X} {α : Fin p → X → ℝ}
    {w : Fin p → ℝ} {c : ℝ} (hc1 : c ≠ 1) (hw1 : ∑ i, w i = 1)
    (h : IsLambdaPreserving μ Φ α) : IsLambdaPreserving μ Φ (residualWeights α w c) := by
  have h1 : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  filter_upwards [h] with x hx
  rw [weightPushSum_residualWeights hw1, hx, Pi.one_apply, div_self h1]

/-- **(2) The residual policy leaves `λ` invariant**: `λπ_α = λ ⇒ λπ_β = λ`, for a σ-finite `λ`
(through `invariant_iff_isLambdaPreserving`, no cancellation of measures). -/
theorem IsEGFPolicy.bind_residual_eq [SigmaFinite μ] {π : Kernel X X} {Φ : Fin p → X ≃ᵐ X}
    {α : Fin p → X → ℝ} (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) {w : Fin p → ℝ} {c : ℝ} (hw1 : ∑ i, w i = 1)
    (hc1 : c < 1) (hc : ∀ i x, c * w i ≤ α i x) (hinv : μ.bind π = μ) :
    μ.bind (egfKernel (fun i => ⇑(Φ i)) (residualWeights α w c) hπ.measurable_map
      (measurable_residualWeights hπ.measurable_weight w c)) = μ :=
  (hπ.isEGFPolicy_residual hw1 hc1 hc).invariant_of_isLambdaPreserving hΦ
    (isLambdaPreserving_residualWeights hc1.ne hw1
      ((hπ.invariant_iff_isLambdaPreserving hΦ).1 hinv))

end ResidualPreserving

/-! ## (4) The operator lemmas -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex combination of contractions is a contraction. -/
theorem norm_convexComb_le_one {A B : E →L[ℝ] E} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : ‖c • A + (1 - c) • B‖ ≤ 1 := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.2 hc1
  calc ‖c • A + (1 - c) • B‖ ≤ ‖c • A‖ + ‖(1 - c) • B‖ := norm_add_le _ _
    _ = c * ‖A‖ + (1 - c) * ‖B‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc0, Real.norm_of_nonneg h1c]
    _ ≤ c * 1 + (1 - c) * 1 := by gcongr
    _ = 1 := by ring

/-- **(4) the power lemma**: `‖(cA + (1 − c)B)ᵐ − cᵐAᵐ‖ ≤ 1 − cᵐ` for contractions `A`, `B` and
`c ∈ [0, 1]` (induction: `Tᵐ⁺¹ − cᵐ⁺¹Aᵐ⁺¹ = T(Tᵐ − cᵐAᵐ) + cᵐ(1 − c)BAᵐ`). -/
theorem norm_convexComb_pow_sub_le {A B : E →L[ℝ] E} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m : ℕ) :
    ‖(c • A + (1 - c) • B) ^ m - c ^ m • A ^ m‖ ≤ 1 - c ^ m := by
  set T := c • A + (1 - c) • B with hT
  have hT1 : ‖T‖ ≤ 1 := norm_convexComb_le_one hA hB hc0 hc1
  have h1c : 0 ≤ 1 - c := sub_nonneg.2 hc1
  induction m with
  | zero => simp
  | succ m ih =>
    have hAm : ‖A ^ m‖ ≤ 1 := (norm_opPow_le A m).trans (pow_le_one₀ (norm_nonneg A) hA)
    have hcm : 0 ≤ c ^ m := pow_nonneg hc0 m
    have hTA : T * A ^ m = c • A ^ (m + 1) + (1 - c) • (B * A ^ m) := by
      rw [hT, add_mul, smul_mul_assoc, smul_mul_assoc, ← pow_succ']
    have key : T ^ (m + 1) - c ^ (m + 1) • A ^ (m + 1)
        = T * (T ^ m - c ^ m • A ^ m) + (c ^ m * (1 - c)) • (B * A ^ m) := by
      rw [mul_sub, mul_smul_comm, hTA, ← pow_succ']
      module
    rw [key]
    calc ‖T * (T ^ m - c ^ m • A ^ m) + (c ^ m * (1 - c)) • (B * A ^ m)‖
        ≤ ‖T * (T ^ m - c ^ m • A ^ m)‖ + ‖(c ^ m * (1 - c)) • (B * A ^ m)‖ := norm_add_le _ _
      _ ≤ ‖T‖ * ‖T ^ m - c ^ m • A ^ m‖ + c ^ m * (1 - c) * (‖B‖ * ‖A ^ m‖) := by
          gcongr
          · exact norm_mul_le _ _
          · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hcm h1c)]
            gcongr
            exact norm_mul_le _ _
      _ ≤ 1 * (1 - c ^ m) + c ^ m * (1 - c) * (1 * 1) := by gcongr
      _ = 1 - c ^ (m + 1) := by ring

/-- **(4) norm**: `‖A‖ ≤ ρ`, `‖B‖ ≤ 1` ⇒ `‖cA + (1 − c)B‖ ≤ cρ + 1 − c`. -/
theorem NormGap.convexComb {A B : E →L[ℝ] E} {ρ : ℝ} (hA : NormGap A ρ) (hB : ‖B‖ ≤ 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : NormGap (c • A + (1 - c) • B) (c * ρ + (1 - c)) := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.2 hc1
  calc ‖c • A + (1 - c) • B‖ ≤ ‖c • A‖ + ‖(1 - c) • B‖ := norm_add_le _ _
    _ = c * ‖A‖ + (1 - c) * ‖B‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc0, Real.norm_of_nonneg h1c]
    _ ≤ c * ρ + (1 - c) * 1 := by gcongr; exact hA
    _ = c * ρ + (1 - c) := by ring

/-- **(4) powers**: `‖Aᵐ‖ ≤ θ`, `‖A‖, ‖B‖ ≤ 1` ⇒ `‖(cA + (1 − c)B)ᵐ‖ ≤ 1 − cᵐ(1 − θ)`. -/
theorem PowContraction.convexComb {A B : E →L[ℝ] E} {m : ℕ} {θ : ℝ} (hA : PowContraction A m θ)
    (hA1 : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    PowContraction (c • A + (1 - c) • B) m (1 - c ^ m * (1 - θ)) := by
  have hcm : 0 ≤ c ^ m := pow_nonneg hc0 m
  unfold PowContraction
  calc ‖(c • A + (1 - c) • B) ^ m‖
      = ‖((c • A + (1 - c) • B) ^ m - c ^ m • A ^ m) + c ^ m • A ^ m‖ := by rw [sub_add_cancel]
    _ ≤ ‖(c • A + (1 - c) • B) ^ m - c ^ m • A ^ m‖ + ‖c ^ m • A ^ m‖ := norm_add_le _ _
    _ ≤ (1 - c ^ m) + c ^ m * θ := by
        gcongr
        · exact norm_convexComb_pow_sub_le hA1 hB hc0 hc1 m
        · rw [norm_smul, Real.norm_of_nonneg hcm]
          gcongr
          exact hA
    _ = 1 - c ^ m * (1 - θ) := by ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **(4) one-sided**, on a real inner-product space: `⟨Ax, x⟩ ≤ g‖x‖²`, `‖B‖ ≤ 1` ⇒
`⟨(cA + (1 − c)B)x, x⟩ ≤ (cg + 1 − c)‖x‖²`. -/
theorem OneSidedGap.convexComb {A B : F →L[ℝ] F} {g : ℝ} (hA : OneSidedGap A g) (hB : ‖B‖ ≤ 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : OneSidedGap (c • A + (1 - c) • B) (c * g + (1 - c)) := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.2 hc1
  intro x
  have hAx := hA x
  rw [RCLike.re_to_real] at hAx ⊢
  have hBx : ⟪B x, x⟫_ℝ ≤ ‖x‖ ^ 2 :=
    calc ⟪B x, x⟫_ℝ ≤ ‖B x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (‖B‖ * ‖x‖) * ‖x‖ := by gcongr; exact B.le_opNorm x
      _ ≤ (1 * ‖x‖) * ‖x‖ := by gcongr
      _ = ‖x‖ ^ 2 := by ring
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  calc c * ⟪A x, x⟫_ℝ + (1 - c) * ⟪B x, x⟫_ℝ ≤ c * (g * ‖x‖ ^ 2) + (1 - c) * ‖x‖ ^ 2 := by
        gcongr
    _ = (c * g + (1 - c)) * ‖x‖ ^ 2 := by ring

end Operators

/-! ## (3) The transfer operator splits -/

section Transfer

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {μ : Measure X} [IsFiniteMeasure μ]
  {π : Kernel X X} [IsMarkovKernel π] {Φ : Fin p → X ≃ᵐ X} {α : Fin p → X → ℝ}
  {w : Fin p → ℝ} {c : ℝ}

/-- **F1 on the transfer of functions**: `L_α = c L_w + (1 − c) L_β`, pointwise (`c ≠ 1`). -/
theorem transferFun_eq_add_residual (hc1 : c ≠ 1) (φ : X → ℝ) (x : X) :
    transferFun Φ α φ x = c * transferFun Φ (fun i _ => w i) φ x
      + (1 - c) * transferFun Φ (residualWeights α w c) φ x := by
  simp only [transferFun, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq_add_residualWeights (α := α) (w := w) hc1 i ((Φ i).symm x)]
  ring

/-- **(3) The transfer splits** on `L²₀(λ)`, for `λ` finite, `λπ_α = λ`, `w` a probability vector, `c < 1`, `αᵢ ≥ c wᵢ`. -/
theorem IsEGFPolicy.transferOp₀_eq_add_residual (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hc1 : c < 1) (hc : ∀ i x, c * w i ≤ α i x) :
    haveI := isMarkovKernel_egfKernelConst hΦ hw0 hw1
    haveI := (hπ.isEGFPolicy_residual hw1 hc1 hc).isMarkovKernel
    transferOp₀ π μ hinv = c • transferOp₀ (egfKernelConst w hΦ) μ (bind_egfKernelConst hΦ hw0 hw1)
      + (1 - c) • transferOp₀ (egfKernel (fun i => ⇑(Φ i)) (residualWeights α w c)
          hπ.measurable_map (measurable_residualWeights hπ.measurable_weight w c)) μ
          (hπ.bind_residual_eq hΦ hw1 hc1 hc hinv) := by
  have hπw := isEGFPolicy_egfKernelConst hΦ hw0 hw1
  have hπβ := hπ.isEGFPolicy_residual hw1 hc1 hc
  haveI := hπw.isMarkovKernel
  haveI := hπβ.isMarkovKernel
  ext1 f
  refine Subtype.ext (Lp.ext ?_)
  have hf : AEMeasurable ((f : Lp ℝ 2 μ) : X → ℝ) μ := (Lp.aestronglyMeasurable _).aemeasurable
  have h1 := (coeFn_transferOp₀ hinv f).trans (hπ.transfer_one_ae hΦ hf)
  have h2 := (coeFn_transferOp₀ (bind_egfKernelConst hΦ hw0 hw1) f).trans
    (hπw.transfer_one_ae hΦ hf)
  have h3 := (coeFn_transferOp₀ (hπ.bind_residual_eq hΦ hw1 hc1 hc hinv) f).trans
    (hπβ.transfer_one_ae hΦ hf)
  set A := transferOp₀ (egfKernelConst w hΦ) μ (bind_egfKernelConst hΦ hw0 hw1)
  set B := transferOp₀ (egfKernel (fun i => ⇑(Φ i)) (residualWeights α w c)
    hπ.measurable_map (measurable_residualWeights hπ.measurable_weight w c)) μ
    (hπ.bind_residual_eq hΦ hw1 hc1 hc hinv)
  have e : (((c • A + (1 - c) • B) f : L2Zero ℝ μ) : Lp ℝ 2 μ)
      = c • ((A f : L2Zero ℝ μ) : Lp ℝ 2 μ) + (1 - c) • ((B f : L2Zero ℝ μ) : Lp ℝ 2 μ) := by
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_smul]
  rw [e]
  filter_upwards [h1, h2, h3, Lp.coeFn_add (c • ((A f : L2Zero ℝ μ) : Lp ℝ 2 μ))
    ((1 - c) • ((B f : L2Zero ℝ μ) : Lp ℝ 2 μ)),
    Lp.coeFn_smul c ((A f : L2Zero ℝ μ) : Lp ℝ 2 μ),
    Lp.coeFn_smul (1 - c) ((B f : L2Zero ℝ μ) : Lp ℝ 2 μ)] with x hx1 hx2 hx3 hx4 hx5 hx6
  rw [hx1, hx4, Pi.add_apply, hx5, hx6, Pi.smul_apply, Pi.smul_apply, hx2, hx3, smul_eq_mul,
    smul_eq_mul]
  exact transferFun_eq_add_residual hc1.ne _ x

/-- **(3) with `P₀*`**: `T_α = c P₀* + (1 − c) T_β`, through `transferOp₀_egfKernelConst`
(`EGF/SpectralGap/Bridges.lean:950`). -/
theorem IsEGFPolicy.transferOp₀_eq_adjoint_add_residual (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hc1 : c < 1) (hc : ∀ i x, c * w i ≤ α i x) :
    haveI := (hπ.isEGFPolicy_residual hw1 hc1 hc).isMarkovKernel
    transferOp₀ π μ hinv = c • ContinuousLinearMap.adjoint (markovOp₀ ℝ w hΦ)
      + (1 - c) • transferOp₀ (egfKernel (fun i => ⇑(Φ i)) (residualWeights α w c)
          hπ.measurable_map (measurable_residualWeights hπ.measurable_weight w c)) μ
          (hπ.bind_residual_eq hΦ hw1 hc1 hc hinv) := by
  haveI := (hπ.isEGFPolicy_residual hw1 hc1 hc).isMarkovKernel
  rw [hπ.transferOp₀_eq_add_residual hΦ hinv hw0 hw1 hc1 hc, transferOp₀_egfKernelConst hΦ hw0 hw1]

/-- With `c ∈ [0, 1)` the transfer is `c P₀* + (1 − c) B` for a contraction `B` of `L²₀(λ)`
(`B` is the transfer of the residual policy). -/
theorem IsEGFPolicy.exists_transferOp₀_eq (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hc1 : c < 1) (hc : ∀ i x, c * w i ≤ α i x) :
    ∃ B : L2Zero ℝ μ →L[ℝ] L2Zero ℝ μ, ‖B‖ ≤ 1 ∧
      transferOp₀ π μ hinv = c • ContinuousLinearMap.adjoint (markovOp₀ ℝ w hΦ) + (1 - c) • B := by
  haveI := (hπ.isEGFPolicy_residual hw1 hc1 hc).isMarkovKernel
  refine ⟨_, norm_transferOp₀_le_one (hπ.bind_residual_eq hΦ hw1 hc1 hc hinv), ?_⟩
  rw [hπ.transferOp₀_eq_add_residual hΦ hinv hw0 hw1 hc1 hc, transferOp₀_egfKernelConst hΦ hw0 hw1]

/-- `c = 1` forces `α = w` (both sum to `1`), and the transfer is `P₀*`. -/
theorem IsEGFPolicy.transferOp₀_eq_adjoint_of_one (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hc : ∀ i x, w i ≤ α i x) :
    transferOp₀ π μ hinv = ContinuousLinearMap.adjoint (markovOp₀ ℝ w hΦ) := by
  have hαw : ∀ i x, α i x = w i := fun i x => by
    have h0 : ∑ j, (α j x - w j) = 0 := by
      rw [Finset.sum_sub_distrib, hπ.weight_sum x, hw1, sub_self]
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sub_nonneg.2 (hc j x)).1 h0 i (Finset.mem_univ i)
    linarith
  have hπeq : π = egfKernelConst w hΦ := by
    ext1 x
    rw [hπ.apply_eq x]
    change _ = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (Φ i x)
    simp only [hαw]
  subst hπeq
  exact transferOp₀_egfKernelConst hΦ hw0 hw1

/-! ## (5) The transfers: `λ` finite, `λπ_α = λ`, `w` a probability vector, `αᵢ ≥ c wᵢ`, `c ∈ [0, 1]` -/

/-- **(5) one-sided**: `OneSidedGap P_w g ⇒ OneSidedGap T_α (c g + 1 − c)`. -/
theorem IsEGFPolicy.oneSidedGap_transferOp₀_of_oneSidedGap
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : ∀ i x, c * w i ≤ α i x) {g : ℝ} (hg : OneSidedGap (markovOp₀ ℝ w hΦ) g) :
    OneSidedGap (transferOp₀ π μ hinv) (c * g + (1 - c)) := by
  have hA : OneSidedGap (ContinuousLinearMap.adjoint (markovOp₀ ℝ w hΦ)) g :=
    oneSidedGap_adjoint_iff.2 hg
  rcases hc1.lt_or_eq with hlt | rfl
  · obtain ⟨B, hB, hT⟩ := hπ.exists_transferOp₀_eq hΦ hinv hw0 hw1 hlt hc
    rw [hT]
    exact hA.convexComb hB hc0 hlt.le
  · rw [hπ.transferOp₀_eq_adjoint_of_one hΦ hinv hw0 hw1 fun i x => by simpa using hc i x]
    have e : (1 : ℝ) * g + (1 - 1) = g := by ring
    rw [e]
    exact hA

/-- **(5) norm**: `NormGap P_w ρ ⇒ NormGap T_α (c ρ + 1 − c)`. -/
theorem IsEGFPolicy.normGap_transferOp₀_of_normGap
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : ∀ i x, c * w i ≤ α i x) {ρ : ℝ} (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ) :
    NormGap (transferOp₀ π μ hinv) (c * ρ + (1 - c)) := by
  have hA : NormGap (ContinuousLinearMap.adjoint (markovOp₀ ℝ w hΦ)) ρ :=
    normGap_adjoint_iff.2 hρ
  rcases hc1.lt_or_eq with hlt | rfl
  · obtain ⟨B, hB, hT⟩ := hπ.exists_transferOp₀_eq hΦ hinv hw0 hw1 hlt hc
    rw [hT]
    exact hA.convexComb hB hc0 hlt.le
  · rw [hπ.transferOp₀_eq_adjoint_of_one hΦ hinv hw0 hw1 fun i x => by simpa using hc i x]
    have e : (1 : ℝ) * ρ + (1 - 1) = ρ := by ring
    rw [e]
    exact hA

/-- **(5) powers**: `PowContraction P_w m θ ⇒ PowContraction T_α m (1 − cᵐ(1 − θ))`. -/
theorem IsEGFPolicy.powContraction_transferOp₀_of_powContraction
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : ∀ i x, c * w i ≤ α i x) {m : ℕ} {θ : ℝ} (hθ : PowContraction (markovOp₀ ℝ w hΦ) m θ) :
    PowContraction (transferOp₀ π μ hinv) m (1 - c ^ m * (1 - θ)) := by
  have hA : PowContraction (ContinuousLinearMap.adjoint (markovOp₀ ℝ w hΦ)) m θ :=
    powContraction_adjoint_iff.2 hθ
  have hA1 : ‖ContinuousLinearMap.adjoint (markovOp₀ ℝ w hΦ)‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact norm_markovOp₀_le_one hΦ hw0 hw1
  rcases hc1.lt_or_eq with hlt | rfl
  · obtain ⟨B, hB, hT⟩ := hπ.exists_transferOp₀_eq hΦ hinv hw0 hw1 hlt hc
    rw [hT]
    exact hA.convexComb hA1 hB hc0 hlt.le
  · rw [hπ.transferOp₀_eq_adjoint_of_one hΦ hinv hw0 hw1 fun i x => by simpa using hc i x]
    have e : 1 - (1 : ℝ) ^ m * (1 - θ) = θ := by ring
    rw [e]
    exact hA

/-- **(5) Gelfand radius**: `SpectralRadiusLt P_w 1 ⇒ SpectralRadiusLt T_α 1` for `c > 0` (the
notion of C-79; `spectralRadiusLt_one_iff`). -/
theorem IsEGFPolicy.spectralRadiusLt_transferOp₀_of_spectralRadiusLt
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : ∀ i x, c * w i ≤ α i x) (h : SpectralRadiusLt (markovOp₀ ℝ w hΦ) 1) :
    SpectralRadiusLt (transferOp₀ π μ hinv) 1 := by
  obtain ⟨m, θ, hm, hθ1, hθ⟩ := spectralRadiusLt_one_iff.1 h
  have hT := hπ.powContraction_transferOp₀_of_powContraction hΦ hinv hw0 hw1 hc0.le hc1 hc hθ
  have hr : 1 - c ^ m * (1 - θ) < 1 := by
    have : 0 < c ^ m * (1 - θ) := mul_pos (pow_pos hc0 m) (by linarith)
    linarith
  exact spectralRadiusLt_one_iff.2 ⟨m, _, hm, hr, hT⟩

/-- **(5) one-sided, qualitative**: `HasOneSidedGap P_w ⇒ HasOneSidedGap T_α` for `c > 0`. -/
theorem IsEGFPolicy.hasOneSidedGap_transferOp₀_of_hasOneSidedGap
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : ∀ i x, c * w i ≤ α i x) (h : HasOneSidedGap (markovOp₀ ℝ w hΦ)) :
    HasOneSidedGap (transferOp₀ π μ hinv) := by
  obtain ⟨g, hg1, hg⟩ := h
  refine ⟨c * g + (1 - c), ?_,
    hπ.oneSidedGap_transferOp₀_of_oneSidedGap hΦ hinv hw0 hw1 hc0.le hc1 hc hg⟩
  have : 0 < c * (1 - g) := mul_pos hc0 (by linarith)
  linarith

/-! ## (6) The paper-facing consequences, under (5)'s hypotheses; for summable mixing `c > 0`, `m ≥ 1`, `θ < 1` -/

/-- **(6) the rate**: `γₙ ≤ (1 − cᵐ(1 − θ))^{2⌊n/m⌋}`. -/
theorem IsEGFPolicy.mixingCoeff_le_of_powContraction
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : ∀ i x, c * w i ≤ α i x) {m : ℕ} {θ : ℝ} (hθ : PowContraction (markovOp₀ ℝ w hΦ) m θ)
    (n : ℕ) : mixingCoeff π μ μ n ≤ ENNReal.ofReal ((1 - c ^ m * (1 - θ)) ^ (2 * (n / m))) := by
  have hT := hπ.powContraction_transferOp₀_of_powContraction hΦ hinv hw0 hw1 hc0 hc1 hc hθ
  have hn := hT.norm_pow_le (norm_transferOp₀_le_one hinv) n
  rw [mixingCoeff_eq_norm_transferOp₀_pow hinv n]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖transferOp₀ π μ hinv ^ n‖ ^ 2 ≤ ((1 - c ^ m * (1 - θ)) ^ (n / m)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg (transferOp₀ π μ hinv ^ n)) hn 2
    _ = (1 - c ^ m * (1 - θ)) ^ (2 * (n / m)) := (pow_mul' _ 2 (n / m)).symm

/-- **(6) `def:summably_mixing` with `λ̂ = λ`**, and exponential decay. -/
theorem IsEGFPolicy.isSummablyL2Mixing_of_constPowContraction
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : ∀ i x, c * w i ≤ α i x) {m : ℕ} {θ : ℝ} (hm : 0 < m) (hθ1 : θ < 1)
    (hθ : PowContraction (markovOp₀ ℝ w hΦ) m θ) :
    IsSummablyL2Mixing π μ ∧ HasExponentialL2Decay π μ := by
  have hT := hπ.powContraction_transferOp₀_of_powContraction hΦ hinv hw0 hw1 hc0.le hc1 hc hθ
  have hr : 1 - c ^ m * (1 - θ) < 1 := by
    have : 0 < c ^ m * (1 - θ) := mul_pos (pow_pos hc0 m) (by linarith)
    linarith
  exact isSummablyL2Mixing_of_spectralRadiusLt hinv (spectralRadiusLt_one_iff.2 ⟨m, _, hm, hr, hT⟩)

/-- **(6) the Cesàro rate under the one-sided gap alone** (`g < 1`, `c > 0`, no power contraction). -/
theorem IsEGFPolicy.integral_cesaro_transfer_sq_le_of_oneSidedGap
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : ∀ i x, c * w i ≤ α i x) {g : ℝ} (hg1 : g < 1) (hg : OneSidedGap (markovOp₀ ℝ w hΦ) g)
    {φ : X → ℝ} (hφ : MemLp φ 2 μ) (hφ0 : ∫ s, φ s ∂μ = 0) (n : ℕ) :
    ∫ s, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, transfer π μ k φ s) ^ 2 ∂μ ≤
      (2 / (n * (c * (1 - g)))) ^ 2 * ∫ s, φ s ^ 2 ∂μ := by
  have hT := hπ.oneSidedGap_transferOp₀_of_oneSidedGap hΦ hinv hw0 hw1 hc0.le hc1 hc hg
  have hγ : 0 < c * (1 - g) := mul_pos hc0 (by linarith)
  have h : ∀ φ : X → ℝ, MemLp φ 2 μ → ∫ s, φ s ∂μ = 0 →
      ∫ s, transfer π μ 1 φ s * φ s ∂μ ≤ (1 - c * (1 - g)) * ∫ s, φ s ^ 2 ∂μ := by
    refine (forall_meanZero_iff hinv (fun a b _ => a ≤ (1 - c * (1 - g)) * b)).2 fun x => ?_
    have h1 := hT x
    rw [RCLike.re_to_real] at h1
    have e : c * g + (1 - c) = 1 - c * (1 - g) := by ring
    rw [e] at h1
    exact h1
  exact integral_cesaro_transfer_sq_le hinv hγ h hφ hφ0 n

/-! ## (7) Universality, under (5)'s hypotheses, `c > 0` and `‖P_wᵐ‖ ≤ θ < 1` for some `m ≥ 1` -/

/-- **(7) universality** (Theorem B.1 through `isUniversalPolicy_of_isSummablyL2Mixing`), and
ergodicity. -/
theorem IsEGFPolicy.isUniversalPolicy_of_constPowContraction
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (hinv : μ.bind π = μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : ∀ i x, c * w i ≤ α i x) {m : ℕ} {θ : ℝ} (hm : 0 < m) (hθ1 : θ < 1)
    (hθ : PowContraction (markovOp₀ ℝ w hΦ) m θ) :
    IsUniversalPolicy μ π ∧ IsKernelErgodic π μ := by
  have hmix := (hπ.isSummablyL2Mixing_of_constPowContraction hΦ hinv hw0 hw1 hc0 hc1 hc hm hθ1
    hθ).1
  exact ⟨isUniversalPolicy_of_isSummablyL2Mixing μ π hmix,
    isKernelErgodic_of_isSummablyL2Mixing μ π hmix⟩

end Transfer

/-! ## The same through `IsLambdaPreserving` -/

section Preserving

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {μ : Measure X} [IsFiniteMeasure μ]
  {π : Kernel X X} {Φ : Fin p → X ≃ᵐ X} {α : Fin p → X → ℝ} {w : Fin p → ℝ} {c : ℝ}

/-- **(6)–(7) in the doubly stochastic form**: for `λ` finite and an EGF policy of invertible `λ`-preserving moves, `S_α = 1` a.e.,
`αᵢ ≥ c wᵢ` with `w` a probability vector, `0 < c ≤ 1`, and `‖P_wᵐ‖ ≤ θ < 1` for some `m ≥ 1`, give `λ` invariant, summable `L²`-mixing with
`λ̂ = λ`, exponential decay, ergodicity and universality. -/
theorem IsEGFPolicy.mixing_universal_of_isLambdaPreserving
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (hpres : IsLambdaPreserving μ Φ α) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hc : ∀ i x, c * w i ≤ α i x) {m : ℕ} {θ : ℝ} (hm : 0 < m) (hθ1 : θ < 1)
    (hθ : PowContraction (markovOp₀ ℝ w hΦ) m θ) :
    Kernel.Invariant π μ ∧ IsSummablyL2Mixing π μ ∧ HasExponentialL2Decay π μ ∧
      IsKernelErgodic π μ ∧ IsUniversalPolicy μ π := by
  haveI := hπ.isMarkovKernel
  have hinv : μ.bind π = μ := hπ.invariant_of_isLambdaPreserving hΦ hpres
  have h6 := hπ.isSummablyL2Mixing_of_constPowContraction hΦ hinv hw0 hw1 hc0 hc1 hc hm hθ1 hθ
  have h7 := hπ.isUniversalPolicy_of_constPowContraction hΦ hinv hw0 hw1 hc0 hc1 hc hm hθ1 hθ
  exact ⟨hinv, h6.1, h6.2, h7.2, h7.1⟩

end Preserving

/-! ## A λ-preserving family with state-dependent weights on `ZMod 3` (non-vacuity) -/

namespace LambdaPreservingZMod3

/-- The moves `x ↦ x`, `x ↦ x + 1`, `x ↦ x − 1` of `ZMod 3` (`EGF.Cycle3.shift` and its inverse). -/
def moves : Fin 3 → ZMod 3 ≃ᵐ ZMod 3 :=
  ![MeasurableEquiv.refl (ZMod 3), Cycle3.shift, Cycle3.shift.symm]

/-- `moves 0 x = x`. -/
theorem moves_zero_apply (x : ZMod 3) : moves 0 x = x := rfl

/-- `moves 1 x = x + 1`. -/
theorem moves_one_apply (x : ZMod 3) : moves 1 x = x + 1 := rfl

/-- `moves 2 x = x − 1`. -/
theorem moves_two_apply (x : ZMod 3) : moves 2 x = x - 1 := Cycle3.shift_symm_apply x

/-- `(moves 0)⁻¹ x = x`. -/
theorem moves_zero_symm (x : ZMod 3) : (moves 0).symm x = x := rfl

/-- `(moves 1)⁻¹ x = x − 1`. -/
theorem moves_one_symm (x : ZMod 3) : (moves 1).symm x = x - 1 := Cycle3.shift_symm_apply x

/-- `(moves 2)⁻¹ x = x + 1`. -/
theorem moves_two_symm (x : ZMod 3) : (moves 2).symm x = x + 1 := rfl

/-- The three moves preserve the uniform probability `λ`. -/
theorem measurePreserving_moves : ∀ i, MeasurePreserving (moves i) Cycle3.lam Cycle3.lam := by
  intro i
  fin_cases i
  · exact MeasurePreserving.id _
  · exact Cycle3.measurePreserving_shift
  · exact MeasurePreserving.symm _ Cycle3.measurePreserving_shift

/-- The weight of `x ↦ x`: `(3, 4, 5)/10` at `(0, 1, 2)`. -/
def stay (x : ZMod 3) : ℝ := if x = 0 then 3 / 10 else if x = 1 then 4 / 10 else 5 / 10

/-- The weight of `x ↦ x + 1`: `(4, 2, 3)/10`. -/
def up (x : ZMod 3) : ℝ := if x = 0 then 4 / 10 else if x = 1 then 2 / 10 else 3 / 10

/-- The weight of `x ↦ x − 1`: `(3, 4, 2)/10`. -/
def down (x : ZMod 3) : ℝ := if x = 0 then 3 / 10 else if x = 1 then 4 / 10 else 2 / 10

/-- The state-dependent weights `α = (stay, up, down)`. -/
def weights : Fin 3 → ZMod 3 → ℝ := ![stay, up, down]

/-- `stay ≥ 1/5`. -/
theorem stay_ge (x : ZMod 3) : 1 / 5 ≤ stay x := by unfold stay; split_ifs <;> norm_num

/-- `up ≥ 1/5`. -/
theorem up_ge (x : ZMod 3) : 1 / 5 ≤ up x := by unfold up; split_ifs <;> norm_num

/-- `down ≥ 1/5`. -/
theorem down_ge (x : ZMod 3) : 1 / 5 ≤ down x := by unfold down; split_ifs <;> norm_num

/-- Every weight is at least `1/5`. -/
theorem weights_ge : ∀ i x, 1 / 5 ≤ weights i x := by
  intro i x
  fin_cases i
  · exact stay_ge x
  · exact up_ge x
  · exact down_ge x

/-- The weights sum to `1` at every state. -/
theorem weights_sum (x : ZMod 3) : ∑ i, weights i x = 1 := by
  rw [Fin.sum_univ_three]
  change stay x + up x + down x = 1
  unfold stay up down
  split_ifs <;> norm_num

/-- **The weights depend on the state**: the weight of `x ↦ x` is `3/10` at `0`, `4/10` at `1`. -/
theorem weights_not_const : weights 0 0 ≠ weights 0 1 := by
  change stay 0 ≠ stay 1
  unfold stay
  simp (config := {decide := true})

/-- **The policy** `π(x) = stay(x) δ_x + up(x) δ_{x+1} + down(x) δ_{x−1}`. -/
def policy : Kernel (ZMod 3) (ZMod 3) :=
  egfKernel (fun i => ⇑(moves i)) weights (fun i => (moves i).measurable)
    fun _ => measurable_of_countable _

/-- An EGF policy (`main.tex:219`) with positive state-dependent weights. -/
theorem isEGFPolicy_policy : IsEGFPolicy policy (fun i => ⇑(moves i)) weights :=
  isEGFPolicy_egfKernel _ _ _ _ (fun i x => le_trans (by norm_num) (weights_ge i x)) weights_sum

/-- The policy is Markov. -/
instance isMarkovKernel_policy : IsMarkovKernel policy := isEGFPolicy_policy.isMarkovKernel

/-- **`S_α = 1`**: `stay(x) + up(x − 1) + down(x + 1) = 1` (the matrix of the chain is doubly
stochastic). -/
theorem isLambdaPreserving : IsLambdaPreserving Cycle3.lam moves weights := by
  refine Cycle3.ae_lam_iff.2 fun x => ?_
  rw [weightPushSum, Fin.sum_univ_three, moves_zero_symm, moves_one_symm, moves_two_symm,
    Pi.one_apply]
  change stay x + up (x - 1) + down (x + 1) = 1
  rcases Cycle3.eq_zero_or_one_or_two x with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [stay, up, down] <;> norm_num

/-- **`λ` is invariant**: `λπ = λ`. -/
theorem bind_policy : Cycle3.lam.bind policy = Cycle3.lam :=
  isEGFPolicy_policy.invariant_of_isLambdaPreserving measurePreserving_moves isLambdaPreserving

/-- The constant weights `w = (1/3, 1/3, 1/3)`. -/
def w : Fin 3 → ℝ := fun _ => 1 / 3

/-- `w ≥ 0`. -/
theorem w_nonneg : ∀ i, 0 ≤ w i := fun _ => by norm_num [w]

/-- `∑ᵢ wᵢ = 1`. -/
theorem w_sum : ∑ i, w i = 1 := by simp [w]

/-- `αᵢ ≥ c wᵢ` with `c = 3/5`: `(3/5)(1/3) = 1/5`. -/
theorem le_weights : ∀ i x, 3 / 5 * w i ≤ weights i x := fun i x => by
  have h := weights_ge i x
  simp only [w]
  linarith

/-- **The constant-weight operator vanishes on `L²₀`**: `P_w f(x) = (f(x) + f(x+1) + f(x−1))/3`
is the mean of `f`. -/
theorem markovOp₀_w : markovOp₀ ℝ w measurePreserving_moves = 0 := by
  ext1 f
  refine Subtype.ext (Lp.ext (Cycle3.ae_lam_iff.2 fun x => ?_))
  set F : Lp ℝ 2 Cycle3.lam := (f : Lp ℝ 2 Cycle3.lam) with hF
  have hmean : F 0 + F 1 + F 2 = 0 := by
    have h := mem_L2Zero_iff.1 f.2
    rw [Cycle3.integral_lam] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (inv_ne_zero (by norm_num))
    · exact h
  have h1 := Cycle3.ae_lam_iff.1 (coeFn_markovOp w measurePreserving_moves F) x
  have hz : (((0 : L2Zero ℝ Cycle3.lam) : Lp ℝ 2 Cycle3.lam) : ZMod 3 → ℝ) x = 0 :=
    Cycle3.ae_lam_iff.1 (Lp.coeFn_zero ℝ 2 Cycle3.lam) x
  rw [_root_.zero_apply, hz, coe_markovOp₀_apply, ← hF, h1]
  beta_reduce
  rw [Fin.sum_univ_three, moves_zero_apply, moves_one_apply, moves_two_apply]
  simp only [w, RCLike.ofReal_real_eq_id, id_eq]
  rcases Cycle3.eq_zero_or_one_or_two x with rfl | rfl | rfl
  · have e1 : (0 : ZMod 3) + 1 = 1 := rfl
    have e2 : (0 : ZMod 3) - 1 = 2 := by decide
    rw [e1, e2]; linear_combination (1 / 3 : ℝ) * hmean
  · have e1 : (1 : ZMod 3) + 1 = 2 := rfl
    have e2 : (1 : ZMod 3) - 1 = 0 := by decide
    rw [e1, e2]; linear_combination (1 / 3 : ℝ) * hmean
  · have e1 : (2 : ZMod 3) + 1 = 0 := rfl
    have e2 : (2 : ZMod 3) - 1 = 1 := by decide
    rw [e1, e2]; linear_combination (1 / 3 : ℝ) * hmean

/-- `ρ_w = 0`. -/
theorem normGap_markovOp₀ : NormGap (markovOp₀ ℝ w measurePreserving_moves) 0 := by
  rw [NormGap, markovOp₀_w]
  exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => by simp

/-- **(5) on the instance**: the transfer of the state-dependent policy has `‖T_α‖ ≤ 2/5` on
`L²₀(λ)` (`c = 3/5`, `ρ_w = 0`). -/
theorem normGap_transferOp₀ : NormGap (transferOp₀ policy Cycle3.lam bind_policy) (2 / 5) := by
  have h := isEGFPolicy_policy.normGap_transferOp₀_of_normGap measurePreserving_moves bind_policy
    w_nonneg w_sum (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num) le_weights normGap_markovOp₀
  have e : (3 / 5 : ℝ) * 0 + (1 - 3 / 5) = 2 / 5 := by norm_num
  rwa [e] at h

/-- **(1) on the instance**: `π(x) = (3/5) π_w(x) + (2/5) π_β(x)`, `β = (α − 1/5)/(2/5)`. -/
theorem policy_apply_eq (x : ZMod 3) :
    policy x = ENNReal.ofReal (3 / 5) • egfKernelConst w measurePreserving_moves x
      + ENNReal.ofReal (1 - 3 / 5) • egfKernel (fun i => ⇑(moves i))
        (residualWeights weights w (3 / 5))
        isEGFPolicy_policy.measurable_map
        (measurable_residualWeights isEGFPolicy_policy.measurable_weight w (3 / 5)) x :=
  isEGFPolicy_policy.apply_eq_egfKernelConst_add_residual measurePreserving_moves w_nonneg
    (by norm_num) (by norm_num) le_weights x

/-- **(3) on the instance**: `T_α = (3/5) T_w + (2/5) T_β` on `L²₀(λ)`. -/
theorem transferOp₀_policy_eq :
    haveI := isMarkovKernel_egfKernelConst measurePreserving_moves w_nonneg w_sum
    haveI := (isEGFPolicy_policy.isEGFPolicy_residual w_sum (by norm_num : (3 / 5 : ℝ) < 1)
      le_weights).isMarkovKernel
    transferOp₀ policy Cycle3.lam bind_policy =
      (3 / 5 : ℝ) • transferOp₀ (egfKernelConst w measurePreserving_moves) Cycle3.lam
          (bind_egfKernelConst measurePreserving_moves w_nonneg w_sum)
        + (1 - 3 / 5 : ℝ) • transferOp₀ (egfKernel (fun i => ⇑(moves i))
            (residualWeights weights w (3 / 5)) isEGFPolicy_policy.measurable_map
            (measurable_residualWeights isEGFPolicy_policy.measurable_weight w (3 / 5))) Cycle3.lam
            (isEGFPolicy_policy.bind_residual_eq measurePreserving_moves w_sum
              (by norm_num : (3 / 5 : ℝ) < 1) le_weights bind_policy) :=
  isEGFPolicy_policy.transferOp₀_eq_add_residual measurePreserving_moves bind_policy w_nonneg
    w_sum (by norm_num) le_weights

/-- **`c = 1` on the instance** (`α = w`): the constant-weight policy's transfer is `P_w* = 0`. -/
theorem transferOp₀_const :
    haveI := isMarkovKernel_egfKernelConst measurePreserving_moves w_nonneg w_sum
    transferOp₀ (egfKernelConst w measurePreserving_moves) Cycle3.lam
        (bind_egfKernelConst measurePreserving_moves w_nonneg w_sum) =
      ContinuousLinearMap.adjoint (markovOp₀ ℝ w measurePreserving_moves) :=
  haveI := isMarkovKernel_egfKernelConst measurePreserving_moves w_nonneg w_sum
  (isEGFPolicy_egfKernelConst measurePreserving_moves w_nonneg w_sum).transferOp₀_eq_adjoint_of_one
    measurePreserving_moves _ w_nonneg w_sum fun _ _ => le_rfl

/-- **(5) one-sided on the instance**: `⟨T_α φ, φ⟩ ≤ (2/5)‖φ‖²` on `L²₀(λ)`. -/
theorem oneSidedGap_transferOp₀ :
    OneSidedGap (transferOp₀ policy Cycle3.lam bind_policy) (2 / 5) := by
  have h := isEGFPolicy_policy.oneSidedGap_transferOp₀_of_oneSidedGap measurePreserving_moves
    bind_policy w_nonneg w_sum (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num) le_weights
    normGap_markovOp₀.oneSidedGap
  have e : (3 / 5 : ℝ) * 0 + (1 - 3 / 5) = 2 / 5 := by norm_num
  rwa [e] at h

/-- **(5) Gelfand radius on the instance**. -/
theorem spectralRadiusLt_transferOp₀ :
    SpectralRadiusLt (transferOp₀ policy Cycle3.lam bind_policy) 1 :=
  isEGFPolicy_policy.spectralRadiusLt_transferOp₀_of_spectralRadiusLt measurePreserving_moves
    bind_policy w_nonneg w_sum (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num) le_weights
    (spectralRadiusLt_one_iff.2 ⟨1, 0, one_pos, by norm_num, normGap_markovOp₀.powContraction_one⟩)

/-- **(6) the Cesàro rate on the instance**: `∫ ((1/n)∑_{k<n} φπᵏ)² dλ ≤ (10/(3n))² ∫ φ² dλ`. -/
theorem integral_cesaro_le {φ : ZMod 3 → ℝ} (hφ0 : ∫ s, φ s ∂Cycle3.lam = 0) (n : ℕ) :
    ∫ s, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, transfer policy Cycle3.lam k φ s) ^ 2 ∂Cycle3.lam ≤
      (2 / (n * (3 / 5 * (1 - 0)))) ^ 2 * ∫ s, φ s ^ 2 ∂Cycle3.lam :=
  isEGFPolicy_policy.integral_cesaro_transfer_sq_le_of_oneSidedGap measurePreserving_moves
    bind_policy w_nonneg w_sum (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num) le_weights
    (by norm_num : (0 : ℝ) < 1) normGap_markovOp₀.oneSidedGap MemLp.of_discrete hφ0 n

/-- **(6) on the instance**: `γₙ ≤ (2/5)^{2n}`. -/
theorem mixingCoeff_le (n : ℕ) :
    mixingCoeff policy Cycle3.lam Cycle3.lam n ≤ ENNReal.ofReal ((2 / 5) ^ (2 * n)) := by
  have h := isEGFPolicy_policy.mixingCoeff_le_of_powContraction measurePreserving_moves
    bind_policy w_nonneg w_sum (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num) le_weights
    normGap_markovOp₀.powContraction_one n
  have e : (1 - (3 / 5 : ℝ) ^ 1 * (1 - 0)) = 2 / 5 := by norm_num
  rwa [e, Nat.div_one] at h

/-- **(6) on the instance**: summably `L²`-mixing with `λ̂ = λ`, exponential decay. -/
theorem isSummablyL2Mixing_policy :
    IsSummablyL2Mixing policy Cycle3.lam ∧ HasExponentialL2Decay policy Cycle3.lam :=
  isEGFPolicy_policy.isSummablyL2Mixing_of_constPowContraction measurePreserving_moves bind_policy
    w_nonneg w_sum (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num) le_weights one_pos
    (by norm_num : (0 : ℝ) < 1) normGap_markovOp₀.powContraction_one

/-- **(7) on the instance**: universal and ergodic. -/
theorem isUniversalPolicy_policy :
    IsUniversalPolicy Cycle3.lam policy ∧ IsKernelErgodic policy Cycle3.lam :=
  isEGFPolicy_policy.isUniversalPolicy_of_constPowContraction measurePreserving_moves bind_policy
    w_nonneg w_sum (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num) le_weights one_pos
    (by norm_num : (0 : ℝ) < 1) normGap_markovOp₀.powContraction_one

/-- **(6)–(7) in the doubly stochastic form on the instance**: from `S_α = 1` alone (no `hinv`). -/
theorem mixing_universal :
    Kernel.Invariant policy Cycle3.lam ∧ IsSummablyL2Mixing policy Cycle3.lam ∧
      HasExponentialL2Decay policy Cycle3.lam ∧ IsKernelErgodic policy Cycle3.lam ∧
      IsUniversalPolicy Cycle3.lam policy :=
  isEGFPolicy_policy.mixing_universal_of_isLambdaPreserving measurePreserving_moves
    isLambdaPreserving w_nonneg w_sum (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num) le_weights
    one_pos (by norm_num : (0 : ℝ) < 1) normGap_markovOp₀.powContraction_one

/-- **The non-vacuity witness, bundled**: on `ZMod 3` with the moves `x ↦ x, x ± 1` and the
state-dependent weights `(stay, up, down)`, every hypothesis of the transfers holds with
`w = (1/3, 1/3, 1/3)`, `c = 3/5`, `ρ_w = 0`, and the conclusions follow. -/
theorem witness :
    IsEGFPolicy policy (fun i => ⇑(moves i)) weights ∧ weights 0 0 ≠ weights 0 1 ∧
      IsLambdaPreserving Cycle3.lam moves weights ∧ Cycle3.lam.bind policy = Cycle3.lam ∧
      (∀ i x, 3 / 5 * w i ≤ weights i x) ∧ NormGap (markovOp₀ ℝ w measurePreserving_moves) 0 ∧
      NormGap (transferOp₀ policy Cycle3.lam bind_policy) (2 / 5) ∧
      IsSummablyL2Mixing policy Cycle3.lam ∧ HasExponentialL2Decay policy Cycle3.lam ∧
      IsUniversalPolicy Cycle3.lam policy ∧ IsKernelErgodic policy Cycle3.lam :=
  ⟨isEGFPolicy_policy, weights_not_const, isLambdaPreserving, bind_policy, le_weights,
    normGap_markovOp₀, normGap_transferOp₀, isSummablyL2Mixing_policy.1,
    isSummablyL2Mixing_policy.2, isUniversalPolicy_policy.1, isUniversalPolicy_policy.2⟩

end LambdaPreservingZMod3

end

end EGF
