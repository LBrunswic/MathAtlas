import EGF.Quant.UniformCost
import EGF.Quant.ExactSteering
import EGF.Alpha.TorusSink

/-!
# Uniform weights need `log(1/ε)`, with the factor `M`

For the uniform weights on the minimal four moves of `𝕋²` **at zero translations**, from
`F_init = λ`, to the uniform law on a centred square of density `M ≥ 9.06`: the least `𝔼τ` within
`ε` tends to infinity like `log(1/ε)` as `ε → 0`, so no flow with this policy samples this target
exactly in finite mean time, while state-dependent weights on the same moves do in `≤ 16.34` steps
at `M = 10`.

`theo:sampling_theorem` — `main.tex:179` (`𝔼(τ)` at `main.tex:187`)

Target `T-egf-quant-uniform-log` (`papers/egf/programme/roadmap.toml`). The mark is not set: see
SCOPE.

> If the flow-matching constraint $\Finit + \Foutstar\ForwardPolicyStar = \Fterm + \Foutstar$
> is satisfied then $\Finit(\Statespace)=\Fterm(\Statespace)$ and:
> $\mathbb E(\tau)\leq \frac{\Foutstar(\Statespace)}{\Finit(\Statespace)}+1,\quad
> \underline s_\tau \sim \Fterm.$ (`main.tex:180–188`)

Notation: `g = 1807/94400`, a certified lower bound of the gap at uniform weights; `L₀` the transfer
on `L²₀(λ)`;
`squareTarget M = λ(· | torusSquare M)`; `leastTime π λ ν ε` the infimum of `𝔼τ` over every outflow
and stopping density with policy `π` and `TV(s_τ, ν) ≤ ε`, `TV = ½‖·‖`; the **lazy walk** of
parameter `η`: weight `(1 − η)/2` on each of `S^{±1}`, `η/2` on each of `T^{±1}` (`shearKernel η`),
uniform at `η = 1/2`.

## What is proved (no `sorry`)

| planned | here |
|---|---|
| (1) dual bound | `GenerativeFlow.lintegral_sampledState_le` (Dynkin: `πf ≤ f + C`, `0 ≤ f ≤ W < ∞`), `lintegral_min_resolventFun_le` (the clipping step), `GenerativeFlow.dual_bound`: any Markov `π` with `λπ = λ`, no symmetry, no gap |
| (1)+(2), any policy with a gap | **`GenerativeFlow.dual_bound_of_gap`**: `λπ = λ`, `‖L₀‖ ≤ 1 − g`, `ν ≤ Kλ`, any test density `≤ D`; no symmetry |
| (2) the square | `squareStep_shearKernel`, `occupation_square_ge`, `square_dual_bound`: started in the square `2ᵏ` times smaller, the walk (it is symmetric) spends at least `4(k + 1) − 8·2ᵏ(7/8)ᴺ` of its first `N` steps in the square on average (planned `k + 1`; here, at each point of a square, one of `T^{±1}` stays in it) |
| (3) `≥ c(M − 37) log(1/ε) − C(M)` | **`square_lintegral_stopTime_ge_log`**: `𝔼τ ≥ (M − 9.06)(2 log(1/ε) − 4 log M − 17) − 48 log M − 159`, `M ≥ 1`, `0 < ε ≤ 1`; to compute with: `square_lintegral_stopTime_ge_scales` |
| (3) `𝔼τ → ∞`; no exact flow | **`square_uniform_leastTime`**, `M ≥ 9.06`: `leastTime → ∞`; `= Θ(log(1/ε))`; every flow with this policy and `s_τ ∼ λ(· \| square)` has `𝔼τ = ∞`; eventual slopes in `log(1/ε)`: any number below `(4M − log 2/g)/(2 log 2)`, any number above `(M − 1)/(2g)` |
| `M log(1/ε)` on both sides | **`square_uniform_two_sided`**: `M log(1/ε)/20 ≤ leastTime ≤ 33 M log(1/ε)` when `M ≥ 10`, `ε ≤ M⁻¹⁰⁰`, or `M ≥ 20`, `ε ≤ M⁻¹²` |
| optional: the lazy walk | `shearKernel_lintegral_stopTime_ge`, **`leastTime_shearKernel_two_sided`**, `0 < η ≤ 1/2`: the same with the factor `1/(2η)`, uniformly in `η`; its gap is in `[2ηg, 2η]` (`normGap_shearKernel`, `gap_shearKernel_le`), so the order is `M log(1/ε)/gap` in the range stated |
| (4) the table | **`square_table`** |

Minimal four moves, zero translations, `F_init = λ`, target `λ(· | square)`:

| `M` | `ε` | uniform weights, every flow: `𝔼τ ≥` | uniform, one flow: `𝔼τ ≤` | state-dependent weights, one flow: `𝔼τ ≤` |
|---|---|---|---|---|
| `10` | `1/100` | 33.129 (graduated) | 2229.51 (graduated) | 16.34, exact (graduated) |
| `10` | `10⁻¹⁰⁰` | **290** | — | 16.34, exact |
| `10` | `0` | **`∞`** (no flow with `𝔼τ < ∞` is exact) | — | 16.34, exact |
| `100` | `10⁻¹⁰` | **2184** (`square_hundred_two_sided`) | 73186 | — |

## Hypothesis checklist

| paper / roadmap | here |
|---|---|
| `F_init`, `F_term` finite, flow matching (`:180–184`) | lower bounds: flow matching dropped, `F_init = λ` a probability, `F_term` any measure |
| (1) `P` symmetric | weakened: `λπ = λ`, `π` Markov |
| (2), (3) uniform weights, zero translations, `F_init = λ`, the square | ⚠ named; zero translations are used: the moves must act linearly at the centre of the squares |
| (3) `M ≥ 37` | weakened: `M ≥ 9.06`; in fact `log 2/g < 4M`, i.e. `M > 9.0527…` (`shearKernel_exact_eq_top`) |

## SCOPE (disclosed)

`theo:sampling_theorem` is not marked: it is certified in `EGF/Sampling.lean`, and nothing here is
printed in the paper. No printed statement is contradicted; no corrections entry.
The lower bounds concern the fixed policies `shearKernel η` at zero translations and one explicit
target; nothing is claimed at other translations, for other `λ`-preserving weights, for other
targets, or for `1 < M ≤ 9.05`, where the method gives nothing (its threshold compares the time
spent in the square with the `L²` mixing time, and is not claimed to be sharp). The statements on
exact sampling (law of `s_τ` equal to the target) say that no flow with this policy and `𝔼τ < ∞`
does it; they do not say that one with `𝔼τ = ∞` exists. By hand, not in Lean, none does
(`campaign/T-egf-quant-uniform-log/AUDIT-1.json`, `checks.exact_sampling`). At `M` close to the
threshold the bound is useful only for very small `ε`: at `M = 10` (numerically, not proved) the
form `square_lintegral_stopTime_ge_scales` exceeds the graduated `33.129` only for `ε` about `10⁻⁵⁷`
and below, and `square_dual_bound`, with `N`, `k`, `a` optimized, for `ε` about `10⁻³⁰` and below;
at `ε = 1/100` the graduated bound is the one in the table. The two
eventual slopes are a factor `(M − 1)(2 log 2)/(2g(4M − log 2/g))` apart, `≈ 9.05` as `M → ∞`; the
limit of `leastTime/log(1/ε)` is not determined. The two-sided
order in `(M, ε)` is proved only in
the two ranges stated, and is false without any restriction (`ε = 1`). The dependence on the gap is
shown along the family `η → 0` only, not for every policy with a gap. The state-dependent flow is
the one of `EGF/Quant/ExactSteering.lean`. Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-uniform-log` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

noncomputable section

/-! ## (1) The dual bound -/

section Dynkin

variable {S : Type*} [MeasurableSpace S]

/-- **Dynkin's inequality for the sampler**: `f` measurable, `0 ≤ f ≤ W < ∞`, `πf ≤ f + C`
everywhere, `F_init ≠ 0` finite, any outflow, any stopping density, `𝔼τ < ∞`:
`𝔼f(s_τ) + C ≤ ∫ f d(F_init/F_init(𝒮)) + C 𝔼τ`. -/
theorem GenerativeFlow.lintegral_sampledState_le (F : GenerativeFlow S) {Finit : Measure S}
    (Fterm : Measure S) [IsFiniteMeasure Finit] (hinit : Finit ≠ 0) {f : S → ℝ≥0∞}
    (hf : Measurable f) {W C : ℝ≥0∞} (hW : W ≠ ∞) (hfW : ∀ x, f x ≤ W)
    (hC : ∀ x, ∫⁻ y, f y ∂(F.policy x) ≤ f x + C)
    (hE : ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) ≠ ∞) :
    ∫⁻ x, f x ∂((F.pathLaw Finit Fterm).map sampledState) + C
      ≤ ∫⁻ x, f x ∂(normalize Finit)
        + C * ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) := by
  rw [F.lintegral_stopTime Finit Fterm hinit] at hE ⊢
  rw [(F.pathLaw_sampledState Finit Fterm hinit hE).2]
  rw [GenerativeFlow.expectedTau_eq_occupation] at hE ⊢
  have hu := F.occupation_univ Fterm (normalize Finit)
  rw [normalize_univ _ hinit] at hu
  set Q := F.occupation Fterm (normalize Finit) with hQ
  have hcm := F.measurable_cont Fterm
  have hsm := F.measurable_stop Fterm
  have hrec : ∫⁻ x, f x ∂Q = ∫⁻ x, f x ∂(normalize Finit)
      + ∫⁻ x, F.cont Fterm x * ∫⁻ y, f y ∂(F.policy x) ∂Q := by
    rw [hQ, GenerativeFlow.occupation, lintegral_sum_measure, lintegral_sum_measure,
      tsum_eq_zero_add' ENNReal.summable]
    congr 1
    exact tsum_congr fun n => by rw [F.lintegral_step Fterm hf, ← F.occ_succ]
  have hle : ∫⁻ x, F.cont Fterm x * ∫⁻ y, f y ∂(F.policy x) ∂Q
      ≤ ∫⁻ x, F.cont Fterm x * f x ∂Q + C * ∫⁻ x, F.cont Fterm x ∂Q := by
    rw [← lintegral_const_mul _ hcm, ← lintegral_add_left (hcm.mul hf)]
    refine lintegral_mono fun x => ?_
    calc _ ≤ F.cont Fterm x * (f x + C) := by gcongr; exact hC x
      _ = _ := by ring
  have hsplit : ∫⁻ x, f x ∂Q
      = ∫⁻ x, F.cont Fterm x * f x ∂Q + ∫⁻ x, F.stop Fterm x * f x ∂Q := by
    rw [← lintegral_add_left (hcm.mul hf)]
    refine lintegral_congr fun x => ?_
    rw [← add_mul, F.cont_add_stop, one_mul]
  have hfin : ∫⁻ x, F.cont Fterm x * f x ∂Q ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hW hE) ?_
    calc _ ≤ ∫⁻ _, W ∂Q := lintegral_mono fun x => by
          calc _ ≤ 1 * W := by gcongr; exacts [F.cont_le_one Fterm x, hfW x]
            _ = W := one_mul _
      _ = _ := by simp
  have hlaw : ∫⁻ x, f x ∂(F.sampleLaw Finit Fterm) = ∫⁻ x, F.stop Fterm x * f x ∂Q := by
    rw [GenerativeFlow.sampleLaw, GenerativeFlow.termLaw,
      lintegral_withDensity_eq_lintegral_mul _ hsm hf]
    rfl
  rw [hlaw]
  have h1 : ∫⁻ x, F.stop Fterm x * f x ∂Q
      ≤ ∫⁻ x, f x ∂(normalize Finit) + C * ∫⁻ x, F.cont Fterm x ∂Q := by
    refine (ENNReal.add_le_add_iff_left hfin).1 ?_
    rw [← hsplit, hrec]
    calc _ ≤ ∫⁻ x, f x ∂(normalize Finit)
          + (∫⁻ x, F.cont Fterm x * f x ∂Q + C * ∫⁻ x, F.cont Fterm x ∂Q) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∫⁻ x, f x ∂(normalize Finit) + C * ∫⁻ x, F.cont Fterm x ∂Q + C := by gcongr
    _ = _ := by rw [hu]; ring

/-- `∫ f dν ≤ ∫ f dμ + W TV(μ, ν)` for `0 ≤ f ≤ W`, two probabilities. -/
theorem lintegral_le_add_tvDist {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : S → ℝ≥0∞} {W : ℝ≥0∞} (hfW : ∀ x, f x ≤ W) :
    ∫⁻ x, f x ∂ν ≤ ∫⁻ x, f x ∂μ + W * tvDist μ ν := by
  rw [tvDist_comm, tvDist_eq_sub_univ (by simp)]
  calc ∫⁻ x, f x ∂ν ≤ ∫⁻ x, f x ∂((ν - μ) + μ) :=
        lintegral_mono' (Measure.sub_le_iff_le_add.mp le_rfl) le_rfl
    _ = ∫⁻ x, f x ∂(ν - μ) + ∫⁻ x, f x ∂μ := lintegral_add_measure _ _ _
    _ ≤ ∫⁻ _, W ∂(ν - μ) + ∫⁻ x, f x ∂μ := by gcongr; exact hfW _
    _ = _ := by rw [lintegral_const, add_comm]

end Dynkin

section Resolvent

variable {S : Type*} [MeasurableSpace S]

/-- The iterates of the kernel on functions: `πⁿf`. -/
def kernelIter (π : Kernel S S) (f : S → ℝ≥0∞) : ℕ → S → ℝ≥0∞
  | 0 => f
  | n + 1 => fun x => ∫⁻ y, kernelIter π f n y ∂(π x)

theorem measurable_kernelIter (π : Kernel S S) {f : S → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable (kernelIter π f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact Measurable.lintegral_kernel ih

theorem kernelIter_le (π : Kernel S S) [IsMarkovKernel π] {f : S → ℝ≥0∞} {D : ℝ≥0∞}
    (hf : ∀ x, f x ≤ D) (n : ℕ) (x : S) : kernelIter π f n x ≤ D := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    calc _ ≤ ∫⁻ _, D ∂(π x) := lintegral_mono fun y => ih y
      _ = D := by simp

theorem lintegral_kernelIter (π : Kernel S S) {f : S → ℝ≥0∞} (hf : Measurable f) (n : ℕ)
    (μ : Measure S) : ∫⁻ x, kernelIter π f n x ∂μ = ∫⁻ x, f x ∂(pushIter π n μ) := by
  induction n generalizing μ with
  | zero => rfl
  | succ n ih =>
    have e : pushIter π (n + 1) μ = pushIter π n (μ.bind π) := Function.iterate_succ_apply _ n μ
    rw [e, ← ih, Measure.lintegral_bind π.aemeasurable (measurable_kernelIter π hf n).aemeasurable]
    rfl

/-- The resolvent `w = ∑_t bᵗ πᵗf`. -/
def resolventFun (π : Kernel S S) (b : ℝ≥0∞) (f : S → ℝ≥0∞) (x : S) : ℝ≥0∞ :=
  ∑' t, b ^ t * kernelIter π f t x

theorem measurable_resolventFun (π : Kernel S S) (b : ℝ≥0∞) {f : S → ℝ≥0∞} (hf : Measurable f) :
    Measurable (resolventFun π b f) :=
  Measurable.tsum fun t => (measurable_kernelIter π hf t).const_mul _

/-- `w = f + b πw`. -/
theorem resolventFun_eq (π : Kernel S S) (b : ℝ≥0∞) {f : S → ℝ≥0∞} (hf : Measurable f) (x : S) :
    resolventFun π b f x = f x + b * ∫⁻ y, resolventFun π b f y ∂(π x) := by
  have hm := measurable_kernelIter π hf
  simp only [resolventFun]
  rw [tsum_eq_zero_add' ENNReal.summable,
    lintegral_tsum fun t => ((hm t).const_mul _).aemeasurable, ← ENNReal.tsum_mul_left]
  congr 1
  · simp [kernelIter]
  · refine tsum_congr fun t => ?_
    rw [lintegral_const_mul _ (hm t), pow_succ', mul_assoc]
    rfl

/-- **The clipping step**: `π(w ∧ W) ≤ w ∧ W + (1 − b)W` everywhere, `π` Markov, `b ≤ 1`. -/
theorem lintegral_min_resolventFun_le (π : Kernel S S) [IsMarkovKernel π] {b : ℝ≥0∞} (hb : b ≤ 1)
    {f : S → ℝ≥0∞} (hf : Measurable f) (W : ℝ≥0∞) (x : S) :
    ∫⁻ y, min (resolventFun π b f y) W ∂(π x)
      ≤ min (resolventFun π b f x) W + (1 - b) * W := by
  have h1 : ∫⁻ y, min (resolventFun π b f y) W ∂(π x) ≤ W :=
    (lintegral_mono fun y => min_le_right _ _).trans (by simp)
  rcases le_total W (resolventFun π b f x) with h | h
  · rw [min_eq_right h]; exact h1.trans le_self_add
  · rw [min_eq_left h, resolventFun_eq π b hf x]
    calc _ = (b + (1 - b)) * ∫⁻ y, min (resolventFun π b f y) W ∂(π x) := by
          rw [add_tsub_cancel_of_le hb, one_mul]
      _ = b * ∫⁻ y, min (resolventFun π b f y) W ∂(π x)
          + (1 - b) * ∫⁻ y, min (resolventFun π b f y) W ∂(π x) := add_mul _ _ _
      _ ≤ b * ∫⁻ y, resolventFun π b f y ∂(π x) + (1 - b) * W := by
          gcongr; exact min_le_left _ _
      _ ≤ _ := by gcongr; exact le_add_self

/-- `∫ w dλ = (1 − b)⁻¹` when `λπ = λ` and `∫ f dλ = 1`. -/
theorem lintegral_resolventFun {π : Kernel S S} {lam : Measure S} (hinv : lam.bind π = lam)
    (b : ℝ≥0∞) {f : S → ℝ≥0∞} (hf : Measurable f) (h1 : ∫⁻ x, f x ∂lam = 1) :
    ∫⁻ x, resolventFun π b f x ∂lam = (1 - b)⁻¹ := by
  simp only [resolventFun]
  rw [lintegral_tsum fun t => ((measurable_kernelIter π hf t).const_mul _).aemeasurable,
    ← ENNReal.tsum_geometric]
  refine tsum_congr fun t => ?_
  rw [lintegral_const_mul _ (measurable_kernelIter π hf t), lintegral_kernelIter π hf,
    pushIter_of_bind_eq π hinv, h1, mul_one]

/-- **(1) The dual bound**: `λ` a probability, `λπ = λ`, `F_init = λ`, any outflow, any stopping
density with `𝔼τ < ∞` and `TV(s_τ, ν) ≤ ε`; `f ≥ 0` with `∫ f dλ = 1`, `b ≤ 1`, `W < ∞`,
`w = ∑_t bᵗπᵗf`: `∫ (w ∧ W) dν + (1 − b)W ≤ (1 − b)⁻¹ + Wε + (1 − b)W 𝔼τ`. -/
theorem GenerativeFlow.dual_bound (F : GenerativeFlow S) {lam : Measure S}
    [IsProbabilityMeasure lam] (Fterm : Measure S) (hinv : lam.bind F.policy = lam)
    {ν : Measure S} [IsProbabilityMeasure ν]
    {ε b W : ℝ≥0∞} (hTV : tvDist ((F.pathLaw lam Fterm).map sampledState) ν ≤ ε) (hb : b ≤ 1)
    (hW : W ≠ ∞) {f : S → ℝ≥0∞} (hf : Measurable f) (h1 : ∫⁻ x, f x ∂lam = 1)
    (hE : ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw lam Fterm) ≠ ∞) :
    ∫⁻ x, min (resolventFun F.policy b f x) W ∂ν + (1 - b) * W
      ≤ (1 - b)⁻¹ + W * ε
        + (1 - b) * W * ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw lam Fterm) := by
  have h0 : lam ≠ 0 := IsProbabilityMeasure.ne_zero _
  haveI := F.isProbabilityMeasure_pathLaw lam Fterm h0
  haveI := Measure.isProbabilityMeasure_map (μ := F.pathLaw lam Fterm)
    measurable_sampledState.aemeasurable
  have hm := measurable_resolventFun F.policy b hf
  have hD := F.lintegral_sampledState_le Fterm h0 (hm.min measurable_const) hW
    (fun x => min_le_right _ W) (lintegral_min_resolventFun_le F.policy hb hf W) hE
  rw [normalize_eq_self] at hD
  have hT := lintegral_le_add_tvDist (μ := (F.pathLaw lam Fterm).map sampledState) (ν := ν)
    (f := fun x => min (resolventFun F.policy b f x) W) (fun x => min_le_right _ W)
  calc _ ≤ (∫⁻ x, min (resolventFun F.policy b f x) W ∂((F.pathLaw lam Fterm).map sampledState)
          + W * ε) + (1 - b) * W := by gcongr; exact hT.trans (by gcongr)
    _ = (∫⁻ x, min (resolventFun F.policy b f x) W ∂((F.pathLaw lam Fterm).map sampledState)
          + (1 - b) * W) + W * ε := by ring
    _ ≤ (∫⁻ x, min (resolventFun F.policy b f x) W ∂lam
          + (1 - b) * W * ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw lam Fterm)) + W * ε := by gcongr
    _ ≤ ((1 - b)⁻¹
          + (1 - b) * W * ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw lam Fterm)) + W * ε := by
        gcongr
        rw [← lintegral_resolventFun hinv b hf h1]
        exact lintegral_mono fun x => min_le_left _ _
    _ = _ := by ring

end Resolvent

/-! ## (2) The head and the tail of the resolvent -/

section Correlation

/-- `‖Tⁿ‖ ≤ ‖T‖ⁿ`. -/
theorem opNorm_pow_le_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E)
    (n : ℕ) : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)

variable {X : Type*} [MeasurableSpace X] {π : Kernel X X} [IsMarkovKernel π] {lam : Measure X}
  [IsProbabilityMeasure lam]

/-- For `μ ≤ Kλ`, `μ(𝒮) ≤ 1`, the centred density `f_μ − μ(𝒮)` is in `L²₀(λ)`, of norm `≤ √K`. -/
theorem exists_centred_density {μ : Measure X} {K : ℝ≥0} (hμ : μ ≤ (K : ℝ≥0∞) • lam)
    (h1 : μ Set.univ ≤ 1) :
    ∃ x : L2Zero ℝ lam, (x : X → ℝ) =ᵐ[lam] densityDiff lam μ (μ Set.univ • lam) ∧
      (x : X → ℝ) =ᵐ[lam] (fun s => (μ.rnDeriv lam s).toReal - (μ Set.univ).toReal) ∧
      ‖x‖ ≤ Real.sqrt K := by
  haveI : IsFiniteMeasure μ := ⟨h1.trans_lt ENNReal.one_lt_top⟩
  have hac : μ ≪ lam := Measure.absolutelyContinuous_of_le_smul hμ
  haveI : IsFiniteMeasure (μ Set.univ • lam) := Measure.smul_finite _ (measure_ne_top _ _)
  set m : ℝ := (μ Set.univ).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hm1 : m ≤ 1 := ENNReal.toReal_le_of_le_ofReal one_pos.le (by simpa using h1)
  have hae : densityDiff lam μ (μ Set.univ • lam)
      =ᵐ[lam] fun s => (μ.rnDeriv lam s).toReal - m := by
    filter_upwards [Measure.rnDeriv_smul_left_of_ne_top lam lam (measure_ne_top μ Set.univ),
      Measure.rnDeriv_self lam] with s hs1 hs2
    simp [densityDiff, hs1, hs2, hm]
  have hfK := ae_toReal_rnDeriv_le (K := K) hμ
  have hfi : Integrable (fun s => (μ.rnDeriv lam s).toReal) lam := Measure.integrable_toReal_rnDeriv
  have hfint : ∫ s, (μ.rnDeriv lam s).toReal ∂lam = m := by
    rw [Measure.integral_toReal_rnDeriv hac]; rfl
  have hmeas : Measurable (densityDiff lam μ (μ Set.univ • lam)) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
      (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hL2 : MemLp (densityDiff lam μ (μ Set.univ • lam)) 2 lam := by
    refine MemLp.of_bound hmeas.aestronglyMeasurable (K + 1) ?_
    filter_upwards [hae, hfK] with s hs hs'
    have h0 := ENNReal.toReal_nonneg (a := μ.rnDeriv lam s)
    have hK0 := K.coe_nonneg
    rw [hs, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hmass : μ Set.univ = (μ Set.univ • lam) Set.univ := by simp
  have hac' : μ Set.univ • lam ≪ lam := Measure.smul_absolutelyContinuous
  refine ⟨densityDiffL2 hac hac' hmass hL2, coeFn_densityDiffL2 _ _ _ _,
    (coeFn_densityDiffL2 _ _ _ _).trans hae, ?_⟩
  have hsq : ∫ s, densityDiff lam μ (μ Set.univ • lam) s ^ 2 ∂lam ≤ K := by
    calc _ ≤ ∫ s, (((K : ℝ) - 2 * m) * (μ.rnDeriv lam s).toReal + m ^ 2) ∂lam := by
          refine integral_mono_ae hL2.integrable_sq ((hfi.const_mul _).add (integrable_const _)) ?_
          filter_upwards [hae, hfK] with s hs hs'
          have h0 := ENNReal.toReal_nonneg (a := μ.rnDeriv lam s)
          simp only [hs]; nlinarith
      _ = (K - 2 * m) * m + m ^ 2 := by
          rw [integral_add (hfi.const_mul _) (integrable_const _), integral_const_mul, hfint]
          simp
      _ ≤ K := by nlinarith [K.coe_nonneg]
  rw [Submodule.coe_norm]
  change ‖hL2.toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  refine Real.le_sqrt_of_sq_le ((le_of_eq ?_).trans hsq)
  rw [← ENNReal.toReal_pow, eLpNorm_two_sq_eq_lintegral,
    ← ofReal_integral_eq_lintegral_ofReal hL2.integrable_sq (ae_of_all _ fun s => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun s => sq_nonneg _)]

/-- **Correlations decay in `L²`, on the side needed**: `λπ = λ`, `‖L₀‖ ≤ c`, `μ ≤ Kλ`,
`μ(𝒮) ≤ 1`, `0 ≤ f ≤ D`, `∫ f dλ = 1`: `∫ f d(μπⁿ) ≥ μ(𝒮) − cⁿ√(DK)`. -/
theorem le_lintegral_pushIter_add (hinv : lam.bind π = lam) {c : ℝ}
    (hgap : NormGap (transferOp₀ π lam hinv) c) {μ : Measure X} {K D : ℝ≥0}
    (hμ : μ ≤ (K : ℝ≥0∞) • lam) (hμ1 : μ Set.univ ≤ 1) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfD : ∀ x, f x ≤ D) (hf1 : ∫⁻ x, f x ∂lam = 1) (n : ℕ) :
    μ Set.univ ≤ ∫⁻ x, f x ∂(pushIter π n μ) + ENNReal.ofReal (c ^ n * Real.sqrt (D * K)) := by
  haveI : IsFiniteMeasure μ := ⟨hμ1.trans_lt ENNReal.one_lt_top⟩
  haveI : IsFiniteMeasure (μ Set.univ • lam) := Measure.smul_finite _ (measure_ne_top _ _)
  have hac : μ ≪ lam := Measure.absolutelyContinuous_of_le_smul hμ
  set ρ := lam.withDensity f with hρ
  have hρ1 : ρ Set.univ = 1 := by
    rw [hρ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf1]
  have hρD : ρ ≤ (D : ℝ≥0∞) • lam := by
    rw [← withDensity_const]; exact withDensity_mono (ae_of_all _ hfD)
  obtain ⟨x, hx1, -, hx3⟩ := exists_centred_density hμ hμ1
  obtain ⟨y, -, hy2, hy3⟩ := exists_centred_density hρD hρ1.le
  set φ := densityDiff lam μ (μ Set.univ • lam) with hφ
  have hfin : ∀ P : Measure X, IsFiniteMeasure P → ∫⁻ x, f x ∂P ≠ ∞ := fun P _ => by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top P Set.univ))
      ((lintegral_mono hfD).trans_eq (lintegral_const _))
  -- balance of the positive and negative parts
  have hφi : Integrable φ lam :=
    Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv
  set U := lam.withDensity fun s => ENNReal.ofReal (φ s) with hU
  set V := lam.withDensity fun s => ENNReal.ofReal (-φ s) with hV
  haveI : IsFiniteMeasure U := isFiniteMeasure_withDensity_ofReal hφi.2
  haveI : IsFiniteMeasure V := isFiniteMeasure_withDensity_ofReal hφi.neg.2
  have hac' : μ Set.univ • lam ≪ lam := Measure.smul_absolutelyContinuous
  have hbal : μ + V = μ Set.univ • lam + U := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ lam hac]
    conv_rhs => rw [← Measure.withDensity_rnDeriv_eq _ lam hac']
    rw [hU, hV, ← withDensity_add_left (Measure.measurable_rnDeriv _ _),
      ← withDensity_add_left (Measure.measurable_rnDeriv _ _)]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ lam, Measure.rnDeriv_lt_top (μ Set.univ • lam) lam]
      with s h0 h1
    simp only [Pi.add_apply, hφ, densityDiff, neg_sub]
    rw [ofReal_toReal_sub_toReal h1.ne h0.ne, ofReal_toReal_sub_toReal h0.ne h1.ne]
    rcases le_total (μ.rnDeriv lam s) ((μ Set.univ • lam).rnDeriv lam s) with h | h
    · rw [tsub_eq_zero_of_le h, add_zero, add_tsub_cancel_of_le h]
    · rw [tsub_eq_zero_of_le h, add_zero, add_tsub_cancel_of_le h]
  have hbal' : ∫⁻ x, f x ∂(pushIter π n μ) + ∫⁻ x, f x ∂(pushIter π n V)
      = μ Set.univ + ∫⁻ x, f x ∂(pushIter π n U) := by
    have h := congrArg (fun P => ∫⁻ x, f x ∂(pushIter π n P)) hbal
    simp only [pushIter_add, pushIter_smul, pushIter_of_bind_eq π hinv, lintegral_add_measure,
      lintegral_smul_measure, hf1, smul_eq_mul, mul_one] at h
    exact h
  -- the inner product
  have hUac : pushIter π n U ≪ lam :=
    pushIter_ac_of_bind_ac π (by rw [hinv]) (withDensity_absolutelyContinuous _ _) n
  have hVac : pushIter π n V ≪ lam :=
    pushIter_ac_of_bind_ac π (by rw [hinv]) (withDensity_absolutelyContinuous _ _) n
  have hT : ((transferOp₀ π lam hinv ^ n) x : X → ℝ) =ᵐ[lam] transfer π lam n φ := by
    refine (coeFn_transferOp₀_pow hinv n x).trans (Filter.EventuallyEq.of_eq ?_)
    unfold transfer
    rw [withDensity_congr_ae (hx1.mono fun s hs => congrArg ENNReal.ofReal hs),
      withDensity_congr_ae (hx1.mono fun s hs => congrArg (fun r => ENNReal.ofReal (-r)) hs)]
  have hpair : ∀ P : Measure X, IsFiniteMeasure P → P ≪ lam →
      Integrable (fun s => (f s).toReal * (P.rnDeriv lam s).toReal) lam ∧
      ∫ s, (f s).toReal * (P.rnDeriv lam s).toReal ∂lam = (∫⁻ x, f x ∂P).toReal := by
    intro P _ hP
    have hme : Measurable fun s => P.rnDeriv lam s * f s := (Measure.measurable_rnDeriv _ _).mul hf
    have hl := lintegral_rnDeriv_mul hP hf.aemeasurable
    have hne : ∫⁻ s, P.rnDeriv lam s * f s ∂lam ≠ ∞ := by rw [hl]; exact hfin P inferInstance
    have e : (fun s => (f s).toReal * (P.rnDeriv lam s).toReal)
        = fun s => (P.rnDeriv lam s * f s).toReal := by
      funext s; rw [ENNReal.toReal_mul, mul_comm]
    rw [e]
    exact ⟨integrable_toReal_of_lintegral_ne_top hme.aemeasurable hne, by
      rw [integral_toReal hme.aemeasurable (ae_lt_top hme hne), hl]⟩
  have hinner : ⟪(y : Lp ℝ 2 lam), ((transferOp₀ π lam hinv ^ n) x : Lp ℝ 2 lam)⟫_ℝ
      = (∫⁻ x, f x ∂(pushIter π n U)).toReal - (∫⁻ x, f x ∂(pushIter π n V)).toReal := by
    have h0 : ∫ s, ((transferOp₀ π lam hinv ^ n) x : X → ℝ) s ∂lam = 0 :=
      mem_L2Zero_iff.1 ((transferOp₀ π lam hinv ^ n) x).2
    obtain ⟨iU, eU⟩ := hpair (pushIter π n U) inferInstance hUac
    obtain ⟨iV, eV⟩ := hpair (pushIter π n V) inferInstance hVac
    have hTi : Integrable ((transferOp₀ π lam hinv ^ n) x : X → ℝ) lam := Markov.integrable_of_Lp _
    rw [L2.inner_def, ← eU, ← eV, ← integral_sub iU iV]
    have h2 : ∫ s, ((transferOp₀ π lam hinv ^ n) x : X → ℝ) s
        + ⟪(y : X → ℝ) s, ((transferOp₀ π lam hinv ^ n) x : X → ℝ) s⟫_ℝ ∂lam
        = ∫ s, ⟪(y : X → ℝ) s, ((transferOp₀ π lam hinv ^ n) x : X → ℝ) s⟫_ℝ ∂lam := by
      rw [integral_add hTi (L2.integrable_inner _ _), h0, zero_add]
    rw [← h2]
    refine integral_congr_ae ?_
    filter_upwards [hT, hy2, Measure.rnDeriv_withDensity lam hf] with s h3 h4 h5
    rw [h4, h3, hρ1, h5]
    simp only [transfer, RCLike.inner_apply, conj_trivial, ENNReal.toReal_one]
    ring
  have hc0 : 0 ≤ c := (norm_nonneg (transferOp₀ π lam hinv)).trans hgap
  have hbound : -(c ^ n * Real.sqrt (D * K))
      ≤ (∫⁻ x, f x ∂(pushIter π n U)).toReal - (∫⁻ x, f x ∂(pushIter π n V)).toReal := by
    rw [← hinner]
    have h1 := abs_real_inner_le_norm (y : Lp ℝ 2 lam) ((transferOp₀ π lam hinv ^ n) x : Lp ℝ 2 lam)
    have h2 : ‖((transferOp₀ π lam hinv ^ n) x : Lp ℝ 2 lam)‖ ≤ c ^ n * Real.sqrt K := by
      rw [← Submodule.coe_norm]
      refine ((transferOp₀ π lam hinv ^ n).le_opNorm x).trans ?_
      have h3 : ‖transferOp₀ π lam hinv ^ n‖ ≤ c ^ n :=
        (opNorm_pow_le_pow (transferOp₀ π lam hinv) n).trans
          (pow_le_pow_left₀ (norm_nonneg (transferOp₀ π lam hinv)) hgap n)
      gcongr
    have h4 : ‖(y : Lp ℝ 2 lam)‖ ≤ Real.sqrt D := by rw [← Submodule.coe_norm]; exact hy3
    have h5 : ‖(y : Lp ℝ 2 lam)‖ * ‖((transferOp₀ π lam hinv ^ n) x : Lp ℝ 2 lam)‖
        ≤ Real.sqrt D * (c ^ n * Real.sqrt K) := by gcongr
    rw [Real.sqrt_mul D.coe_nonneg]
    have := (abs_le.1 (h1.trans h5)).1
    linarith
  have hUt := hfin (pushIter π n U) inferInstance
  have hVt := hfin (pushIter π n V) inferInstance
  have hμt := hfin (pushIter π n μ) inferInstance
  have h6 := congrArg ENNReal.toReal hbal'
  rw [ENNReal.toReal_add hμt hVt, ENNReal.toReal_add (measure_ne_top _ _) hUt] at h6
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← ENNReal.ofReal_toReal hμt,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The head/tail split**: `λπ = λ`, `‖L₀‖ ≤ c`, `ν ≤ Kλ`, `ν(𝒮) ≤ 1`, `0 ≤ f ≤ D`,
`∫ f dλ = 1`, `b ≤ 1`, `W ≥ ND + ∑_{t≥N} bᵗ`: `∫ (w ∧ W) dν` is at least
`∑_{t<N} bᵗ ∫ πᵗf dν + (∑_{t≥N} bᵗ) ν(𝒮) − ∑_{t≥N} cᵗ√(DK)`. -/
theorem lintegral_min_resolventFun_ge (hinv : lam.bind π = lam) {c : ℝ}
    (hgap : NormGap (transferOp₀ π lam hinv) c) {ν : Measure X} {K D : ℝ≥0}
    (hν : ν ≤ (K : ℝ≥0∞) • lam) (hν1 : ν Set.univ ≤ 1) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfD : ∀ x, f x ≤ D) (hf1 : ∫⁻ x, f x ∂lam = 1) {b : ℝ≥0∞} (hb : b ≤ 1) (N : ℕ) {W : ℝ≥0∞}
    (hW : (N : ℝ≥0∞) * D + ∑' t, b ^ (t + N) ≤ W) :
    ∑ t ∈ Finset.range N, b ^ t * ∫⁻ x, kernelIter π f t x ∂ν
        + (∑' t, b ^ (t + N)) * ν Set.univ
      ≤ ∫⁻ x, min (resolventFun π b f x) W ∂ν
        + ∑' t, ENNReal.ofReal (c ^ (t + N) * Real.sqrt (D * K)) := by
  have hm := measurable_kernelIter π hf
  have hwm := measurable_resolventFun π b hf
  set T := ∑' t, b ^ (t + N) with hT
  set E := ∑' t, ENNReal.ofReal (c ^ (t + N) * Real.sqrt (D * K)) with hE
  set A : Set X := {x | resolventFun π b f x ≤ W} with hA
  have hAm : MeasurableSet A := measurableSet_le hwm measurable_const
  set h : X → ℝ≥0∞ := fun x => ∑ t ∈ Finset.range N, b ^ t * kernelIter π f t x with hh
  have hhm : Measurable h := Finset.measurable_fun_sum _ fun t _ => (hm t).const_mul _
  have hhD : ∀ x, h x ≤ N * D := fun x => by
    calc h x ≤ ∑ _t ∈ Finset.range N, (D : ℝ≥0∞) := Finset.sum_le_sum fun t _ => by
          calc _ ≤ 1 * (D : ℝ≥0∞) := by
                gcongr; exacts [pow_le_one₀ zero_le hb, kernelIter_le π hfD t x]
            _ = D := one_mul _
      _ = _ := by simp
  have hhead : ∑ t ∈ Finset.range N, b ^ t * ∫⁻ x, kernelIter π f t x ∂ν = ∫⁻ x, h x ∂ν := by
    rw [hh, lintegral_finsetSum _ fun t _ => (hm t).const_mul _]
    exact Finset.sum_congr rfl fun t _ => (lintegral_const_mul _ (hm t)).symm
  have hw : ∀ x, resolventFun π b f x = h x + ∑' t, b ^ (t + N) * kernelIter π f (t + N) x :=
    fun x => (ENNReal.summable.sum_add_tsum_nat_add' (k := N)
      (f := fun t => b ^ t * kernelIter π f t x)).symm
  rw [hhead, ← lintegral_add_compl _ hAm (μ := ν),
    ← lintegral_add_compl (fun x => min (resolventFun π b f x) W) hAm (μ := ν),
    ← measure_add_measure_compl hAm, mul_add]
  have hin : ∫⁻ x in A, h x ∂ν + T * ν A
      ≤ ∫⁻ x in A, min (resolventFun π b f x) W ∂ν + E := by
    have e1 : ∫⁻ x in A, min (resolventFun π b f x) W ∂ν
        = ∫⁻ x in A, h x ∂ν + ∑' t, b ^ (t + N) * ∫⁻ x in A, kernelIter π f (t + N) x ∂ν := by
      rw [setLIntegral_congr_fun hAm (g := fun x => h x
        + ∑' t, b ^ (t + N) * kernelIter π f (t + N) x) fun x hx => by
          rw [min_eq_left hx]; exact hw x]
      rw [lintegral_add_left hhm, lintegral_tsum fun t => ((hm _).const_mul _).aemeasurable]
      congr 1
      exact tsum_congr fun t => lintegral_const_mul _ (hm _)
    rw [e1, add_assoc]
    gcongr
    rw [hT, hE, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun t => ?_
    have hc := le_lintegral_pushIter_add hinv hgap (μ := ν.restrict A)
      (Measure.restrict_le_self.trans hν)
      ((Measure.restrict_le_self Set.univ).trans hν1) hf hfD hf1 (t + N)
    rw [← lintegral_kernelIter π hf, Measure.restrict_apply_univ] at hc
    calc _ ≤ b ^ (t + N) * (∫⁻ x in A, kernelIter π f (t + N) x ∂ν
          + ENNReal.ofReal (c ^ (t + N) * Real.sqrt (D * K))) := by gcongr
      _ ≤ b ^ (t + N) * ∫⁻ x in A, kernelIter π f (t + N) x ∂ν
          + 1 * ENNReal.ofReal (c ^ (t + N) * Real.sqrt (D * K)) := by
          rw [mul_add]; gcongr; exact pow_le_one₀ zero_le hb
      _ = _ := by rw [one_mul]
  have hout : ∫⁻ x in Aᶜ, h x ∂ν + T * ν Aᶜ
      ≤ ∫⁻ x in Aᶜ, min (resolventFun π b f x) W ∂ν := by
    have e1 : ∫⁻ x in Aᶜ, min (resolventFun π b f x) W ∂ν = W * ν Aᶜ := by
      rw [← setLIntegral_const]
      refine setLIntegral_congr_fun hAm.compl fun x hx => ?_
      have hx' : ¬ resolventFun π b f x ≤ W := hx
      exact min_eq_right (not_le.1 hx').le
    have e2 : ∫⁻ x in Aᶜ, h x ∂ν ≤ N * D * ν Aᶜ := by
      rw [← setLIntegral_const]; exact lintegral_mono hhD
    rw [e1]
    calc _ ≤ N * D * ν Aᶜ + T * ν Aᶜ := by gcongr
      _ = (N * D + T) * ν Aᶜ := (add_mul _ _ _).symm
      _ ≤ _ := by gcongr
  calc _ = (∫⁻ x in A, h x ∂ν + T * ν A) + (∫⁻ x in Aᶜ, h x ∂ν + T * ν Aᶜ) := by ring
    _ ≤ _ := add_le_add hin hout
    _ = _ := by ring

end Correlation

section GapBound

variable {X : Type*} [MeasurableSpace X]

/-- **(1)+(2), any policy with a gap.** `λ` a probability, `λπ = λ`, `‖L₀‖ ≤ 1 − g` on `L²₀(λ)`,
`g > 0`; `ν ≤ Kλ` a probability; `f` with `0 ≤ f ≤ D`, `∫ f dλ = 1`. For every flow with policy
`π`, `F_init = λ`, `𝔼τ < ∞`, `TV(s_τ, ν) ≤ ε`, every `N ≥ 1`, `a ∈ (0, 1]` and
`0 ≤ H ≤ ∑_{t<N} ∫ f d(νπᵗ)`:
`(1 − a/D)H ≤ (1 + a)(𝔼τ − 1) + N + √(DK)(1 − g)ᴺ/g + εND(1 + 1/a)`. -/
theorem GenerativeFlow.dual_bound_of_gap {π : Kernel X X} [IsMarkovKernel π] {lam : Measure X}
    [IsProbabilityMeasure lam] (hinv : lam.bind π = lam) {g : ℝ} (hg0 : 0 < g)
    (hgap : NormGap (transferOp₀ π lam hinv) (1 - g)) (F : GenerativeFlow X) (hF : F.policy = π)
    (Fterm : Measure X) {ν : Measure X} [IsProbabilityMeasure ν] {K D : ℝ≥0}
    (hν : ν ≤ (K : ℝ≥0∞) • lam) {f : X → ℝ≥0∞} (hf : Measurable f) (hfD : ∀ x, f x ≤ D)
    (hf1 : ∫⁻ x, f x ∂lam = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hTV : tvDist ((F.pathLaw lam Fterm).map sampledState) ν ≤ ENNReal.ofReal ε)
    (hE : ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw lam Fterm) ≠ ∞) {N : ℕ} (hN : 1 ≤ N) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ENNReal.ofReal H ≤ ∑ t ∈ Finset.range N, ∫⁻ x, f x ∂(pushIter π t ν)) :
    (1 - a / D) * H ≤ (1 + a) * ((∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw lam Fterm)).toReal - 1)
      + N + Real.sqrt (D * K) * (1 - g) ^ N / g + ε * (N * D * (1 + 1 / a)) := by
  subst hF
  have hg1 : 0 ≤ 1 - g := (norm_nonneg (transferOp₀ F.policy lam hinv)).trans hgap
  have hD1 : (1 : ℝ) ≤ D := by
    have h : (1 : ℝ≥0∞) ≤ D := by
      rw [← hf1]; exact (lintegral_mono hfD).trans (by simp)
    exact_mod_cast h
  have hD0 : (0 : ℝ) < D := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hND : (1 : ℝ) ≤ N * D := by nlinarith
  set u : ℝ := a / (N * D) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hNu : N * u = a / D := by rw [hu]; field_simp
  have h1u : 0 ≤ 1 - u := by linarith
  set b : ℝ≥0∞ := ENNReal.ofReal (1 - u) with hb
  have hb1 : b ≤ 1 := by rw [hb, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1b : 1 - b = ENNReal.ofReal u := by
    rw [hb, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1u]; congr 1; ring
  have hbpow : ∀ t : ℕ, 1 - t * u ≤ (1 - u) ^ t := fun t => by
    have h := one_add_mul_le_pow (a := -u) (by linarith) t
    have e : (1 : ℝ) + -u = 1 - u := by ring
    rw [e] at h; linarith
  set W : ℝ := N * D * (1 + 1 / a) with hW
  have hW0 : 0 ≤ W := by positivity
  have hWu : W = N * D + 1 / u := by rw [hW, hu]; field_simp
  have huW : u * W = 1 + a := by rw [hWu, hu]; field_simp; ring
  have hTt : ∑' t, b ^ (t + N) = ENNReal.ofReal ((1 - u) ^ N / u) := by
    simp_rw [pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, h1b, ← ENNReal.ofReal_inv_of_pos hu0, hb,
      ← ENNReal.ofReal_pow h1u, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hEt : ∑' t, ENNReal.ofReal ((1 - g) ^ (t + N) * Real.sqrt (D * K))
      = ENNReal.ofReal (Real.sqrt (D * K) * (1 - g) ^ N / g) := by
    have e : ∀ t : ℕ, ENNReal.ofReal ((1 - g) ^ (t + N) * Real.sqrt (D * K))
        = ENNReal.ofReal (1 - g) ^ t * ENNReal.ofReal ((1 - g) ^ N * Real.sqrt (D * K)) := by
      intro t
      rw [← ENNReal.ofReal_pow hg1, ← ENNReal.ofReal_mul (by positivity), pow_add, mul_assoc]
    simp_rw [e]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ hg1, sub_sub_cancel, ← ENNReal.ofReal_inv_of_pos hg0,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hpN : (1 - u) ^ N ≤ 1 := pow_le_one₀ h1u (by linarith)
  have h2 := F.dual_bound Fterm hinv hTV hb1 (W := ENNReal.ofReal W) ENNReal.ofReal_ne_top hf hf1 hE
  have h3 := lintegral_min_resolventFun_ge hinv hgap hν prob_le_one hf hfD hf1 hb1 N
    (W := ENNReal.ofReal W) (by
      rw [hTt, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        hWu]
      refine ENNReal.ofReal_le_ofReal ?_
      gcongr)
  rw [hTt, hEt, measure_univ, mul_one] at h3
  -- the weighted head
  have hDa : 0 ≤ 1 - a / D := by
    rw [sub_nonneg, div_le_one hD0]; linarith
  have h4 : ENNReal.ofReal ((1 - a / D) * H)
      ≤ ∑ t ∈ Finset.range N, b ^ t * ∫⁻ x, kernelIter F.policy f t x ∂ν := by
    rw [ENNReal.ofReal_mul hDa]
    refine (mul_le_mul_right hH _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [lintegral_kernelIter _ hf]
    gcongr
    rw [hb, ← ENNReal.ofReal_pow h1u]
    refine ENNReal.ofReal_le_ofReal ((le_trans ?_ (hbpow t)))
    rw [← hNu]
    have : (t : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 ht).le
    nlinarith
  set τ := ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw lam Fterm) with hτ
  set τr := τ.toReal with hτr
  have hτ0 : 0 ≤ τr := ENNReal.toReal_nonneg
  have hτe : τ = ENNReal.ofReal τr := (ENNReal.ofReal_toReal hE).symm
  rw [h1b, ← ENNReal.ofReal_mul hu0.le, huW, ← ENNReal.ofReal_inv_of_pos hu0, hτe,
    ← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_mul (by positivity)] at h2
  set I := ∫⁻ x, min (resolventFun F.policy b f x) (ENNReal.ofReal W) ∂ν with hI
  have h5 : ENNReal.ofReal ((1 - a / D) * H + (1 - u) ^ N / u + (1 + a))
      ≤ ENNReal.ofReal (u⁻¹ + W * ε + (1 + a) * τr + Real.sqrt (D * K) * (1 - g) ^ N / g) := by
    have e3 : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → ENNReal.ofReal (x + y + z)
        = ENNReal.ofReal x + ENNReal.ofReal y + ENNReal.ofReal z := fun x y z hx hy hz => by
      rw [ENNReal.ofReal_add (add_nonneg hx hy) hz, ENNReal.ofReal_add hx hy]
    have p1 : 0 ≤ (1 - a / D) * H := mul_nonneg hDa hH0
    have p2 : 0 ≤ (1 - u) ^ N / u := by positivity
    have p3 : 0 ≤ u⁻¹ := by positivity
    have p4 : 0 ≤ W * ε := by positivity
    have p5 : 0 ≤ (1 + a) * τr := by positivity
    have p6 : 0 ≤ Real.sqrt (D * K) * (1 - g) ^ N / g := by positivity
    rw [e3 _ _ _ p1 p2 (by positivity),
      ENNReal.ofReal_add (add_nonneg (add_nonneg p3 p4) p5) p6, e3 _ _ _ p3 p4 p5]
    calc _ ≤ (I + ENNReal.ofReal (Real.sqrt (D * K) * (1 - g) ^ N / g))
          + ENNReal.ofReal (1 + a) := add_le_add ((add_le_add h4 le_rfl).trans h3) le_rfl
      _ = (I + ENNReal.ofReal (1 + a))
          + ENNReal.ofReal (Real.sqrt (D * K) * (1 - g) ^ N / g) := by ring
      _ ≤ _ := add_le_add h2 le_rfl
  have h6 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
  have h7 : u⁻¹ - (1 - u) ^ N / u ≤ N := by
    have h := hbpow N
    rw [inv_eq_one_div, ← sub_div, div_le_iff₀ hu0]; linarith
  have h8 : W * ε = ε * (N * D * (1 + 1 / a)) := by rw [hW]; ring
  linarith

end GapBound

/-! ## (2) The squares -/

section Squares

/-- The square of half-side `2⁻ʲr`: density `4ʲM`. -/
abbrev subSquare (M : ℝ≥0) (j : ℕ) : Set (UnitAddTorus (Fin 2)) := torusSquare (4 ^ j * M)

theorem mem_subSquare {M : ℝ≥0} {j : ℕ} {x : UnitAddTorus (Fin 2)} :
    x ∈ subSquare M j ↔ ‖x 0‖ ≤ 1 / (2 * Real.sqrt M) / 2 ^ j ∧
      ‖x 1‖ ≤ 1 / (2 * Real.sqrt M) / 2 ^ j := by
  have e : 1 / (2 * Real.sqrt ((4 ^ j * M : ℝ≥0) : ℝ)) = 1 / (2 * Real.sqrt M) / 2 ^ j := by
    have h4 : Real.sqrt ((4 : ℝ) ^ j) = 2 ^ j := by
      rw [show (4 : ℝ) ^ j = (2 ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact Real.sqrt_sq (by positivity)
    push_cast
    rw [Real.sqrt_mul (by positivity), h4, div_div]
    congr 1; ring
  rw [subSquare, mem_torusSquare, e]

theorem subSquare_succ_subset (M : ℝ≥0) (j : ℕ) : subSquare M (j + 1) ⊆ subSquare M j := by
  intro x hx
  rw [mem_subSquare] at hx ⊢
  have h : 1 / (2 * Real.sqrt (M : ℝ)) / 2 ^ (j + 1) ≤ 1 / (2 * Real.sqrt M) / 2 ^ j := by
    gcongr <;> norm_num
  exact ⟨hx.1.trans h, hx.2.trans h⟩

theorem subSquare_antitone (M : ℝ≥0) : Antitone (subSquare M) :=
  antitone_nat_of_succ_le (subSquare_succ_subset M)

theorem volume_subSquare {M : ℝ≥0} (hM : 1 ≤ M) (j : ℕ) :
    ((4 ^ j * M : ℝ≥0) : ℝ≥0∞) * volume (subSquare M j) = 1 := by
  have h1 : (1 : ℝ≥0) ≤ 4 ^ j * M := one_le_mul (one_le_pow₀ (by norm_num)) hM
  have h0 : (0 : ℝ) < ((4 ^ j * M : ℝ≥0) : ℝ) := by
    have : (1 : ℝ) ≤ ((4 ^ j * M : ℝ≥0) : ℝ) := by exact_mod_cast h1
    linarith
  rw [subSquare, volume_torusSquare h1, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul h0.le,
    mul_one_div_cancel h0.ne', ENNReal.ofReal_one]

/-- **One of `T^{±1}` does not leave the square**: on the circle one of `‖u + v‖`, `‖u − v‖` is
`≤ max(‖u‖, ‖v‖)`. -/
theorem norm_add_or_sub_le (u v : UnitAddCircle) {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u + v‖ ≤ r ∨ ‖u + -v‖ ≤ r := by
  obtain ⟨x, rfl, hx⟩ := TorusSink.exists_rep u
  obtain ⟨y, rfl, hy⟩ := TorusSink.exists_rep v
  rw [← hx] at hu
  rw [← hy] at hv
  have hle : ∀ s : ℝ, ‖(s : UnitAddCircle)‖ ≤ |s| := fun s => by
    rw [UnitAddCircle.norm_eq]; exact round_le s 0 |>.trans (by simp)
  rw [abs_le] at hu hv
  rw [← sub_eq_add_neg, ← AddCircle.coe_sub, ← AddCircle.coe_add]
  rcases le_total 0 x with h1 | h1 <;> rcases le_total 0 y with h2 | h2
  · right; refine (hle _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  · left; refine (hle _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  · left; refine (hle _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  · right; refine (hle _).trans (abs_le.2 ⟨by linarith, by linarith⟩)

/-- **One step from a square**, `B_j` the square of density `4ʲM`: for every `j`,
`(1 − p) 1_{B_j}λ + p 1_{B_{j+1}}λ ≤ (1_{B_j}λ)π`. -/
def SquareStep (M : ℝ≥0) (p : ℝ)
    (π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))) : Prop :=
  ∀ j : ℕ, ENNReal.ofReal (1 - p) • volume.restrict (subSquare M j)
      + ENNReal.ofReal p • volume.restrict (subSquare M (j + 1))
    ≤ (volume.restrict (subSquare M j)).bind π

/-- `f = 4ᵏM · 1`, the density of the small square. -/
def subDensity (M : ℝ≥0) (k : ℕ) : UnitAddTorus (Fin 2) → ℝ≥0∞ :=
  (subSquare M k).indicator fun _ => ((4 ^ k * M : ℝ≥0) : ℝ≥0∞)

theorem measurable_subDensity (M : ℝ≥0) (k : ℕ) : Measurable (subDensity M k) :=
  measurable_const.indicator (measurableSet_torusSquare _)

theorem subDensity_le (M : ℝ≥0) (k : ℕ) (x : UnitAddTorus (Fin 2)) :
    subDensity M k x ≤ ((4 ^ k * M : ℝ≥0) : ℝ≥0∞) := Set.indicator_le_self' (fun _ _ => zero_le) x

theorem lintegral_subDensity {M : ℝ≥0} (hM : 1 ≤ M) (k : ℕ) :
    ∫⁻ x, subDensity M k x = 1 := by
  rw [subDensity, lintegral_indicator_const (measurableSet_torusSquare _), volume_subSquare hM]

theorem setLIntegral_subDensity {M : ℝ≥0} (hM : 1 ≤ M) {j k : ℕ} (hjk : j ≤ k) :
    ∫⁻ x in subSquare M j, subDensity M k x = 1 := by
  rw [subDensity, lintegral_indicator_const (measurableSet_torusSquare _),
    Measure.restrict_apply (measurableSet_torusSquare _),
    Set.inter_eq_left.2 (subSquare_antitone M hjk), volume_subSquare hM]

/-- **The time spent in the square**: `B_j` the square of density `4ʲM`, `f = 4ⁱ⁺ʲM 1_{B_{i+j}}`,
`π` Markov with `SquareStep M p`, `0 < p ≤ 1`:
`∑_{t<N} ∫ f d((1_{B_j}λ)πᵗ) ≥ (i + 1)/p − (2/p) 2ⁱ (1 − p/2)ᴺ`. For a walk symmetric for `λ` the
left side is the mean number of its first `N` states in `B_j`, started uniformly in `B_{i+j}`. -/
theorem occupation_square_ge {M : ℝ≥0} (hM : 1 ≤ M) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))} [IsMarkovKernel π]
    (hstep : SquareStep M p π) (N i j : ℕ) :
    ENNReal.ofReal ((i + 1) / p - 2 / p * 2 ^ i * (1 - p / 2) ^ N)
      ≤ ∑ t ∈ Finset.range N,
        ∫⁻ x, subDensity M (i + j) x ∂(pushIter π t (volume.restrict (subSquare M j))) := by
  induction N generalizing i j with
  | zero =>
    rw [Finset.sum_range_zero, ENNReal.ofReal_of_nonpos]
    have h : ((i : ℝ) + 1) ≤ 2 * 2 ^ i := by
      have h1 : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
      have h2 : ((i : ℝ) + 1) ≤ 2 ^ i := by exact_mod_cast h1
      linarith [show (0 : ℝ) < 2 ^ i by positivity]
    rw [pow_zero, mul_one, div_mul_eq_mul_div, ← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le
  | succ N ih =>
    have hq : 0 ≤ 1 - p := by linarith
    set f := subDensity M (i + j) with hf
    have h1 : ∀ t, ENNReal.ofReal (1 - p)
          * ∫⁻ x, f x ∂(pushIter π t (volume.restrict (subSquare M j)))
        + ENNReal.ofReal p * ∫⁻ x, f x ∂(pushIter π t (volume.restrict (subSquare M (j + 1))))
        ≤ ∫⁻ x, f x ∂(pushIter π (t + 1) (volume.restrict (subSquare M j))) := fun t => by
      have e : pushIter π (t + 1) (volume.restrict (subSquare M j))
          = pushIter π t ((volume.restrict (subSquare M j)).bind π) :=
        Function.iterate_succ_apply _ t _
      rw [e]
      refine le_trans (le_of_eq ?_) (lintegral_mono' (pushIter_mono π t (hstep j)) le_rfl)
      rw [pushIter_add, pushIter_smul, pushIter_smul, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
    have h2 := ih i j
    set A := ∑ t ∈ Finset.range N, ∫⁻ x, f x ∂(pushIter π t (volume.restrict (subSquare M j)))
    set A' := ∑ t ∈ Finset.range N,
      ∫⁻ x, f x ∂(pushIter π t (volume.restrict (subSquare M (j + 1))))
    have h3 : ENNReal.ofReal (i / p - 1 / p * 2 ^ i * (1 - p / 2) ^ N) ≤ A' := by
      cases i with
      | zero =>
        rw [ENNReal.ofReal_of_nonpos]
        · exact zero_le
        · have : 0 ≤ 1 / p * 2 ^ 0 * (1 - p / 2) ^ N :=
            mul_nonneg (by positivity) (pow_nonneg (by linarith) N)
          simp only [Nat.cast_zero, zero_div]; linarith
      | succ i =>
        have h := ih i (j + 1)
        rw [show i + (j + 1) = i + 1 + j by ring] at h
        refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) h
        push_cast; ring
    rw [Finset.sum_range_succ']
    have h0 : ∫⁻ x, f x ∂(pushIter π 0 (volume.restrict (subSquare M j))) = 1 :=
      setLIntegral_subDensity hM (Nat.le_add_left j i)
    rw [h0]
    have h4 : ENNReal.ofReal (1 - p) * A + ENNReal.ofReal p * A' + 1
        ≤ ∑ t ∈ Finset.range N,
          ∫⁻ x, f x ∂(pushIter π (t + 1) (volume.restrict (subSquare M j))) + 1 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      gcongr
      exact h1 _
    refine le_trans ?_ h4
    calc _ = ENNReal.ofReal ((1 - p) * ((i + 1) / p - 2 / p * 2 ^ i * (1 - p / 2) ^ N)
          + p * (i / p - 1 / p * 2 ^ i * (1 - p / 2) ^ N) + 1) := by
          congr 1; field_simp; ring
      _ ≤ ENNReal.ofReal ((1 - p) * ((i + 1) / p - 2 / p * 2 ^ i * (1 - p / 2) ^ N))
          + ENNReal.ofReal (p * (i / p - 1 / p * 2 ^ i * (1 - p / 2) ^ N)) + ENNReal.ofReal 1 :=
          (ENNReal.ofReal_add_le).trans (add_le_add ENNReal.ofReal_add_le le_rfl)
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul hq, ENNReal.ofReal_mul hp0.le, ENNReal.ofReal_one]
          gcongr

/-- **(2) The square, every choice of the parameters**: `M ≥ 1`, `π` with `SquareStep M p`,
`λπ = λ`, `‖L₀‖ ≤ 1 − g`; every flow with policy `π`, `F_init = λ`, `𝔼τ < ∞`,
`TV(s_τ, λ(· | square)) ≤ ε`; every `k`, `N ≥ 1`, `a ∈ (0, 1]`: `M(k + 1)/p` is at most
`(1 + a)(𝔼τ − 1) + N + 2ᵏM(1 − g)ᴺ/g + (2/p)2ᵏM(1 − p/2)ᴺ + a(k + 1)/(p4ᵏ) + εN4ᵏM(1 + 1/a)`. -/
theorem square_dual_bound {M : ℝ≥0} (hM : 1 ≤ M) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))} [IsMarkovKernel π]
    (hstep : SquareStep M p π) (hinv : volume.bind π = volume) {g : ℝ} (hg0 : 0 < g)
    (hgap : NormGap (transferOp₀ π volume hinv) (1 - g))
    (F : GenerativeFlow (UnitAddTorus (Fin 2))) (hF : F.policy = π)
    (Fterm : Measure (UnitAddTorus (Fin 2))) {ε : ℝ} (hε : 0 ≤ ε)
    (hTV : tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget M) ≤ ENNReal.ofReal ε)
    (hE : ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ≠ ∞) (k : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    M * (k + 1) / p
      ≤ (1 + a) * ((∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)).toReal - 1)
        + N + 2 ^ k * M * (1 - g) ^ N / g + 2 / p * (2 ^ k * M) * (1 - p / 2) ^ N
        + a * (k + 1) / (p * 4 ^ k) + ε * (N * (4 ^ k * M) * (1 + 1 / a)) := by
  obtain ⟨hP, hle, -⟩ := squareTarget_spec hM
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  set Y : ℝ := (k + 1) / p - 2 / p * 2 ^ k * (1 - p / 2) ^ N with hY
  have hocc := occupation_square_ge hM hp0 hp1 hstep N k 0
  rw [← hY, add_zero] at hocc
  have hν : squareTarget M = (M : ℝ≥0∞) • volume.restrict (subSquare M 0) := by
    have hM0' : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le one_pos hM).ne'
    rw [squareTarget, ProbabilityTheory.cond, subSquare, pow_zero, one_mul, volume_torusSquare hM,
      one_div, ENNReal.ofReal_inv_of_pos hM0, inv_inv, ENNReal.ofReal_coe_nnreal]
  have hH : ENNReal.ofReal (M * max Y 0)
      ≤ ∑ t ∈ Finset.range N, ∫⁻ x, subDensity M k x ∂(pushIter π t (squareTarget M)) := by
    rw [ENNReal.ofReal_mul hM0.le, ENNReal.ofReal_coe_nnreal, hν]
    simp_rw [pushIter_smul, lintegral_smul_measure, smul_eq_mul]
    rw [← Finset.mul_sum, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    gcongr
  have h := GenerativeFlow.dual_bound_of_gap hinv hg0 hgap F hF Fterm hle
    (measurable_subDensity M k) (subDensity_le M k) (lintegral_subDensity hM k) hε hTV hE hN ha0 ha1
    (by positivity) hH
  have hsq : Real.sqrt (((4 ^ k * M : ℝ≥0) : ℝ) * M) = 2 ^ k * M := by
    push_cast
    rw [show (4 : ℝ) ^ k * M * M = (2 ^ k * M) ^ 2 by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsq] at h
  push_cast at h
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hr : 0 ≤ (1 - p / 2) ^ N := pow_nonneg (by linarith) N
  have hYle : max Y 0 ≤ (k + 1) / p := by
    refine max_le ?_ (by positivity)
    have : 0 ≤ 2 / p * 2 ^ k * (1 - p / 2) ^ N := mul_nonneg (by positivity) hr
    linarith
  have h1 : a / (4 ^ k * M) * (M * max Y 0) ≤ a * (k + 1) / (p * 4 ^ k) := by
    calc _ = a / 4 ^ k * max Y 0 := by field_simp
      _ ≤ a / 4 ^ k * ((k + 1) / p) := by gcongr
      _ = _ := by field_simp
  have h2 : M * Y ≤ M * max Y 0 := by gcongr; exact le_max_left _ _
  have h3 : M * Y = M * (k + 1) / p - 2 / p * (2 ^ k * M) * (1 - p / 2) ^ N := by rw [hY]; ring
  linarith

/-- **(2) with the head length chosen**, `N = ⌈log(2ᵏM/g)/g⌉`, `n_k = k log 2/g + log(M/g)/g + 1`:
if `g ≤ p/2` and `ε n_k 4ᵏ (1 + 1/a)M ≤ 1` then
`M(k + 1)/p ≤ (1 + a)(𝔼τ − 1) + n_k + 2 + 2g/p + a/p`. -/
theorem square_dual_bound' {M : ℝ≥0} (hM : 1 ≤ M) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))} [IsMarkovKernel π]
    (hstep : SquareStep M p π) (hinv : volume.bind π = volume) {g : ℝ} (hg0 : 0 < g)
    (hgp : g ≤ p / 2) (hgap : NormGap (transferOp₀ π volume hinv) (1 - g))
    (F : GenerativeFlow (UnitAddTorus (Fin 2))) (hF : F.policy = π)
    (Fterm : Measure (UnitAddTorus (Fin 2))) {ε : ℝ} (hε : 0 ≤ ε)
    (hTV : tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget M) ≤ ENNReal.ofReal ε)
    (hE : ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ≠ ∞) (k : ℕ)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hk : ε * ((k * (Real.log 2 / g) + (Real.log (M / g) / g + 1)) * 4 ^ k * ((1 + 1 / a) * M))
      ≤ 1) :
    M * (k + 1) / p
      ≤ (1 + a) * ((∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)).toReal - 1)
        + (k * (Real.log 2 / g) + (Real.log (M / g) / g + 1)) + 2 + 2 * g / p + a / p := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hg1 : g ≤ 1 / 2 := by linarith
  have h1M : 1 < M / g := by rw [lt_div_iff₀ hg0]; linarith
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hA : 1 < 2 ^ k * M / g := by rw [mul_div_assoc]; nlinarith
  set N := ⌈1 / g * Real.log (2 ^ k * M / g / 1)⌉₊ with hNdef
  have hN : 1 ≤ N := Nat.one_le_ceil_iff.2 (by
    rw [div_one]; exact mul_pos (by positivity) (Real.log_pos hA))
  have hpow : 2 ^ k * M / g * (1 - g) ^ N ≤ 1 :=
    mul_one_sub_pow_le (by positivity) hg0 (by linarith) one_pos (Nat.le_ceil _)
  have hNle : (N : ℝ) ≤ k * (Real.log 2 / g) + (Real.log (M / g) / g + 1) := by
    have h := (Nat.ceil_lt_add_one (a := 1 / g * Real.log (2 ^ k * M / g / 1)) (by
      rw [div_one]; exact mul_nonneg (by positivity) (Real.log_nonneg hA.le))).le
    refine h.trans (le_of_eq ?_)
    rw [div_one, mul_div_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  have h := square_dual_bound hM hp0 hp1 hstep hinv hg0 hgap F hF Fterm hε hTV hE k hN ha0 ha1
  have t1 : 2 ^ k * M * (1 - g) ^ N / g ≤ 1 := by
    refine (le_of_eq ?_).trans hpow; ring
  have t2 : 2 / p * (2 ^ k * M) * (1 - p / 2) ^ N ≤ 2 * g / p := by
    have hr : (1 - p / 2) ^ N ≤ (1 - g) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    calc _ ≤ 2 / p * (2 ^ k * M) * (1 - g) ^ N := by gcongr
      _ = 2 * g / p * (2 ^ k * M / g * (1 - g) ^ N) := by field_simp
      _ ≤ 2 * g / p * 1 := by gcongr
      _ = _ := mul_one _
  have t3 : a * (k + 1) / (p * 4 ^ k) ≤ a / p := by
    have h4 : ((k : ℝ) + 1) ≤ 4 ^ k := by
      have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      have h2 : ((k : ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast h1
      exact h2.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
    rw [div_le_div_iff₀ (by positivity) hp0]
    calc a * (k + 1) * p ≤ a * 4 ^ k * p := by gcongr
      _ = _ := by ring
  have t4 : ε * (N * (4 ^ k * M) * (1 + 1 / a)) ≤ 1 := by
    refine le_trans ?_ hk
    calc _ = ε * (N * 4 ^ k * ((1 + 1 / a) * M)) := by ring
      _ ≤ _ := by gcongr
  linarith

/-- **(3) The number of scales a precision `ε` buys**: same hypotheses, `ε > 0`, `s > 0`. There is a
`j ∈ ℕ` with
`(2 log 2 + log 2/(gs)) j ≥ log(1/ε) − log((1 + 1/a)M) − ((log(M/g)/g + 1)/s + log s − 1)`
such that, if `j > 0`, the bound of `square_dual_bound'` holds at `k = j − 1`. -/
theorem exists_scale_bound {M : ℝ≥0} (hM : 1 ≤ M) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))} [IsMarkovKernel π]
    (hstep : SquareStep M p π) (hinv : volume.bind π = volume) {g : ℝ} (hg0 : 0 < g)
    (hgp : g ≤ p / 2) (hgap : NormGap (transferOp₀ π volume hinv) (1 - g))
    (F : GenerativeFlow (UnitAddTorus (Fin 2))) (hF : F.policy = π)
    (Fterm : Measure (UnitAddTorus (Fin 2))) {ε : ℝ} (hε : 0 < ε)
    (hTV : tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget M) ≤ ENNReal.ofReal ε)
    (hE : ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ≠ ∞)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {s : ℝ} (hs : 0 < s) :
    ∃ j : ℕ, Real.log (1 / ε) - Real.log ((1 + 1 / a) * M)
          - ((Real.log (M / g) / g + 1) / s + Real.log s - 1)
        ≤ (2 * Real.log 2 + Real.log 2 / g / s) * j ∧
      (0 < j → M * j / p
        ≤ (1 + a) * ((∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)).toReal - 1)
          + ((j - 1) * (Real.log 2 / g) + (Real.log (M / g) / g + 1)) + 2 + 2 * g / p + a / p) := by
  classical
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h1M : 1 < M / g := by rw [lt_div_iff₀ hg0]; linarith
  have hB : 1 ≤ Real.log (M / g) / g + 1 := by
    have := div_nonneg (Real.log_nonneg h1M.le) hg0.le; linarith
  set B := Real.log (M / g) / g + 1 with hBdef
  have hL : 0 < Real.log 2 / g := div_pos (Real.log_pos (by norm_num)) hg0
  set C := (1 + 1 / a) * (M : ℝ) with hC
  have hC0 : 0 < C := by positivity
  have hex : ∃ k : ℕ, ¬ ε * ((k * (Real.log 2 / g) + B) * 4 ^ k * C) ≤ 1 := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (ε * C)) (by norm_num : (1 : ℝ) < 4)
    refine ⟨k, not_le.2 ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hk
    have h1 : 1 ≤ k * (Real.log 2 / g) + B := by
      have : 0 ≤ k * (Real.log 2 / g) := by positivity
      linarith
    calc (1 : ℝ) < 1 * (4 ^ k * (ε * C)) := by rw [one_mul]; exact hk
      _ ≤ (k * (Real.log 2 / g) + B) * (4 ^ k * (ε * C)) := by gcongr
      _ = _ := by ring
  refine ⟨Nat.find hex, ?_, fun hj => ?_⟩
  · have h := not_le.1 (Nat.find_spec hex)
    set j := Nat.find hex
    set n := j * (Real.log 2 / g) + B with hn
    have hn0 : 0 < n := by
      have : 0 ≤ j * (Real.log 2 / g) := by positivity
      linarith
    have h1 := Real.log_pos h
    rw [Real.log_mul hε.ne' (by positivity), Real.log_mul (by positivity) hC0.ne',
      Real.log_mul hn0.ne' (by positivity), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (div_pos hn0 hs)
    rw [Real.log_div hn0.ne' hs.ne'] at h2
    rw [one_div, Real.log_inv]
    have h3 : n / s = Real.log 2 / g / s * j + B / s := by rw [hn]; ring
    push_cast at h1
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : ε * ((k * (Real.log 2 / g) + B) * 4 ^ k * C) ≤ 1 :=
      not_not.1 (Nat.find_min hex (by omega))
    have h := square_dual_bound' hM hp0 hp1 hstep hinv hg0 hgp hgap F hF Fterm hε.le hTV hE k
      ha0 ha1 hlt
    rw [hk]; push_cast
    rw [add_sub_cancel_right]; exact h

end Squares

/-! ## (2) The kernels: weight `η/2` on each of `T^{±1}` -/

section Lazy

/-- Weights `(1 − η)/2` on `S^{±1}` and `η/2` on `T^{±1}`. -/
def shearWeights (η : ℝ) : Fin 4 → ℝ := ![(1 - η) / 2, (1 - η) / 2, η / 2, η / 2]

theorem shearWeights_nonneg {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (i : Fin 4) :
    0 ≤ shearWeights η i := by
  fin_cases i <;> simp [shearWeights] <;> linarith

theorem sum_shearWeights (η : ℝ) : ∑ i, shearWeights η i = 1 := by
  simp [shearWeights, Fin.sum_univ_four]; ring

/-- The minimal four moves at zero translations, shears played with probability `η`. -/
def shearKernel (η : ℝ) : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2)) :=
  egfKernelConst (shearWeights η) (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves 0)

/-- Uniform weights are `η = 1/2`. -/
theorem shearKernel_half : shearKernel (1 / 2) = torusUniformKernel minimalMoves 0 := by
  have e : shearWeights (1 / 2) = fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ) := by
    funext i; fin_cases i <;> simp [shearWeights] <;> norm_num
  rw [torusUniformKernel_eq_egfKernelConst isUnit_det_minimalMoves, shearKernel, e]

theorem isEGFPolicy_shearKernel {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    IsEGFPolicy (shearKernel η) (fun i => torusAffine (minimalMoves i) 0)
      fun i _ => shearWeights η i :=
  isEGFPolicy_egfKernelConst _ (shearWeights_nonneg h0 h1) (sum_shearWeights η)

theorem isMarkovKernel_shearKernel {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    IsMarkovKernel (shearKernel η) := (isEGFPolicy_shearKernel h0 h1).isMarkovKernel

theorem bind_shearKernel {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (volume : Measure (UnitAddTorus (Fin 2))).bind (shearKernel η) = volume :=
  bind_egfKernelConst _ (shearWeights_nonneg h0 h1) (sum_shearWeights η)

/-- `‖P_η‖ ≤ 2ηc + (1 − 2η)` on `L²₀`, `c` a norm gap at uniform weights, `0 ≤ η ≤ 1/2`. -/
theorem norm_markovOp₀_shearWeights_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {Φ : Fin 4 → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) {η c : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2)
    (hc : NormGap (markovOp₀ ℝ (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ)) hΦ) c) :
    ‖markovOp₀ ℝ (shearWeights η) hΦ‖ ≤ 2 * η * c + (1 - 2 * η) := by
  have e : markovOp₀ ℝ (shearWeights η) hΦ
      = (2 * η) • markovOp₀ ℝ (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ)) hΦ
        + (1 - 2 * η) • markovOp₀ ℝ (shearWeights 0) hΦ := by
    ext1 f
    rw [add_apply, smul_apply, smul_apply, markovOp₀, markovOp₀, markovOp₀, avgOp_apply,
      avgOp_apply, avgOp_apply, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    fin_cases i <;> simp [shearWeights] <;> ring
  have hQ1 := norm_markovOp₀_le_one (𝕜 := ℝ) hΦ (shearWeights_nonneg le_rfl zero_le_one)
    (sum_shearWeights 0)
  rw [e]
  exact NormGap.convexComb hc hQ1 (by linarith) (by linarith)

/-- **The gap of the lazy walk is at least `2ηg`**, `g = 1807/94400`, `0 ≤ η ≤ 1/2`, by convexity:
`‖L₀‖ ≤ 1 − 2ηg`. -/
theorem normGap_shearKernel {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    haveI := isMarkovKernel_shearKernel h0 (by linarith : η ≤ 1)
    NormGap (transferOp₀ (shearKernel η) volume (bind_shearKernel h0 (by linarith)))
      (1 - 2 * η * (1807 / 94400)) := by
  haveI := isMarkovKernel_shearKernel h0 (by linarith : η ≤ 1)
  rw [NormGap]
  have e : transferOp₀ (shearKernel η) volume (bind_shearKernel h0 (by linarith))
      = ContinuousLinearMap.adjoint (markovOp₀ ℝ (shearWeights η)
        (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves 0)) :=
    transferOp₀_egfKernelConst _ (shearWeights_nonneg h0 (by linarith)) (sum_shearWeights η)
  rw [e, LinearIsometryEquiv.norm_map]
  refine (norm_markovOp₀_shearWeights_le _ h0 h1 (minimalMoves_normGap_real 0)).trans
    (le_of_eq (by ring))

/-- **One step of the walk keeps the squares nested**: `S^{±1}` and one of `T^{±1}` keep a square,
the other one at most doubles it. -/
theorem squareStep_shearKernel (M : ℝ≥0) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    SquareStep M (η / 2) (shearKernel η) := by
  intro j
  set B := subSquare M j with hB
  set B' := subSquare M (j + 1) with hB'
  have hBm : MeasurableSet B := measurableSet_torusSquare _
  have hB'm : MeasurableSet B' := measurableSet_torusSquare _
  set m : Fin 4 → UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2) :=
    fun i => torusAffine (minimalMoves i) 0 with hm
  have hmm : ∀ i, Measurable (m i) := fun i => measurable_torusAffine _ _
  have hmp : ∀ i, MeasurePreserving (m i) volume volume := fun i =>
    measurePreserving_torusAffine (isUnit_det_minimalMoves i) 0
  have m0 : ∀ x, m 0 x = ![-x 1, x 0] := fun x => (minimalMoves_zero_apply x).1
  have m1 : ∀ x, m 1 x = ![x 1, -x 0] := fun x => (minimalMoves_zero_apply x).2.1
  have m2 : ∀ x, m 2 x = ![x 0 + x 1, x 1] := fun x => (minimalMoves_zero_apply x).2.2.1
  have m3 : ∀ x, m 3 x = ![x 0 + -x 1, x 1] := fun x => (minimalMoves_zero_apply x).2.2.2
  have c01 : ∀ x, m 1 (m 0 x) = x := fun x => by
    rw [m1, m0]; funext i; fin_cases i <;> simp
  have c10 : ∀ x, m 0 (m 1 x) = x := fun x => by
    rw [m0, m1]; funext i; fin_cases i <;> simp
  have c23 : ∀ x, m 3 (m 2 x) = x := fun x => by
    rw [m3, m2]; funext i; fin_cases i <;> simp
  have c32 : ∀ x, m 2 (m 3 x) = x := fun x => by
    rw [m2, m3]; funext i; fin_cases i <;> simp
  refine Measure.le_iff.2 fun s hs => ?_
  have hpush : ∀ i i' : Fin 4, (∀ x, m i' (m i x) = x) →
      (volume.restrict B) (m i ⁻¹' s) = volume (s ∩ m i' ⁻¹' B) := by
    intro i i' h
    rw [Measure.restrict_apply (hmm i hs), ← (hmp i).measure_preimage
      (hs.inter (hmm i' hBm)).nullMeasurableSet]
    congr 1; ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, h x]
  have hbind : (volume.restrict B).bind (shearKernel η) s
      = ∑ i : Fin 4, ENNReal.ofReal (shearWeights η i) * (volume.restrict B) (m i ⁻¹' s) := by
    rw [Measure.bind_apply hs (shearKernel η).aemeasurable]
    have e : ∀ x, shearKernel η x s = ∑ i : Fin 4, ENNReal.ofReal (shearWeights η i)
        * (m i ⁻¹' s).indicator 1 x := fun x =>
      (isEGFPolicy_shearKernel h0 h1).apply_set x hs
    simp_rw [e]
    rw [lintegral_finsetSum _ fun i _ => (measurable_one.indicator (hmm i hs)).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (hmm i hs)),
      lintegral_indicator_one (hmm i hs)]
  rw [hbind, Fin.sum_univ_four, hpush 0 1 c01, hpush 1 0 c10, hpush 2 3 c23, hpush 3 2 c32]
  have s0 : s ∩ B ⊆ s ∩ m 0 ⁻¹' B := fun x hx => ⟨hx.1, by
    have h := mem_subSquare.1 hx.2
    rw [Set.mem_preimage, m0]
    exact mem_subSquare.2 ⟨(norm_neg (x 1)).le.trans h.2, h.1⟩⟩
  have s1 : s ∩ B ⊆ s ∩ m 1 ⁻¹' B := fun x hx => ⟨hx.1, by
    have h := mem_subSquare.1 hx.2
    rw [Set.mem_preimage, m1]
    exact mem_subSquare.2 ⟨h.2, (norm_neg (x 0)).le.trans h.1⟩⟩
  have sU : s ∩ B ⊆ (s ∩ m 2 ⁻¹' B) ∪ (s ∩ m 3 ⁻¹' B) := fun x hx => by
    have h := mem_subSquare.1 hx.2
    rcases norm_add_or_sub_le (x 0) (x 1) h.1 h.2 with h' | h'
    · left; refine ⟨hx.1, ?_⟩
      rw [Set.mem_preimage, m2]; exact mem_subSquare.2 ⟨h', h.2⟩
    · right; refine ⟨hx.1, ?_⟩
      rw [Set.mem_preimage, m3]; exact mem_subSquare.2 ⟨h', h.2⟩
  have sI : s ∩ B' ⊆ (s ∩ m 2 ⁻¹' B) ∩ (s ∩ m 3 ⁻¹' B) := fun x hx => by
    have h := mem_subSquare.1 hx.2
    have hj := mem_subSquare.1 (subSquare_succ_subset M j hx.2)
    have hd : 1 / (2 * Real.sqrt (M : ℝ)) / 2 ^ (j + 1) + 1 / (2 * Real.sqrt M) / 2 ^ (j + 1)
        = 1 / (2 * Real.sqrt M) / 2 ^ j := by rw [pow_succ]; ring
    refine ⟨⟨hx.1, ?_⟩, ⟨hx.1, ?_⟩⟩
    · rw [Set.mem_preimage, m2]
      have h2 : ‖x 0 + x 1‖ ≤ 1 / (2 * Real.sqrt M) / 2 ^ j :=
        (norm_add_le _ _).trans ((add_le_add h.1 h.2).trans hd.le)
      exact mem_subSquare.2 ⟨h2, hj.2⟩
    · rw [Set.mem_preimage, m3]
      have h2 : ‖x 0 + -x 1‖ ≤ 1 / (2 * Real.sqrt M) / 2 ^ j :=
        (norm_add_le _ _).trans ((add_le_add h.1 (by rw [norm_neg]; exact h.2)).trans hd.le)
      exact mem_subSquare.2 ⟨h2, hj.2⟩
  have hUI : volume (s ∩ B) + volume (s ∩ B')
      ≤ volume (s ∩ m 2 ⁻¹' B) + volume (s ∩ m 3 ⁻¹' B) := by
    rw [← measure_union_add_inter _ (hs.inter (hmm 3 hBm))]
    exact add_le_add (measure_mono sU) (measure_mono sI)
  have w0 : shearWeights η 0 = (1 - η) / 2 := rfl
  have w1 : shearWeights η 1 = (1 - η) / 2 := rfl
  have w2 : shearWeights η 2 = η / 2 := rfl
  have w3 : shearWeights η 3 = η / 2 := rfl
  rw [w0, w1, w2, w3, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply hs, Measure.restrict_apply hs, smul_eq_mul, smul_eq_mul]
  have hw : ENNReal.ofReal (1 - η / 2) = ENNReal.ofReal ((1 - η) / 2)
      + ENNReal.ofReal ((1 - η) / 2) + ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  calc _ = ENNReal.ofReal ((1 - η) / 2) * volume (s ∩ B)
        + ENNReal.ofReal ((1 - η) / 2) * volume (s ∩ B)
        + ENNReal.ofReal (η / 2) * (volume (s ∩ B) + volume (s ∩ B')) := by rw [hw]; ring
    _ ≤ ENNReal.ofReal ((1 - η) / 2) * volume (s ∩ m 1 ⁻¹' B)
        + ENNReal.ofReal ((1 - η) / 2) * volume (s ∩ m 0 ⁻¹' B)
        + ENNReal.ofReal (η / 2) * (volume (s ∩ m 2 ⁻¹' B) + volume (s ∩ m 3 ⁻¹' B)) := by
        gcongr
    _ = _ := by ring

/-- A function fixed by the first two moves loses at most `2η` in one step. -/
theorem le_norm_markovOp₀_shearWeights {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {Φ : Fin 4 → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) {f : L2Zero ℝ μ} (hf0 : koopman₀ ℝ (hΦ 0) f = f)
    (hf1 : koopman₀ ℝ (hΦ 1) f = f) :
    (1 - 2 * η) * ‖f‖ ≤ ‖markovOp₀ ℝ (shearWeights η) hΦ f‖ := by
  have hP : markovOp₀ ℝ (shearWeights η) hΦ f = (1 - η) • f
      + ((η / 2) • koopman₀ ℝ (hΦ 2) f + (η / 2) • koopman₀ ℝ (hΦ 3) f) := by
    rw [markovOp₀, avgOp_apply, Fin.sum_univ_four, hf0, hf1, add_assoc, ← add_smul]
    congr 2
    change (1 - η) / 2 + (1 - η) / 2 = 1 - η
    ring
  rw [hP]
  set v := koopman₀ ℝ (hΦ 2) f with hv
  set w := koopman₀ ℝ (hΦ 3) f with hw
  have hvn : ‖v‖ = ‖f‖ := norm_koopman₀_apply _ _
  have hwn : ‖w‖ = ‖f‖ := norm_koopman₀_apply _ _
  have hun : ‖(η / 2) • v + (η / 2) • w‖ ≤ η * ‖f‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ η / 2), hvn, hwn]
    linarith
  have h := norm_sub_le ((1 - η) • f + ((η / 2) • v + (η / 2) • w)) ((η / 2) • v + (η / 2) • w)
  rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - η)] at h
  linarith

/-- The centred square of measure `1/4`, a non-zero element of `L²₀` fixed by `S^{±1}`. -/
theorem exists_fixed_quarter_turn : ∃ f : L2Zero ℝ (volume : Measure (UnitAddTorus (Fin 2))),
    0 < ‖f‖ ∧
    koopman₀ ℝ (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves 0 0) f = f ∧
    koopman₀ ℝ (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves 0 1) f = f := by
  set B := torusSquare 4 with hB
  have hBm : MeasurableSet B := measurableSet_torusSquare 4
  have hBv : volume.real B = 1 / 4 := by
    rw [measureReal_def, hB, volume_torusSquare (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
  set φ : UnitAddTorus (Fin 2) → ℝ := fun x => B.indicator (fun _ => (1 : ℝ)) x - 1 / 4 with hφ
  have hi : Integrable (B.indicator fun _ => (1 : ℝ)) (volume : Measure (UnitAddTorus (Fin 2))) :=
    (integrable_const _).indicator hBm
  have hφm : Measurable φ := (measurable_const.indicator hBm).sub measurable_const
  have hφL : MemLp φ 2 volume := by
    refine MemLp.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    simp only [hφ]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]; norm_num
    · rw [Set.indicator_of_notMem hx]; norm_num
  have hφ0 : ∫ x, φ x = 0 := by
    simp only [hφ]
    rw [integral_sub hi (integrable_const _), integral_indicator_const _ hBm, hBv]
    simp
  have hfix : ∀ i : Fin 4, (∀ x, torusAffine (minimalMoves i) 0 x ∈ B ↔ x ∈ B) →
      koopman₀ ℝ (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves 0 i)
        ⟨hφL.toLp φ, toLp_mem_L2Zero hφL hφ0⟩ = ⟨hφL.toLp φ, toLp_mem_L2Zero hφL hφ0⟩ := by
    intro i hiB
    refine Subtype.ext (Lp.ext ?_)
    rw [coe_koopman₀_apply]
    refine (coeFn_koopman _ _).trans ?_
    refine ((measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves 0
      i).quasiMeasurePreserving.ae_eq_comp hφL.coeFn_toLp).trans ?_
    refine Filter.EventuallyEq.trans (Filter.EventuallyEq.of_eq ?_) hφL.coeFn_toLp.symm
    funext x
    change φ (torusAffine (minimalMoves i) 0 x) = φ x
    simp only [hφ]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hiB x).2 hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h => hx ((hiB x).1 h)]
  refine ⟨⟨hφL.toLp φ, toLp_mem_L2Zero hφL hφ0⟩, ?_, hfix 0 fun x => ?_, hfix 1 fun x => ?_⟩
  · rw [norm_pos_iff]
    intro h
    have h2 : (hφL.toLp φ : Lp ℝ 2 volume) = 0 := congrArg Subtype.val h
    have h3 : φ =ᵐ[volume] 0 := hφL.coeFn_toLp.symm.trans (by
      rw [h2]; exact Lp.coeFn_zero ℝ 2 volume)
    have h4 : volume B = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h3)
      simp only [hφ, Set.mem_setOf_eq, Set.indicator_of_mem hx, Pi.zero_apply]; norm_num
    rw [measureReal_def, h4] at hBv
    norm_num at hBv
  · rw [(minimalMoves_zero_apply x).1, hB, mem_torusSquare, mem_torusSquare]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg]; tauto
  · rw [(minimalMoves_zero_apply x).2.1, hB, mem_torusSquare, mem_torusSquare]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg]; tauto

/-- **The gap of the lazy walk is at most `2η`**: the centred square is fixed by `S^{±1}`. With
`normGap_shearKernel`, the gap `1 − ‖L₀‖` lies in `[2ηg, 2η]`, `g = 1807/94400`, `0 ≤ η ≤ 1/2`: it
is of order `η`. -/
theorem gap_shearKernel_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {γ : ℝ}
    (hgap : haveI := isMarkovKernel_shearKernel h0 h1
      NormGap (transferOp₀ (shearKernel η) volume (bind_shearKernel h0 h1)) (1 - γ)) :
    γ ≤ 2 * η := by
  haveI := isMarkovKernel_shearKernel h0 h1
  have e : transferOp₀ (shearKernel η) volume (bind_shearKernel h0 h1)
      = ContinuousLinearMap.adjoint (markovOp₀ ℝ (shearWeights η)
        (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves 0)) :=
    transferOp₀_egfKernelConst _ (shearWeights_nonneg h0 h1) (sum_shearWeights η)
  rw [NormGap, e, LinearIsometryEquiv.norm_map] at hgap
  obtain ⟨f, hf, hf0, hf1⟩ := exists_fixed_quarter_turn
  have h2 := (le_norm_markovOp₀_shearWeights _ h0 h1 hf0 hf1).trans
    ((ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right hgap hf.le))
  have := le_of_mul_le_mul_right h2 hf
  linarith

end Lazy

/-! ## (3) The conclusion, every `η` -/

section Numbers

/-- `log x ≤ (m/n) log 2` from `xⁿ ≤ 2ᵐ`. -/
theorem log_mul_le_of_pow_le {x : ℝ} (hx : 0 < x) {n m : ℕ} (h : x ^ n ≤ 2 ^ m) :
    n * Real.log x ≤ m * Real.log 2 := by
  have h1 := Real.log_le_log (pow_pos hx n) h
  rwa [Real.log_pow, Real.log_pow] at h1

set_option exponentiation.threshold 1000 in
theorem log_gap_le : Real.log (94400 / 1807) ≤ 3957 / 1000 := by
  have h := log_mul_le_of_pow_le (x := 94400 / 1807) (by norm_num) (n := 24) (m := 137)
    (by norm_num)
  have l2 := Real.log_two_lt_d9
  push_cast at h; norm_num at l2 h ⊢; linarith

theorem log_eleven_le : Real.log 11 ≤ 2398 / 1000 := by
  have h := log_mul_le_of_pow_le (x := 11) (by norm_num) (n := 37) (m := 128) (by norm_num)
  have l2 := Real.log_two_lt_d9
  push_cast at h; norm_num at l2 h ⊢; linarith

theorem log_eighty_four_le : Real.log 84 ≤ 4432 / 1000 := by
  have h := log_mul_le_of_pow_le (x := 84) (by norm_num) (n := 28) (m := 179) (by norm_num)
  have l2 := Real.log_two_lt_d9
  push_cast at h; norm_num at l2 h ⊢; linarith

/-- The arithmetic of `shearKernel_lintegral_stopTime_ge`. -/
theorem shear_arith {M q x m T j ℓ lam0 : ℝ} (hM : 1 ≤ M) (hq1 : 1 ≤ q) (hx0 : 0 ≤ x)
    (hm0 : 0 ≤ m) (hT0 : 0 ≤ T) (hj0 : 0 ≤ j) (l2a : 6931471803 / 10000000000 < ℓ)
    (l2b : ℓ < 6931471808 / 10000000000) (lg : lam0 ≤ 3957 / 1000)
    (hA0 : x - m - 583 / 100 - (m + lam0) * (94400 / 1807) / 84 - 1 / 84
      ≤ (2 * ℓ + ℓ * (94400 / 1807) / 84) * j)
    (hB0 : 0 < j → q * (4 * M * j) ≤ 11 / 10 * (T - 1) + ((j - 1) * (q * (ℓ * (94400 / 1807)))
      + (q * ((m + lam0) * (94400 / 1807)) + 1)) + 2 + 8 * (1807 / 94400) + q * (4 / 10)) :
    q * ((M - 906 / 100) * (2 * x - 4 * m - 17) - 48 * m - 159) ≤ T := by
  have hq0 : 0 < q := by linarith
  have hκ : (2 * ℓ + ℓ * (94400 / 1807) / 84) * j ≤ 18174 / 10000 * j := by
    refine mul_le_mul_of_nonneg_right ?_ hj0; linarith
  have hA : 55 / 100 * x - 11 / 10 * m - 4675 / 1000 ≤ j := by linarith
  set y := 2 * x - 4 * m - 17 with hy
  have hjy : 275 / 1000 * y ≤ j := by rw [hy]; linarith
  have triv : ∀ z : ℝ, z ≤ 0 → q * z ≤ T := fun z hz =>
    (mul_nonpos_of_nonneg_of_nonpos hq0.le hz).trans hT0
  rcases le_or_gt y 0 with hy0 | hy0
  · refine triv _ ?_
    have hy1 : -(4 * m + 17) ≤ y := by rw [hy]; linarith
    rcases le_total (906 / 100) (M : ℝ) with h | h
    · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) hy0
      linarith
    · have h1 : (906 / 100 - (M : ℝ)) * -y ≤ 806 / 100 * (4 * m + 17) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      linarith
  rcases le_total (M : ℝ) (906 / 100) with h | h
  · refine triv _ ?_
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hy0.le
    linarith
  have hB := hB0 (by linarith)
  -- the products
  have g1 : 0 ≤ q * ((M - 906 / 100) * (j - 275 / 1000 * y)) :=
    mul_nonneg hq0.le (mul_nonneg (by linarith) (by linarith))
  have g2 : 0 ≤ q * (j * (3624 / 100 - ℓ * (94400 / 1807))) :=
    mul_nonneg hq0.le (mul_nonneg hj0 (by linarith))
  have g3 : 0 ≤ q * m := by positivity
  have g4 : q * ((m + lam0) * (94400 / 1807)) ≤ q * ((m + 3957 / 1000) * (94400 / 1807)) := by
    gcongr
  have g5 : q * (36 : ℝ) ≤ q * (ℓ * (94400 / 1807)) := by gcongr; linarith
  have g6 : q * ((M - 906 / 100) * y) ≤ q * ((M - 906 / 100) * j) * (40 / 11) := by nlinarith
  nlinarith

/-- **(3) The lower bound, every `0 < η ≤ 1/2`**: `M ≥ 1`, `0 < ε ≤ 1`, zero translations,
`F_init = λ`. Every flow with the weights `(1 − η)/2` on `S^{±1}`, `η/2` on `T^{±1}`, whatever its
outflow and stopping density, with `TV(s_τ, λ(· | square)) ≤ ε`, has, with `m = log(M/(2η))`,
`𝔼τ ≥ (1/(2η)) ((M − 9.06)(2 log(1/ε) − 4m − 17) − 48m − 159)`. -/
theorem shearKernel_lintegral_stopTime_ge {M : ℝ≥0} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 2) (F : GenerativeFlow (UnitAddTorus (Fin 2)))
    (hF : F.policy = shearKernel η) (Fterm : Measure (UnitAddTorus (Fin 2))) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hTV : tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget M)
      ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (1 / (2 * η) * ((M - 906 / 100)
        * (2 * Real.log (1 / ε) - 4 * Real.log (M / (2 * η)) - 17)
        - 48 * Real.log (M / (2 * η)) - 159))
      ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := by
  haveI := isMarkovKernel_shearKernel hη0.le (by linarith : η ≤ 1)
  by_cases hE : ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) = ∞
  · rw [hE]; exact le_top
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  set q : ℝ := 1 / (2 * η) with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ (by positivity)]; linarith
  have hq0 : 0 < q := by linarith
  have hηq : η = 1 / (2 * q) := by rw [hq]; field_simp
  set x := Real.log (1 / ε) with hx
  have hx0 : 0 ≤ x := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hmq : (M : ℝ) / (2 * η) = M * q := by rw [hq]; ring
  rw [hmq]
  set m := Real.log (M * q) with hm
  have hm0 : 0 ≤ m := Real.log_nonneg (by nlinarith)
  have hmadd : m = Real.log M + Real.log q := Real.log_mul hM0.ne' hq0.ne'
  set T := (∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)).toReal with hT
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [← hT]
  obtain ⟨j, hj1, hj2⟩ := exists_scale_bound hM (p := η / 2) (by positivity) (by linarith)
    (squareStep_shearKernel M hη0.le (by linarith)) (bind_shearKernel hη0.le (by linarith))
    (g := 2 * η * (1807 / 94400)) (by positivity) (by linarith) (normGap_shearKernel hη0.le hη1)
    F hF Fterm hε hTV hE (a := 1 / 10) (by norm_num) (by norm_num) (s := 84 * q) (by positivity)
  rw [← hx] at hj1
  rw [← hT] at hj2
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  norm_num at l2a l2b
  set ℓ := Real.log 2 with hℓ
  have lg := log_gap_le
  have l11 := log_eleven_le
  have l84 := log_eighty_four_le
  set lam0 := Real.log (94400 / 1807) with hlam0
  have e1 : ℓ / (2 * η * (1807 / 94400)) = q * (ℓ * (94400 / 1807)) := by rw [hηq]; field_simp
  have e2 : Real.log (M / (2 * η * (1807 / 94400))) = m + lam0 := by
    rw [hm, hlam0, ← Real.log_mul (by positivity) (by norm_num)]
    congr 1; rw [hηq]; field_simp
  have e3 : (m + lam0) / (2 * η * (1807 / 94400)) = q * ((m + lam0) * (94400 / 1807)) := by
    rw [hηq]; field_simp
  have e4 : Real.log ((1 + 1 / (1 / 10)) * M) = Real.log 11 + Real.log M := by
    rw [← Real.log_mul (by norm_num) hM0.ne']; norm_num
  have e5 : Real.log (84 * q) = Real.log 84 + Real.log q :=
    Real.log_mul (by norm_num) hq0.ne'
  have e6 : q * (ℓ * (94400 / 1807)) / (84 * q) = ℓ * (94400 / 1807) / 84 := by field_simp
  have e7 : (q * ((m + lam0) * (94400 / 1807)) + 1) / (84 * q)
      ≤ (m + lam0) * (94400 / 1807) / 84 + 1 / 84 := by
    rw [add_div]
    refine add_le_add (le_of_eq (by field_simp)) ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [e1, e2, e3, e4, e5, e6] at hj1
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have f1 : (M : ℝ) * j / (η / 2) = q * (4 * M * j) := by rw [hηq]; field_simp; norm_num
  have f2 : 2 * (2 * η * (1807 / 94400)) / (η / 2) = 8 * (1807 / 94400) := by field_simp; norm_num
  have f3 : (1 : ℝ) / 10 / (η / 2) = q * (4 / 10) := by rw [hηq]; field_simp; norm_num
  refine shear_arith (M := M) (x := x) (m := m) (T := T) (j := j) (ℓ := ℓ) (lam0 := lam0)
    hM' hq1 hx0 hm0 hT0 hj0 (by linarith) (by linarith) lg ?_ fun hj => ?_
  · linarith
  · have hB := hj2 (Nat.cast_pos.1 hj)
    rw [e1, e2, e3, f1, f2, f3] at hB
    linarith

/-- **(3) The slope in `log(1/ε)`, from below**: `M ≥ 1`, `0 < η ≤ 1/2`, `g = 1807/94400`. For every
`σ < (1/(2η)) (4M − log 2/g)/(2 log 2)`, `leastTime ≥ σ log(1/ε)` for all small `ε > 0`. -/
theorem shearKernel_eventually_ge {M : ℝ≥0} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {σ : ℝ} (hσ : σ < 1 / (2 * η) * ((4 * M - Real.log 2 / (1807 / 94400)) / (2 * Real.log 2))) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ENNReal.ofReal (σ * Real.log (1 / ε))
      ≤ leastTime (shearKernel η) volume (squareTarget M) (ENNReal.ofReal ε) := by
  haveI := isMarkovKernel_shearKernel hη0.le (by linarith : η ≤ 1)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlim : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simp_rw [one_div, Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt σ 0 with hσ0 | hσ0
  · filter_upwards [hlim.eventually_ge_atTop 0] with ε hx
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hσ0 hx)]
    exact zero_le
  set g : ℝ := 2 * η * (1807 / 94400) with hg
  have hg0 : 0 < g := by positivity
  set S : ℝ := M / (η / 2) - Real.log 2 / g with hS
  have hSe : 1 / (2 * η) * ((4 * M - Real.log 2 / (1807 / 94400)) / (2 * Real.log 2))
      = S / (2 * Real.log 2) := by
    rw [hS, hg]; field_simp; norm_num
  rw [hSe] at hσ
  -- choose the clipping parameter and the scale of `log log`
  obtain ⟨t, ht0, ht1, htσ⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      σ < S / ((1 + t) * (2 * Real.log 2 + Real.log 2 / g * t)) := by
    have hc : ContinuousAt
        (fun t : ℝ => S / ((1 + t) * (2 * Real.log 2 + Real.log 2 / g * t))) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp only [add_zero, mul_zero, one_mul]; positivity
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, σ < S / ((1 + t) * (2 * Real.log 2 + Real.log 2 / g * t)) := by
      refine hc.eventually_const_lt ?_
      simpa using hσ
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, σ < S / ((1 + t) * (2 * Real.log 2 + Real.log 2 / g * t)) :=
      h1.filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
    obtain ⟨t, h4, h5⟩ := (h2.and h3).exists
    exact ⟨t, h5.1, h5.2, h4⟩
  set κ : ℝ := 2 * Real.log 2 + Real.log 2 / g * t with hκ
  have hκ0 : 0 < κ := by positivity
  have hS0 : 0 < S := by
    by_contra hcon
    have h' : S / ((1 + t) * κ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) (by positivity)
    linarith
  set B : ℝ := Real.log (M / g) / g + 1 with hB
  set K : ℝ := Real.log ((1 + 1 / t) * M) + (B / (1 / t) + Real.log (1 / t) - 1) with hK
  set R : ℝ := B - Real.log 2 / g + 2 + 2 * g / (η / 2) + t / (η / 2) with hR
  set σ' : ℝ := S / ((1 + t) * κ) with hσ'
  have hev := hlim.eventually_ge_atTop (max (K + 1) ((σ' * K + |R|) / (σ' - σ)))
  filter_upwards [hev, self_mem_nhdsWithin] with ε hx hε
  have hε0 : (0 : ℝ) < ε := hε
  set x := Real.log (1 / ε) with hxdef
  refine le_iInf fun F => le_iInf fun Fterm => le_iInf fun hF => le_iInf fun hTV => ?_
  by_cases hE : ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) = ∞
  · rw [hE]; exact le_top
  refine ENNReal.ofReal_le_of_le_toReal ?_
  obtain ⟨j, hj1, hj2⟩ := exists_scale_bound hM (p := η / 2) (by positivity) (by linarith)
    (squareStep_shearKernel M hη0.le (by linarith)) (bind_shearKernel hη0.le (by linarith))
    (g := g) hg0 (by rw [hg]; linarith) (normGap_shearKernel hη0.le hη1)
    F hF Fterm hε0 hTV hE ht0 ht1 (s := 1 / t) (by positivity)
  set T := (∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)).toReal
  have e1 : 2 * Real.log 2 + Real.log 2 / g / (1 / t) = κ := by rw [hκ]; field_simp
  rw [e1] at hj1
  have hj3 : x - K ≤ κ * j := by rw [hK]; linarith
  have hxK : K + 1 ≤ x := (le_max_left _ _).trans hx
  have hjpos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h' | h'
    · rw [h', Nat.cast_zero, mul_zero] at hj3; linarith
    · exact h'
  have h1 := hj2 hjpos
  have h2 : S * j ≤ (1 + t) * (T - 1) + R := by
    have e2 : S * j = M * j / (η / 2) - j * (Real.log 2 / g) := by rw [hS]; ring
    rw [e2, hR]; linarith
  have h3 : σ' * (x - K) * (1 + t) ≤ S * j := by
    have e3 : S * j = σ' * (κ * j) * (1 + t) := by rw [hσ']; field_simp
    rw [e3]
    have : 0 ≤ σ' := by positivity
    gcongr
  have hx2 : (σ' * K + |R|) / (σ' - σ) ≤ x := (le_max_right _ _).trans hx
  have hd : 0 < σ' - σ := sub_pos.2 htσ
  rw [div_le_iff₀ hd] at hx2
  have h4 : (1 + t) * (σ' * (x - K)) ≤ (1 + t) * (T + |R|) := by
    have h5 := le_abs_self R
    have h6 : 0 ≤ t * |R| := by positivity
    linarith
  have h5 := le_of_mul_le_mul_left h4 (by linarith : 0 < 1 + t)
  linarith

/-- The upper bound, every `η`: `EGF.hasQuantSampler_clipped_uniform` at the gap `g' = 2ηg`,
`g = 1807/94400`: `leastTime ≤ 1 + ε + (M − 1)(1/g' + ⌈log(1/(2εg'))/(2g')⌉)`, `M ≥ 1`,
`0 < η ≤ 1/2`, `ε > 0`. -/
theorem leastTime_shearKernel_le {M : ℝ≥0} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    leastTime (shearKernel η) volume (squareTarget M) (ENNReal.ofReal ε) ≤ ENNReal.ofReal
      (1 + ε + (M - 1) * (1 / (2 * η * (1807 / 94400)) + ⌈1 / (2 * (2 * η * (1807 / 94400)))
        * Real.log (1 / (2 * ε * (2 * η * (1807 / 94400))))⌉₊)) := by
  haveI := isMarkovKernel_shearKernel hη0.le (by linarith : η ≤ 1)
  obtain ⟨hP, hle, -⟩ := squareTarget_spec hM
  obtain ⟨F, hF, hQ, hE⟩ := hasQuantSampler_clipped_uniform _ (by positivity)
    (normGap_shearKernel hη0.le hη1) hle hε
  exact (iInf₂_le_of_le F _ (iInf₂_le_of_le hF hQ.2.2.2.2.2.1 le_rfl)).trans hE

/-- **(3) The order `M log(1/ε)/(2η)` on both sides**, with absolute constants, uniformly in
`0 < η ≤ 1/2`, in two ranges: `M ≥ 10` and `ε ≤ (2η/M)¹⁰⁰`, or `M ≥ 20` and `ε ≤ (2η/M)¹²`. The gap
of the walk is of order `η` (`normGap_shearKernel`, `gap_shearKernel_le`). -/
theorem leastTime_shearKernel_two_sided {M : ℝ≥0} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) {ε : ℝ}
    (hε : 0 < ε) (hrange : (10 ≤ M ∧ ε * (M / (2 * η)) ^ 100 ≤ 1) ∨
      (20 ≤ M ∧ ε * (M / (2 * η)) ^ 12 ≤ 1)) :
    ENNReal.ofReal (1 / (2 * η) * (1 / 20 * (M * Real.log (1 / ε))))
        ≤ leastTime (shearKernel η) volume (squareTarget M) (ENNReal.ofReal ε) ∧
      leastTime (shearKernel η) volume (squareTarget M) (ENNReal.ofReal ε)
        ≤ ENNReal.ofReal (1 / (2 * η) * (33 * (M * Real.log (1 / ε)))) := by
  have hM10 : (10 : ℝ≥0) ≤ M := by
    rcases hrange with h | h
    · exact h.1
    · exact le_trans (by norm_num) h.1
  have hM : 1 ≤ M := le_trans (by norm_num) hM10
  have hM' : (10 : ℝ) ≤ M := by exact_mod_cast hM10
  set q : ℝ := 1 / (2 * η) with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ (by positivity)]; linarith
  have hq0 : 0 < q := by linarith
  have hmq : (M : ℝ) / (2 * η) = M * q := by rw [hq]; ring
  have hηq : 2 * η = 1 / q := by rw [hq]; field_simp
  rw [hmq] at hrange
  set x := Real.log (1 / ε) with hx
  set m := Real.log (M * q) with hm
  have hMq : (M : ℝ) ≤ M * q := le_mul_of_one_le_right (by linarith) hq1
  have hpow : ∀ n : ℕ, ε * (M * q) ^ n ≤ 1 → n * m ≤ x := fun n hn => by
    rw [hm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by rwa [le_div_iff₀ hε, mul_comm])
  have l2 := Real.log_two_gt_d9
  have hlog8 : 3 * Real.log 2 = Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  -- `m ≥ 2.3` in the first range, `m ≥ 2.99` in the second
  have hr : (10 ≤ (M : ℝ) ∧ 100 * m ≤ x ∧ 23 / 10 ≤ m) ∨
      (20 ≤ (M : ℝ) ∧ 12 * m ≤ x ∧ 299 / 100 ≤ m) := by
    have key : ∀ (y : ℝ) (n k : ℕ), 0 < y → y ≤ M * q → (2 : ℝ) ^ k ≤ y ^ n →
        k * Real.log 2 ≤ n * m := fun y n k hy hyM h => by
      rw [← Real.log_pow, hm, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (h.trans (pow_le_pow_left₀ hy.le hyM n))
    rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨hM', by simpa using hpow 100 h2, ?_⟩
      have h := key 10 28 93 (by norm_num) (by linarith) (by norm_num)
      push_cast at h; norm_num at l2; linarith
    · right
      have h1' : (20 : ℝ) ≤ M := by exact_mod_cast h1
      refine ⟨h1', by simpa using hpow 12 h2, ?_⟩
      have h := key 20 28 121 (by norm_num) (by linarith) (by norm_num)
      push_cast at h; norm_num at l2; linarith
  have hm0 : 0 ≤ m := by rcases hr with h | h <;> linarith [h.2.2]
  have hx0 : 0 ≤ x := by rcases hr with h | h <;> linarith [h.2.1, h.2.2]
  have hε1 : ε ≤ 1 := by
    by_contra hcon
    have h1 : x < 0 := by
      rw [hx, one_div, Real.log_inv]
      linarith [Real.log_pos (not_le.1 hcon)]
    linarith
  constructor
  · refine le_iInf fun F => le_iInf fun Fterm => le_iInf fun hF => le_iInf fun hTV => ?_
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (shearKernel_lintegral_stopTime_ge hM hη0 hη1 F hF Fterm hε hε1 hTV)
    rw [hmq, ← hq, ← hx, ← hm]
    refine mul_le_mul_of_nonneg_left ?_ hq0.le
    rcases hr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have a1 : 188 / 100 * x ≤ 2 * x - 4 * m - 17 := by linarith
      have a2 : (94 / 1000 : ℝ) * M ≤ M - 906 / 100 := by linarith
      have a3 : (94 / 1000 * M) * (188 / 100 * x) ≤ (M - 906 / 100) * (2 * x - 4 * m - 17) :=
        mul_le_mul a2 a1 (by linarith) (by linarith)
      have a4 : 10 * x ≤ M * x := by gcongr
      linarith
    · have a1 : 119 / 100 * x ≤ 2 * x - 4 * m - 17 := by linarith
      have a2 : (547 / 1000 : ℝ) * M ≤ M - 906 / 100 := by linarith
      have a3 : (547 / 1000 * M) * (119 / 100 * x) ≤ (M - 906 / 100) * (2 * x - 4 * m - 17) :=
        mul_le_mul a2 a1 (by linarith) (by linarith)
      have a4 : 20 * x ≤ M * x := by gcongr
      linarith
  · refine (leastTime_shearKernel_le hM hη0 hη1 hε).trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : 1 / (2 * η * (1807 / 94400)) = q * (94400 / 1807) := by rw [hηq]; field_simp
    have e2 : 1 / (2 * (2 * η * (1807 / 94400))) = q * (94400 / 1807 / 2) := by
      rw [hηq]; field_simp
    have lg := log_gap_le
    have e3 : Real.log (1 / (2 * ε * (2 * η * (1807 / 94400)))) ≤ x + m + 3957 / 1000 := by
      have e4 : 1 / (2 * ε * (2 * η * (1807 / 94400))) ≤ 1 / ε * (M * q) * (94400 / 1807) := by
        rw [hηq]
        have h1 : 1 / (2 * ε * (1 / q * (1807 / 94400)))
            = 1 / ε * (1 / 2 * q) * (94400 / 1807) := by
          field_simp
        rw [h1]
        gcongr
        linarith
      refine (Real.log_le_log (by positivity) e4).trans ?_
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity)]
      linarith
    rw [e1, e2]
    have hce : (⌈q * (94400 / 1807 / 2)
        * Real.log (1 / (2 * ε * (2 * η * (1807 / 94400))))⌉₊ : ℝ)
        ≤ q * (94400 / 1807 / 2) * (x + m + 3957 / 1000) + 1 := by
      have h1 : ⌈q * (94400 / 1807 / 2) * Real.log (1 / (2 * ε * (2 * η * (1807 / 94400))))⌉₊
          ≤ ⌈q * (94400 / 1807 / 2) * (x + m + 3957 / 1000)⌉₊ := Nat.ceil_mono (by gcongr)
      refine le_trans (by exact_mod_cast h1) (Nat.ceil_lt_add_one (by positivity)).le
    have hfin : 94400 / 1807 + 94400 / 1807 / 2 * (x + m + 3957 / 1000) + 1 ≤ 329 / 10 * x := by
      rcases hr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
    have h2x : 2 ≤ x := by rcases hr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
    calc _ ≤ 1 + 1 + (M - 1) * (q * (94400 / 1807)
          + (q * (94400 / 1807 / 2) * (x + m + 3957 / 1000) + 1)) := by
          have : (0 : ℝ) ≤ M - 1 := by linarith
          gcongr
      _ ≤ q * 2 + (M - 1) * (q * (94400 / 1807)
          + (q * (94400 / 1807 / 2) * (x + m + 3957 / 1000) + q * 1)) := by
          have : (0 : ℝ) ≤ M - 1 := by linarith
          gcongr <;> linarith
      _ = q * (2 + (M - 1) * (94400 / 1807 + 94400 / 1807 / 2 * (x + m + 3957 / 1000) + 1)) := by
          ring
      _ ≤ q * (x + (M - 1) * (329 / 10 * x)) := by
          have : (0 : ℝ) ≤ M - 1 := by linarith
          gcongr
      _ ≤ _ := by
          gcongr
          nlinarith

/-- `log(1/ε) → ∞` as `ε → 0⁺`. -/
theorem tendsto_log_one_div : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
  simp_rw [one_div, Real.log_inv]
  exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- **(3) The slope in `log(1/ε)`, from above**: `M ≥ 1`, `0 < η ≤ 1/2`, `g = 1807/94400`. For every
`σ > (1/(2η)) (M − 1)/(2g)`, `leastTime ≤ σ log(1/ε)` for all small `ε > 0`. -/
theorem shearKernel_eventually_le {M : ℝ≥0} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {σ : ℝ} (hσ : 1 / (2 * η) * ((M - 1) / (2 * (1807 / 94400))) < σ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, leastTime (shearKernel η) volume (squareTarget M) (ENNReal.ofReal ε)
      ≤ ENNReal.ofReal (σ * Real.log (1 / ε)) := by
  have hM' : (0 : ℝ) ≤ M - 1 := sub_nonneg.2 (by exact_mod_cast hM)
  set g : ℝ := 2 * η * (1807 / 94400) with hg
  have hg0 : 0 < g := by positivity
  set σ₀ : ℝ := (M - 1) / (2 * g) with hσ₀
  have hσ' : σ₀ < σ := by
    refine lt_of_le_of_lt (le_of_eq ?_) hσ
    rw [hσ₀, hg]; field_simp
  set lg := |Real.log (1 / (2 * g))| with hlg
  set R : ℝ := 2 + (M - 1) * (1 / g + 1 + 1 / (2 * g) * lg) with hR
  filter_upwards [tendsto_log_one_div.eventually_ge_atTop (max 0 (R / (σ - σ₀))),
    Ioc_mem_nhdsGT one_pos] with ε hx hε
  have hε0 : 0 < ε := hε.1
  refine (leastTime_shearKernel_le hM hη0 hη1 hε0).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← hg]
  set x := Real.log (1 / ε) with hxdef
  have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
  have hx1 := (le_max_right _ _).trans hx
  rw [div_le_iff₀ (sub_pos.2 hσ')] at hx1
  have e1 : Real.log (1 / (2 * ε * g)) ≤ x + lg := by
    have e : 1 / (2 * ε * g) = 1 / ε * (1 / (2 * g)) := by field_simp
    rw [e, Real.log_mul (by positivity) (by positivity)]
    linarith [le_abs_self (Real.log (1 / (2 * g)))]
  have hlg0 : 0 ≤ lg := abs_nonneg _
  have hce : (⌈1 / (2 * g) * Real.log (1 / (2 * ε * g))⌉₊ : ℝ) ≤ 1 / (2 * g) * (x + lg) + 1 := by
    have h1 : ⌈1 / (2 * g) * Real.log (1 / (2 * ε * g))⌉₊ ≤ ⌈1 / (2 * g) * (x + lg)⌉₊ :=
      Nat.ceil_mono (by gcongr)
    exact le_trans (by exact_mod_cast h1) (Nat.ceil_lt_add_one (by positivity)).le
  calc _ ≤ 1 + 1 + (M - 1) * (1 / g + (1 / (2 * g) * (x + lg) + 1)) := by
        gcongr; exact hε.2
    _ = σ₀ * x + R := by rw [hσ₀, hR]; field_simp; ring
    _ ≤ σ * x := by linarith

/-- `log 2/g ≤ 36.24`: the threshold `log 2/(4g) = 9.0527…` is below `9.06`. -/
theorem threshold_le : Real.log 2 / (1807 / 94400) < 3624 / 100 := by
  have l2 := Real.log_two_lt_d9
  rw [div_lt_iff₀ (by norm_num)]; norm_num at l2 ⊢; linarith

/-- **`leastTime → ∞` as `ε → 0`** for `M > log 2/(4g) = 9.0527…`, `0 < η ≤ 1/2`. -/
theorem shearKernel_tendsto_top {M : ℝ≥0} (hM : 1 ≤ M)
    (hthr : Real.log 2 / (1807 / 94400) < 4 * M) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    Tendsto (fun ε : ℝ => leastTime (shearKernel η) volume (squareTarget M) (ENNReal.ofReal ε))
      (𝓝[>] 0) (𝓝 ∞) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : 0 < 1 / (2 * η) * ((4 * M - Real.log 2 / (1807 / 94400)) / (2 * Real.log 2)) :=
    mul_pos (by positivity) (div_pos (by linarith) (by positivity))
  obtain ⟨σ, hσ0, hσ⟩ := exists_between hS
  have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (σ * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_log_one_div.const_mul_atTop hσ0)
  exact tendsto_nhds_top_mono h1 (shearKernel_eventually_ge hM hη0 hη1 hσ)

/-- **No exact flow in finite mean time** for `M > log 2/(4g) = 9.0527…`, `0 < η ≤ 1/2`: every flow
with this policy from `F_init = λ` whose `s_τ` has the law `λ(· | square)` has `𝔼τ = ∞`. -/
theorem shearKernel_exact_eq_top {M : ℝ≥0} (hM : 1 ≤ M)
    (hthr : Real.log 2 / (1807 / 94400) < 4 * M) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (F : GenerativeFlow (UnitAddTorus (Fin 2))) (hF : F.policy = shearKernel η)
    (Fterm : Measure (UnitAddTorus (Fin 2)))
    (hlaw : (F.pathLaw volume Fterm).map sampledState = squareTarget M) :
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) = ∞ := by
  obtain ⟨hP, -, -⟩ := squareTarget_spec hM
  refine top_le_iff.1 (le_of_tendsto (shearKernel_tendsto_top hM hthr hη0 hη1)
    (Eventually.of_forall fun ε => ?_))
  refine iInf₂_le_of_le F Fterm (iInf₂_le_of_le hF ?_ le_rfl)
  rw [hlaw, tvDist_eq_sub_univ rfl, Measure.sub_self]
  exact zero_le

/-- **`leastTime = Θ(log(1/ε))` as `ε → 0⁺`**, `M > log 2/(4g) = 9.0527…` and `η` fixed. -/
theorem shearKernel_isTheta {M : ℝ≥0} (hM : 1 ≤ M)
    (hthr : Real.log 2 / (1807 / 94400) < 4 * M) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    (fun ε : ℝ => (leastTime (shearKernel η) volume (squareTarget M) (ENNReal.ofReal ε)).toReal)
      =Θ[𝓝[>] 0] fun ε : ℝ => Real.log (1 / ε) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : 0 < 1 / (2 * η) * ((4 * M - Real.log 2 / (1807 / 94400)) / (2 * Real.log 2)) :=
    mul_pos (by positivity) (div_pos (by linarith) (by positivity))
  obtain ⟨σ, hσ0, hσ⟩ := exists_between hS
  obtain ⟨σ', hσ'⟩ := exists_gt (1 / (2 * η) * ((M - 1) / (2 * (1807 / 94400))))
  have hM' : (0 : ℝ) ≤ M - 1 := sub_nonneg.2 (by exact_mod_cast hM)
  have hσ'0 : 0 < σ' := lt_of_le_of_lt (by positivity) hσ'
  constructor
  · refine Asymptotics.IsBigO.of_bound σ' ?_
    filter_upwards [shearKernel_eventually_le hM hη0 hη1 hσ',
      tendsto_log_one_div.eventually_ge_atTop 0] with ε h hx
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hx]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  · refine Asymptotics.IsBigO.of_bound (1 / σ) ?_
    filter_upwards [shearKernel_eventually_ge hM hη0 hη1 hσ,
      shearKernel_eventually_le hM hη0 hη1 hσ',
      tendsto_log_one_div.eventually_ge_atTop 0] with ε h h' hx
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hx,
      one_div_mul_eq_div, le_div_iff₀ hσ0, mul_comm]
    have h1 := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h') h
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1

end Numbers

/-! ## (4) Uniform weights: the statements at `η = 1/2`, and side by side -/

section Uniform

/-- **(3) Uniform weights need `log(1/ε)`, with the factor `M`.** Minimal four moves, uniform
weights `1/4`, **zero translations**, `F_init = λ`, target `λ(· | square)` of density `M ≥ 1`,
`0 < ε ≤ 1`: every flow with this policy, whatever its outflow and stopping density, with
`TV(s_τ, target) ≤ ε` has
`𝔼τ ≥ (M − 9.06)(2 log(1/ε) − 4 log M − 17) − 48 log M − 159`
(informative for `M > 9.06` and `ε` small). -/
theorem square_lintegral_stopTime_ge_log {M : ℝ≥0} (hM : 1 ≤ M)
    (F : GenerativeFlow (UnitAddTorus (Fin 2))) (hF : F.policy = torusUniformKernel minimalMoves 0)
    (Fterm : Measure (UnitAddTorus (Fin 2))) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hTV : tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget M)
      ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal ((M - 906 / 100) * (2 * Real.log (1 / ε) - 4 * Real.log M - 17)
        - 48 * Real.log M - 159)
      ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := by
  have h := shearKernel_lintegral_stopTime_ge hM (η := 1 / 2) (by norm_num) le_rfl F
    (hF.trans shearKernel_half.symm) Fterm hε hε1 hTV
  have e : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rwa [e, div_one, div_one, one_mul] at h

/-- **The form to compute with**, same data, `ε ≥ 0`: every `k ∈ ℕ`, `a ∈ (0, 1]` and
`n ≥ (k log 2 + log(M/g))/g + 1` with `ε n 4ᵏ(1 + 1/a)M ≤ 1` give
`𝔼τ ≥ 1 + (4M(k + 1) − n − 2 − 8g − 4a)/(1 + a)`, `g = 1807/94400`. -/
theorem square_lintegral_stopTime_ge_scales {M : ℝ≥0} (hM : 1 ≤ M)
    (F : GenerativeFlow (UnitAddTorus (Fin 2))) (hF : F.policy = torusUniformKernel minimalMoves 0)
    (Fterm : Measure (UnitAddTorus (Fin 2))) {ε : ℝ} (hε : 0 ≤ ε)
    (hTV : tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget M)
      ≤ ENNReal.ofReal ε) (k : ℕ) {a n : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hn : (k * Real.log 2 + Real.log (M * (94400 / 1807))) * (94400 / 1807) + 1 ≤ n)
    (hk : ε * (n * 4 ^ k * ((1 + 1 / a) * M)) ≤ 1) :
    ENNReal.ofReal (1 + (4 * M * (k + 1) - n - 2 - 8 * (1807 / 94400) - 4 * a) / (1 + a))
      ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := by
  haveI := isMarkovKernel_shearKernel (η := 1 / 2) (by norm_num) (by norm_num)
  by_cases hE : ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) = ∞
  · rw [hE]; exact le_top
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have hn' : k * (Real.log 2 / (2 * (1 / 2) * (1807 / 94400)))
      + (Real.log (M / (2 * (1 / 2) * (1807 / 94400))) / (2 * (1 / 2) * (1807 / 94400)) + 1)
      ≤ n := by
    refine le_trans (le_of_eq ?_) hn
    have e : (M : ℝ) / (2 * (1 / 2) * (1807 / 94400)) = M * (94400 / 1807) := by field_simp
    rw [e]; field_simp; ring
  have h := square_dual_bound' hM (p := 1 / 2 / 2) (by norm_num) (by norm_num)
    (squareStep_shearKernel M (by norm_num) (by norm_num))
    (bind_shearKernel (by norm_num) (by norm_num)) (g := 2 * (1 / 2) * (1807 / 94400))
    (by norm_num) (by norm_num) (normGap_shearKernel (by norm_num) le_rfl) F
    (hF.trans shearKernel_half.symm) Fterm hε hTV hE k ha0 ha1 (le_trans (by gcongr) hk)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
  set T := (∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)).toReal
  have e1 : (M : ℝ) * (k + 1) / (1 / 2 / 2) = 4 * M * (k + 1) := by ring
  have e2 : a / (1 / 2 / 2) = 4 * a := by ring
  rw [e1, e2] at h
  linarith

/-- **(3) Uniform weights as `ε → 0`, `M ≥ 9.06` fixed**, minimal four moves, **zero translations**,
`F_init = λ`, target `λ(· | square)` of density `M`, `g = 1807/94400`:
* the least `𝔼τ` within `ε` tends to `∞`, and is `Θ(log(1/ε))`;
* no flow with this policy and `𝔼τ < ∞` samples the target exactly (stated: exact ⟹ `𝔼τ = ∞`);
* `leastTime ≥ σ log(1/ε)` eventually, for every `σ < (4M − log 2/g)/(2 log 2)`;
* `leastTime ≤ σ log(1/ε)` eventually, for every `σ > (M − 1)/(2g)`. -/
theorem square_uniform_leastTime {M : ℝ≥0} (hM : 906 / 100 ≤ M) :
    Tendsto (fun ε : ℝ => leastTime (torusUniformKernel minimalMoves 0) volume (squareTarget M)
        (ENNReal.ofReal ε)) (𝓝[>] 0) (𝓝 ∞) ∧
    ((fun ε : ℝ => (leastTime (torusUniformKernel minimalMoves 0) volume (squareTarget M)
        (ENNReal.ofReal ε)).toReal) =Θ[𝓝[>] 0] fun ε : ℝ => Real.log (1 / ε)) ∧
    (∀ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
      F.policy = torusUniformKernel minimalMoves 0 →
      (F.pathLaw volume Fterm).map sampledState = squareTarget M →
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) = ∞) ∧
    (∀ σ : ℝ, σ < (4 * M - Real.log 2 / (1807 / 94400)) / (2 * Real.log 2) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ENNReal.ofReal (σ * Real.log (1 / ε))
        ≤ leastTime (torusUniformKernel minimalMoves 0) volume (squareTarget M)
          (ENNReal.ofReal ε)) ∧
    ∀ σ : ℝ, (M - 1) / (2 * (1807 / 94400)) < σ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, leastTime (torusUniformKernel minimalMoves 0) volume (squareTarget M)
          (ENNReal.ofReal ε) ≤ ENNReal.ofReal (σ * Real.log (1 / ε)) := by
  have hM1 : (1 : ℝ≥0) ≤ M := by
    refine le_trans ?_ hM
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hM' : (906 / 100 : ℝ) ≤ M := by exact_mod_cast hM
  have hthr : Real.log 2 / (1807 / 94400) < 4 * (M : ℝ) := by linarith [threshold_le]
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have e : (1 : ℝ) / (2 * (1 / 2)) = 1 := by norm_num
  rw [← shearKernel_half]
  refine ⟨shearKernel_tendsto_top hM1 hthr h0 le_rfl, shearKernel_isTheta hM1 hthr h0 le_rfl,
    fun F Fterm hF hlaw => shearKernel_exact_eq_top hM1 hthr h0 le_rfl F hF Fterm hlaw,
    fun σ hσ => shearKernel_eventually_ge hM1 h0 le_rfl (by rwa [e, one_mul]),
    fun σ hσ => shearKernel_eventually_le hM1 h0 le_rfl (by rwa [e, one_mul])⟩

/-- **(3) `M log(1/ε)` on both sides at uniform weights**, same data: if `M ≥ 10` and `ε ≤ M⁻¹⁰⁰`,
or `M ≥ 20` and `ε ≤ M⁻¹²`, then `M log(1/ε)/20 ≤ leastTime ≤ 33 M log(1/ε)`. -/
theorem square_uniform_two_sided {M : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hrange : (10 ≤ M ∧ ε * (M : ℝ) ^ 100 ≤ 1) ∨ (20 ≤ M ∧ ε * (M : ℝ) ^ 12 ≤ 1)) :
    ENNReal.ofReal (1 / 20 * (M * Real.log (1 / ε)))
        ≤ leastTime (torusUniformKernel minimalMoves 0) volume (squareTarget M)
          (ENNReal.ofReal ε) ∧
      leastTime (torusUniformKernel minimalMoves 0) volume (squareTarget M) (ENNReal.ofReal ε)
        ≤ ENNReal.ofReal (33 * (M * Real.log (1 / ε))) := by
  have e : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have h := leastTime_shearKernel_two_sided (M := M) (η := 1 / 2) (by norm_num) le_rfl hε
    (by rwa [e, div_one])
  rwa [shearKernel_half, e, div_one, one_mul, one_mul] at h

set_option exponentiation.threshold 1000 in
theorem log_ten_le : Real.log 10 ≤ 2303 / 1000 := by
  have h := log_mul_le_of_pow_le (x := 10) (by norm_num) (n := 59) (m := 196) (by norm_num)
  have l2 := Real.log_two_lt_d9
  push_cast at h; norm_num at l2 h ⊢; linarith

set_option exponentiation.threshold 1000 in
/-- **Instance, `M = 10`, `ε = 10⁻¹⁰⁰`**: every flow with the uniform weights has `𝔼τ ≥ 290`
(`k = 155`, `a = 1/50`). -/
theorem square_ten_tiny (F : GenerativeFlow (UnitAddTorus (Fin 2)))
    (hF : F.policy = torusUniformKernel minimalMoves 0) (Fterm : Measure (UnitAddTorus (Fin 2)))
    (hTV : tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget 10)
      ≤ ENNReal.ofReal (1 / 10 ^ 100)) :
    ENNReal.ofReal 290 ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := by
  have l2 := Real.log_two_lt_d9
  have lg := log_gap_le
  have l10 := log_ten_le
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (square_lintegral_stopTime_ge_scales (by norm_num)
    F hF Fterm (by positivity) hTV 155 (a := 1 / 50) (n := 5942) (by norm_num) (by norm_num) ?_ ?_)
  · push_cast; norm_num
  · push_cast
    rw [Real.log_mul (by norm_num) (by norm_num)]
    norm_num at l2 lg ⊢; linarith
  · push_cast; norm_num

set_option exponentiation.threshold 1000 in
/-- **Instance, both sides, `M = 100`, `ε = 10⁻¹⁰`**: `2184 ≤ leastTime ≤ 73186` at uniform weights
(`k = 7`, `a = 1/7` on the left). -/
theorem square_hundred_two_sided :
    ENNReal.ofReal 2184 ≤ leastTime (torusUniformKernel minimalMoves 0) volume (squareTarget 100)
        (ENNReal.ofReal (1 / 10 ^ 10)) ∧
      leastTime (torusUniformKernel minimalMoves 0) volume (squareTarget 100)
        (ENNReal.ofReal (1 / 10 ^ 10)) ≤ ENNReal.ofReal 73186 := by
  have l2 := Real.log_two_lt_d9
  constructor
  · have lg := log_gap_le
    have l10 := log_ten_le
    refine le_iInf fun F => le_iInf fun Fterm => le_iInf fun hF => le_iInf fun hTV => ?_
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (square_lintegral_stopTime_ge_scales (by norm_num) F hF Fterm (by positivity) hTV 7
        (a := 1 / 7) (n := 702) (by norm_num) (by norm_num) ?_ ?_)
    · push_cast; norm_num
    · push_cast
      rw [Real.log_mul (by norm_num) (by norm_num), show (100 : ℝ) = 10 ^ 2 by norm_num,
        Real.log_pow]
      norm_num at l2 lg ⊢; linarith
    · push_cast; norm_num
  · have h := leastTime_shearKernel_le (M := 100) (by norm_num) (η := 1 / 2) (by norm_num) le_rfl
      (ε := 1 / 10 ^ 10) (by positivity)
    rw [shearKernel_half] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hc : ⌈1 / (2 * (2 * (1 / 2) * (1807 / 94400)))
        * Real.log (1 / (2 * (1 / 10 ^ 10) * (2 * (1 / 2) * (1807 / 94400))))⌉₊ ≤ 687 := by
      have h1 := log_mul_le_of_pow_le (x := 94400 / 1807 * (5 * 10 ^ 9)) (by norm_num) (n := 14)
        (m := 531) (by norm_num)
      rw [Nat.ceil_le, show (1 / (2 * (1 / 10 ^ 10) * (2 * (1 / 2) * (1807 / 94400))) : ℝ)
        = 94400 / 1807 * (5 * 10 ^ 9) by norm_num]
      push_cast at h1 ⊢
      norm_num at l2 h1 ⊢; linarith
    have hc' : ((⌈1 / (2 * (2 * (1 / 2) * (1807 / 94400)))
        * Real.log (1 / (2 * (1 / 10 ^ 10) * (2 * (1 / 2) * (1807 / 94400))))⌉₊ : ℕ) : ℝ)
        ≤ 687 := by
      exact_mod_cast hc
    have := mul_le_mul_of_nonneg_left hc' (by norm_num : (0 : ℝ) ≤ 100 - 1)
    push_cast
    norm_num at this ⊢; linarith

/-- **(4) The separation**: minimal four moves, **zero translations**, `F_init = λ`, target
`λ(· | square)` of density `10` on its square.
* Uniform weights, every outflow and every stopping density: `𝔼τ ≥ 33.129` within `1/100` of the
  target, `𝔼τ ≥ 290` within `10⁻¹⁰⁰`, and none with `𝔼τ < ∞` samples it exactly (stated:
  exact ⟹ `𝔼τ = ∞`); one such flow is within `1/100` with `𝔼τ ≤ 2229.51`.
* State-dependent weights on the same moves: one flow, exactly flow matching, samples the target
  exactly with `𝔼τ ≤ 16.34`. -/
theorem square_table :
    (∀ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
      F.policy = torusUniformKernel minimalMoves 0 →
      (tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget 10)
          ≤ ENNReal.ofReal (1 / 100) →
        ENNReal.ofReal (33 + 129 / 1000)
          ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)) ∧
      (tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget 10)
          ≤ ENNReal.ofReal (1 / 10 ^ 100) →
        ENNReal.ofReal 290 ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)) ∧
      ((F.pathLaw volume Fterm).map sampledState = squareTarget 10 →
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) = ∞)) ∧
    (∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
      F.policy = torusUniformKernel minimalMoves 0 ∧
      tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget 10)
        ≤ ENNReal.ofReal (1 / 100) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ≤ ENNReal.ofReal (2229 + 51 / 100)) ∧
    ∃ F : GenerativeFlow (UnitAddTorus (Fin 2)),
      (∃ α, IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) 0) α) ∧
      F.outflow ≪ volume ∧ F.IsFlowMatching volume (squareTarget 10) ∧
      (F.pathLaw volume (squareTarget 10)).map sampledState = squareTarget 10 ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume (squareTarget 10)) ≤ ENNReal.ofReal 16.34 := by
  have h10 : (906 / 100 : ℝ≥0) ≤ 10 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  obtain ⟨hP, hle, -⟩ := squareTarget_spec (M := 10) (by norm_num)
  refine ⟨fun F Fterm hF => ⟨(square_side_by_side.1 F Fterm hF).1, square_ten_tiny F hF Fterm,
    (square_uniform_leastTime h10).2.2.1 F Fterm hF⟩, ?_, ?_⟩
  · obtain ⟨F, Fterm, h1, h2, -, h4⟩ := square_side_by_side.2
    exact ⟨F, Fterm, h1, h2, h4⟩
  · exact (minimalMoves_exact_steering_numbers (b := 0) (fun i => by
      rw [Pi.zero_apply, Pi.zero_apply, map_zero, neg_zero])).1 hle

end Uniform

end

end EGF
