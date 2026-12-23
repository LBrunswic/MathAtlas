import EGF.Sampling
import EGF.SamplingCorollaries
import EGF.UniversalityErgodic
import EGF.DefEGF
import EGF.SpectralGap.BurgerTorus
import EGF.Quant.Universality

/-!
# The sampler's length, exactly: flow matching is the conservation law of the stopping rule, under ergodicity the expected number of visits is the flow over `F_init(𝒮)`, and truncating at `t` costs at most `𝔼(τ)/(t + 1)`

`theo:sampling_theorem` — `main.tex:179` (`𝔼(τ)` at `main.tex:187`; v2 at `c48e1dd`, l.196)

`theo:negative_control` — `main.tex:322` (statement `main.tex:321–328`; v2 l.377–386)

Target `T-egf-quant-stopping` (DEC-305 (2); SYNTHESIS "Q9–Q11", Q9 "The dictionary" and
"Truncation (V4)", "For the quantitative Lean plan" B5, B6). The marks are not set here: see
SCOPE. The two assembly theorems `sampling_theorem_exact` and
`main_quantitative_sampling_truncated` contain the printed statements verbatim (through
`EGF.sampling_theorem` and `EGF.main_quantitative_sampling`) with no added hypothesis.

> If the flow-matching constraint $\Finit + \Foutstar\ForwardPolicyStar = \Fterm + \Foutstar$
> is satisfied then $\Finit(\Statespace)=\Fterm(\Statespace)$ and:
> $\mathbb E(\tau)\leq \frac{\Foutstar(\Statespace)}{\Finit(\Statespace)}+1,\quad \quad
> \underline s_\tau \sim \Fterm.$ (`main.tex:180–188`)

> Assume that $\Finit\neq 0$ and consider the sample $s_\tau$ of the generative flow Markov chain
> from $\Finit$ to $\Ftermhat$ then:
> $\TV\left(s_\tau \left\| \frac{1}{\Ftermhat(\Statespace )} \Ftermhat\right.\right) \leq
> \frac{\delta\Finit(\Statespace)}{\Ftermhat(\Statespace)}$ (`main.tex:323–326`)

Notation: `Q = F.occupation Fterm (normalize Finit)` the expected visits `A ↦ 𝔼 #{1 ≤ t ≤ τ : s_t ∈ A}`
(`lintegral_visits`), `G = F_term + F_out` (`stopBase`), `H = G/F_init(𝒮)`, `D = H − Q` the part
of the flow the sampler never traverses (`untraversed`), `λ̂` a finite invariant measure.

## What is proved (no `sorry`)

| | |
|---|---|
| `GenerativeFlow.step_sum`, `GenerativeFlow.occupation_eq_add_step` | (1) `Q = μ₀ + (cont · Q) π`, as measures |
| `occupation_le_smul_stopBase`, `untraversed`, `occupation_add_untraversed`, `step_untraversed`, `ae_stop_untraversed`, `ae_cont_untraversed`, `bind_untraversed` | (2) `Q ≤ H`, `Q + D = H`, `D` is fixed by the step, never stops, and is `π`-invariant |
| `exists_eq_smul_of_bind_eq_of_isKernelErgodic` | (3) a finite invariant `D ≪ λ̂` is `c λ̂` |
| `expectedTau_add_untraversed`, `untraversed_eq_zero_of_isKernelErgodic`, `occupation_eq_of_isKernelErgodic`, `expectedTau_eq_of_isKernelErgodic`, `lintegral_stopTime_eq_of_isKernelErgodic`, `lintegral_visits`, `lintegral_visits_eq_of_isKernelErgodic`, `sampling_theorem_exact`, `sampling_theorem_ergodic` | (4) `𝔼(τ) + D(𝒮) = F_out(𝒮)/F_init(𝒮) + 1` always; when `λ̂` is finite, invariant, ergodic and `F_term, F_out ≪ λ̂`, `D = 0`, so `𝔼(τ) = F_out(𝒮)/F_init(𝒮) + 1` and the expected visits are `(F_term + F_out)/F_init(𝒮)` |
| `StoppingBool.*` | (5) each of ergodicity, `F_out ≪ λ̂`, `F_term ≪ λ̂` is needed: one flow on `Bool` (`π = id`, `F_init = F_term = δ_true`, `F_out = δ_false`, `𝔼(τ) = 1 < 2`), three `λ̂` (`ergodicity_needed`, `outflow_ac_needed`, `fterm_ac_needed`) |
| `IsEGFErgodic.lintegral_stopTime_eq`, `minimalMoves_lintegral_stopTime_eq`, `StoppingTorus.*` | (6) EGF instances: positive weights and a finite invariant `λ̂ ~ λ`; the minimal four moves on `𝕋²`, every translation, no cited Prop; a flow with `𝔼(τ) = 2` (`StoppingTorus.lintegral_stopTime_eq_two`) |
| `bind_add_eq_of_isFlowMatching`, `outflow_eq_add_smul_of_isFlowMatching`, `outflow_univ_le_iff_essInf_eq_zero`, `div_add_one_le_div_add_one_iff`, `expectedTau_le_iff_essInf_eq_zero` | (7) two exact outflows differ by `c λ̂`, `c ∈ ℝ≥0`; least mass (least `𝔼(τ)`) iff `ess inf dF_out/dλ̂ = 0` |
| `truncatedSample`, `measurable_truncatedSample`, `truncatedSample_eq_sampledState`, `truncatedSample_eq_of_lt`, `measure_lt_stopTime_le`, `tvDist_map_le_of_eqOn_compl`, `tvDist_truncatedSample_le`, `sampling_theorem_truncated`, `main_quantitative_sampling_truncated` | (8) `P(τ > t) ≤ 𝔼(τ)/(t + 1)`; `TV(s_{τ∧t}, s_τ) ≤ P(τ > t)`; Theorems 2.1 and 3.7 for the truncated sampler |

## Hypothesis checklist

| paper / roadmap | here |
|---|---|
| `F_init`, `F_term` unnormalized, `F_term ≠ 0`, flow matching (`:180–185`) | ✓ carried; finite measures on any measurable space |
| (4) the identity (no paper statement; SYNTHESIS `[D]`) | ⚠ added, each named: `λ̂` finite, `λ̂π = λ̂`, `IsKernelErgodic π λ̂`, `F_term ≪ λ̂`, `F_out ≪ λ̂`; each needed (`StoppingBool`) |
| (7) (no paper statement) | ⚠ added: `λ̂` finite, invariant, ergodic, `λ̂ ≠ 0`, outflows `≪ λ̂` |
| (6) EGF form (no paper statement) | ⚠ added: positive weights, `λ̂` finite, `λ̂π = λ̂`, `λ̂ ≪ λ ≪ λ̂`, `F_term, F_out ≪ λ`; on `𝕋²` only `F_term, F_out ≪ λ` |
| Theorem 3.7: `F_init ≠ 0` (`:323`) | ✓ carried; truncation adds nothing |
| (8) the roadmap's `𝔼(τ)/t` | strengthened to `𝔼(τ)/(t + 1)`, every `t ≥ 0` |

## SCOPE (disclosed)

Neither label is marked: both are certified in `EGF/Sampling.lean`. This file proves
strengthenings: (4) the bound of `main.tex:187` is the identity `𝔼(τ) + D(𝒮) = F_out(𝒮)/F_init(𝒮) + 1`
with an explicit defect `D`, an equality under (4)'s hypotheses on `λ̂`; (8) the printed theorems for the sampler
stopped at `min(τ, t)`. No printed statement is shown wrong (no corrections entry, DEC-303). No tail
for `τ` beyond Markov's inequality (SYNTHESIS "What the literature does not settle" 3). Nothing is
ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-stopping` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

variable {S : Type*} [MeasurableSpace S]

/-! ## (3) A finite invariant measure under an ergodic one is a multiple of it -/

/-- **(3)** For `λ̂` finite, `λ̂π = λ̂`, `π` ergodic for `λ̂`: every finite `π`-invariant `D ≪ λ̂` is
`c λ̂`, `c` finite (`Markov.ae_eq_const_of_densityAction_eq` on `dD/dλ̂`). -/
theorem exists_eq_smul_of_bind_eq_of_isKernelErgodic (π : Kernel S S) [IsMarkovKernel π]
    {lamHat : Measure S} [IsFiniteMeasure lamHat] (hinv : lamHat.bind π = lamHat)
    (herg : IsKernelErgodic π lamHat) {D : Measure S} [IsFiniteMeasure D] (hD : D ≪ lamHat)
    (hDinv : D.bind π = D) : ∃ c : ℝ≥0, D = (c : ℝ≥0∞) • lamHat := by
  set z : S → ℝ := fun s => (D.rnDeriv lamHat s).toReal with hz
  have hzm : Measurable z := (Measure.measurable_rnDeriv D lamHat).ennreal_toReal
  have hzi : Integrable z lamHat := Measure.integrable_toReal_rnDeriv
  have hfix : Markov.densityAction π lamHat z =ᵐ[lamHat] z := by
    have h := Markov.densityAction_toReal_rnDeriv π lamHat D hD
    rw [hDinv] at h
    exact h
  obtain ⟨c, hc⟩ := Markov.ae_eq_const_of_densityAction_eq π lamHat hinv herg hzm hzi hfix
  refine ⟨Real.toNNReal c, ?_⟩
  have hr : D.rnDeriv lamHat =ᵐ[lamHat] fun _ => ENNReal.ofReal c := by
    filter_upwards [Measure.rnDeriv_lt_top D lamHat, hc] with s hs hcs
    rw [← hcs, hz, ENNReal.ofReal_toReal hs.ne]
  rw [← Measure.withDensity_rnDeriv_eq D lamHat hD, withDensity_congr_ae hr, withDensity_const]
  rfl

namespace GenerativeFlow

variable (F : GenerativeFlow S) (Finit Fterm : Measure S)

/-! ## (1) The occupation equation -/

/-- The step commutes with countable sums. -/
theorem step_sum (μs : ℕ → Measure S) :
    F.step Fterm (Measure.sum μs) = Measure.sum fun n => F.step Fterm (μs n) := by
  ext s hs
  rw [F.step_apply Fterm _ hs, Measure.sum_apply _ hs, lintegral_sum_measure]
  exact tsum_congr fun n => (F.step_apply Fterm _ hs).symm

/-- **(1) The occupation equation**: `Q = μ₀ + (cont · Q) π`, as measures. -/
theorem occupation_eq_add_step (μ₀ : Measure S) :
    F.occupation Fterm μ₀ = μ₀ + F.step Fterm (F.occupation Fterm μ₀) := by
  ext s hs
  rw [Measure.add_apply, occupation, F.step_sum, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    tsum_eq_zero_add' ENNReal.summable]
  rfl

/-! ## (2) The untraversed part of the flow -/

/-- **The untraversed part** `D := (F_term + F_out)/F_init(𝒮) − Q`. -/
noncomputable def untraversed : Measure S :=
  (Finit Set.univ)⁻¹ • F.stopBase Fterm - F.occupation Fterm (normalize Finit)

section Untraversed

variable [IsFiniteMeasure Fterm]

theorem occupation_le_smul_stopBase (hFM : F.IsFlowMatching Finit Fterm) :
    F.occupation Fterm (normalize Finit) ≤ (Finit Set.univ)⁻¹ • F.stopBase Fterm := by
  exact F.occupation_le Fterm (le_of_eq (F.normalize_add_step Finit Fterm hFM))

theorem isFiniteMeasure_smul_stopBase (hterm : Fterm ≠ 0) (hFM : F.IsFlowMatching Finit Fterm) :
    IsFiniteMeasure ((Finit Set.univ)⁻¹ • F.stopBase Fterm) := by
  have hZ := F.finit_univ_ne_zero Finit Fterm hterm hFM
  exact ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hZ))
      (measure_lt_top _ _)⟩

theorem isFiniteMeasure_untraversed (hterm : Fterm ≠ 0) (hFM : F.IsFlowMatching Finit Fterm) :
    IsFiniteMeasure (F.untraversed Finit Fterm) := by
  haveI := F.isFiniteMeasure_smul_stopBase Finit Fterm hterm hFM
  exact isFiniteMeasure_of_le _ (Measure.sub_le)

/-- `Q + D = H`. -/
theorem occupation_add_untraversed (hterm : Fterm ≠ 0) (hFM : F.IsFlowMatching Finit Fterm) :
    F.occupation Fterm (normalize Finit) + F.untraversed Finit Fterm
      = (Finit Set.univ)⁻¹ • F.stopBase Fterm := by
  haveI := F.isFiniteMeasure_smul_stopBase Finit Fterm hterm hFM
  have hle := F.occupation_le_smul_stopBase Finit Fterm hFM
  haveI := isFiniteMeasure_of_le _ hle
  rw [untraversed, add_comm]
  exact Measure.sub_add_cancel_of_le hle

/-- **(2)** The untraversed part is fixed by the step: `(cont · D) π = D`. -/
theorem step_untraversed (hterm : Fterm ≠ 0) (hFM : F.IsFlowMatching Finit Fterm) :
    F.step Fterm (F.untraversed Finit Fterm) = F.untraversed Finit Fterm := by
  haveI := F.isFiniteMeasure_smul_stopBase Finit Fterm hterm hFM
  have hle := F.occupation_le_smul_stopBase Finit Fterm hFM
  haveI := isFiniteMeasure_of_le _ hle
  set Q := F.occupation Fterm (normalize Finit) with hQdef
  set D := F.untraversed Finit Fterm
  have hQ : Q = normalize Finit + F.step Fterm Q := F.occupation_eq_add_step Fterm _
  have hQD := F.occupation_add_untraversed Finit Fterm hterm hFM
  have hH := F.normalize_add_step Finit Fterm hFM
  have e : Q + F.step Fterm D = Q + D := by
    calc Q + F.step Fterm D = normalize Finit + F.step Fterm Q + F.step Fterm D := by rw [← hQ]
      _ = normalize Finit + F.step Fterm (Q + D) := by rw [step_add, add_assoc]
      _ = Q + D := by rw [hQD, hH]
  ext s hs
  have := congrArg (fun m : Measure S => m s) e
  simp only [Measure.add_apply] at this
  exact (ENNReal.add_right_inj (measure_ne_top Q s)).1 this

/-- **(2)** The sampler never stops on the untraversed part: `stop = 0`, `D`-a.e. -/
theorem ae_stop_untraversed (hterm : Fterm ≠ 0) (hFM : F.IsFlowMatching Finit Fterm) :
    ∀ᵐ x ∂(F.untraversed Finit Fterm), F.stop Fterm x = 0 := by
  haveI := F.isFiniteMeasure_untraversed Finit Fterm hterm hFM
  set D := F.untraversed Finit Fterm
  have h1 : ∫⁻ x, F.cont Fterm x ∂D = D Set.univ := by
    have := congrArg (fun m : Measure S => m Set.univ) (F.step_untraversed Finit Fterm hterm hFM)
    simp only [F.step_apply Fterm _ MeasurableSet.univ, measure_univ, mul_one] at this
    exact this
  have h2 := F.lintegral_cont_add_stop Fterm D
  have hfin : ∫⁻ x, F.cont Fterm x ∂D ≠ ∞ := by rw [h1]; exact measure_ne_top _ _
  have h0 : ∫⁻ x, F.stop Fterm x ∂D = 0 := by
    rw [← h1] at h2
    exact (ENNReal.add_right_inj hfin).1 (h2.trans (add_zero _).symm)
  exact (lintegral_eq_zero_iff (F.measurable_stop Fterm)).1 h0

/-- **(2)** `cont = 1`, `D`-a.e. -/
theorem ae_cont_untraversed (hterm : Fterm ≠ 0) (hFM : F.IsFlowMatching Finit Fterm) :
    ∀ᵐ x ∂(F.untraversed Finit Fterm), F.cont Fterm x = 1 := by
  filter_upwards [F.ae_stop_untraversed Finit Fterm hterm hFM] with x hx
  have := F.cont_add_stop Fterm x
  rwa [hx, add_zero] at this

/-- **(2)** The untraversed part is `π`-invariant: `Dπ = D`. -/
theorem bind_untraversed (hterm : Fterm ≠ 0) (hFM : F.IsFlowMatching Finit Fterm) :
    (F.untraversed Finit Fterm).bind F.policy = F.untraversed Finit Fterm := by
  have h := F.step_untraversed Finit Fterm hterm hFM
  have hc : F.cont Fterm =ᵐ[F.untraversed Finit Fterm] 1 := F.ae_cont_untraversed Finit Fterm hterm hFM
  rwa [step, withDensity_congr_ae hc, withDensity_one] at h

/-! ## (4) The identity; `D = 0` when `λ̂` is finite, invariant and ergodic with `F_term, F_out ≪ λ̂` -/

/-- **(4) Theorem 2.1's bound with its exact defect**: `𝔼(τ) + D(𝒮) = F_out(𝒮)/F_init(𝒮) + 1`. -/
theorem expectedTau_add_untraversed (hterm : Fterm ≠ 0) (hFM : F.IsFlowMatching Finit Fterm) :
    F.expectedTau Finit Fterm + F.untraversed Finit Fterm Set.univ
      = F.outflow Set.univ / Finit Set.univ + 1 := by
  have hZ := F.finit_univ_ne_zero Finit Fterm hterm hFM
  have hZt : Finit Set.univ ≠ ∞ := by
    rw [F.mass_eq Finit Fterm hFM]; exact measure_ne_top _ _
  rw [expectedTau_eq_occupation, ← Measure.add_apply, F.occupation_add_untraversed Finit Fterm hterm hFM,
    Measure.smul_apply, smul_eq_mul, stopBase, Measure.add_apply, ← F.mass_eq Finit Fterm hFM,
    mul_add, ENNReal.inv_mul_cancel hZ hZt, div_eq_mul_inv, mul_comm, add_comm]

/-- **(4)** For `λ̂` finite, invariant, ergodic and `F_term, F_out ≪ λ̂`, the untraversed part vanishes. -/
theorem untraversed_eq_zero_of_isKernelErgodic (hterm : Fterm ≠ 0)
    (hFM : F.IsFlowMatching Finit Fterm) {lamHat : Measure S} [IsFiniteMeasure lamHat]
    (hinv : lamHat.bind F.policy = lamHat) (herg : IsKernelErgodic F.policy lamHat)
    (hterm_ac : Fterm ≪ lamHat) (hout_ac : F.outflow ≪ lamHat) :
    F.untraversed Finit Fterm = 0 := by
  haveI := F.isFiniteMeasure_untraversed Finit Fterm hterm hFM
  have hG : F.stopBase Fterm ≪ lamHat := hterm_ac.add_left hout_ac
  have hDac : F.untraversed Finit Fterm ≪ lamHat :=
    Measure.absolutelyContinuous_of_le_smul (μ := F.stopBase Fterm) Measure.sub_le |>.trans hG
  obtain ⟨c, hc⟩ := exists_eq_smul_of_bind_eq_of_isKernelErgodic F.policy hinv herg hDac
    (F.bind_untraversed Finit Fterm hterm hFM)
  by_cases hc0 : (c : ℝ≥0∞) = 0
  · rw [hc, hc0, zero_smul]
  exfalso
  have hstop := F.ae_stop_untraversed Finit Fterm hterm hFM
  rw [hc] at hstop
  have hstopG : F.stop Fterm =ᵐ[F.stopBase Fterm] 0 :=
    hG.ae_le ((Measure.absolutelyContinuous_smul hc0).ae_le hstop)
  have := F.withDensity_stop Fterm
  rw [withDensity_congr_ae hstopG, withDensity_zero] at this
  exact hterm this.symm

/-- **(4) The expected visits are the flow**, under the same hypotheses on `λ̂`: `Q = (F_term + F_out)/F_init(𝒮)`. -/
theorem occupation_eq_of_isKernelErgodic (hterm : Fterm ≠ 0)
    (hFM : F.IsFlowMatching Finit Fterm) {lamHat : Measure S} [IsFiniteMeasure lamHat]
    (hinv : lamHat.bind F.policy = lamHat) (herg : IsKernelErgodic F.policy lamHat)
    (hterm_ac : Fterm ≪ lamHat) (hout_ac : F.outflow ≪ lamHat) :
    F.occupation Fterm (normalize Finit) = (Finit Set.univ)⁻¹ • (Fterm + F.outflow) := by
  have h := F.occupation_add_untraversed Finit Fterm hterm hFM
  rwa [F.untraversed_eq_zero_of_isKernelErgodic Finit Fterm hterm hFM hinv herg hterm_ac hout_ac,
    add_zero] at h

/-- **(4) The identity**, under the same hypotheses on `λ̂`: `𝔼(τ) = F_out(𝒮)/F_init(𝒮) + 1`, on the marginals. -/
theorem expectedTau_eq_of_isKernelErgodic (hterm : Fterm ≠ 0)
    (hFM : F.IsFlowMatching Finit Fterm) {lamHat : Measure S} [IsFiniteMeasure lamHat]
    (hinv : lamHat.bind F.policy = lamHat) (herg : IsKernelErgodic F.policy lamHat)
    (hterm_ac : Fterm ≪ lamHat) (hout_ac : F.outflow ≪ lamHat) :
    F.expectedTau Finit Fterm = F.outflow Set.univ / Finit Set.univ + 1 := by
  have h := F.expectedTau_add_untraversed Finit Fterm hterm hFM
  rwa [F.untraversed_eq_zero_of_isKernelErgodic Finit Fterm hterm hFM hinv herg hterm_ac hout_ac,
    Measure.coe_zero, Pi.zero_apply, add_zero] at h

/-- **(4) The identity on the path space**, under the same hypotheses on `λ̂`: `𝔼(τ) = F_out(𝒮)/F_init(𝒮) + 1`. -/
theorem lintegral_stopTime_eq_of_isKernelErgodic [IsFiniteMeasure Finit] (hterm : Fterm ≠ 0)
    (hFM : F.IsFlowMatching Finit Fterm) {lamHat : Measure S} [IsFiniteMeasure lamHat]
    (hinv : lamHat.bind F.policy = lamHat) (herg : IsKernelErgodic F.policy lamHat)
    (hterm_ac : Fterm ≪ lamHat) (hout_ac : F.outflow ≪ lamHat) :
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)
      = F.outflow Set.univ / Finit Set.univ + 1 := by
  have hZ := F.finit_univ_ne_zero Finit Fterm hterm hFM
  have hinit : Finit ≠ 0 := fun h => hZ (by rw [h]; rfl)
  rw [F.lintegral_stopTime Finit Fterm hinit]
  exact F.expectedTau_eq_of_isKernelErgodic Finit Fterm hterm hFM hinv herg hterm_ac hout_ac

end Untraversed

/-- **The expected number of visits to `A`** on the path space, `𝔼 #{1 ≤ t ≤ τ : s_t ∈ A}`
(`ω n = (s_{n+1}, b_n)`), is `Q(A)`. -/
theorem lintegral_visits [IsFiniteMeasure Finit] (hinit : Finit ≠ 0) {A : Set S}
    (hA : MeasurableSet A) :
    ∫⁻ ω, ∑' n : ℕ, {ω : ℕ → S × Bool | (n : ℕ∞) < stopTime ω ∧ (ω n).1 ∈ A}.indicator 1 ω
        ∂(F.pathLaw Finit Fterm)
      = F.occupation Fterm (normalize Finit) A := by
  have hmeas : ∀ n : ℕ, MeasurableSet
      {ω : ℕ → S × Bool | (n : ℕ∞) < stopTime ω ∧ (ω n).1 ∈ A} := fun n =>
    (measurable_stopTime (MeasurableSet.of_discrete (s := Set.Ioi (n : ℕ∞)))).inter
      ((measurable_fst.comp (measurable_eval n)) hA)
  rw [lintegral_tsum fun n => (measurable_one.indicator (hmeas n)).aemeasurable]
  simp_rw [lintegral_indicator_one (hmeas _)]
  rw [F.occupation_apply Fterm _ hA]
  refine tsum_congr fun n => ?_
  have e : {ω : ℕ → S × Bool | (n : ℕ∞) < stopTime ω ∧ (ω n).1 ∈ A}
      = {ω | (n : ℕ∞) ≤ stopIndex ω ∧ (ω n).1 ∈ A} := by
    ext ω
    simp only [Set.mem_setOf_eq, stopTime]
    rw [ENat.lt_add_one_iff' (ENat.coe_ne_top n)]
  rw [e, F.pathLaw_le_stopIndex Finit Fterm hinit n hA]

/-- **(4) The expected visits on the path space are the flow**, under the same hypotheses on `λ̂`:
`𝔼 #{1 ≤ t ≤ τ : s_t ∈ A} = (F_term(A) + F_out(A))/F_init(𝒮)`. -/
theorem lintegral_visits_eq_of_isKernelErgodic [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm]
    (hterm : Fterm ≠ 0) (hFM : F.IsFlowMatching Finit Fterm) {lamHat : Measure S}
    [IsFiniteMeasure lamHat] (hinv : lamHat.bind F.policy = lamHat)
    (herg : IsKernelErgodic F.policy lamHat) (hterm_ac : Fterm ≪ lamHat)
    (hout_ac : F.outflow ≪ lamHat) {A : Set S} (hA : MeasurableSet A) :
    ∫⁻ ω, ∑' n : ℕ, {ω : ℕ → S × Bool | (n : ℕ∞) < stopTime ω ∧ (ω n).1 ∈ A}.indicator 1 ω
        ∂(F.pathLaw Finit Fterm)
      = (Fterm A + F.outflow A) / Finit Set.univ := by
  have hZ := F.finit_univ_ne_zero Finit Fterm hterm hFM
  have hinit : Finit ≠ 0 := fun h => hZ (by rw [h]; rfl)
  rw [F.lintegral_visits Finit Fterm hinit hA,
    F.occupation_eq_of_isKernelErgodic Finit Fterm hterm hFM hinv herg hterm_ac hout_ac,
    Measure.smul_apply, smul_eq_mul, Measure.add_apply, div_eq_mul_inv, mul_comm]

end GenerativeFlow

/-! ## (4) The assembly theorems -/

/-- **Theorem 2.1 with its exact defect** (`main.tex:180–188`, verbatim through
`EGF.sampling_theorem`, no added hypothesis): besides the printed conclusions,
`𝔼(τ) + D(𝒮) = F_out(𝒮)/F_init(𝒮) + 1` on the path space, `D` the untraversed part. -/
theorem sampling_theorem_exact (F : GenerativeFlow S) {Finit Fterm : Measure S}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hterm : Fterm ≠ 0)
    (hFM : F.IsFlowMatching Finit Fterm) :
    (Finit Set.univ = Fterm Set.univ ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) ≤ F.outflow Set.univ / Finit Set.univ + 1 ∧
      F.pathLaw Finit Fterm {ω | stopTime ω = ⊤} = 0 ∧
      (F.pathLaw Finit Fterm).map sampledState = normalize Fterm) ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) + F.untraversed Finit Fterm Set.univ
      = F.outflow Set.univ / Finit Set.univ + 1 := by
  have hZ := F.finit_univ_ne_zero Finit Fterm hterm hFM
  have hinit : Finit ≠ 0 := fun h => hZ (by rw [h]; rfl)
  refine ⟨sampling_theorem F hterm hFM, ?_⟩
  rw [F.lintegral_stopTime Finit Fterm hinit]
  exact F.expectedTau_add_untraversed Finit Fterm hterm hFM

/-- **Theorem 2.1 as an identity under ergodicity** (`main.tex:180–188`, verbatim through
`EGF.sampling_theorem`, with the named hypotheses of (4)): `𝔼(τ) = F_out(𝒮)/F_init(𝒮) + 1` and the
expected number of visits to every measurable `A` is `(F_term(A) + F_out(A))/F_init(𝒮)`. -/
theorem sampling_theorem_ergodic (F : GenerativeFlow S) {Finit Fterm : Measure S}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hterm : Fterm ≠ 0)
    (hFM : F.IsFlowMatching Finit Fterm) {lamHat : Measure S} [IsFiniteMeasure lamHat]
    (hinv : lamHat.bind F.policy = lamHat) (herg : IsKernelErgodic F.policy lamHat)
    (hterm_ac : Fterm ≪ lamHat) (hout_ac : F.outflow ≪ lamHat) :
    (Finit Set.univ = Fterm Set.univ ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) ≤ F.outflow Set.univ / Finit Set.univ + 1 ∧
      F.pathLaw Finit Fterm {ω | stopTime ω = ⊤} = 0 ∧
      (F.pathLaw Finit Fterm).map sampledState = normalize Fterm) ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) = F.outflow Set.univ / Finit Set.univ + 1 ∧
    ∀ A : Set S, MeasurableSet A →
      ∫⁻ ω, ∑' n : ℕ, {ω : ℕ → S × Bool | (n : ℕ∞) < stopTime ω ∧ (ω n).1 ∈ A}.indicator 1 ω
          ∂(F.pathLaw Finit Fterm)
        = (Fterm A + F.outflow A) / Finit Set.univ :=
  ⟨sampling_theorem F hterm hFM,
    F.lintegral_stopTime_eq_of_isKernelErgodic Finit Fterm hterm hFM hinv herg hterm_ac hout_ac,
    fun _ hA => F.lintegral_visits_eq_of_isKernelErgodic Finit Fterm hterm hFM hinv herg hterm_ac
      hout_ac hA⟩

/-! ## (7) Exit frequencies: exact outflows are unique up to a multiple of `λ̂` -/

/-- Two flow-matching outflows for the same policy, `F_init` (finite) and `F_term` satisfy `F_out π + F_out' = F_out' π + F_out`. -/
theorem bind_add_eq_of_isFlowMatching (π : Kernel S S) [IsMarkovKernel π]
    {Fout Fout' Finit Fterm : Measure S} [IsFiniteMeasure Finit]
    (h : IsFlowMatching π Fout Finit Fterm) (h' : IsFlowMatching π Fout' Finit Fterm) :
    Fout.bind π + Fout' = Fout'.bind π + Fout := by
  ext s hs
  have e1 := congrArg (fun m : Measure S => m s) h
  have e2 := congrArg (fun m : Measure S => m s) h'
  simp only [Measure.add_apply, inflow] at e1 e2 ⊢
  refine (ENNReal.add_right_inj (measure_ne_top Finit s)).1 ?_
  calc Finit s + (Fout.bind π s + Fout' s) = (Finit s + Fout.bind π s) + Fout' s := by ring
    _ = Fterm s + Fout s + Fout' s := by rw [e1]
    _ = (Finit s + Fout'.bind π s) + Fout s := by rw [e2]; ring
    _ = Finit s + (Fout'.bind π s + Fout s) := by ring

/-- **(7) Exact outflows differ by a multiple of `λ̂`**: for `λ̂` finite, invariant and ergodic,
two outflows `F_out, F_out' ≪ λ̂` flow matching from `F_init` to `F_term` for the same policy satisfy
`F_out = F_out' + c λ̂` or `F_out' = F_out + c λ̂` (the reader's `[D]` for EGF; finite chains:
`beveridge2010exit` (1.5), `levin2008markov` Thm 24.14). -/
theorem outflow_eq_add_smul_of_isFlowMatching (π : Kernel S S) [IsMarkovKernel π]
    {Fout Fout' Finit Fterm : Measure S} [IsFiniteMeasure Fout] [IsFiniteMeasure Fout']
    [IsFiniteMeasure Finit] (h : IsFlowMatching π Fout Finit Fterm)
    (h' : IsFlowMatching π Fout' Finit Fterm) {lamHat : Measure S} [IsFiniteMeasure lamHat]
    (hinv : lamHat.bind π = lamHat) (herg : IsKernelErgodic π lamHat) (hac : Fout ≪ lamHat)
    (hac' : Fout' ≪ lamHat) :
    ∃ c : ℝ≥0, Fout = Fout' + (c : ℝ≥0∞) • lamHat ∨ Fout' = Fout + (c : ℝ≥0∞) • lamHat := by
  set f : S → ℝ := fun x => (Fout.rnDeriv lamHat x).toReal with hf
  set f' : S → ℝ := fun x => (Fout'.rnDeriv lamHat x).toReal with hf'
  set a : S → ℝ := fun x => ((Fout.bind π).rnDeriv lamHat x).toReal with ha
  set b : S → ℝ := fun x => ((Fout'.bind π).rnDeriv lamHat x).toReal with hb
  have hfi : Integrable f lamHat := Measure.integrable_toReal_rnDeriv
  have hfi' : Integrable f' lamHat := Measure.integrable_toReal_rnDeriv
  have e := bind_add_eq_of_isFlowMatching π h h'
  -- `a + f' = b + f`, `λ̂`-a.e.
  have hab : ∀ᵐ x ∂lamHat, a x + f' x = b x + f x := by
    have h1 := Measure.rnDeriv_add (Fout.bind π) Fout' lamHat
    have h2 := Measure.rnDeriv_add (Fout'.bind π) Fout lamHat
    rw [e] at h1
    filter_upwards [h1, h2, Measure.rnDeriv_lt_top (Fout.bind π) lamHat,
      Measure.rnDeriv_lt_top Fout' lamHat, Measure.rnDeriv_lt_top (Fout'.bind π) lamHat,
      Measure.rnDeriv_lt_top Fout lamHat] with x hx1 hx2 t1 t2 t3 t4
    have := hx1.symm.trans hx2
    simp only [Pi.add_apply] at this
    simp only [ha, hb, hf, hf']
    rw [← ENNReal.toReal_add t1.ne t2.ne, ← ENNReal.toReal_add t3.ne t4.ne, this]
  set z : S → ℝ := fun x => f x + -f' x with hz
  have hzm : Measurable z :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.add
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.neg
  have hzi : Integrable z lamHat := hfi.add hfi'.neg
  have hfix : Markov.densityAction π lamHat z =ᵐ[lamHat] z := by
    have hadd : Markov.densityAction π lamHat z =ᵐ[lamHat] fun x =>
        Markov.densityAction π lamHat f x + Markov.densityAction π lamHat (fun x => -f' x) x :=
      Markov.densityAction_add π hinv (g := fun x => -f' x) hfi hfi'.neg
    have hneg : Markov.densityAction π lamHat (fun x => -f' x)
        = fun x => -Markov.densityAction π lamHat f' x := Markov.densityAction_neg π lamHat f'
    have d1 : Markov.densityAction π lamHat f =ᵐ[lamHat] a :=
      Markov.densityAction_toReal_rnDeriv π lamHat Fout hac
    have d2 : Markov.densityAction π lamHat f' =ᵐ[lamHat] b :=
      Markov.densityAction_toReal_rnDeriv π lamHat Fout' hac'
    filter_upwards [hadd, d1, d2, hab] with x hx hx1 hx2 hx3
    rw [hx, hneg]
    simp only [hz]
    rw [hx1, hx2]
    linarith
  obtain ⟨c, hc⟩ := Markov.ae_eq_const_of_densityAction_eq π lamHat hinv herg hzm hzi hfix
  have hfin := Measure.rnDeriv_lt_top Fout lamHat
  have hfin' := Measure.rnDeriv_lt_top Fout' lamHat
  rcases le_total 0 c with hc0 | hc0
  · refine ⟨Real.toNNReal c, Or.inl ?_⟩
    have hr : Fout.rnDeriv lamHat =ᵐ[lamHat] Fout'.rnDeriv lamHat + fun _ => ENNReal.ofReal c := by
      filter_upwards [hc, hfin, hfin'] with x hx t1 t2
      simp only [hz, hf, hf'] at hx
      simp only [Pi.add_apply]
      rw [← ENNReal.ofReal_toReal t1.ne, ← ENNReal.ofReal_toReal t2.ne,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hc0]
      congr 1; linarith
    rw [← Measure.withDensity_rnDeriv_eq Fout lamHat hac, withDensity_congr_ae hr,
      withDensity_add_left (Measure.measurable_rnDeriv _ _), withDensity_const,
      Measure.withDensity_rnDeriv_eq Fout' lamHat hac']
    rfl
  · refine ⟨Real.toNNReal (-c), Or.inr ?_⟩
    have hr : Fout'.rnDeriv lamHat =ᵐ[lamHat]
        Fout.rnDeriv lamHat + fun _ => ENNReal.ofReal (-c) := by
      filter_upwards [hc, hfin, hfin'] with x hx t1 t2
      simp only [hz, hf, hf'] at hx
      simp only [Pi.add_apply]
      rw [← ENNReal.ofReal_toReal t1.ne, ← ENNReal.ofReal_toReal t2.ne,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
      congr 1; linarith
    rw [← Measure.withDensity_rnDeriv_eq Fout' lamHat hac', withDensity_congr_ae hr,
      withDensity_add_left (Measure.measurable_rnDeriv _ _), withDensity_const,
      Measure.withDensity_rnDeriv_eq Fout lamHat hac]
    rfl

/-- **(7) The least exact outflow**: among the outflows `≪ λ̂` flow matching from `F_init` to
`F_term` for the policy `π` (`λ̂ ≠ 0` finite, invariant, ergodic), `F_out` has the least mass iff
`ess inf dF_out/dλ̂ = 0` (a halting state, `beveridge2010exit` (1.6) for finite chains). -/
theorem outflow_univ_le_iff_essInf_eq_zero (π : Kernel S S) [IsMarkovKernel π]
    {Fout Finit Fterm : Measure S} [IsFiniteMeasure Fout] [IsFiniteMeasure Finit]
    (h : IsFlowMatching π Fout Finit Fterm) {lamHat : Measure S} [IsFiniteMeasure lamHat]
    (hlam : lamHat ≠ 0) (hinv : lamHat.bind π = lamHat) (herg : IsKernelErgodic π lamHat)
    (hac : Fout ≪ lamHat) :
    (∀ Fout' : Measure S, IsFiniteMeasure Fout' → IsFlowMatching π Fout' Finit Fterm →
        Fout' ≪ lamHat → Fout Set.univ ≤ Fout' Set.univ)
      ↔ essInf (Fout.rnDeriv lamHat) lamHat = 0 := by
  haveI : NeZero lamHat := ⟨hlam⟩
  constructor
  · intro hmin
    by_contra hm
    set m := essInf (Fout.rnDeriv lamHat) lamHat with hmdef
    have hle : ∀ᵐ x ∂lamHat, m ≤ Fout.rnDeriv lamHat x := ae_essInf_le
    have hmtop : m ≠ ∞ := by
      obtain ⟨x, hx1, hx2⟩ := (hle.and (Measure.rnDeriv_lt_top Fout lamHat)).exists
      exact (hx1.trans_lt hx2).ne
    set Fout' := lamHat.withDensity (fun x => Fout.rnDeriv lamHat x - m) with hF'
    have hsplit : Fout = Fout' + m • lamHat := by
      have hr : Fout.rnDeriv lamHat =ᵐ[lamHat]
          (fun x => Fout.rnDeriv lamHat x - m) + fun _ => m := by
        filter_upwards [hle] with x hx
        simp only [Pi.add_apply]
        exact (tsub_add_cancel_of_le hx).symm
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq Fout lamHat hac]
      rw [withDensity_congr_ae hr,
        withDensity_add_left ((Measure.measurable_rnDeriv _ _).sub measurable_const),
        withDensity_const]
    have hF'le : Fout' ≤ Fout := by rw [hsplit]; exact Measure.le_add_right le_rfl
    haveI : IsFiniteMeasure Fout' := isFiniteMeasure_of_le _ hF'le
    haveI : IsFiniteMeasure (m • lamHat) := by
      refine ⟨?_⟩
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hmtop.lt_top (measure_lt_top _ _)
    have hFM' : IsFlowMatching π Fout' Finit Fterm := by
      have e := h
      unfold IsFlowMatching inflow at e ⊢
      rw [hsplit, bind_add_measure, Measure.bind_smul, hinv] at e
      ext s hs
      have es := congrArg (fun μ : Measure S => μ s) e
      simp only [Measure.add_apply] at es ⊢
      refine (ENNReal.add_left_inj (measure_ne_top (m • lamHat) s)).1 ?_
      calc Finit s + Fout'.bind π s + (m • lamHat) s
          = Finit s + (Fout'.bind π s + (m • lamHat) s) := by ring
        _ = Fterm s + (Fout' s + (m • lamHat) s) := es
        _ = Fterm s + Fout' s + (m • lamHat) s := by ring
    have hlt := hmin Fout' inferInstance hFM' (withDensity_absolutelyContinuous _ _)
    have hpos : (m • lamHat) Set.univ ≠ 0 := by
      rw [Measure.smul_apply, smul_eq_mul]
      exact mul_ne_zero hm (fun h0 => hlam (Measure.measure_univ_eq_zero.1 h0))
    rw [hsplit, Measure.add_apply] at hlt
    have h2 : Fout' Set.univ + (m • lamHat) Set.univ ≤ Fout' Set.univ + 0 := by
      rwa [add_zero]
    exact hpos (le_antisymm ((ENNReal.add_le_add_iff_left (measure_ne_top _ _)).1 h2) zero_le)
  · intro h0 Fout' hfin' h' hac'
    obtain ⟨c, hc | hc⟩ := outflow_eq_add_smul_of_isFlowMatching π h h' hinv herg hac hac'
    · have hr : Fout.rnDeriv lamHat =ᵐ[lamHat] Fout'.rnDeriv lamHat + (c : ℝ≥0∞) • 1 := by
        haveI : IsFiniteMeasure ((c : ℝ≥0∞) • lamHat) := by
          refine ⟨?_⟩
          rw [Measure.smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
        have h1 := Measure.rnDeriv_add Fout' ((c : ℝ≥0∞) • lamHat) lamHat
        have h2 := Measure.rnDeriv_smul_left lamHat lamHat c
        have h3 := Measure.rnDeriv_self lamHat
        rw [← hc] at h1
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        rw [hx1]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply] at hx2 ⊢
        rw [← ENNReal.smul_def, hx2, hx3]
        rfl
      have hge : (fun _ => (c : ℝ≥0∞)) ≤ᵐ[lamHat] Fout.rnDeriv lamHat := by
        filter_upwards [hr] with x hx
        rw [hx]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        exact le_add_self
      have hc0 := (le_essInf_of_ae_le _ hge).trans h0.le
      rw [nonpos_iff_eq_zero] at hc0
      rw [hc, hc0, zero_smul, add_zero]
    · rw [hc, Measure.add_apply]; exact le_self_add

theorem div_add_one_le_div_add_one_iff {a b Z : ℝ≥0∞} (h0 : Z ≠ 0) (ht : Z ≠ ∞) :
    a / Z + 1 ≤ b / Z + 1 ↔ a ≤ b := by
  rw [ENNReal.add_le_add_iff_right ENNReal.one_ne_top]
  refine ⟨fun h => ?_, fun h => ENNReal.div_le_div_right h Z⟩
  rw [← ENNReal.div_mul_cancel h0 ht (b := a), ← ENNReal.div_mul_cancel h0 ht (b := b)]
  gcongr

/-- **(7) The least `𝔼(τ)` among exact samplers**: under the hypotheses of (4), among the flows
with policy `π` flow matching from `F_init` to `F_term` with outflow `≪ λ̂`, `F` has the least
expected sampling time iff `ess inf dF_out/dλ̂ = 0`. -/
theorem expectedTau_le_iff_essInf_eq_zero (F : GenerativeFlow S) {Finit Fterm : Measure S}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hterm : Fterm ≠ 0)
    (hFM : F.IsFlowMatching Finit Fterm) {lamHat : Measure S} [IsFiniteMeasure lamHat]
    (hlam : lamHat ≠ 0) (hinv : lamHat.bind F.policy = lamHat)
    (herg : IsKernelErgodic F.policy lamHat) (hterm_ac : Fterm ≪ lamHat)
    (hout_ac : F.outflow ≪ lamHat) :
    (∀ F' : GenerativeFlow S, F'.policy = F.policy → F'.IsFlowMatching Finit Fterm →
        F'.outflow ≪ lamHat → F.expectedTau Finit Fterm ≤ F'.expectedTau Finit Fterm)
      ↔ essInf (F.outflow.rnDeriv lamHat) lamHat = 0 := by
  have hZ := F.finit_univ_ne_zero Finit Fterm hterm hFM
  have hZt : Finit Set.univ ≠ ∞ := measure_ne_top _ _
  rw [← outflow_univ_le_iff_essInf_eq_zero F.policy hFM hlam hinv herg hout_ac,
    F.expectedTau_eq_of_isKernelErgodic Finit Fterm hterm hFM hinv herg hterm_ac hout_ac]
  constructor
  · intro H Fout' hfin hFM' hac'
    let F' : GenerativeFlow S := ⟨F.policy, Fout', inferInstance, hfin⟩
    have := H F' rfl hFM' hac'
    rw [F'.expectedTau_eq_of_isKernelErgodic Finit Fterm hterm hFM' hinv herg hterm_ac hac'] at this
    exact (div_add_one_le_div_add_one_iff hZ hZt).1 this
  · intro H F' hpol hFM' hac'
    have hFM'' : IsFlowMatching F.policy F'.outflow Finit Fterm := hpol ▸ hFM'
    rw [F'.expectedTau_eq_of_isKernelErgodic Finit Fterm hterm hFM' (hpol ▸ hinv) (hpol ▸ herg)
      hterm_ac hac']
    exact (div_add_one_le_div_add_one_iff hZ hZt).2 (H F'.outflow inferInstance hFM'' hac')

/-! ## (5) Each hypothesis of (4) is needed: one flow on `Bool`, three `λ̂`

`π = id`, `F_init = F_term = δ_true`, `F_out = δ_false`: flow matching, `𝔼(τ) = 1` (the sampler
starts at `true`, where it stops at once), while `F_out(𝒮)/F_init(𝒮) + 1 = 2`; the untraversed part
is `δ_false`. Each `λ̂` below is finite and `π`-invariant, and satisfies all of (4)'s hypotheses but
one. -/

namespace StoppingBool

/-- The identity policy on `Bool` with outflow `δ_false`. -/
noncomputable def flow : GenerativeFlow Bool where
  policy := Kernel.id
  outflow := Measure.dirac false
  isMarkovKernel_policy := inferInstance
  isFiniteMeasure_outflow := inferInstance

theorem bind_id (μ : Measure Bool) : μ.bind (Kernel.id : Kernel Bool Bool) = μ := by
  change μ.bind (fun x => (Kernel.id : Kernel Bool Bool) x) = μ
  simp only [Kernel.id_apply]
  exact Measure.bind_dirac

theorem isFlowMatching : flow.IsFlowMatching (Measure.dirac true) (Measure.dirac true) := by
  change Measure.dirac true + inflow Kernel.id (Measure.dirac false)
    = Measure.dirac true + Measure.dirac false
  rw [inflow, bind_id]

/-- The unstopped mass never reaches `false`. -/
theorem occ_false (n : ℕ) :
    flow.occ (Measure.dirac true) (normalize (Measure.dirac true)) n {false} = 0 := by
  induction n with
  | zero => simp [GenerativeFlow.occ_zero, normalize]
  | succ n ih =>
    rw [GenerativeFlow.occ_succ, flow.step_apply _ _ (measurableSet_singleton _)]
    refine le_antisymm ?_ zero_le
    calc ∫⁻ x, flow.cont (Measure.dirac true) x * flow.policy x {false} ∂(flow.occ _ _ n)
        ≤ ∫⁻ x, flow.policy x {false} ∂(flow.occ (Measure.dirac true) _ n) :=
          lintegral_mono fun x => by
            calc flow.cont (Measure.dirac true) x * flow.policy x {false}
                ≤ 1 * flow.policy x {false} := by
                  gcongr; exact flow.cont_le_one _ x
              _ = _ := one_mul _
      _ = flow.occ (Measure.dirac true) _ n {false} := by
          simp only [flow, Kernel.id_apply]
          simp_rw [Measure.dirac_apply' _ (measurableSet_singleton false)]
          rw [lintegral_indicator_one (measurableSet_singleton false)]
      _ = 0 := ih

theorem outflow_univ_div : flow.outflow Set.univ / Measure.dirac true Set.univ + 1 = 2 := by
  simp only [flow, measure_univ, div_one]; norm_num

/-- **`𝔼(τ) = 1 < 2 = F_out(𝒮)/F_init(𝒮) + 1`**: the bound of `main.tex:187` is strict here. -/
theorem expectedTau_eq_one :
    flow.expectedTau (Measure.dirac true) (Measure.dirac true) = 1 := by
  have hterm : (Measure.dirac true : Measure Bool) ≠ 0 := Measure.dirac_ne_zero
  have hFM := isFlowMatching
  haveI := flow.isFiniteMeasure_smul_stopBase _ _ hterm hFM
  have hle := flow.occupation_le_smul_stopBase _ _ hFM
  haveI := isFiniteMeasure_of_le _ hle
  have hQf : flow.occupation (Measure.dirac true) (normalize (Measure.dirac true)) {false} = 0 := by
    rw [flow.occupation_apply _ _ (measurableSet_singleton _)]
    simp only [occ_false, tsum_zero]
  have hDf : flow.untraversed (Measure.dirac true) (Measure.dirac true) {false} = 1 := by
    rw [GenerativeFlow.untraversed, sub_apply_of_null hQf, Measure.smul_apply, smul_eq_mul,
      GenerativeFlow.stopBase, Measure.add_apply]
    simp [flow]
  have hD : 1 ≤ flow.untraversed (Measure.dirac true) (Measure.dirac true) Set.univ := by
    rw [← hDf]; exact measure_mono (Set.subset_univ _)
  have hid := flow.expectedTau_add_untraversed _ _ hterm hFM
  rw [outflow_univ_div] at hid
  have hge : 1 ≤ flow.expectedTau (Measure.dirac true) (Measure.dirac true) := by
    calc (1 : ℝ≥0∞) = flow.tailProb (Measure.dirac true) (Measure.dirac true) 0 := by
          rw [GenerativeFlow.tailProb, GenerativeFlow.occ_zero,
            normalize_univ _ Measure.dirac_ne_zero]
      _ ≤ _ := ENNReal.le_tsum 0
  refine le_antisymm ?_ hge
  have h2 : flow.expectedTau (Measure.dirac true) (Measure.dirac true) + 1 ≤ 1 + 1 := by
    calc _ ≤ flow.expectedTau (Measure.dirac true) (Measure.dirac true)
          + flow.untraversed (Measure.dirac true) (Measure.dirac true) Set.univ := by gcongr
      _ = 1 + 1 := by rw [hid]; norm_num
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h2

theorem lintegral_stopTime_eq_one :
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(flow.pathLaw (Measure.dirac true) (Measure.dirac true)) = 1 := by
  rw [flow.lintegral_stopTime _ _ Measure.dirac_ne_zero, expectedTau_eq_one]

theorem lintegral_stopTime_ne :
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(flow.pathLaw (Measure.dirac true) (Measure.dirac true))
      ≠ flow.outflow Set.univ / Measure.dirac true Set.univ + 1 := by
  rw [lintegral_stopTime_eq_one, outflow_univ_div]; norm_num

theorem isKernelErgodic_dirac (b : Bool) : IsKernelErgodic flow.policy (Measure.dirac b) := by
  intro A hA _
  by_cases hb : b ∈ A
  · right; rw [Measure.dirac_apply' _ hA.compl]; simp [hb]
  · left; rw [Measure.dirac_apply' _ hA]; simp [hb]

/-- **Ergodicity is needed**: for the counting measure every hypothesis of (4) but ergodicity
holds, and the identity fails. -/
theorem ergodicity_needed :
    (Measure.dirac true + Measure.dirac false).bind flow.policy
        = Measure.dirac true + Measure.dirac false ∧
    Measure.dirac true ≪ Measure.dirac true + Measure.dirac false ∧
    flow.outflow ≪ Measure.dirac true + Measure.dirac false ∧
    ¬ IsKernelErgodic flow.policy (Measure.dirac true + Measure.dirac false) ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(flow.pathLaw (Measure.dirac true) (Measure.dirac true))
      ≠ flow.outflow Set.univ / Measure.dirac true Set.univ + 1 := by
  refine ⟨bind_id _, Measure.AbsolutelyContinuous.add_right .rfl _,
    Measure.AbsolutelyContinuous.add_right' .rfl _, fun h => ?_, lintegral_stopTime_ne⟩
  have hA : MeasurableSet ({true} : Set Bool) := measurableSet_singleton _
  rcases h {true} hA (Filter.Eventually.of_forall fun x => by
      change (Measure.dirac x) {true} = _
      rw [Measure.dirac_apply' _ hA]) with h0 | h0
  · simp at h0
  · have : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
    rw [this] at h0
    simp at h0

/-- **`F_out ≪ λ̂` is needed**: `λ̂ = δ_true` is invariant and ergodic, `F_term ≪ λ̂`. -/
theorem outflow_ac_needed :
    (Measure.dirac true).bind flow.policy = Measure.dirac true ∧
    IsKernelErgodic flow.policy (Measure.dirac true) ∧
    Measure.dirac true ≪ Measure.dirac true ∧
    ¬ flow.outflow ≪ Measure.dirac true ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(flow.pathLaw (Measure.dirac true) (Measure.dirac true))
      ≠ flow.outflow Set.univ / Measure.dirac true Set.univ + 1 := by
  refine ⟨bind_id _, isKernelErgodic_dirac true, .rfl, fun h => ?_, lintegral_stopTime_ne⟩
  have := h (s := {false}) (by simp)
  simp [flow] at this

/-- **`F_term ≪ λ̂` is needed**: `λ̂ = δ_false` is invariant and ergodic, `F_out ≪ λ̂`. -/
theorem fterm_ac_needed :
    (Measure.dirac false).bind flow.policy = Measure.dirac false ∧
    IsKernelErgodic flow.policy (Measure.dirac false) ∧
    flow.outflow ≪ Measure.dirac false ∧
    ¬ Measure.dirac true ≪ Measure.dirac false ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(flow.pathLaw (Measure.dirac true) (Measure.dirac true))
      ≠ flow.outflow Set.univ / Measure.dirac true Set.univ + 1 := by
  refine ⟨bind_id _, isKernelErgodic_dirac false, .rfl, fun h => ?_, lintegral_stopTime_ne⟩
  have := h (s := {true}) (by simp)
  simp at this

end StoppingBool

/-! ## (6) EGF instances -/

/-- **(6) Every flow-matching EGF with positive weights samples in exactly
`1 + F_out(𝒮)/F_init(𝒮)` steps** on average, once its kernel has a finite invariant `λ̂` with the
null sets of `λ` and `F_term, F_out ≪ λ` (ergodicity from `IsEGFErgodic.isKernelErgodic` and
`isKernelErgodic_congr`). -/
theorem IsEGFErgodic.lintegral_stopTime_eq {lam : Measure S} {F : GenerativeFlow S} {p : ℕ}
    {Φ : Fin p → S ≃ᵐ S} {α : Fin p → S → ℝ} (h : IsEGFErgodic lam F Φ α)
    (hpos : ∀ i s, 0 < α i s) {lamHat : Measure S} [IsFiniteMeasure lamHat]
    (hinv : lamHat.bind F.policy = lamHat) (h₁ : lamHat ≪ lam) (h₂ : lam ≪ lamHat)
    {Finit Fterm : Measure S} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hterm : Fterm ≠ 0)
    (hFM : F.IsFlowMatching Finit Fterm) (hterm_ac : Fterm ≪ lam) (hout_ac : F.outflow ≪ lam) :
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)
      = F.outflow Set.univ / Finit Set.univ + 1 :=
  F.lintegral_stopTime_eq_of_isKernelErgodic Finit Fterm hterm hFM hinv
    ((isKernelErgodic_congr h₂ h₁).1 (h.isKernelErgodic hpos)) (hterm_ac.trans h₂)
    (hout_ac.trans h₂)

namespace StoppingTorus

/-- The minimal four moves are ergodic for the Haar measure, every translation (summable
`L²`-mixing, `EGF.minimalMoves_gaps`). -/
theorem isKernelErgodic (b : Fin 4 → UnitAddTorus (Fin 2)) :
    IsKernelErgodic (torusUniformKernel minimalMoves b) volume :=
  isKernelErgodic_of_isSummablyL2Mixing volume _ (minimalMoves_gaps b).2.2.2.2.2.2.2.2.2.1

/-- A flow with the minimal-move policy, outflow `λ`, from `λ` to `λ`. -/
noncomputable def flow (b : Fin 4 → UnitAddTorus (Fin 2)) : GenerativeFlow (UnitAddTorus (Fin 2)) where
  policy := torusUniformKernel minimalMoves b
  outflow := volume
  isMarkovKernel_policy := inferInstance
  isFiniteMeasure_outflow := inferInstance

theorem isFlowMatching (b : Fin 4 → UnitAddTorus (Fin 2)) :
    (flow b).IsFlowMatching volume volume := by
  change volume + inflow (torusUniformKernel minimalMoves b) volume = volume + volume
  rw [inflow, bind_torusUniformKernel isUnit_det_minimalMoves b]

end StoppingTorus

/-- **(6) The minimal four moves on `𝕋²`, uniform weights, every translation `b`**: every
flow-matching outflow `≪ λ` from `F_init` to `F_term ≪ λ`, `F_term ≠ 0`, samples in exactly
`1 + F_out(𝒮)/F_init(𝒮)` steps on average, and its expected visits are
`(F_term + F_out)/F_init(𝒮)`. No cited Prop. -/
theorem minimalMoves_lintegral_stopTime_eq (b : Fin 4 → UnitAddTorus (Fin 2))
    (F : GenerativeFlow (UnitAddTorus (Fin 2))) (hpol : F.policy = torusUniformKernel minimalMoves b)
    {Finit Fterm : Measure (UnitAddTorus (Fin 2))} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm]
    (hterm : Fterm ≠ 0) (hFM : F.IsFlowMatching Finit Fterm) (hterm_ac : Fterm ≪ volume)
    (hout_ac : F.outflow ≪ volume) :
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)
        = F.outflow Set.univ / Finit Set.univ + 1 ∧
    ∀ A : Set (UnitAddTorus (Fin 2)), MeasurableSet A →
      ∫⁻ ω, ∑' n : ℕ, {ω : ℕ → UnitAddTorus (Fin 2) × Bool |
            (n : ℕ∞) < stopTime ω ∧ (ω n).1 ∈ A}.indicator 1 ω ∂(F.pathLaw Finit Fterm)
        = (Fterm A + F.outflow A) / Finit Set.univ := by
  have hinv : (volume : Measure (UnitAddTorus (Fin 2))).bind F.policy = volume := by
    rw [hpol]; exact bind_torusUniformKernel isUnit_det_minimalMoves b
  have herg : IsKernelErgodic F.policy volume := by
    rw [hpol]; exact StoppingTorus.isKernelErgodic b
  exact ⟨F.lintegral_stopTime_eq_of_isKernelErgodic Finit Fterm hterm hFM hinv herg hterm_ac hout_ac,
    fun _ hA => F.lintegral_visits_eq_of_isKernelErgodic Finit Fterm hterm hFM hinv herg hterm_ac
      hout_ac hA⟩

/-- **(6) Inhabitation**: the minimal-move flow with outflow `λ` from `λ` to `λ` samples in exactly
two steps on average, every translation. -/
theorem StoppingTorus.lintegral_stopTime_eq_two (b : Fin 4 → UnitAddTorus (Fin 2)) :
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂((StoppingTorus.flow b).pathLaw volume volume) = 2 := by
  rw [(minimalMoves_lintegral_stopTime_eq b (StoppingTorus.flow b) rfl
    (IsProbabilityMeasure.ne_zero _) (StoppingTorus.isFlowMatching b) .rfl .rfl).1]
  simp only [StoppingTorus.flow, measure_univ, div_one]
  norm_num

/-! ## (8) Truncation -/

/-- **The sample of the sampler run for at most `t` steps**, `s_{min(τ, t)}` (for `t ≥ 1`;
`ω n = (s_{n+1}, b_n)`, so the index is `min(τ, t) − 1`); at `t = 0` it is `s₁`. -/
noncomputable def truncatedSample (t : ℕ) (ω : ℕ → S × Bool) : S :=
  (ω (min (stopIndex ω) ((t - 1 : ℕ) : ℕ∞)).toNat).1

theorem measurable_truncatedSample (t : ℕ) :
    Measurable (truncatedSample (S := S) t) := by
  have h : Measurable fun p : (ℕ → S × Bool) × ℕ∞ =>
      (p.1 (min p.2 ((t - 1 : ℕ) : ℕ∞)).toNat).1 :=
    measurable_from_prod_countable_left fun m =>
      measurable_fst.comp (measurable_eval (min m ((t - 1 : ℕ) : ℕ∞)).toNat)
  exact h.comp (measurable_id.prodMk measurable_stopIndex)

omit [MeasurableSpace S] in
/-- On `{τ ≤ t}` the truncated sampler returns `s_τ`. -/
theorem truncatedSample_eq_sampledState {t : ℕ} {ω : ℕ → S × Bool} (h : stopTime ω ≤ t) :
    truncatedSample t ω = sampledState ω := by
  unfold truncatedSample sampledState
  congr 3
  induction hs : stopIndex ω using ENat.recTopCoe with
  | top =>
    rw [stopTime, hs, top_add] at h
    exact absurd h (by simp)
  | coe m =>
    rw [stopTime, hs] at h
    have hm : m + 1 ≤ t := by exact_mod_cast h
    exact min_eq_left (by exact_mod_cast (by omega : m ≤ t - 1))

omit [MeasurableSpace S] in
/-- On `{τ > t}`, `t ≥ 1`, it returns `s_t`. -/
theorem truncatedSample_eq_of_lt {t : ℕ} (ht : 1 ≤ t) {ω : ℕ → S × Bool}
    (h : (t : ℕ∞) < stopTime ω) : truncatedSample t ω = (ω (t - 1)).1 := by
  unfold truncatedSample
  congr 2
  induction hs : stopIndex ω using ENat.recTopCoe with
  | top => rw [min_eq_right le_top, ENat.toNat_coe]
  | coe m =>
    rw [stopTime, hs] at h
    have hm : t < m + 1 := by exact_mod_cast h
    rw [min_eq_right (by exact_mod_cast (by omega : t - 1 ≤ m))]
    rfl

/-- **Markov's inequality for `τ`**: `P(τ > t) ≤ 𝔼(τ)/(t + 1)`, for any measure on paths. -/
theorem measure_lt_stopTime_le (μ : Measure (ℕ → S × Bool)) (t : ℕ) :
    μ {ω | (t : ℕ∞) < stopTime ω} ≤ (∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂μ) / (t + 1) := by
  have hm : Measurable fun ω : ℕ → S × Bool => (stopTime ω : ℝ≥0∞) :=
    (measurable_of_countable _).comp measurable_stopTime
  calc μ {ω | (t : ℕ∞) < stopTime ω}
      ≤ μ {ω | (t + 1 : ℝ≥0∞) ≤ (stopTime ω : ℝ≥0∞)} := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_setOf_eq] at hω ⊢
        have h1 : ((t + 1 : ℕ) : ℕ∞) ≤ stopTime ω :=
          (ENat.add_one_le_iff (ENat.coe_ne_top t)).2 hω
        have h2 := ENat.toENNReal_le.2 h1
        simpa using h2
    _ ≤ (∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂μ) / (t + 1) :=
        meas_ge_le_lintegral_div hm.aemeasurable (by simp) (by simp)

/-- Two maps that agree off `E` push a finite measure to laws at total variation `≤ μ(E)`. -/
theorem tvDist_map_le_of_eqOn_compl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f g : α → S} (hf : Measurable f) (hg : Measurable g) (E : Set α)
    (hfg : ∀ x, x ∉ E → f x = g x) : tvDist (μ.map f) (μ.map g) ≤ μ E := by
  have hu : μ.map f Set.univ = μ.map g Set.univ := by
    rw [Measure.map_apply hf MeasurableSet.univ, Measure.map_apply hg MeasurableSet.univ]
    rfl
  have key : ∀ {f g : α → S}, Measurable f → Measurable g → (∀ x, x ∉ E → f x = g x) →
      ∀ A, MeasurableSet A → μ.map f A - μ.map g A ≤ μ E := by
    intro f g hf hg hfg A hA
    rw [Measure.map_apply hf hA, Measure.map_apply hg hA, tsub_le_iff_left]
    calc μ (f ⁻¹' A) ≤ μ (g ⁻¹' A ∪ E) := by
          refine measure_mono fun x hx => ?_
          by_cases hxE : x ∈ E
          · exact Or.inr hxE
          · left; simp only [Set.mem_preimage] at hx ⊢; rwa [← hfg x hxE]
      _ ≤ μ (g ⁻¹' A) + μ E := measure_union_le _ _
  rw [tvDist_eq_iSup hu]
  refine iSup₂_le fun A hA => sup_le (key hf hg hfg A hA) (key hg hf ?_ A hA)
  exact fun x hx => (hfg x hx).symm

/-- **The cost of truncation**: `TV(s_{τ∧t}, s_τ) ≤ P(τ > t)`. -/
theorem tvDist_truncatedSample_le (μ : Measure (ℕ → S × Bool)) [IsFiniteMeasure μ] (t : ℕ) :
    tvDist (μ.map (truncatedSample t)) (μ.map sampledState) ≤ μ {ω | (t : ℕ∞) < stopTime ω} := by
  refine tvDist_map_le_of_eqOn_compl μ (measurable_truncatedSample t) measurable_sampledState _
    fun ω hω => truncatedSample_eq_sampledState ?_
  simpa using hω

/-- **Theorem 2.1 for the truncated sampler** (`main.tex:180–188`, verbatim through
`EGF.sampling_theorem`): under flow matching, besides the printed conclusions, for every `t`
`P(τ > t) ≤ (F_out(𝒮)/F_init(𝒮) + 1)/(t + 1)` and the sampler stopped at `min(τ, t)` returns a
state whose law is within that much of `F_term/F_term(𝒮)` in total variation. -/
theorem sampling_theorem_truncated (F : GenerativeFlow S) {Finit Fterm : Measure S}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hterm : Fterm ≠ 0)
    (hFM : F.IsFlowMatching Finit Fterm) :
    (Finit Set.univ = Fterm Set.univ ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) ≤ F.outflow Set.univ / Finit Set.univ + 1 ∧
      F.pathLaw Finit Fterm {ω | stopTime ω = ⊤} = 0 ∧
      (F.pathLaw Finit Fterm).map sampledState = normalize Fterm) ∧
    ∀ t : ℕ,
      F.pathLaw Finit Fterm {ω | (t : ℕ∞) < stopTime ω}
          ≤ (F.outflow Set.univ / Finit Set.univ + 1) / (t + 1) ∧
      tvDist ((F.pathLaw Finit Fterm).map (truncatedSample t)) (normalize Fterm)
          ≤ (F.outflow Set.univ / Finit Set.univ + 1) / (t + 1) := by
  have hST := sampling_theorem F hterm hFM
  have hZ := F.finit_univ_ne_zero Finit Fterm hterm hFM
  have hinit : Finit ≠ 0 := fun h => hZ (by rw [h]; rfl)
  haveI := F.isProbabilityMeasure_pathLaw Finit Fterm hinit
  refine ⟨hST, fun t => ?_⟩
  have hP : F.pathLaw Finit Fterm {ω | (t : ℕ∞) < stopTime ω}
      ≤ (F.outflow Set.univ / Finit Set.univ + 1) / (t + 1) :=
    (measure_lt_stopTime_le _ t).trans (ENNReal.div_le_div_right hST.2.1 _)
  refine ⟨hP, ?_⟩
  rw [← hST.2.2.2]
  exact (tvDist_truncatedSample_le _ t).trans hP

/-- **Theorem 3.7 for the truncated sampler** (`main.tex:321–328`, verbatim through
`EGF.main_quantitative_sampling`): with no flow matching, besides the printed conclusions, for
every `t` the sampler stopped at `min(τ, t)` satisfies
`TV(s_{τ∧t} ‖ F̂_term/F̂_term(𝒮)) ≤ δF_init(𝒮)/F̂_term(𝒮) + ((F̂_term(𝒮) + F_out(𝒮))/F_init(𝒮))/(t + 1)`. -/
theorem main_quantitative_sampling_truncated (F : GenerativeFlow S) {Finit Fterm : Measure S}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≠ 0) :
    (F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm) {ω | stopTime ω = ⊤} = 0 ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm))
      ≤ (virtualTerm F.policy F.outflow Finit Fterm Set.univ + F.outflow Set.univ)
        / Finit Set.univ ∧
    IsProbabilityMeasure
      ((F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)).map sampledState) ∧
    virtualTerm F.policy F.outflow Finit Fterm Set.univ
      = Finit Set.univ + initialError F.policy F.outflow Finit Fterm Set.univ ∧
    tvDist ((F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)).map sampledState)
        (normalize (virtualTerm F.policy F.outflow Finit Fterm))
      ≤ initialError F.policy F.outflow Finit Fterm Set.univ
        / virtualTerm F.policy F.outflow Finit Fterm Set.univ ∧
    ∀ A, MeasurableSet A →
      (F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)).map sampledState A
        ≤ normalize (virtualTerm F.policy F.outflow Finit Fterm) A
          + initialError F.policy F.outflow Finit Fterm Set.univ
            / virtualTerm F.policy F.outflow Finit Fterm Set.univ ∧
      normalize (virtualTerm F.policy F.outflow Finit Fterm) A
        ≤ (F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)).map sampledState A
          + initialError F.policy F.outflow Finit Fterm Set.univ
            / virtualTerm F.policy F.outflow Finit Fterm Set.univ) ∧
    ∀ t : ℕ,
      F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm) {ω | (t : ℕ∞) < stopTime ω}
          ≤ ((virtualTerm F.policy F.outflow Finit Fterm Set.univ + F.outflow Set.univ)
              / Finit Set.univ) / (t + 1) ∧
      tvDist ((F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)).map
            (truncatedSample t))
          (normalize (virtualTerm F.policy F.outflow Finit Fterm))
        ≤ initialError F.policy F.outflow Finit Fterm Set.univ
            / virtualTerm F.policy F.outflow Finit Fterm Set.univ
          + ((virtualTerm F.policy F.outflow Finit Fterm Set.univ + F.outflow Set.univ)
              / Finit Set.univ) / (t + 1) := by
  have hQ := main_quantitative_sampling F (Fterm := Fterm) hinit
  haveI := F.isProbabilityMeasure_pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm) hinit
  refine ⟨hQ, fun t => ?_⟩
  have hP := (measure_lt_stopTime_le
    (F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)) t).trans
    (ENNReal.div_le_div_right hQ.2.1 _)
  refine ⟨hP, ?_⟩
  calc _ ≤ tvDist ((F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)).map
            (truncatedSample t))
          ((F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)).map sampledState)
        + tvDist ((F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)).map sampledState)
          (normalize (virtualTerm F.policy F.outflow Finit Fterm)) := tvDist_triangle _ _ _
    _ ≤ _ := by
        rw [add_comm]
        exact add_le_add hQ.2.2.2.2.1 ((tvDist_truncatedSample_le _ t).trans hP)

end EGF
