import EGF.SpectralGap.Bridges
import EGF.SpectralGap.Relations
import EGF.SpectralGap.BurgerTorus
import EGF.Universality
import EGF.Sampling
import EGF.SamplingCorollaries
import EGF.InflowNonsingular
import EGF.MixingCriteria
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative universality from an explicit gap

`theo:universality_true` — `main.tex:775` (statement `main.tex:775–776`, proof `main.tex:778–804`;
not marked: a quantitative strengthening for the new iteration, DEC-303, DEC-305 (2); the label is
marked in `EGF/Universality.lean`; see SCOPE)

> Let $(\Statespace,\lambda)$ be a measured Polish space and let $\ForwardPolicyStar$ be a Markov
> kernel acting on $\Statespace$. Assume that $\ForwardPolicyStar$ is ergodic on
> $(\Statespace,\lambda)$ with summable $L^2$-mixing coefficients, then for any probability
> distributions $\Finit,\Fterm \ll \lambda$ with density in $L^2(\lambda)$ and any
> $\varepsilon>0$, there exists $\foutstar\in L^2(\lambda)$ such that the generative flow
> $(\ForwardPolicyStar,\foutstar)$ from $\Finit$ to $\Fterm$ is such that
> $\delta\Finit(\Statespace)+\delta\Fterm(\Statespace)<\varepsilon$. (`main.tex:775–776`)

> This property is in particular satisfied if the policy $\pi$ induces a Koopman operator
> $\phi \mapsto \frac{d (\phi\lambda)\pi}{d\lambda}$ on $L^2(\Statespace)$, which has a so-called
> {\it spectral gap} […] In this case, the convergence of iterates by $\pi$ is exponential.
> (`main.tex:273–274`)

> EGFs suffer from limited proven applicability, further theory is needed to easily enforce
> $L^2$-mixing summability in higher dimension […] (`main.tex:698`; v2 l.806)

v2 (`~/Dropbox/ErgodicGFN arXiv/source/main.tex` at `c48e1dd`, l.921, the remark after the proof
of Theorem B.1): "$\gamma_n\leq C\rho^n$ for some $C<\infty$ and $\rho<1$ […] its partial sums,
lifted by a multiple of $\lambda$, give the outflow directly".

## What is proved

For `λ` a probability, `π` a Markov kernel with `λπ = λ`, `F_init`, `F_term` probabilities,
`F_init ≪ λ`, `F_term ≤ M λ`, `φ = dF_init/dλ − dF_term/dλ`, in `L²(λ)` for the rates of (3)–(4), and `N₀ ≥ 1` (standing in the docstrings of (1)–(4) unless they say otherwise; (5) needs `λ` finite, `λπ = λ`). `‖μ − ν‖_TV` is `tvMass`, the whole mass; `TV` is `tvDist`, half of it:

| | |
|---|---|
| `truncatedOutflow`, `truncatedFlow` | (1) `F_out = ∑_{t≤T} F_init πᵗ + ((T+1)M λ − ∑_{t≤T} F_term πᵗ)` |
| `truncatedOutflow_ac`, `truncatedOutflow_univ`, `truncatedOutflow_le_smul`, `errors_truncatedOutflow_le` | (1) `F_out ≪ λ`, `F_out(𝒮) = (T+1)M`, `F_out ≤ (T+1)(K+M)λ` when `F_init ≤ Kλ`, `δF_init(𝒮) + δF_term(𝒮) ≤ ‖F_init π^{T+1} − F_term π^{T+1}‖_TV` |
| `tvMass_pushIter_le_sqrt_mixingCoeff` | (3) **V1**: `‖F_init πⁿ − F_term πⁿ‖_TV ≤ √γₙ ‖φ‖₂`, `γₙ` of `def:summably_mixing` with `λ̂ = λ`; only `λπ ≪ λ` |
| `tvMass_pushIter_le_norm_transferOp₀_pow`, `tvMass_pushIter_le_of_powContraction`, `tvMass_pushIter_le_of_decay` | (3) V1 with `‖L₀ⁿ‖`, with `c^⌊n/N₀⌋` under `PowContraction N₀ c`, and with `√(Cρⁿ)` under `γₙ ≤ Cρⁿ` |
| `quantitative_universality_of_tvMass_le` | (2) the end-to-end statement: defect `≤ ε`, the sampler from `F_init` stopped with `F̂_term` ends a.s., `𝔼τ ≤ 1 + ε/2 + (T+1)M`, `TV(s_τ, F_term) ≤ ε` |
| `quantitative_universality_of_decay`, `quantitative_universality_of_powContraction` | (3) the same for `T + 1 ≥ log(√C‖φ‖₂/ε)/log(1/√ρ)`, resp. `T + 1 ≥ N₀ k`, `k ≥ log(‖φ‖₂/ε)/log(1/c)` |
| `minimalMoves_quantitative_universality`, `burgerMoves_quantitative_universality` | (4) on `𝕋²`, uniform weights, every translation, no cited Prop: `T + 1 ≥ (2640/23) log(‖φ‖₂/ε)`, resp. `8/(3 − 2√2)` (`= 8(3+2√2)`); conjuncts kept as listed in each docstring; sharper in `EGF.Quant.SharpConstants`: `94400/1807`, and `4(3 + 2√2)` for the unit shears |
| `eLpNorm_densityDiff_self_le`, `minimalMoves_quantitative_uniform_two` | (4) uniform start: `‖φ‖₂ ≤ √(M − 1)`; explicit numbers for the minimal four moves, uniform weights, every translation: `M = 2`, `ε = 2⁻ᵏ`, `T + 1 = 80k`, `𝔼τ ≤ 1 + 2⁻ᵏ/2 + 160k` (`37k` steps in `EGF.quantitative_uniform_two_sharp`) |
| `meanProj`, `Mixing.beta`, `Mixing.B` | (5) ported from GFNBounds (copied, never imported, OQ-1) on `Markov.densityActionL2` |
| `beta_eq_norm_transferOp₀_pow`, `summable_beta_of_powContraction`, `B_le_of_powContraction` | (5) `β̂ₙ = ‖L₀ⁿ‖`, `B̂ ≤ N₀/(1 − c)` under `PowContraction N₀ c` |
| `norm_sub_meanProj_le_B_mul`, `norm_sub_meanProj_le_of_oneSidedGap` | (5) the coercivity `‖h − Πh‖ ≤ B̂ ‖(I − L)h‖` (Neumann series), and `≤ ‖(I − L)h‖/(1 − c)` under a one-sided gap |
| `minimalMoves_B_le` | (5) `B̂ ≤ 2640/23` on `𝕋²`, minimal four moves, uniform weights, every translation (`94400/1807` in `EGF.B_le_sharp`) |

## Hypothesis checklist

| paper (`main.tex:775`) | here |
|---|---|
| `(𝒮, λ)` a measured Polish space | ⚠ changed: the Polish structure is dropped (any measurable space), and `λ` a probability is added (the normalisation of the mass `(T+1)M`) |
| `π` Markov, ergodic on `(𝒮, λ)` | ⚠ changed: `λπ = λ` (Walters' ergodicity contains it, `EGF/Universality.lean` finding 2); ergodicity is not assumed, the rate replaces it |
| summable `L²`-mixing coefficients | ⚠ strengthened to an explicit rate, as `main.tex:274` announces: `γₙ ≤ Cρⁿ` (`0 < ρ < 1`) with `λ̂ = λ`, or `PowContraction N₀ c` of the paper's operator on `L²₀(λ)`; V1 itself assumes nothing on `γₙ` |
| `F_init, F_term ≪ λ` probabilities with `L²(λ)` densities | ✓ `F_init ≪ λ`; ⚠ `F_term ≤ Mλ` (bounded density, `M` the price of the lift, unavoidable from `F_init = λ` for `λ`-preserving policies and, up to the factor `a/A`, for conductances in `[a, A]`: `EGF.factor_M_unavoidable`, SYNTHESIS V5); `φ ∈ L²(λ)` |
| conclusion `δF_init(𝒮) + δF_term(𝒮) < ε` | ✓ `≤ ε` at an explicit `T` (the strict `< ε` at `ε/2`), plus the outflow's mass and the sampler's `𝔼τ` and `TV(s_τ, F_term)` |
| conclusion `f_out ∈ L²(λ)` | ⚠ weakened: in general only `F_out ≪ λ` (`truncatedOutflow_ac`); a bounded, hence `L²(λ)`, density is proved only under the extra hypothesis `F_init ≤ Kλ` (`truncatedOutflow_le_smul`) |

## SCOPE (disclosed)

**Not marked.** `theo:universality_true` is certified in its printed form by
`EGF.main_universality`. This file is the quantitative form planned by DEC-305 (2) for the new
iteration (DEC-303): its rates do not go to v2; `quantitative_universality_of_powContraction` is an anchor of C-81 (a wording, applied). Every statement is
proved, no `sorry`, no named Prop. GFNBounds' `meanProj`, `Mixing.beta`, `Mixing.B` are copied
with provenance comments (OQ-1); `meanProj` is the `p = 2` case, its mean functional the inner
product with `1` (`inner_const_one_left`) in place of GFNBounds' Hölder-bounded `integralCLM`;
the coercivity is proved here from the Neumann series, not ported. V1's TV bound needs no
reversibility (SYNTHESIS V1: montenegro2006mathematical (2.11) [V], transferred [D], proved
here). Truncation at `t_max` (planner's item (6)) is T-egf-quant-stopping's.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

variable {S : Type*} [MeasurableSpace S]

/-! ## (1) The truncated outflow -/

/-- **The outflow of the truncated Neumann series, lifted by `(T+1)Mλ`**:
`F_out = ∑_{t≤T} F_init πᵗ + ((T+1)M λ − ∑_{t≤T} F_term πᵗ)` (`EGF.tvMass_construction` with
`R = (T+1)M λ`). -/
noncomputable def truncatedOutflow (π : Kernel S S) (lam : Measure S) (M : ℝ≥0) (T : ℕ)
    (Finit Fterm : Measure S) : Measure S :=
  ∑ t ∈ Finset.range (T + 1), pushIter π t Finit
    + ((((T : ℝ≥0) + 1) * M) • lam - ∑ t ∈ Finset.range (T + 1), pushIter π t Fterm)

instance isFiniteMeasure_truncatedOutflow (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [IsFiniteMeasure lam] (M : ℝ≥0) (T : ℕ) (Finit Fterm : Measure S) [IsFiniteMeasure Finit] :
    IsFiniteMeasure (truncatedOutflow π lam M T Finit Fterm) := by
  unfold truncatedOutflow; infer_instance

/-- The generative flow `(π, F_out)` of the truncated outflow. -/
noncomputable def truncatedFlow (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [IsFiniteMeasure lam] (M : ℝ≥0) (T : ℕ) (Finit Fterm : Measure S) [IsFiniteMeasure Finit] :
    GenerativeFlow S where
  policy := π
  outflow := truncatedOutflow π lam M T Finit Fterm
  isMarkovKernel_policy := inferInstance
  isFiniteMeasure_outflow := inferInstance

/-- `μ ≪ λ` and `λπ ≪ λ` give `μπⁿ ≪ λ`. -/
theorem pushIter_ac_of_bind_ac (π : Kernel S S) {lam μ : Measure S} (hac : lam.bind π ≪ lam)
    (h : μ ≪ lam) (n : ℕ) : pushIter π n μ ≪ lam := by
  induction n with
  | zero => exact h
  | succ n ih =>
      rw [pushIter_succ]
      exact (bind_ac_bind π ih).trans hac

/-- `μ ≤ M λ` and `λπ = λ` give `∑_{t≤T} μπᵗ ≤ (T+1)M λ`. -/
theorem sum_pushIter_le_smul (π : Kernel S S) {lam : Measure S} (hinv : lam.bind π = lam)
    {M : ℝ≥0} {μ : Measure S} (hM : μ ≤ (M : ℝ≥0∞) • lam) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), pushIter π t μ ≤ (((T : ℝ≥0) + 1) * M) • lam := by
  have h1 : ∀ t, pushIter π t μ ≤ (M : ℝ≥0∞) • lam := fun t => by
    calc pushIter π t μ ≤ pushIter π t ((M : ℝ≥0∞) • lam) := pushIter_mono π t hM
      _ = (M : ℝ≥0∞) • lam := by rw [pushIter_smul, pushIter_of_bind_eq π hinv]
  calc ∑ t ∈ Finset.range (T + 1), pushIter π t μ
        ≤ ∑ t ∈ Finset.range (T + 1), (M : ℝ≥0∞) • lam := Finset.sum_le_sum fun t _ => h1 t
    _ = (((T : ℝ≥0) + 1) * M) • lam := by
        rw [Finset.sum_const, Finset.card_range]
        ext s hs
        rw [Measure.smul_apply, Measure.smul_apply, Measure.smul_apply, Measure.nnreal_smul_coe_apply,
          nsmul_eq_mul, smul_eq_mul]
        push_cast
        ring

/-- **(1) The defect of the truncated outflow is the total variation at time `T + 1`**:
`δF_init(𝒮) + δF_term(𝒮) ≤ ‖F_init π^{T+1} − F_term π^{T+1}‖_TV`. -/
theorem errors_truncatedOutflow_le (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [IsFiniteMeasure lam] (hinv : lam.bind π = lam) (Finit Fterm : Measure S)
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] {M : ℝ≥0} (hM : Fterm ≤ (M : ℝ≥0∞) • lam)
    (T : ℕ) :
    initialError π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm Set.univ
        + terminalError π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm Set.univ
      ≤ tvMass (pushIter π (T + 1) Finit) (pushIter π (T + 1) Fterm) := by
  rw [errors_eq_tvMass]
  have hR : ((((T : ℝ≥0) + 1) * M) • lam).bind π = (((T : ℝ≥0) + 1) * M) • lam := by
    rw [show (((T : ℝ≥0) + 1) * M) • lam = ((((T : ℝ≥0) + 1) * M : ℝ≥0) : ℝ≥0∞) • lam from rfl,
      Measure.bind_smul, hinv]
  exact tvMass_construction π Finit Fterm _ hR T (sum_pushIter_le_smul π hinv hM T)

/-- **(1) The mass of the truncated outflow** is exactly `(T + 1)M`. -/
theorem truncatedOutflow_univ (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [IsProbabilityMeasure lam] (hinv : lam.bind π = lam) (Finit Fterm : Measure S)
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • lam) (T : ℕ) :
    truncatedOutflow π lam M T Finit Fterm Set.univ = ((T : ℝ≥0∞) + 1) * M := by
  have hB := sum_pushIter_le_smul π hinv hM T
  have hBu := hB Set.univ
  unfold truncatedOutflow
  rw [Measure.add_apply, Measure.sub_apply MeasurableSet.univ hB]
  simp only [Measure.finsetSum_apply, pushIter_univ, measure_univ, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at hBu ⊢
  rw [add_tsub_cancel_of_le hBu, Measure.smul_apply, Measure.nnreal_smul_coe_apply, measure_univ, mul_one]
  push_cast; ring

/-- **(1) The truncated outflow is absolutely continuous** with respect to `λ`. -/
theorem truncatedOutflow_ac (π : Kernel S S) {lam : Measure S} (hinv : lam.bind π = lam)
    {Finit : Measure S} (hinit : Finit ≪ lam) (Fterm : Measure S) (M : ℝ≥0) (T : ℕ) :
    truncatedOutflow π lam M T Finit Fterm ≪ lam := by
  intro s hs
  unfold truncatedOutflow
  rw [Measure.add_apply, Measure.finsetSum_apply]
  have h1 : ∀ t, pushIter π t Finit s = 0 := fun t =>
    pushIter_ac_of_bind_ac π (by rw [hinv]) hinit t hs
  have h2 : ((((T : ℝ≥0) + 1) * M) • lam - ∑ t ∈ Finset.range (T + 1), pushIter π t Fterm) s = 0 := by
    refine le_antisymm ((Measure.sub_le (μ := (((T : ℝ≥0) + 1) * M) • lam) s).trans ?_) zero_le
    rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply, hs, mul_zero]
  simp [h1, h2]

/-- **(1) A bounded initial density gives a bounded outflow density**: `F_init ≤ Kλ` gives
`F_out ≤ (T+1)(K+M) λ`. -/
theorem truncatedOutflow_le_smul (π : Kernel S S) {lam : Measure S} (hinv : lam.bind π = lam)
    {Finit : Measure S} {K : ℝ≥0} (hK : Finit ≤ (K : ℝ≥0∞) • lam) (Fterm : Measure S) (M : ℝ≥0)
    (T : ℕ) : truncatedOutflow π lam M T Finit Fterm ≤ (((T : ℝ≥0) + 1) * (K + M)) • lam := by
  unfold truncatedOutflow
  calc _ ≤ (((T : ℝ≥0) + 1) * K) • lam + (((T : ℝ≥0) + 1) * M) • lam :=
        add_le_add (sum_pushIter_le_smul π hinv hK T) Measure.sub_le
    _ = (((T : ℝ≥0) + 1) * (K + M)) • lam := by rw [mul_add, add_smul]

/-! ## (3) V1: total variation from an `L²` density, no reversibility -/

/-- `φ = dF_init/dλ − dF_term/dλ`, the signed density whose `L²(λ)` norm enters the rate. -/
noncomputable def densityDiff (lam Finit Fterm : Measure S) (s : S) : ℝ :=
  (Finit.rnDeriv lam s).toReal - (Fterm.rnDeriv lam s).toReal

/-- `(x²)^{1/2} = x` in `ℝ≥0∞`. -/
theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **V1** (montenegro2006mathematical (2.11), Remarks 2.17, 2.19 [V]; the transfer to atomic
kernels [D], proved here): for `λ` a probability, `π` Markov with `λπ ≪ λ`, and two measures
`≪ λ` of equal mass whose density difference `φ` is in `L²(λ)`,
`‖F_init πⁿ − F_term πⁿ‖_TV ≤ √γₙ ‖φ‖₂`, `γₙ = mixingCoeff π λ λ n` (`def:summably_mixing` with
`λ̂ = λ`). -/
theorem tvMass_pushIter_le_sqrt_mixingCoeff (π : Kernel S S) [IsMarkovKernel π]
    (lam : Measure S) [IsProbabilityMeasure lam] (hac : lam.bind π ≪ lam)
    {Finit Fterm : Measure S} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm]
    (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam) (hmass : Finit Set.univ = Fterm Set.univ)
    (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) (n : ℕ) :
    tvMass (pushIter π n Finit) (pushIter π n Fterm)
      ≤ mixingCoeff π lam lam n ^ (1 / 2 : ℝ) * eLpNorm (densityDiff lam Finit Fterm) 2 lam := by
  have hf₀m : Measurable (Finit.rnDeriv lam) := Measure.measurable_rnDeriv _ _
  have hf₁m : Measurable (Fterm.rnDeriv lam) := Measure.measurable_rnDeriv _ _
  have hφm : Measurable (densityDiff lam Finit Fterm) :=
    hf₀m.ennreal_toReal.sub hf₁m.ennreal_toReal
  have hφi : Integrable (densityDiff lam Finit Fterm) lam :=
    Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv
  have hφ0 : ∫ s, densityDiff lam Finit Fterm s ∂lam = 0 := by
    unfold densityDiff
    rw [integral_sub Measure.integrable_toReal_rnDeriv Measure.integrable_toReal_rnDeriv,
      Measure.integral_toReal_rnDeriv hinit, Measure.integral_toReal_rnDeriv hterm]
    simp [measureReal_def, hmass]
  set φ := densityDiff lam Finit Fterm with hφdef
  set U₀ := lam.withDensity fun x => ENNReal.ofReal (φ x) with hU₀
  set V₀ := lam.withDensity fun x => ENNReal.ofReal (-φ x) with hV₀
  haveI : IsFiniteMeasure U₀ := isFiniteMeasure_withDensity_ofReal hφi.2
  haveI : IsFiniteMeasure V₀ := isFiniteMeasure_withDensity_ofReal hφi.neg.2
  have hbal : Finit + V₀ = Fterm + U₀ := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq Finit lam hinit]
    conv_rhs => rw [← Measure.withDensity_rnDeriv_eq Fterm lam hterm]
    rw [hU₀, hV₀, ← withDensity_add_left hf₀m, ← withDensity_add_left hf₁m]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top Finit lam, Measure.rnDeriv_lt_top Fterm lam]
      with x h0 h1
    simp only [Pi.add_apply, hφdef, densityDiff, neg_sub]
    rw [ofReal_toReal_sub_toReal h1.ne h0.ne, ofReal_toReal_sub_toReal h0.ne h1.ne]
    rcases le_total (Finit.rnDeriv lam x) (Fterm.rnDeriv lam x) with h | h
    · rw [tsub_eq_zero_of_le h, add_zero, add_tsub_cancel_of_le h]
    · rw [tsub_eq_zero_of_le h, add_zero, add_tsub_cancel_of_le h]
  have hU : pushIter π n U₀ ≪ lam :=
    pushIter_ac_of_bind_ac π hac (withDensity_absolutelyContinuous _ _) n
  have hV : pushIter π n V₀ ≪ lam :=
    pushIter_ac_of_bind_ac π hac (withDensity_absolutelyContinuous _ _) n
  have hu : lam.withDensity ((pushIter π n U₀).rnDeriv lam) = pushIter π n U₀ :=
    Measure.withDensity_rnDeriv_eq _ _ hU
  have hv : lam.withDensity ((pushIter π n V₀).rnDeriv lam) = pushIter π n V₀ :=
    Measure.withDensity_rnDeriv_eq _ _ hV
  have hstep1 : tvMass (pushIter π n Finit) (pushIter π n Fterm)
      ≤ ∫⁻ s, ENNReal.ofReal |transfer π lam n φ s| ∂lam := by
    calc tvMass (pushIter π n Finit) (pushIter π n Fterm)
        ≤ tvMass (pushIter π n Finit + pushIter π n V₀) (pushIter π n Fterm + pushIter π n V₀) :=
          tvMass_le_add_right _ _ _
      _ = tvMass (pushIter π n Fterm + pushIter π n U₀) (pushIter π n Fterm + pushIter π n V₀) := by
          rw [← pushIter_add, hbal, pushIter_add]
      _ ≤ tvMass (pushIter π n U₀) (pushIter π n V₀) := tvMass_add_left_le _ _ _
      _ = tvMass (lam.withDensity ((pushIter π n U₀).rnDeriv lam))
            (lam.withDensity ((pushIter π n V₀).rnDeriv lam)) := by rw [hu, hv]
      _ ≤ ∫⁻ s, (((pushIter π n U₀).rnDeriv lam s - (pushIter π n V₀).rnDeriv lam s)
            + ((pushIter π n V₀).rnDeriv lam s - (pushIter π n U₀).rnDeriv lam s)) ∂lam :=
          tvMass_withDensity_le lam (Measure.measurable_rnDeriv _ _)
            (Measure.measurable_rnDeriv _ _)
      _ = ∫⁻ s, ENNReal.ofReal |transfer π lam n φ s| ∂lam := by
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.rnDeriv_lt_top (pushIter π n U₀) lam,
            Measure.rnDeriv_lt_top (pushIter π n V₀) lam] with s hs1 hs2
          rw [tsub_add_tsub_eq_ofReal_abs hs1.ne hs2.ne]
          rfl
  have hg : Measurable (transfer π lam n φ) := measurable_transfer π lam n φ
  have h1 : ∫⁻ s, ENNReal.ofReal |transfer π lam n φ s| ∂lam
      = eLpNorm (transfer π lam n φ) 1 lam := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp_rw [Real.enorm_eq_ofReal_abs]
  have h2 : eLpNorm (transfer π lam n φ) 1 lam ≤ eLpNorm (transfer π lam n φ) 2 lam :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hg.aestronglyMeasurable
  have h3 : eLpNorm (transfer π lam n φ) 2 lam ^ 2 ≤ mixingCoeff π lam lam n * eLpNorm φ 2 lam ^ 2 := by
    rw [eLpNorm_two_sq_eq_lintegral]
    exact lintegral_transfer_sq_le π lam lam Measure.AbsolutelyContinuous.rfl n hφm hL2 hφ0
  have h4 : eLpNorm (transfer π lam n φ) 2 lam
      ≤ mixingCoeff π lam lam n ^ (1 / 2 : ℝ) * eLpNorm φ 2 lam := by
    have h5 := ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_half, sq_rpow_half] at h5
  calc tvMass (pushIter π n Finit) (pushIter π n Fterm)
      ≤ ∫⁻ s, ENNReal.ofReal |transfer π lam n φ s| ∂lam := hstep1
    _ = eLpNorm (transfer π lam n φ) 1 lam := h1
    _ ≤ eLpNorm (transfer π lam n φ) 2 lam := h2
    _ ≤ _ := h4

/-- `(ofReal x)^{1/2} = ofReal √x` (both `0` for `x ≤ 0`). -/
theorem ofReal_rpow_half (x : ℝ) : ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt x) := by
  rcases le_total 0 x with hx | hx
  · rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]
  · rw [ENNReal.ofReal_of_nonpos hx, Real.sqrt_eq_zero_of_nonpos hx, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (by norm_num)]

/-- **V1 with the paper's operator on `L²₀`**: `‖F_init πⁿ − F_term πⁿ‖_TV ≤ ‖L₀ⁿ‖ ‖φ‖₂`. -/
theorem tvMass_pushIter_le_norm_transferOp₀_pow (π : Kernel S S) [IsMarkovKernel π]
    (lam : Measure S) [IsProbabilityMeasure lam] (hinv : lam.bind π = lam)
    {Finit Fterm : Measure S} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm]
    (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam) (hmass : Finit Set.univ = Fterm Set.univ)
    (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) (n : ℕ) :
    tvMass (pushIter π n Finit) (pushIter π n Fterm)
      ≤ ENNReal.ofReal ‖transferOp₀ π lam hinv ^ n‖
        * eLpNorm (densityDiff lam Finit Fterm) 2 lam := by
  have h := tvMass_pushIter_le_sqrt_mixingCoeff π lam (Measure.absolutelyContinuous_of_le hinv.le)
    hinit hterm hmass hL2 n
  rwa [mixingCoeff_eq_norm_transferOp₀_pow hinv n, ofReal_rpow_half,
    Real.sqrt_sq (norm_nonneg (transferOp₀ π lam hinv ^ n))] at h

/-- **V1 under a power contraction** `‖L₀^{N₀}‖ ≤ c`: `‖F_init πⁿ − F_term πⁿ‖_TV ≤ c^⌊n/N₀⌋ ‖φ‖₂`. -/
theorem tvMass_pushIter_le_of_powContraction (π : Kernel S S) [IsMarkovKernel π]
    (lam : Measure S) [IsProbabilityMeasure lam] (hinv : lam.bind π = lam)
    {Finit Fterm : Measure S} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm]
    (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam) (hmass : Finit Set.univ = Fterm Set.univ)
    (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) {N₀ : ℕ} {c : ℝ}
    (hc : PowContraction (transferOp₀ π lam hinv) N₀ c) (n : ℕ) :
    tvMass (pushIter π n Finit) (pushIter π n Fterm)
      ≤ ENNReal.ofReal (c ^ (n / N₀)) * eLpNorm (densityDiff lam Finit Fterm) 2 lam := by
  refine (tvMass_pushIter_le_norm_transferOp₀_pow π lam hinv hinit hterm hmass hL2 n).trans ?_
  gcongr
  exact hc.norm_pow_le (norm_transferOp₀_le_one hinv) n

/-- **V1 under exponential decay** `γₙ ≤ Cρⁿ` (`main.tex:274`; v2 l.921):
`‖F_init πⁿ − F_term πⁿ‖_TV ≤ √(Cρⁿ) ‖φ‖₂`. -/
theorem tvMass_pushIter_le_of_decay (π : Kernel S S) [IsMarkovKernel π]
    (lam : Measure S) [IsProbabilityMeasure lam] (hac : lam.bind π ≪ lam)
    {Finit Fterm : Measure S} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm]
    (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam) (hmass : Finit Set.univ = Fterm Set.univ)
    (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) {C ρ : ℝ}
    (hγ : ∀ n, mixingCoeff π lam lam n ≤ ENNReal.ofReal (C * ρ ^ n)) (n : ℕ) :
    tvMass (pushIter π n Finit) (pushIter π n Fterm)
      ≤ ENNReal.ofReal (Real.sqrt (C * ρ ^ n)) * eLpNorm (densityDiff lam Finit Fterm) 2 lam := by
  refine (tvMass_pushIter_le_sqrt_mixingCoeff π lam hac hinit hterm hmass hL2 n).trans ?_
  gcongr
  calc mixingCoeff π lam lam n ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * ρ ^ n) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (hγ n) (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (C * ρ ^ n)) := ofReal_rpow_half _

/-! ## The number of steps -/

/-- **The choice of `T`**: for `0 < r < 1`, `a ≥ 0`, `ε > 0` and `n ≥ log(a/ε)/log(1/r)`,
`a rⁿ ≤ ε`. -/
theorem mul_pow_le_of_log_div_le {a r ε : ℝ} (ha : 0 ≤ a) (hr0 : 0 < r) (hr1 : r < 1)
    (hε : 0 < ε) {n : ℕ} (hn : Real.log (a / ε) / Real.log (1 / r) ≤ n) : a * r ^ n ≤ ε := by
  have hlr : 0 < Real.log (1 / r) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hr0 |>.mpr hr1)
  rcases le_or_gt a ε with h | h
  · calc a * r ^ n ≤ a * 1 := by gcongr; exact pow_le_one₀ hr0.le hr1.le
      _ ≤ ε := by linarith
  · have ha0 : 0 < a := hε.trans h
    have h1 : Real.log (a / ε) ≤ Real.log ((1 / r) ^ n) := by
      rw [Real.log_pow]; rwa [div_le_iff₀ hlr] at hn
    have h2 : a / ε ≤ (1 / r) ^ n :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
    rw [div_le_iff₀ hε, one_div, inv_pow] at h2
    have hrn : 0 < r ^ n := pow_pos hr0 n
    calc a * r ^ n ≤ (r ^ n)⁻¹ * ε * r ^ n := by gcongr
      _ = ε := by field_simp

/-- `log(1/r) ≥ 1 − r`: the step count `log(a/ε)/(1 − r)` suffices. -/
theorem log_div_log_le_of_div_sub_le {a r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {x : ℝ}
    (hx : 0 ≤ x) (h : Real.log (a / ε) / (1 - r) ≤ x) :
    Real.log (a / ε) / Real.log (1 / r) ≤ x := by
  have hlr : 0 < Real.log (1 / r) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hr0 |>.mpr hr1)
  have hle : 1 - r ≤ Real.log (1 / r) := by
    rw [one_div, Real.log_inv]; have := Real.log_le_sub_one_of_pos hr0; linarith
  rcases le_or_gt (Real.log (a / ε)) 0 with h0 | h0
  · exact (div_nonpos_of_nonpos_of_nonneg h0 hlr.le).trans hx
  · calc Real.log (a / ε) / Real.log (1 / r) ≤ Real.log (a / ε) / (1 - r) :=
          div_le_div_of_nonneg_left h0.le (by linarith) hle
      _ ≤ x := h

/-! ## (2) The end-to-end statement -/

/-- **(2) Quantitative universality, end to end**: if `‖F_init π^{T+1} − F_term π^{T+1}‖_TV ≤ ε`,
the truncated outflow `F_out` (mass `(T+1)M`, `≪ λ`) has `δF_init(𝒮) + δF_term(𝒮) ≤ ε`; the
sampler of `(π, F_out)` run from `F_init` and stopped with `F̂_term = F_term + δF_term`
(`main_quantitative_sampling`) ends almost surely, with `𝔼τ ≤ 1 + ε/2 + (T+1)M`, and
`TV(s_τ, F_term) ≤ ε`. -/
theorem quantitative_universality_of_tvMass_le (π : Kernel S S) [IsMarkovKernel π]
    (lam : Measure S) [IsProbabilityMeasure lam] (hinv : lam.bind π = lam)
    (Finit Fterm : Measure S) [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm]
    (hinit : Finit ≪ lam) {M : ℝ≥0} (hM : Fterm ≤ (M : ℝ≥0∞) • lam) (T : ℕ) {ε : ℝ≥0∞}
    (hT : tvMass (pushIter π (T + 1) Finit) (pushIter π (T + 1) Fterm) ≤ ε) :
    truncatedOutflow π lam M T Finit Fterm ≪ lam ∧
    truncatedOutflow π lam M T Finit Fterm Set.univ = ((T : ℝ≥0∞) + 1) * M ∧
    initialError π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm Set.univ
        + terminalError π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm Set.univ ≤ ε ∧
    (truncatedFlow π lam M T Finit Fterm).pathLaw Finit
        (virtualTerm π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm)
        {ω | stopTime ω = ⊤} = 0 ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂((truncatedFlow π lam M T Finit Fterm).pathLaw Finit
        (virtualTerm π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm))
      ≤ 1 + ε / 2 + ((T : ℝ≥0∞) + 1) * M ∧
    tvDist (((truncatedFlow π lam M T Finit Fterm).pathLaw Finit
        (virtualTerm π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm)).map sampledState)
        Fterm ≤ ε := by
  set Fout := truncatedOutflow π lam M T Finit Fterm with hFout
  set F := truncatedFlow π lam M T Finit Fterm with hF
  have herr := (errors_truncatedOutflow_le π lam hinv Finit Fterm hM T).trans hT
  have hmassF := truncatedOutflow_univ π lam hinv Finit Fterm hM T
  -- the two defects have the same mass
  have hδeq : initialError π Fout Finit Fterm Set.univ = terminalError π Fout Finit Fterm Set.univ := by
    have h := virtualInit_univ π Fout Finit Fterm
    simp only [virtualInit, virtualTerm, Measure.add_apply, measure_univ] at h
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h
  set δi := initialError π Fout Finit Fterm Set.univ with hδi
  set δt := terminalError π Fout Finit Fterm Set.univ with hδt
  have hδhalf : δi ≤ ε / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_two]
    calc δi + δi = δi + δt := by rw [← hδeq]
      _ ≤ ε := herr
  have hQ := main_quantitative_sampling F (Finit := Finit) (Fterm := Fterm)
    (IsProbabilityMeasure.ne_zero Finit)
  obtain ⟨htop, hEτ, hprob, hmass, hTV, -⟩ := hQ
  have hpol : F.policy = π := rfl
  have hout : F.outflow = Fout := rfl
  rw [hpol, hout] at htop hEτ hprob hmass hTV
  haveI := hprob
  refine ⟨truncatedOutflow_ac π hinv hinit Fterm M T, hmassF, herr, htop, ?_, ?_⟩
  · calc ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit (virtualTerm π Fout Finit Fterm))
        ≤ (virtualTerm π Fout Finit Fterm Set.univ + Fout Set.univ) / Finit Set.univ := hEτ
      _ = 1 + δi + ((T : ℝ≥0∞) + 1) * M := by
          rw [hmass, measure_univ, div_one, hmassF]
      _ ≤ 1 + ε / 2 + ((T : ℝ≥0∞) + 1) * M := by gcongr
  · have hFhat : virtualTerm π Fout Finit Fterm = Fterm + terminalError π Fout Finit Fterm := rfl
    have hhat1 : 1 ≤ virtualTerm π Fout Finit Fterm Set.univ := by
      rw [hmass, measure_univ]; exact le_self_add
    have hnorm : normalize Fterm = Fterm := by
      rw [normalize, measure_univ, inv_one, one_smul]
    have h2 := tvDist_normalize_add_le Fterm (terminalError π Fout Finit Fterm)
      (IsProbabilityMeasure.ne_zero Fterm)
    rw [hnorm, ← hFhat] at h2
    have hle : ∀ x : ℝ≥0∞, x / virtualTerm π Fout Finit Fterm Set.univ ≤ x := fun x =>
      ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le hhat1)
    calc tvDist ((F.pathLaw Finit (virtualTerm π Fout Finit Fterm)).map sampledState) Fterm
        ≤ tvDist ((F.pathLaw Finit (virtualTerm π Fout Finit Fterm)).map sampledState)
            (normalize (virtualTerm π Fout Finit Fterm))
          + tvDist (normalize (virtualTerm π Fout Finit Fterm)) Fterm := tvDist_triangle _ _ _
      _ ≤ δi / virtualTerm π Fout Finit Fterm Set.univ
          + δt / virtualTerm π Fout Finit Fterm Set.univ := by
          refine add_le_add hTV ?_
          rw [tvDist_comm]; exact h2
      _ ≤ δi + δt := add_le_add (hle _) (hle _)
      _ ≤ ε := herr

/-- **(3) Quantitative universality under exponential decay** `γₙ ≤ Cρⁿ`, `0 < ρ < 1`
(`main.tex:274`, v2 l.921): with `T + 1 ≥ log(√C ‖φ‖₂/ε)/log(1/√ρ)`, the conclusions of
`quantitative_universality_of_tvMass_le` hold at `ε`. -/
theorem quantitative_universality_of_decay (π : Kernel S S) [IsMarkovKernel π]
    (lam : Measure S) [IsProbabilityMeasure lam] (hinv : lam.bind π = lam)
    (Finit Fterm : Measure S) [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm]
    (hinit : Finit ≪ lam) {M : ℝ≥0} (hM : Fterm ≤ (M : ℝ≥0∞) • lam)
    (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ : ∀ n, mixingCoeff π lam lam n ≤ ENNReal.ofReal (C * ρ ^ n)) {ε : ℝ} (hε : 0 < ε)
    (T : ℕ) (hT : Real.log (Real.sqrt C * (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal / ε)
      / Real.log (1 / Real.sqrt ρ) ≤ T + 1) :
    truncatedOutflow π lam M T Finit Fterm ≪ lam ∧
    truncatedOutflow π lam M T Finit Fterm Set.univ = ((T : ℝ≥0∞) + 1) * M ∧
    initialError π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm Set.univ
        + terminalError π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm Set.univ
      ≤ ENNReal.ofReal ε ∧
    (truncatedFlow π lam M T Finit Fterm).pathLaw Finit
        (virtualTerm π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm)
        {ω | stopTime ω = ⊤} = 0 ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂((truncatedFlow π lam M T Finit Fterm).pathLaw Finit
        (virtualTerm π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm))
      ≤ 1 + ENNReal.ofReal ε / 2 + ((T : ℝ≥0∞) + 1) * M ∧
    tvDist (((truncatedFlow π lam M T Finit Fterm).pathLaw Finit
        (virtualTerm π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm)).map sampledState)
        Fterm ≤ ENNReal.ofReal ε := by
  have hterm : Fterm ≪ lam :=
    (Measure.absolutelyContinuous_of_le hM).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hmass : Finit Set.univ = Fterm Set.univ := by rw [measure_univ, measure_univ]
  have hNfin : eLpNorm (densityDiff lam Finit Fterm) 2 lam ≠ ∞ := hL2.2.ne
  have hV := tvMass_pushIter_le_of_decay π lam (Measure.absolutelyContinuous_of_le hinv.le) hinit
    hterm hmass hL2 hγ (T + 1)
  have hρs0 : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ0
  have hρs1 : Real.sqrt ρ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hρ1
  have harith : Real.sqrt C * (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal
      * Real.sqrt ρ ^ (T + 1) ≤ ε :=
    mul_pow_le_of_log_div_le (by positivity) hρs0 hρs1 hε (by push_cast; exact hT)
  have hsqrtpow : Real.sqrt (ρ ^ (T + 1)) = Real.sqrt ρ ^ (T + 1) := by
    conv_lhs => rw [← Real.sq_sqrt hρ0.le, ← pow_mul, mul_comm, pow_mul]
    exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)
  have hbound : tvMass (pushIter π (T + 1) Finit) (pushIter π (T + 1) Fterm)
      ≤ ENNReal.ofReal ε := by
    refine hV.trans ?_
    rw [← ENNReal.ofReal_toReal hNfin, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      Real.sqrt_mul' _ (pow_nonneg hρ0.le _), hsqrtpow]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ harith)
    ring
  exact quantitative_universality_of_tvMass_le π lam hinv Finit Fterm hinit hM T hbound

/-- **(3) Quantitative universality under a power contraction** `‖L₀^{N₀}‖ ≤ c`, `0 < c < 1`, of
the paper's operator on `L²₀(λ)`: with `k ≥ log(‖φ‖₂/ε)/log(1/c)` and `T + 1 ≥ N₀ k`, the
conclusions of `quantitative_universality_of_tvMass_le` hold at `ε`. -/
theorem quantitative_universality_of_powContraction (π : Kernel S S) [IsMarkovKernel π]
    (lam : Measure S) [IsProbabilityMeasure lam] (hinv : lam.bind π = lam)
    (Finit Fterm : Measure S) [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm]
    (hinit : Finit ≪ lam) {M : ℝ≥0} (hM : Fterm ≤ (M : ℝ≥0∞) • lam)
    (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) {N₀ : ℕ} (hN₀ : 0 < N₀) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hc : PowContraction (transferOp₀ π lam hinv) N₀ c) {ε : ℝ}
    (hε : 0 < ε) (k T : ℕ)
    (hk : Real.log ((eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal / ε)
      / Real.log (1 / c) ≤ k) (hT : N₀ * k ≤ T + 1) :
    truncatedOutflow π lam M T Finit Fterm ≪ lam ∧
    truncatedOutflow π lam M T Finit Fterm Set.univ = ((T : ℝ≥0∞) + 1) * M ∧
    initialError π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm Set.univ
        + terminalError π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm Set.univ
      ≤ ENNReal.ofReal ε ∧
    (truncatedFlow π lam M T Finit Fterm).pathLaw Finit
        (virtualTerm π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm)
        {ω | stopTime ω = ⊤} = 0 ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂((truncatedFlow π lam M T Finit Fterm).pathLaw Finit
        (virtualTerm π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm))
      ≤ 1 + ENNReal.ofReal ε / 2 + ((T : ℝ≥0∞) + 1) * M ∧
    tvDist (((truncatedFlow π lam M T Finit Fterm).pathLaw Finit
        (virtualTerm π (truncatedOutflow π lam M T Finit Fterm) Finit Fterm)).map sampledState)
        Fterm ≤ ENNReal.ofReal ε := by
  have hterm : Fterm ≪ lam :=
    (Measure.absolutelyContinuous_of_le hM).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hmass : Finit Set.univ = Fterm Set.univ := by rw [measure_univ, measure_univ]
  have hNfin : eLpNorm (densityDiff lam Finit Fterm) 2 lam ≠ ∞ := hL2.2.ne
  have hV := tvMass_pushIter_le_of_powContraction π lam hinv hinit hterm hmass hL2 hc (T + 1)
  have hk' : k ≤ (T + 1) / N₀ := (Nat.le_div_iff_mul_le hN₀).2 (by rw [mul_comm]; exact hT)
  have hpow : c ^ ((T + 1) / N₀) ≤ c ^ k := pow_le_pow_of_le_one hc0.le hc1.le hk'
  have harith : (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal * c ^ k ≤ ε :=
    mul_pow_le_of_log_div_le ENNReal.toReal_nonneg hc0 hc1 hε hk
  have hbound : tvMass (pushIter π (T + 1) Finit) (pushIter π (T + 1) Fterm)
      ≤ ENNReal.ofReal ε := by
    refine hV.trans ?_
    rw [← ENNReal.ofReal_toReal hNfin, ← ENNReal.ofReal_mul (pow_nonneg hc0.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c ^ ((T + 1) / N₀) * (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal
        ≤ c ^ k * (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal :=
          mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg
      _ ≤ ε := by rw [mul_comm]; exact harith
  exact quantitative_universality_of_tvMass_le π lam hinv Finit Fterm hinit hM T hbound

/-! ## (4) The torus -/

/-- The uniform kernel of `p ≥ 1` torus moves is Markov. -/
instance isMarkovKernel_torusUniformKernel {d p : ℕ} [NeZero p]
    (A : Fin p → Matrix (Fin d) (Fin d) ℤ) (b : Fin p → UnitAddTorus (Fin d)) :
    IsMarkovKernel (torusUniformKernel A b) :=
  (isEGFPolicy_torusUniformKernel (Nat.pos_of_ne_zero (NeZero.ne p)) A b).isMarkovKernel

/-- The Haar measure of `𝕋ᵈ` is invariant under the uniform kernel of invertible moves. -/
theorem bind_torusUniformKernel {d p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin d) (Fin d) ℤ}
    (hA : ∀ i, IsUnit (A i).det) (b : Fin p → UnitAddTorus (Fin d)) :
    (volume : Measure (UnitAddTorus (Fin d))).bind (torusUniformKernel A b) = volume := by
  rw [torusUniformKernel_eq_egfKernelConst hA b]
  exact bind_egfKernelConst (measurePreserving_torusAffineMEquiv hA b)
    burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight

/-- **The minimal four moves decay at rate `c² = (2617/2640)²`, every translation**:
`γₙ ≤ 1 · ((2617/2640)²)ⁿ` (`EGF.minimalMoves_gaps`, no cited Prop). -/
theorem minimalMoves_mixingCoeff_le (b : Fin 4 → UnitAddTorus (Fin 2)) (n : ℕ) :
    mixingCoeff (torusUniformKernel minimalMoves b) volume volume n
      ≤ ENNReal.ofReal (1 * ((2617 / 2640 : ℝ) ^ 2) ^ n) := by
  refine ((minimalMoves_gaps b).2.2.2.2.2.2.2.2.1 n).trans (le_of_eq ?_)
  rw [one_mul, ← pow_mul]
  norm_num

/-- **(4) EGF's minimal four moves `{S^{±1}, T^{±1}}` on `𝕋²`, uniform weights, every
translation `b`**: with `T + 1 ≥ (2640/23) log(‖φ‖₂/ε)`, the truncated outflow is `≪ λ`, has mass
`(T+1)M` and defect `≤ ε`, and its sampler has `𝔼τ ≤ 1 + ε/2 + (T+1)M` and `TV(s_τ, F_term) ≤ ε`.
These five conjuncts are kept; the almost-sure termination of `quantitative_universality_of_decay`
is not restated. No cited Prop. -/
theorem minimalMoves_quantitative_universality (b : Fin 4 → UnitAddTorus (Fin 2))
    (Finit Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Finit]
    [IsProbabilityMeasure Fterm] (hinit : Finit ≪ volume) {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • volume) (hL2 : MemLp (densityDiff volume Finit Fterm) 2 volume)
    {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (hT : 2640 / 23 * Real.log ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε)
      ≤ T + 1) :
    truncatedOutflow (torusUniformKernel minimalMoves b) volume M T Finit Fterm ≪ volume ∧
    truncatedOutflow (torusUniformKernel minimalMoves b) volume M T Finit Fterm Set.univ
      = ((T : ℝ≥0∞) + 1) * M ∧
    initialError (torusUniformKernel minimalMoves b)
          (truncatedOutflow (torusUniformKernel minimalMoves b) volume M T Finit Fterm)
          Finit Fterm Set.univ
        + terminalError (torusUniformKernel minimalMoves b)
          (truncatedOutflow (torusUniformKernel minimalMoves b) volume M T Finit Fterm)
          Finit Fterm Set.univ
      ≤ ENNReal.ofReal ε ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞)
        ∂((truncatedFlow (torusUniformKernel minimalMoves b) volume M T Finit Fterm).pathLaw Finit
          (virtualTerm (torusUniformKernel minimalMoves b)
            (truncatedOutflow (torusUniformKernel minimalMoves b) volume M T Finit Fterm)
            Finit Fterm))
      ≤ 1 + ENNReal.ofReal ε / 2 + ((T : ℝ≥0∞) + 1) * M ∧
    tvDist (((truncatedFlow (torusUniformKernel minimalMoves b) volume M T Finit Fterm).pathLaw
        Finit (virtualTerm (torusUniformKernel minimalMoves b)
          (truncatedOutflow (torusUniformKernel minimalMoves b) volume M T Finit Fterm)
          Finit Fterm)).map sampledState) Fterm ≤ ENNReal.ofReal ε := by
  have hinv := bind_torusUniformKernel isUnit_det_minimalMoves b
  have h := quantitative_universality_of_decay (torusUniformKernel minimalMoves b) volume hinv
    Finit Fterm hinit hM hL2 (C := 1) (ρ := (2617 / 2640) ^ 2) (by norm_num) (by norm_num)
    (minimalMoves_mixingCoeff_le b) hε T ?_
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · rw [Real.sqrt_one, one_mul, Real.sqrt_sq (by norm_num)]
    refine log_div_log_le_of_div_sub_le (by norm_num) (by norm_num) (by positivity) ?_
    calc Real.log ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε)
          / (1 - 2617 / 2640)
        = 2640 / 23 * Real.log ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε) := by
          ring
      _ ≤ T + 1 := hT

/-- **(4) The Burger families** (unit shears at `m = m' = 1`, Sanov's shears by `2` at
`m = m' = 2`), uniform weights, every translation: with `T + 1 ≥ 8/(3 − 2√2) · log(‖φ‖₂/ε)`
(`1/(1 − c)` for `c = 1 − (3 − 2√2)/8`, `≈ 46.6`), the truncated outflow has defect `≤ ε`, and its
sampler has `𝔼τ ≤ 1 + ε/2 + (T+1)M` and `TV(s_τ, F_term) ≤ ε`. Only these three conjuncts are
kept; `F_out ≪ λ`, the mass `(T+1)M` and the almost-sure termination of
`quantitative_universality_of_decay` are not restated. No cited Prop. -/
theorem burgerMoves_quantitative_universality {m m' : ℤ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (b : Fin 4 → UnitAddTorus (Fin 2))
    (Finit Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Finit]
    [IsProbabilityMeasure Fterm] (hinit : Finit ≪ volume) {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • volume) (hL2 : MemLp (densityDiff volume Finit Fterm) 2 volume)
    {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (hT : 8 / (3 - 2 * Real.sqrt 2)
      * Real.log ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε) ≤ T + 1) :
    initialError (torusUniformKernel (burgerMoves m m') b)
          (truncatedOutflow (torusUniformKernel (burgerMoves m m') b) volume M T Finit Fterm)
          Finit Fterm Set.univ
        + terminalError (torusUniformKernel (burgerMoves m m') b)
          (truncatedOutflow (torusUniformKernel (burgerMoves m m') b) volume M T Finit Fterm)
          Finit Fterm Set.univ
      ≤ ENNReal.ofReal ε ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞)
        ∂((truncatedFlow (torusUniformKernel (burgerMoves m m') b) volume M T Finit Fterm).pathLaw
          Finit (virtualTerm (torusUniformKernel (burgerMoves m m') b)
            (truncatedOutflow (torusUniformKernel (burgerMoves m m') b) volume M T Finit Fterm)
            Finit Fterm))
      ≤ 1 + ENNReal.ofReal ε / 2 + ((T : ℝ≥0∞) + 1) * M ∧
    tvDist (((truncatedFlow (torusUniformKernel (burgerMoves m m') b) volume M T Finit
        Fterm).pathLaw Finit (virtualTerm (torusUniformKernel (burgerMoves m m') b)
          (truncatedOutflow (torusUniformKernel (burgerMoves m m') b) volume M T Finit Fterm)
          Finit Fterm)).map sampledState) Fterm ≤ ENNReal.ofReal ε := by
  have hinv := bind_torusUniformKernel (isUnit_det_burgerMoves m m') b
  have h6 := one_sixth_le_three_sub_two_sqrt_two
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set c : ℝ := 1 - (3 - 2 * Real.sqrt 2) / 8 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc1 : c < 1 := by rw [hc]; linarith
  have hγ : ∀ n, mixingCoeff (torusUniformKernel (burgerMoves m m') b) volume volume n
      ≤ ENNReal.ofReal (1 * (c ^ 2) ^ n) := fun n => by
    refine ((burgerMoves_gaps hm hm' b).2.2.2.2.2.2.2.2.1 n).trans (le_of_eq ?_)
    rw [one_mul, ← pow_mul]
  have h := quantitative_universality_of_decay (torusUniformKernel (burgerMoves m m') b) volume
    hinv Finit Fterm hinit hM hL2 (C := 1) (ρ := c ^ 2) (by positivity)
    (by nlinarith) hγ hε T ?_
  · exact ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · rw [Real.sqrt_one, one_mul, Real.sqrt_sq hc0.le]
    refine log_div_log_le_of_div_sub_le hc0 hc1 (by positivity) ?_
    have hd : (0 : ℝ) < 3 - 2 * Real.sqrt 2 := by linarith
    calc Real.log ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε) / (1 - c)
        = 8 / (3 - 2 * Real.sqrt 2)
          * Real.log ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε) := by
          rw [show 1 - c = (3 - 2 * Real.sqrt 2) / 8 by rw [hc]; ring, div_div_eq_mul_div]
          ring
      _ ≤ T + 1 := hT

/-- **Uniform start**: for `F_init = λ` and `F_term ≤ Mλ` probabilities, `φ = 1 − dF_term/dλ` is
in `L²(λ)` with `‖φ‖₂ ≤ √(M − 1)`. -/
theorem eLpNorm_densityDiff_self_le (lam : Measure S) [IsProbabilityMeasure lam]
    (Fterm : Measure S) [IsProbabilityMeasure Fterm] {M : ℝ≥0} (hM : Fterm ≤ (M : ℝ≥0∞) • lam) :
    MemLp (densityDiff lam lam Fterm) 2 lam ∧
      (eLpNorm (densityDiff lam lam Fterm) 2 lam).toReal ≤ Real.sqrt (M - 1) := by
  have hterm : Fterm ≪ lam :=
    (Measure.absolutelyContinuous_of_le hM).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hfm : Measurable (Fterm.rnDeriv lam) := Measure.measurable_rnDeriv _ _
  have hfM : Fterm.rnDeriv lam ≤ᵐ[lam] fun _ => (M : ℝ≥0∞) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hfm fun s hs _ => ?_
    rw [Measure.setLIntegral_rnDeriv hterm, setLIntegral_const]
    calc Fterm s ≤ ((M : ℝ≥0∞) • lam) s := hM s
      _ = M * lam s := by rw [Measure.smul_apply, smul_eq_mul]
  set g : S → ℝ := fun s => (Fterm.rnDeriv lam s).toReal with hg
  have hφ : densityDiff lam lam Fterm =ᵐ[lam] fun s => 1 - g s := by
    filter_upwards [Measure.rnDeriv_self lam] with s hs
    simp [densityDiff, hs, hg]
  have hg0 : ∀ s, 0 ≤ g s := fun s => ENNReal.toReal_nonneg
  have hgM : ∀ᵐ s ∂lam, g s ≤ M := by
    filter_upwards [hfM] with s hs
    exact ENNReal.toReal_le_of_le_ofReal M.coe_nonneg (by simpa using hs)
  have hgi : Integrable g lam := Measure.integrable_toReal_rnDeriv
  have hgint : ∫ s, g s ∂lam = 1 := by
    rw [hg, Measure.integral_toReal_rnDeriv hterm]; simp [measureReal_def]
  have hφm : Measurable (densityDiff lam lam Fterm) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub hfm.ennreal_toReal
  have hbound : ∀ᵐ s ∂lam, ‖densityDiff lam lam Fterm s‖ ≤ max 1 (M : ℝ) := by
    filter_upwards [hφ, hgM] with s hs hsM
    rw [hs, Real.norm_eq_abs, abs_le]
    have := hg0 s
    constructor
    · have := le_max_right 1 (M : ℝ); linarith
    · have := le_max_left 1 (M : ℝ); linarith
  have hmem : MemLp (densityDiff lam lam Fterm) 2 lam :=
    MemLp.of_bound hφm.aestronglyMeasurable _ hbound
  refine ⟨hmem, ?_⟩
  -- `‖φ‖₂² = ∫ (1 − g)² ≤ ∫ (1 + (M − 2) g) = M − 1`
  have hsq : ∫ s, densityDiff lam lam Fterm s ^ 2 ∂lam ≤ M - 1 := by
    calc ∫ s, densityDiff lam lam Fterm s ^ 2 ∂lam
        ≤ ∫ s, (1 + ((M : ℝ) - 2) * g s) ∂lam := by
          refine integral_mono_ae (hmem.integrable_sq)
            ((integrable_const 1).add (hgi.const_mul _)) ?_
          filter_upwards [hφ, hgM] with s hs hsM
          rw [hs]
          have := hg0 s
          nlinarith
      _ = M - 1 := by
          rw [integral_add (integrable_const 1) (hgi.const_mul _), integral_const_mul, hgint]
          simp [measureReal_def]; ring
  have hN2 : (eLpNorm (densityDiff lam lam Fterm) 2 lam).toReal ^ 2
      = ∫ s, densityDiff lam lam Fterm s ^ 2 ∂lam := by
    rw [← ENNReal.toReal_pow, eLpNorm_two_sq_eq_lintegral,
      ← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
        (ae_of_all _ fun s => sq_nonneg _), ENNReal.toReal_ofReal (integral_nonneg fun s => sq_nonneg _)]
  calc (eLpNorm (densityDiff lam lam Fterm) 2 lam).toReal
      = Real.sqrt ((eLpNorm (densityDiff lam lam Fterm) 2 lam).toReal ^ 2) :=
        (Real.sqrt_sq ENNReal.toReal_nonneg).symm
    _ ≤ Real.sqrt (M - 1) := Real.sqrt_le_sqrt (by rw [hN2]; exact hsq)

/-- **(4) Explicit numbers on `𝕋²`**: minimal four moves, every translation, uniform start
`F_init = λ`, any probability `F_term` with density `≤ 2`, `ε = 2⁻ᵏ`: every `T` with
`T + 1 ≥ 80k` gives defect `≤ 2⁻ᵏ`, `𝔼τ ≤ 1 + 2⁻ᵏ/2 + 2(T + 1)` (`= 1 + 2⁻ᵏ⁻¹ + 160k` at
`T + 1 = 80k`), and `TV(s_τ, F_term) ≤ 2⁻ᵏ`. -/
theorem minimalMoves_quantitative_uniform_two (b : Fin 4 → UnitAddTorus (Fin 2))
    (Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Fterm]
    (hM : Fterm ≤ (2 : ℝ≥0∞) • volume) (k T : ℕ) (hT : 80 * k ≤ T + 1) :
    initialError (torusUniformKernel minimalMoves b)
          (truncatedOutflow (torusUniformKernel minimalMoves b) volume 2 T volume Fterm)
          volume Fterm Set.univ
        + terminalError (torusUniformKernel minimalMoves b)
          (truncatedOutflow (torusUniformKernel minimalMoves b) volume 2 T volume Fterm)
          volume Fterm Set.univ
      ≤ ENNReal.ofReal ((1 / 2) ^ k) ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞)
        ∂((truncatedFlow (torusUniformKernel minimalMoves b) volume 2 T volume Fterm).pathLaw
          volume (virtualTerm (torusUniformKernel minimalMoves b)
            (truncatedOutflow (torusUniformKernel minimalMoves b) volume 2 T volume Fterm)
            volume Fterm))
      ≤ 1 + ENNReal.ofReal ((1 / 2) ^ k) / 2 + ((T : ℝ≥0∞) + 1) * 2 ∧
    tvDist (((truncatedFlow (torusUniformKernel minimalMoves b) volume 2 T volume Fterm).pathLaw
        volume (virtualTerm (torusUniformKernel minimalMoves b)
          (truncatedOutflow (torusUniformKernel minimalMoves b) volume 2 T volume Fterm)
          volume Fterm)).map sampledState) Fterm ≤ ENNReal.ofReal ((1 / 2) ^ k) := by
  have hM' : Fterm ≤ ((2 : ℝ≥0) : ℝ≥0∞) • volume := by rw [ENNReal.coe_ofNat]; exact hM
  obtain ⟨hmem, hN⟩ := eLpNorm_densityDiff_self_le volume Fterm hM'
  set N := (eLpNorm (densityDiff volume volume Fterm) 2 volume).toReal with hNdef
  have hN1 : N ≤ 1 := by
    refine hN.trans (le_of_eq ?_)
    norm_num
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hl2 := Real.log_two_lt_d9
  have hl2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log (N / (1 / 2) ^ k) ≤ k * Real.log 2 := by
    rcases hN0.eq_or_lt with h0 | h0
    · rw [← h0, zero_div, Real.log_zero]; positivity
    · rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      rw [one_div, inv_pow, div_inv_eq_mul]
      calc N * 2 ^ k ≤ 1 * 2 ^ k := by gcongr
        _ = 2 ^ k := one_mul _
  have hT' : 2640 / 23 * Real.log (N / (1 / 2) ^ k) ≤ T + 1 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hc : 2640 / 23 * Real.log 2 ≤ 80 := by norm_num at hl2 ⊢; linarith
    have hT1 : (80 : ℝ) * k ≤ T + 1 := by exact_mod_cast hT
    calc 2640 / 23 * Real.log (N / (1 / 2) ^ k) ≤ 2640 / 23 * (k * Real.log 2) := by gcongr
      _ = (2640 / 23 * Real.log 2) * k := by ring
      _ ≤ 80 * k := by gcongr
      _ ≤ T + 1 := hT1
  have h := minimalMoves_quantitative_universality b volume Fterm
    Measure.AbsolutelyContinuous.rfl hM' hmem (ε := (1 / 2) ^ k) (by positivity) T hT'
  obtain ⟨-, -, h1, h2, h3⟩ := h
  refine ⟨h1, ?_, h3⟩
  rw [ENNReal.coe_ofNat] at h2
  exact h2

/-! ## (5) The Green operator and the coercivity constant `B̂` -/

section Green

variable {X : Type*} [MeasurableSpace X]

-- ported from GFNBounds.Core.meanProj (lean/GFNBounds/Core/Flow.lean:216), at `p = 2`, the mean
-- functional `∫ · dν` written as the inner product with `1` (`inner_const_one_left`)
/-- **The mean projection** `Π f = (∫ f dν / ν(𝒮)) • 𝟏` on `L²(ν)` (GFNBounds' `meanProj` at
`p = 2`). -/
noncomputable def meanProj (ν : Measure X) [IsFiniteMeasure ν] : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  ((ν Set.univ).toReal⁻¹ • innerSL ℝ (Lp.const 2 ν (1 : ℝ))).smulRight (Lp.const 2 ν (1 : ℝ))

-- ported from GFNBounds.Core.meanProj_apply (lean/GFNBounds/Core/Flow.lean:220)
theorem meanProj_apply (ν : Measure X) [IsFiniteMeasure ν] (f : Lp ℝ 2 ν) :
    meanProj ν f = ((∫ x, f x ∂ν) / (ν Set.univ).toReal) • Lp.const 2 ν (1 : ℝ) := by
  rw [meanProj, ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, inner_const_one_left, smul_eq_mul, div_eq_inv_mul]

/-- `⟪𝟏, 𝟏⟫ = ν(𝒮)`. -/
theorem inner_const_one_self (ν : Measure X) [IsFiniteMeasure ν] :
    ⟪Lp.const 2 ν (1 : ℝ), Lp.const 2 ν (1 : ℝ)⟫_ℝ = (ν Set.univ).toReal := by
  rw [inner_const_one_left, integral_congr_ae (Lp.coeFn_const 2 ν (1 : ℝ))]
  simp [measureReal_def]

/-- `h − Πh` has mean zero. -/
theorem sub_meanProj_mem_L2Zero (ν : Measure X) [IsFiniteMeasure ν] (h : Lp ℝ 2 ν) :
    h - meanProj ν h ∈ L2Zero ℝ ν := by
  rw [L2Zero, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, meanProj_apply,
    inner_smul_right, inner_const_one_self, inner_const_one_left]
  by_cases h0 : (ν Set.univ).toReal = 0
  · have hν : ν Set.univ = 0 := by
      rcases ENNReal.toReal_eq_zero_iff _ |>.1 h0 with h | h
      · exact h
      · exact absurd h (measure_ne_top _ _)
    have hint : ∫ x, h x ∂ν = 0 :=
      integral_eq_zero_of_ae ((ae_iff).2 (measure_mono_null (Set.subset_univ _) hν))
    rw [hint]; simp
  · field_simp; ring

/-- `Π` vanishes on `L²₀`. -/
theorem meanProj_eq_zero_of_mem (ν : Measure X) [IsFiniteMeasure ν] {x : Lp ℝ 2 ν}
    (hx : x ∈ L2Zero ℝ ν) : meanProj ν x = 0 := by
  rw [meanProj_apply, (mem_L2Zero_iff).1 hx, zero_div, zero_smul]

/-- `‖h − Πh‖ ≤ ‖h‖` (`Π` is the orthogonal projection on the constants). -/
theorem norm_sub_meanProj_le_norm (ν : Measure X) [IsFiniteMeasure ν] (h : Lp ℝ 2 ν) :
    ‖h - meanProj ν h‖ ≤ ‖h‖ := by
  have hmem := sub_meanProj_mem_L2Zero ν h
  rw [L2Zero, Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
  have horth : ⟪h - meanProj ν h, meanProj ν h⟫_ℝ = 0 := by
    conv_lhs => arg 3; rw [meanProj_apply]
    rw [inner_smul_right, real_inner_comm, hmem, mul_zero]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [sub_add_cancel] at hpy
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_
  rw [hpy]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

namespace Mixing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- ported from GFNBounds.Core.Mixing.beta (lean/GFNBounds/Core/Mixing.lean:119)
/-- The mixing coefficients `β̂ₙ = ‖Pⁿ − Π‖`. -/
noncomputable def beta (P Pi : E →L[ℝ] E) (n : ℕ) : ℝ := ‖P ^ n - Pi‖

-- ported from GFNBounds.Core.Mixing.B (lean/GFNBounds/Core/Mixing.lean:123)
/-- The mixing sum `B̂ = ∑_{n ≥ 0} β̂ₙ`. -/
noncomputable def B (P Pi : E →L[ℝ] E) : ℝ := ∑' n : ℕ, beta P Pi n

/-- `β̂ₙ ≥ 0`. -/
theorem beta_nonneg (P Pi : E →L[ℝ] E) (n : ℕ) : 0 ≤ beta P Pi n := norm_nonneg _

end Mixing

variable (π : Kernel X X) [IsMarkovKernel π] {μ : Measure X} [IsFiniteMeasure μ]
  (hinv : μ.bind π = μ)

/-- `L𝟏 = 𝟏`: the density action fixes the constants (invariance of `λ`). -/
theorem densityActionL2_const_one :
    Markov.densityActionL2 π μ hinv (Lp.const 2 μ (1 : ℝ)) = Lp.const 2 μ (1 : ℝ) := by
  refine Lp.ext ?_
  have h1 := Markov.coeFn_densityActionCLM π μ 2 hinv (Markov.isBoundedDensityAction_two π hinv)
    (Lp.const 2 μ (1 : ℝ))
  have h2 : Markov.densityAction π μ ⇑(Lp.const 2 μ (1 : ℝ)) = Markov.densityAction π μ 1 :=
    Markov.densityAction_congr π μ ((Lp.coeFn_const 2 μ (1 : ℝ)).trans
      (Filter.EventuallyEq.of_eq Function.const_one))
  filter_upwards [h1, Markov.densityAction_one π hinv, Lp.coeFn_const 2 μ (1 : ℝ)]
    with x hx1 hx2 hx3
  rw [Markov.densityActionL2, hx1, h2, hx2, hx3]
  rfl

/-- `LΠ = Π`. -/
theorem densityActionL2_meanProj (h : Lp ℝ 2 μ) :
    Markov.densityActionL2 π μ hinv (meanProj μ h) = meanProj μ h := by
  rw [meanProj_apply, map_smul, densityActionL2_const_one]

/-- `LⁿΠ = Π`. -/
theorem densityActionL2_pow_meanProj (n : ℕ) (h : Lp ℝ 2 μ) :
    (Markov.densityActionL2 π μ hinv ^ n) (meanProj μ h) = meanProj μ h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, densityActionL2_meanProj]

/-- The powers of `L₀` are the restrictions of the powers of `L`. -/
theorem coe_transferOp₀_pow_apply (n : ℕ) (x : L2Zero ℝ μ) :
    (((transferOp₀ π μ hinv ^ n) x : L2Zero ℝ μ) : Lp ℝ 2 μ)
      = (Markov.densityActionL2 π μ hinv ^ n) (x : Lp ℝ 2 μ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      rfl

/-- **`β̂ₙ = ‖L₀ⁿ‖`**: the GFNBounds coefficients of the density action are the norms of the powers
of the paper's operator on `L²₀`. -/
theorem beta_eq_norm_transferOp₀_pow (n : ℕ) :
    Mixing.beta (Markov.densityActionL2 π μ hinv) (meanProj μ) n
      = ‖transferOp₀ π μ hinv ^ n‖ := by
  unfold Mixing.beta
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have hx : (Markov.densityActionL2 π μ hinv ^ n - meanProj μ) h
        = (((transferOp₀ π μ hinv ^ n) ⟨h - meanProj μ h, sub_meanProj_mem_L2Zero μ h⟩
            : L2Zero ℝ μ) : Lp ℝ 2 μ) := by
      rw [coe_transferOp₀_pow_apply, sub_apply]
      change _ = (Markov.densityActionL2 π μ hinv ^ n) (h - meanProj μ h)
      rw [map_sub, densityActionL2_pow_meanProj]
    rw [hx]
    calc ‖(((transferOp₀ π μ hinv ^ n) ⟨h - meanProj μ h, sub_meanProj_mem_L2Zero μ h⟩
            : L2Zero ℝ μ) : Lp ℝ 2 μ)‖
        = ‖(transferOp₀ π μ hinv ^ n) ⟨h - meanProj μ h, sub_meanProj_mem_L2Zero μ h⟩‖ := rfl
      _ ≤ ‖transferOp₀ π μ hinv ^ n‖
          * ‖(⟨h - meanProj μ h, sub_meanProj_mem_L2Zero μ h⟩ : L2Zero ℝ μ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖transferOp₀ π μ hinv ^ n‖ * ‖h‖ := by
          gcongr
          exact norm_sub_meanProj_le_norm μ h
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hx : (((transferOp₀ π μ hinv ^ n) x : L2Zero ℝ μ) : Lp ℝ 2 μ)
        = (Markov.densityActionL2 π μ hinv ^ n - meanProj μ) x := by
      rw [sub_apply, meanProj_eq_zero_of_mem μ x.2, sub_zero,
        coe_transferOp₀_pow_apply]
    calc ‖(transferOp₀ π μ hinv ^ n) x‖
        = ‖(((transferOp₀ π μ hinv ^ n) x : L2Zero ℝ μ) : Lp ℝ 2 μ)‖ := rfl
      _ = ‖(Markov.densityActionL2 π μ hinv ^ n - meanProj μ) x‖ := by rw [hx]
      _ ≤ ‖Markov.densityActionL2 π μ hinv ^ n - meanProj μ‖ * ‖(x : Lp ℝ 2 μ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Markov.densityActionL2 π μ hinv ^ n - meanProj μ‖ * ‖x‖ := rfl

/-- **`∑ c^⌊n/N₀⌋ ≤ N₀/(1 − c)`**, with summability. -/
theorem summable_pow_div_and_tsum_le {N₀ : ℕ} (hN₀ : 0 < N₀) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) :
    Summable (fun n : ℕ => c ^ (n / N₀)) ∧ ∑' n : ℕ, c ^ (n / N₀) ≤ N₀ / (1 - c) := by
  have hpart : ∀ m, ∑ i ∈ Finset.range (N₀ * m), c ^ (i / N₀)
      = N₀ * ∑ q ∈ Finset.range m, c ^ q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
        congr 1
        have hc : ∀ r ∈ Finset.range N₀, c ^ ((N₀ * m + r) / N₀) = c ^ m := fun r hr => by
          rw [Nat.mul_add_div hN₀, Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgeom : ∀ m, ∑ q ∈ Finset.range m, c ^ q ≤ 1 / (1 - c) := fun m => by
    have h := geom_sum_mul_neg c m
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hc0 m]
  have hbound : ∀ m, ∑ i ∈ Finset.range m, c ^ (i / N₀) ≤ N₀ / (1 - c) := fun m => by
    calc ∑ i ∈ Finset.range m, c ^ (i / N₀) ≤ ∑ i ∈ Finset.range (N₀ * m), c ^ (i / N₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_mul_of_pos_left m hN₀)) fun _ _ _ => pow_nonneg hc0 _
      _ = N₀ * ∑ q ∈ Finset.range m, c ^ q := hpart m
      _ ≤ N₀ * (1 / (1 - c)) := by gcongr; exact hgeom m
      _ = N₀ / (1 - c) := by ring
  exact ⟨summable_of_sum_range_le (fun n => pow_nonneg hc0 _) hbound,
    Real.tsum_le_of_sum_range_le (fun n => pow_nonneg hc0 _) hbound⟩

/-- **(5) Under `PowContraction N₀ c`, `c < 1`, the coefficients are summable.** -/
theorem summable_beta_of_powContraction {N₀ : ℕ} (hN₀ : 0 < N₀) {c : ℝ} (hc1 : c < 1)
    (hc : PowContraction (transferOp₀ π μ hinv) N₀ c) :
    Summable (Mixing.beta (Markov.densityActionL2 π μ hinv) (meanProj μ)) := by
  have hc0 : 0 ≤ c := le_trans (by positivity) (show ‖transferOp₀ π μ hinv ^ N₀‖ ≤ c from hc)
  refine (summable_pow_div_and_tsum_le hN₀ hc0 hc1).1.of_nonneg_of_le
    (fun n => norm_nonneg _) fun n => ?_
  rw [beta_eq_norm_transferOp₀_pow π hinv n]
  exact hc.norm_pow_le (norm_transferOp₀_le_one hinv) n

/-- **(5) `B̂ ≤ N₀/(1 − c)` under `PowContraction N₀ c`**, `c < 1`. -/
theorem B_le_of_powContraction {N₀ : ℕ} (hN₀ : 0 < N₀) {c : ℝ} (hc1 : c < 1)
    (hc : PowContraction (transferOp₀ π μ hinv) N₀ c) :
    Mixing.B (Markov.densityActionL2 π μ hinv) (meanProj μ) ≤ N₀ / (1 - c) := by
  have hc0 : 0 ≤ c := le_trans (by positivity) (show ‖transferOp₀ π μ hinv ^ N₀‖ ≤ c from hc)
  have hs := summable_pow_div_and_tsum_le hN₀ hc0 hc1
  calc Mixing.B (Markov.densityActionL2 π μ hinv) (meanProj μ)
      = ∑' n, Mixing.beta (Markov.densityActionL2 π μ hinv) (meanProj μ) n := rfl
    _ ≤ ∑' n : ℕ, c ^ (n / N₀) := by
        refine Summable.tsum_le_tsum (fun n => ?_)
          (summable_beta_of_powContraction π hinv hN₀ hc1 hc) hs.1
        rw [beta_eq_norm_transferOp₀_pow π hinv n]
        exact hc.norm_pow_le (norm_transferOp₀_le_one hinv) n
    _ ≤ N₀ / (1 - c) := hs.2

/-- **(5) The coercivity of `lem:sigma_mixing`** (GFNBounds `sigma_mixing`, proved here from the
Neumann series): summable `β̂` gives `‖h − Πh‖ ≤ B̂ ‖(I − L)h‖` for every `h ∈ L²(λ)`. -/
theorem norm_sub_meanProj_le_B_mul
    (hsum : Summable (Mixing.beta (Markov.densityActionL2 π μ hinv) (meanProj μ)))
    (h : Lp ℝ 2 μ) :
    ‖h - meanProj μ h‖
      ≤ Mixing.B (Markov.densityActionL2 π μ hinv) (meanProj μ)
        * ‖(1 - Markov.densityActionL2 π μ hinv) h‖ := by
  set L := Markov.densityActionL2 π μ hinv with hL
  set T₀ := transferOp₀ π μ hinv with hT₀
  set x : L2Zero ℝ μ := ⟨h - meanProj μ h, sub_meanProj_mem_L2Zero μ h⟩ with hx
  set B := Mixing.B L (meanProj μ) with hB
  have hy : ‖(1 - T₀) x‖ = ‖(1 - L) h‖ := by
    have hc : (((1 - T₀) x : L2Zero ℝ μ) : Lp ℝ 2 μ) = (1 - L) h := by
      change (h - meanProj μ h) - L (h - meanProj μ h) = h - L h
      rw [map_sub, hL, densityActionL2_meanProj]
      abel
    rw [← hc]
    rfl
  have hTn : ∀ n, ‖T₀ ^ n‖ = Mixing.beta L (meanProj μ) n := fun n =>
    (beta_eq_norm_transferOp₀_pow π hinv n).symm
  have hkey : ∀ n, ‖x‖ ≤ B * ‖(1 - T₀) x‖ + ‖T₀ ^ n‖ * ‖x‖ := by
    intro n
    have hdec : x = (∑ k ∈ Finset.range n, T₀ ^ k) ((1 - T₀) x) + (T₀ ^ n) x := by
      have h1 : (∑ k ∈ Finset.range n, T₀ ^ k) ((1 - T₀) x) = (1 - T₀ ^ n) x := by
        rw [← mul_apply_eq_comp, geom_sum_mul_neg]
      rw [h1, sub_apply, one_apply_eq_self]
      abel
    have hS : ‖∑ k ∈ Finset.range n, T₀ ^ k‖ ≤ B := by
      refine ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun k => Mixing.beta_nonneg _ _ k)
        fun y => ?_
      rw [sum_apply]
      calc ‖∑ k ∈ Finset.range n, (T₀ ^ k) y‖ ≤ ∑ k ∈ Finset.range n, ‖(T₀ ^ k) y‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range n, Mixing.beta L (meanProj μ) k * ‖y‖ :=
            Finset.sum_le_sum fun k _ => (hTn k) ▸ (T₀ ^ k).le_opNorm y
        _ = (∑ k ∈ Finset.range n, Mixing.beta L (meanProj μ) k) * ‖y‖ := by
            rw [Finset.sum_mul]
        _ ≤ B * ‖y‖ := by
            gcongr
            exact hsum.sum_le_tsum (Finset.range n) (fun k _ => Mixing.beta_nonneg _ _ k)
    calc ‖x‖ = ‖(∑ k ∈ Finset.range n, T₀ ^ k) ((1 - T₀) x) + (T₀ ^ n) x‖ :=
          congrArg norm hdec
      _ ≤ ‖(∑ k ∈ Finset.range n, T₀ ^ k) ((1 - T₀) x)‖ + ‖(T₀ ^ n) x‖ := norm_add_le _ _
      _ ≤ B * ‖(1 - T₀) x‖ + ‖T₀ ^ n‖ * ‖x‖ := by
          gcongr
          · exact ((∑ k ∈ Finset.range n, T₀ ^ k).le_opNorm _).trans (by gcongr)
          · exact (T₀ ^ n).le_opNorm x
  have hlim : Tendsto (fun n => B * ‖(1 - T₀) x‖ + ‖T₀ ^ n‖ * ‖x‖) atTop
      (𝓝 (B * ‖(1 - T₀) x‖ + 0 * ‖x‖)) := by
    refine tendsto_const_nhds.add (Tendsto.mul_const _ ?_)
    simp_rw [hTn]
    exact hsum.tendsto_atTop_zero
  have hfin := ge_of_tendsto' hlim hkey
  rw [zero_mul, add_zero, hy] at hfin
  exact hfin

/-- **(5) Under a one-sided gap** `Re⟨L₀x, x⟩ ≤ c‖x‖²`, `c < 1`, of the paper's operator on `L²₀`:
`‖h − Πh‖ ≤ ‖(I − L)h‖/(1 − c)` (no summability needed). -/
theorem norm_sub_meanProj_le_of_oneSidedGap {c : ℝ} (hc1 : c < 1)
    (hc : OneSidedGap (transferOp₀ π μ hinv) c) (h : Lp ℝ 2 μ) :
    ‖h - meanProj μ h‖ ≤ ‖(1 - Markov.densityActionL2 π μ hinv) h‖ / (1 - c) := by
  set x : L2Zero ℝ μ := ⟨h - meanProj μ h, sub_meanProj_mem_L2Zero μ h⟩ with hx
  have hsv := hc.singularValueGap x
  have hy : ‖transferOp₀ π μ hinv x - x‖ = ‖(1 - Markov.densityActionL2 π μ hinv) h‖ := by
    rw [norm_sub_rev]
    have hc' : ((x - transferOp₀ π μ hinv x : L2Zero ℝ μ) : Lp ℝ 2 μ)
        = (1 - Markov.densityActionL2 π μ hinv) h := by
      change (h - meanProj μ h) - Markov.densityActionL2 π μ hinv (h - meanProj μ h) = h - _
      rw [map_sub, densityActionL2_meanProj]
      abel
    rw [← hc']
    rfl
  rw [le_div_iff₀ (by linarith)]
  calc ‖h - meanProj μ h‖ * (1 - c) = (1 - c) * ‖x‖ := by rw [mul_comm]; rfl
    _ ≤ ‖transferOp₀ π μ hinv x - x‖ := hsv
    _ = _ := hy

end Green

/-- **(5) On `𝕋²`, minimal four moves, every translation**: `β̂` is summable, `B̂ ≤ 2640/23`, and
`‖h − Πh‖ ≤ (2640/23) ‖(I − L)h‖` for every `h ∈ L²(𝕋²)`. -/
theorem minimalMoves_B_le (b : Fin 4 → UnitAddTorus (Fin 2)) :
    Summable (Mixing.beta (Markov.densityActionL2 (torusUniformKernel minimalMoves b) volume
        (bind_torusUniformKernel isUnit_det_minimalMoves b)) (meanProj volume)) ∧
    Mixing.B (Markov.densityActionL2 (torusUniformKernel minimalMoves b) volume
        (bind_torusUniformKernel isUnit_det_minimalMoves b)) (meanProj volume) ≤ 2640 / 23 ∧
    ∀ h : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 2))),
      ‖h - meanProj volume h‖ ≤ 2640 / 23 * ‖(1 - Markov.densityActionL2
        (torusUniformKernel minimalMoves b) volume
        (bind_torusUniformKernel isUnit_det_minimalMoves b)) h‖ := by
  have hinv := bind_torusUniformKernel isUnit_det_minimalMoves b
  have hPC : PowContraction (transferOp₀ (torusUniformKernel minimalMoves b) volume hinv) 1
      (2617 / 2640) := by
    have h1 := minimalMoves_mixingCoeff_le b 1
    rw [mixingCoeff_eq_norm_transferOp₀_pow hinv 1] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff
      (show (0 : ℝ) ≤ 1 * ((2617 / 2640 : ℝ) ^ 2) ^ 1 by norm_num)).1 h1
    rw [one_mul, pow_one, pow_one] at h2
    rw [PowContraction, pow_one]
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h2
  have hsum := summable_beta_of_powContraction _ hinv one_pos (by norm_num) hPC
  have hB := B_le_of_powContraction _ hinv one_pos (by norm_num) hPC
  have hB' : Mixing.B (Markov.densityActionL2 (torusUniformKernel minimalMoves b) volume hinv)
      (meanProj volume) ≤ 2640 / 23 := by
    refine hB.trans (le_of_eq ?_); norm_num
  refine ⟨hsum, hB', fun h => ?_⟩
  calc ‖h - meanProj volume h‖
      ≤ Mixing.B (Markov.densityActionL2 (torusUniformKernel minimalMoves b) volume hinv)
          (meanProj volume)
        * ‖(1 - Markov.densityActionL2 (torusUniformKernel minimalMoves b) volume hinv) h‖ :=
        norm_sub_meanProj_le_B_mul _ hinv hsum h
    _ ≤ 2640 / 23
        * ‖(1 - Markov.densityActionL2 (torusUniformKernel minimalMoves b) volume hinv) h‖ := by
        gcongr

end EGF
