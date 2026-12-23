import EGF.Sampling
import EGF.Loss
import EGF.Quant.Stopping
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Basic

/-!
# Algorithm 1's loss estimate: Hoeffding over independent paths, unbiased for the truncated occupation, and the sampling error bounded by the computed loss

`cor:pinsker_negative_control` — `main.tex:374` (with Eq. (15) `main.tex:362–366` and Algorithm 1
`main.tex:382–404`; v2 at `c48e1dd`, l.452–486). No mark: the label is marked in
`EGF/SamplingCorollaries.lean`; Algorithm 1 is not a ledger row. Target `T-egf-quant-estimate`
(DEC-305 (2); SYNTHESIS Q10, "For the quantitative Lean plan" B8).

> Fill replay buffer $\mathcal B=\mathcal B_{\rightarrow} \cup \mathcal B_{\leftarrow}$ with $B$
> trajectories $(\underline s_t)_{t=1}^{t_{\text{max}}}$ using $(\Finit, \ForwardPolicy^*)$ for
> $\mathcal B_{\rightarrow}$ and $(\kappa, \BackwardPolicy^*)$ for $\mathcal B_{\leftarrow}$ with
> $t\in \{1,\cdots,\tau\}$ (`main.tex:392`)

> $\mathcal L =\frac{1}{2B}\sum_{t=1}^\tau\deltafinit(\underline s_t)p_t(\underline s)- b
> \mathbb E_{s\sim \target}\log \ftermhat(s)$ (`main.tex:393–396`)

v2 (l.468–471, C-35, C-59, C-65): "$\frac{b}{2B}\sum_{\underline s\in\mathcal B}
\sum_{t=1}^{t_{\text{max}}}\deltafinit(\underline s_t)p_t(\underline s)-\mathbb
E_{s\sim\target}\log\ftermhat(s)$, a Monte-Carlo estimate of (equ:weakFM) with $b$ replaced by $bm$".

> the sampling error is bounded as follow: $\TV\left(s_\tau \left\| \target \right.\right) \leq
> \frac{\delta}{1+\delta} +\sqrt{\frac{1}{2}\KL\left(\left.\frac{\widehat\target}
> {\widehat\target(\Statespace)} \right\| \target \right)}$ (`main.tex:375–378`)

Notation: `Y_n = (s_{n+1}, b_n)` the sampler's path, `occ n` the law of `s_{n+1}` on `{τ > n}`,
`g = δf_init`, `f = f̂_term`, `K ≥ g`, `N` with `λ ≤ N ν_train`.

## What is proved (no `sorry`)

| | |
|---|---|
| `hoeffding_two_sided` | (1) two-sided Hoeffding, independent bounded variables |
| `hoeffding_pi`, `hoeffding_pi_confidence` | (2) the empirical mean on a product; its sample size |
| `algWeight`, `algPath`, `algPath_mem_Icc`, `ae_algPath_mem_Icc` | (3) `p_t ∈ [0, 1]`, the path functional in `[0, t_max K]` |
| `lintegral_past_mul_next`, `map_withDensity_algWeight`, `integral_algPath`, `integral_flagPath` | (4) unbiased for `∑_{n < t_max} occ n`, with the weights `p_t` or with the flags |
| `lintegral_occupation_eq_add_tail`, `truncation_bias`, `tendsto_tsum_tailProb`, `expectedTau_kappaHat_ne_top` | (5) the bias is in `[0, K ∑_{n ≥ t_max} P(τ > n)]` |
| `bufferLaw`, `trainLaw`, `trainMass`, `one_le_trainMass`, `weakFMEstimate`, `integral_weakFMEstimate`, `weakFMEstimate_hoeffding`, `_two_mul` | (6) `𝔼 L̂_w = b m ∫ g dν_train`, `m ≥ 1`; `P(\|L̂_w − 𝔼L̂_w\| ≥ η) ≤ 2 exp(−4Bη²/(b t_max K)²)` |
| `kappaBatch_hoeffding` | (7) the `κ` batch |
| `integral_klwfmEstimate`, `klwfmEstimate_confidence`, `klwfmEstimate_sample_sizes`, `klwfmEstimate_confidence_mean` | (8) sample sizes for `\|L̂ − 𝔼L̂\| < 2η`: centred at the loss (`m > 0`), at `𝔼 L̂` (every `m`) |
| `estimatedLoss_controls_sampling`, `algorithm1_controls_sampling` | (9) `TV(s_τ ‖ κ)` bounded by the computed loss plus `2η` |
| `ae_algWeight_eq_forward`, `ae_algWeight_eq_backward` | the weights are Algorithm 1's density ratios, a.s. |
| `EstimateBool.algorithm1_controls_sampling_inhabited` | every hypothesis of (9) holds at once, `t_max = 2`, `δf_init ≠ 0`, a weight `1/10`, and the bound is `< 1` with probability `≥ ½` |
| `EstimateUnit.not_truncationBiasPlanned` | the planned (5), in real integrals, is false when `𝔼(τ) = ∞` |
| `not_kappaBatchSizeAtLoss` | with the centre at the loss, `m = 0` fails |

## Hypothesis checklist

| paper / roadmap | here |
|---|---|
| `B` paths in each buffer, independent (`:392`, C-65) | ✓ any `B₁, B₂`; `Measure.pi` |
| `δf_init` (`:362`) | ✓ the negative part (C-1) |
| (3), (5), (6), (8), (9) `δf_init ≤ K` | ⚠ added: not in the paper; asked a.e. for the occupation in question (`ν_train` in (6), (8), (9)) |
| (5) `𝔼(τ) < ∞` | ⚠ added for the real-valued form (needed: `not_truncationBiasPlanned`); none for the `[0, ∞]` form; holds for Algorithm 1's forward sampler |
| (7)–(9) `0 < a ≤ f̂_term ≤ a'` `κ`-a.e. | ⚠ added: not in the paper |
| (8), (9) a `κ` batch of `m > 0` | ⚠ added for the centre at the loss only (needed: `not_kappaBatchSizeAtLoss`), hence in (9); not for the centre `𝔼 L̂`. The batch may depend on the buffer |
| (9) `λ ≤ N ν_train`, `b ≥ 1 + N` | ⚠ C-35's, with `ν_train` the buffer's own `t_max`-truncated law; forces `λ(𝒮) ≤ N < ∞`; `N` depends on `t_max` and on the flow |
| (9) `F_init, F_out, F_in, κ ≪ λ`, finite `H(κ)` | ✓ those of `loss_controls_sampling` |

## SCOPE (disclosed)

`cor:pinsker_negative_control` is not marked. The statements are strengthenings for the new
iteration (DEC-303): v2 states no sample size, and no corrections entry is anchored here. The flow is
fixed: nothing is said uniformly over parameters, nor about training, nor for a buffer reused after
an update. The bounds use only the range of the path functional: no variance, no spectral gap (the
killed chain has no literature). `t_max` enters (9) only through `ν_train` and the sample size: the
bias of (5) is not needed there. In (9), `λ ≤ N ν_train` with `ν_train` a probability forces `λ`
finite, `λ(𝒮) ≤ N` (the `SigmaFinite` instance is no gain), and `N`, hence `b` and the sample size,
depends on `t_max` and on the flow. That `p_t` is the conditional expectation of the flag given the
states is not proved; both forms have the same mean. Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-estimate` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ## (1), (2) Hoeffding's inequality, two-sided, and on a product -/

/-- **(1) Hoeffding's inequality, two-sided**: for independent `X i ∈ [a i, b i]` a.s. and `t ≥ 0`,
`P(|∑_{i ∈ s} (X i − 𝔼 X i)| ≥ t) ≤ 2 exp(−2t²/∑_{i ∈ s} (b i − a i)²)`. -/
theorem hoeffding_two_sided {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℝ} (hindep : iIndepFun X μ) {s : Finset ι} {a b : ι → ℝ}
    (hm : ∀ i ∈ s, AEMeasurable (X i) μ) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)|}
      ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  haveI := hindep.isProbabilityMeasure
  have hY : iIndepFun (fun i ω => X i ω - ∫ ω', X i ω' ∂μ) μ :=
    hindep.comp (fun i x => x - ∫ ω', X i ω' ∂μ) fun i => by fun_prop
  have hYn : iIndepFun (fun i ω => -(X i ω - ∫ ω', X i ω' ∂μ)) μ :=
    hY.comp (fun _ x => -x) fun _ => by fun_prop
  have hsub : ∀ i ∈ s, HasSubgaussianMGF (fun ω => X i ω - ∫ ω', X i ω' ∂μ)
      ((‖b i - a i‖₊ / 2) ^ 2) μ := fun i hi => hasSubgaussianMGF_of_mem_Icc (hm i hi) (hb i hi)
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY hsub ht
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hYn
    (fun i hi => (hsub i hi).neg) ht
  have he : -t ^ 2 / (2 * ((∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))
      = -2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2 := by
    have : (2 : ℝ) * ((∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)
        = (∑ i ∈ s, (b i - a i) ^ 2) / 2 := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, Real.norm_eq_abs, sq_abs]; ring
    rw [this, div_div_eq_mul_div]; ring
  push_cast at h1 h2 he
  rw [he] at h1 h2
  calc μ.real {ω | t ≤ |∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)|}
      ≤ μ.real ({ω | t ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)}
          ∪ {ω | t ≤ ∑ i ∈ s, -(X i ω - ∫ ω', X i ω' ∂μ)}) := by
        refine measureReal_mono (fun ω hω => ?_)
        simp only [Set.mem_union, Set.mem_setOf_eq, Finset.sum_neg_distrib] at hω ⊢
        exact le_abs.1 hω
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)

section Product

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **(2) Hoeffding's inequality for the empirical mean on a product**: independent `ω i ∼ ν i`
and `g i ∈ [a, b]` `ν i`-a.s. (`g i` may depend on `i`; i.i.d. when `ν` and `g` are constant). -/
theorem hoeffding_pi (ν : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    {g : ∀ i, Ω i → ℝ} (hg : ∀ i, AEMeasurable (g i) (ν i)) {a b : ℝ}
    (hb : ∀ i, ∀ᵐ x ∂ν i, g i x ∈ Set.Icc a b) {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi ν).real
        {ω | η ≤ |(Fintype.card ι : ℝ)⁻¹ * ∑ i, (g i (ω i) - ∫ x, g i x ∂ν i)|}
      ≤ 2 * Real.exp (-2 * Fintype.card ι * η ^ 2 / (b - a) ^ 2) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans one_le_two
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hpos
  have hqm : ∀ i, Measure.QuasiMeasurePreserving (Function.eval i) (Measure.pi ν) (ν i) :=
    fun i => Measure.quasiMeasurePreserving_eval _ i
  have h := hoeffding_two_sided (iIndepFun_pi hg) (s := Finset.univ) (a := fun _ => a)
    (b := fun _ => b) (fun i _ => (hg i).comp_quasiMeasurePreserving (hqm i))
    (fun i _ => (hqm i).ae (hb i)) (t := Fintype.card ι * η) (by positivity)
  have hint : ∀ i, ∫ ω, g i (ω i) ∂(Measure.pi ν) = ∫ x, g i x ∂ν i := fun i =>
    integral_comp_eval (hg i).aestronglyMeasurable
  simp only [hint] at h
  have hset : {ω : ∀ i, Ω i | η ≤ |(Fintype.card ι : ℝ)⁻¹ * ∑ i, (g i (ω i) - ∫ x, g i x ∂ν i)|}
      = {ω | Fintype.card ι * η ≤ |∑ i, (g i (ω i) - ∫ x, g i x ∂ν i)|} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [abs_mul, abs_of_pos (inv_pos.2 hN), inv_mul_eq_div, le_div_iff₀ hN, mul_comm]
  rw [hset]
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 2
  rw [show -2 * ((Fintype.card ι : ℝ) * η) ^ 2
    = Fintype.card ι * (-2 * Fintype.card ι * η ^ 2) by ring, mul_div_mul_left _ _ hN.ne']

/-- **The sample size of (2)**: `(b − a)² log(2/δ) ≤ 2 N η²` with `N > 0` samples and `η > 0` makes
the failure probability at most `δ`. The degenerate range `a = b` is included. -/
theorem hoeffding_pi_confidence (ν : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    {g : ∀ i, Ω i → ℝ} (hg : ∀ i, AEMeasurable (g i) (ν i)) {a b : ℝ}
    (hb : ∀ i, ∀ᵐ x ∂ν i, g i x ∈ Set.Icc a b) (hN : 0 < Fintype.card ι) {η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) (hsize : (b - a) ^ 2 * Real.log (2 / δ) ≤ 2 * Fintype.card ι * η ^ 2) :
    (Measure.pi ν).real
        {ω | η ≤ |(Fintype.card ι : ℝ)⁻¹ * ∑ i, (g i (ω i) - ∫ x, g i x ∂ν i)|} ≤ δ := by
  rcases le_or_gt 1 δ with h1 | h1
  · exact measureReal_le_one.trans h1
  have hN' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hL : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  set w := Real.sqrt (2 * Fintype.card ι * η ^ 2 / Real.log (2 / δ)) with hw
  have hw2 : w ^ 2 = 2 * Fintype.card ι * η ^ 2 / Real.log (2 / δ) := Real.sq_sqrt (by positivity)
  have hbw : b ≤ a + w := by
    have : b - a ≤ w := Real.le_sqrt_of_sq_le ((le_div_iff₀ hL).2 hsize)
    linarith
  have h := hoeffding_pi ν hg (a := a) (b := a + w)
    (fun i => (hb i).mono fun x hx => ⟨hx.1, hx.2.trans hbw⟩) hη.le
  refine h.trans (le_of_eq ?_)
  have he : -2 * (Fintype.card ι : ℝ) * η ^ 2 / (a + w - a) ^ 2 = -Real.log (2 / δ) := by
    rw [add_sub_cancel_left, hw2]
    field_simp
  rw [he, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

end Product

variable {S : Type*} [MeasurableSpace S]

/-! ## (7) The `κ` batch -/

/-- `log f ∈ [log a, log a']` where `f ∈ [a, a']`, `a > 0`. -/
theorem ae_log_mem_Icc {κ : Measure S} {f : S → ℝ} {a a' : ℝ} (ha : 0 < a)
    (hf : ∀ᵐ x ∂κ, f x ∈ Set.Icc a a') :
    ∀ᵐ x ∂κ, Real.log (f x) ∈ Set.Icc (Real.log a) (Real.log a') :=
  hf.mono fun _ hx => ⟨Real.log_le_log ha hx.1, Real.log_le_log (ha.trans_le hx.1) hx.2⟩

/-- `a ≤ a'` when a probability sees `f ∈ [a, a']`. -/
theorem le_of_ae_mem_Icc {κ : Measure S} [NeZero κ] {f : S → ℝ} {a a' : ℝ}
    (hf : ∀ᵐ x ∂κ, f x ∈ Set.Icc a a') : a ≤ a' := by
  obtain ⟨x, hx⟩ := hf.exists
  exact hx.1.trans hx.2

/-- **(7) The cross-entropy batch**: for `m` i.i.d. samples of `κ` and `0 < a ≤ f̂_term ≤ a'` `κ`-a.e.,
`P(|m⁻¹ ∑ log f̂_term(x_j) − 𝔼_κ log f̂_term| ≥ η) ≤ 2 exp(−2mη²/log(a'/a)²)`. -/
theorem kappaBatch_hoeffding (κ : Measure S) [IsProbabilityMeasure κ] {f : S → ℝ}
    (hfm : AEMeasurable f κ) {a a' : ℝ} (ha : 0 < a) (hf : ∀ᵐ x ∂κ, f x ∈ Set.Icc a a') (m : ℕ)
    {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : Fin m => κ).real
        {x | η ≤ |(m : ℝ)⁻¹ * ∑ j, (Real.log (f (x j)) - ∫ s, Real.log (f s) ∂κ)|}
      ≤ 2 * Real.exp (-2 * m * η ^ 2 / Real.log (a' / a) ^ 2) := by
  have ha' : 0 < a' := ha.trans_le (le_of_ae_mem_Icc hf)
  have h := hoeffding_pi (fun _ : Fin m => κ) (g := fun _ s => Real.log (f s))
    (fun _ => Real.measurable_log.comp_aemeasurable hfm) (fun _ => ae_log_mem_Icc ha hf) hη
  rwa [Fintype.card_fin, ← Real.log_div ha'.ne' ha.ne'] at h

/-- `m⁻¹ ∑ (h(x_j) − c) = m⁻¹ ∑ h(x_j) − c` for `m > 0`. -/
theorem inv_mul_sum_sub_const {m : ℕ} (hm : 0 < m) (h : Fin m → ℝ) (c : ℝ) :
    (m : ℝ)⁻¹ * ∑ j, (h j - c) = (m : ℝ)⁻¹ * ∑ j, h j - c := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ## (3), (4) Algorithm 1's path functional and its mean -/

namespace GenerativeFlow

variable (F : GenerativeFlow S) (Fterm : Measure S)

/-- **Algorithm 1's weight** `p_{n+1}(s) = ∏_{t' ≤ n} cont(s_{t'})` (`main.tex:399`) of the state
`s_{n+1} = (ω n).1`: the product of the continuation probabilities at the states before it. -/
noncomputable def algWeight (n : ℕ) (ω : ℕ → S × Bool) : ℝ :=
  ∏ k ∈ Finset.range n, (F.cont Fterm (ω k).1).toReal

/-- **Algorithm 1's path functional** `∑_{t = 1}^{t_max} p_t(s) g(s_t)` (`main.tex:393–396`),
`g = δf_init`. -/
noncomputable def algPath (g : S → ℝ) (tmax : ℕ) (ω : ℕ → S × Bool) : ℝ :=
  ∑ n ∈ Finset.range tmax, F.algWeight Fterm n ω * g (ω n).1

/-- The path functional with the sampler's own flags in place of the weights:
`∑_{t ≤ min(τ, t_max)} g(s_t)`. -/
noncomputable def flagPath (g : S → ℝ) (tmax : ℕ) (ω : ℕ → S × Bool) : ℝ :=
  ∑ n ∈ Finset.range tmax, {ω : ℕ → S × Bool | (n : ℕ∞) ≤ stopIndex ω}.indicator
    (fun ω => g (ω n).1) ω

/-- **The occupation truncated at `t_max`**, `A ↦ 𝔼 #{1 ≤ t ≤ min(τ, t_max) : s_t ∈ A}`. -/
noncomputable def truncOccupation (μ₀ : Measure S) (tmax : ℕ) : Measure S :=
  ∑ n ∈ Finset.range tmax, F.occ Fterm μ₀ n

theorem measurable_state (n : ℕ) : Measurable fun ω : ℕ → S × Bool => (ω n).1 :=
  measurable_fst.comp (measurable_eval n)

theorem measurable_prod_cont (n : ℕ) :
    Measurable fun ω : ℕ → S × Bool => ∏ k ∈ Finset.range n, F.cont Fterm (ω k).1 :=
  Finset.measurable_fun_prod _ fun k _ => (F.measurable_cont Fterm).comp (measurable_state k)

theorem measurable_algWeight (n : ℕ) : Measurable (F.algWeight Fterm n) :=
  Finset.measurable_fun_prod _ fun k _ =>
    ((F.measurable_cont Fterm).comp (measurable_state k)).ennreal_toReal

theorem algWeight_mem_Icc (n : ℕ) (ω : ℕ → S × Bool) :
    F.algWeight Fterm n ω ∈ Set.Icc 0 1 :=
  ⟨Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg,
    Finset.prod_le_one (fun _ _ => ENNReal.toReal_nonneg) fun _ _ =>
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using F.cont_le_one Fterm _)⟩

theorem algWeight_eq_toReal (n : ℕ) (ω : ℕ → S × Bool) :
    F.algWeight Fterm n ω = (∏ k ∈ Finset.range n, F.cont Fterm (ω k).1).toReal := by
  rw [ENNReal.toReal_prod]; rfl

theorem measurable_algPath {g : S → ℝ} (hg : Measurable g) (tmax : ℕ) :
    Measurable (F.algPath Fterm g tmax) :=
  Finset.measurable_fun_sum _ fun n _ =>
    (F.measurable_algWeight Fterm n).mul (hg.comp (measurable_state n))

/-- **(3) The path functional lies in `[0, t_max K]`** when `0 ≤ g ≤ K`. -/
theorem algPath_mem_Icc {g : S → ℝ} {K : ℝ} (hg : ∀ s, g s ∈ Set.Icc 0 K) (tmax : ℕ)
    (ω : ℕ → S × Bool) : F.algPath Fterm g tmax ω ∈ Set.Icc 0 (tmax * K) := by
  have hw := fun n => F.algWeight_mem_Icc Fterm n ω
  refine ⟨Finset.sum_nonneg fun n _ => mul_nonneg (hw n).1 (hg _).1, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ K fun n _ => ?_).trans (by simp)
  exact (mul_le_of_le_one_left (hg _).1 (hw n).2).trans (hg _).2

section Occ

variable (μ₀ : Measure S)

theorem occ_univ_le (n : ℕ) : F.occ Fterm μ₀ n Set.univ ≤ μ₀ Set.univ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [occ_succ, F.step_apply Fterm _ MeasurableSet.univ]
    refine le_trans ?_ ih
    simp only [measure_univ, mul_one]
    calc ∫⁻ x, F.cont Fterm x ∂(F.occ Fterm μ₀ n) ≤ ∫⁻ _, 1 ∂(F.occ Fterm μ₀ n) :=
          lintegral_mono fun x => F.cont_le_one Fterm x
      _ = _ := lintegral_one

instance isFiniteMeasure_occ [IsFiniteMeasure μ₀] (n : ℕ) : IsFiniteMeasure (F.occ Fterm μ₀ n) :=
  ⟨(F.occ_univ_le Fterm μ₀ n).trans_lt (measure_lt_top _ _)⟩

instance isFiniteMeasure_truncOccupation [IsFiniteMeasure μ₀] (tmax : ℕ) :
    IsFiniteMeasure (F.truncOccupation Fterm μ₀ tmax) := by
  unfold truncOccupation; infer_instance

theorem ae_truncOccupation_iff {p : S → Prop} {tmax : ℕ} :
    (∀ᵐ s ∂(F.truncOccupation Fterm μ₀ tmax), p s)
      ↔ ∀ n < tmax, ∀ᵐ s ∂(F.occ Fterm μ₀ n), p s := by
  simp only [ae_iff, truncOccupation, Measure.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_zero_iff, Finset.mem_range]

theorem truncOccupation_le_occupation (tmax : ℕ) :
    F.truncOccupation Fterm μ₀ tmax ≤ F.occupation Fterm μ₀ := by
  rw [Measure.le_iff]
  intro s hs
  rw [truncOccupation, Measure.coe_finsetSum, Finset.sum_apply, F.occupation_apply Fterm _ hs]
  exact ENNReal.sum_le_tsum _

theorem le_truncOccupation {tmax : ℕ} (h : 0 < tmax) : μ₀ ≤ F.truncOccupation Fterm μ₀ tmax := by
  rw [Measure.le_iff]
  intro s _
  rw [truncOccupation, Measure.coe_finsetSum, Finset.sum_apply]
  exact Finset.single_le_sum (f := fun n => F.occ Fterm μ₀ n s) (fun _ _ => zero_le)
    (Finset.mem_range.2 h)

end Occ

section Path

variable (Finit : Measure S) [IsFiniteMeasure Finit]

omit [IsFiniteMeasure Finit] in
theorem lintegral_pathKernel_fst (z : S × Bool) {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y.1 ∂(F.pathKernel Fterm z) = ∫⁻ y, g y ∂(F.policy z.1) := by
  have e : (F.pathKernel Fterm z).map Prod.fst = F.policy z.1 := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA, ← F.pathKernel_apply_prod_univ Fterm z hA]
    congr 1; ext y; simp
  rw [← e, lintegral_map hg measurable_fst]

/-- **The Markov property against the whole past**: for `H` a function of `Y₀, …, Y_n`,
`𝔼 H f(Y_{n+1}) = 𝔼 H ∫ f d pathKernel(Y_n)`. -/
theorem lintegral_past_mul_next (hinit : Finit ≠ 0) (n : ℕ)
    {H : (Π _ : Finset.Iic n, S × Bool) → ℝ≥0∞} (hH : Measurable H) {f : S × Bool → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, H (Preorder.frestrictLe n ω) * f (ω (n + 1)) ∂(F.pathLaw Finit Fterm)
      = ∫⁻ ω, H (Preorder.frestrictLe n ω) * ∫⁻ y, f y ∂(F.pathKernel Fterm (ω n))
          ∂(F.pathLaw Finit Fterm) := by
  haveI := F.isProbabilityMeasure_start Finit Fterm hinit
  have L := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ => S × Bool)
    (μ₀ := (normalize Finit).bind (F.decide Fterm)) (κ := F.pathKernels Fterm) (a := n)
  have hG : Measurable fun p : (Π _ : Finset.Iic n, S × Bool) × (S × Bool) => H p.1 * f p.2 :=
    (hH.comp measurable_fst).mul (hf.comp measurable_snd)
  have hr : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => S × Bool) n) :=
    Preorder.measurable_frestrictLe n
  have h1 := congrArg (fun m => ∫⁻ p, H p.1 * f p.2 ∂m) L
  beta_reduce at h1
  rw [Measure.lintegral_compProd hG, lintegral_map hG (hr.prodMk (measurable_pi_apply _))] at h1
  unfold pathLaw
  rw [← h1]
  have hin : ∀ h : (Π _ : Finset.Iic n, S × Bool),
      ∫⁻ y, H h * f y ∂(F.pathKernels Fterm n h)
        = H h * ∫⁻ y, f y ∂(F.pathKernels Fterm n h) := fun h => lintegral_const_mul _ hf
  simp only [hin]
  rw [lintegral_map (hH.mul (Measurable.lintegral_kernel hf)) hr]
  rfl

/-- **(4) The `p_t`-weighted law of `s_t` is `occ`**, against `g ≥ 0`:
`𝔼 (∏_{t' < t} cont(s_{t'})) g(s_t) = ∫ g d(occ (t−1))`. -/
theorem lintegral_algWeight (hinit : Finit ≠ 0) (n : ℕ) :
    ∀ {g : S → ℝ≥0∞}, Measurable g →
      ∫⁻ ω, (∏ k ∈ Finset.range n, F.cont Fterm (ω k).1) * g (ω n).1 ∂(F.pathLaw Finit Fterm)
        = ∫⁻ s, g s ∂(F.occ Fterm (normalize Finit) n) := by
  induction n with
  | zero =>
    intro g hg
    simp only [Finset.range_zero, Finset.prod_empty, one_mul]
    rw [← lintegral_map (f := g) hg (measurable_state 0), F.pathLaw_map_state Finit Fterm hinit 0]
    rfl
  | succ n ih =>
    intro g hg
    have hH : Measurable fun h : (Π _ : Finset.Iic n, S × Bool) =>
        ∏ k : Fin (n + 1), F.cont Fterm (h ⟨k, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩).1 :=
      Finset.measurable_fun_prod _ fun k _ =>
        (F.measurable_cont Fterm).comp (measurable_fst.comp (measurable_pi_apply _))
    have h := F.lintegral_past_mul_next Fterm Finit hinit n hH (f := fun y => g y.1)
      (hg.comp measurable_fst)
    have hp : ∀ ω : ℕ → S × Bool, (∏ k : Fin (n + 1), F.cont Fterm
        ((Preorder.frestrictLe (π := fun _ : ℕ => S × Bool) n ω)
          ⟨k, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩).1)
        = ∏ k ∈ Finset.range (n + 1), F.cont Fterm (ω k).1 := fun ω => by
      rw [Finset.prod_range]; rfl
    simp only [hp] at h
    rw [h]
    simp only [F.lintegral_pathKernel_fst Fterm _ hg, Finset.prod_range_succ, mul_assoc]
    have hg' : Measurable fun x => F.cont Fterm x * ∫⁻ y, g y ∂(F.policy x) :=
      (F.measurable_cont Fterm).mul (Measurable.lintegral_kernel hg)
    rw [ih hg', occ_succ, F.lintegral_step Fterm hg]

/-- **(4), as measures**: the `p_t`-weighted law of `s_t` is `occ (t − 1)`. -/
theorem map_withDensity_algWeight (hinit : Finit ≠ 0) (n : ℕ) :
    ((F.pathLaw Finit Fterm).withDensity fun ω => ∏ k ∈ Finset.range n, F.cont Fterm (ω k).1).map
        (fun ω => (ω n).1) = F.occ Fterm (normalize Finit) n := by
  have hm := F.measurable_prod_cont Fterm n
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hgs : Measurable fun ω : ℕ → S × Bool => g (ω n).1 := hg.comp (measurable_state n)
  rw [lintegral_map hg (measurable_state n), lintegral_withDensity_eq_lintegral_mul _ hm hgs, ← F.lintegral_algWeight Fterm Finit hinit n hg]
  rfl

/-- The flagged law of `s_t` is `occ (t − 1)` as well (`pathLaw_le_stopIndex`). -/
theorem map_restrict_le_stopIndex (hinit : Finit ≠ 0) (n : ℕ) :
    ((F.pathLaw Finit Fterm).restrict {ω | (n : ℕ∞) ≤ stopIndex ω}).map (fun ω => (ω n).1)
      = F.occ Fterm (normalize Finit) n := by
  ext A hA
  rw [Measure.map_apply (measurable_state n) hA, Measure.restrict_apply (measurable_state n hA),
    ← F.pathLaw_le_stopIndex Finit Fterm hinit n hA]
  congr 1; ext ω; simp [and_comm]

theorem integrable_algWeight_mul_iff (hinit : Finit ≠ 0) (n : ℕ) {g : S → ℝ} (hg : Measurable g) :
    Integrable (fun ω => F.algWeight Fterm n ω * g (ω n).1) (F.pathLaw Finit Fterm)
      ↔ Integrable g (F.occ Fterm (normalize Finit) n) := by
  have hm := F.measurable_prod_cont Fterm n
  have hlt : ∀ᵐ ω ∂(F.pathLaw Finit Fterm), ∏ k ∈ Finset.range n, F.cont Fterm (ω k).1 < ∞ :=
    ae_of_all _ fun ω => (Finset.prod_le_one' fun k _ => F.cont_le_one Fterm _).trans_lt
      ENNReal.one_lt_top
  rw [← F.map_withDensity_algWeight Fterm Finit hinit n,
    integrable_map_measure hg.aestronglyMeasurable (measurable_state n).aemeasurable,
    integrable_withDensity_iff_integrable_smul' hm hlt]
  simp only [← F.algWeight_eq_toReal Fterm, smul_eq_mul, Function.comp_def]

theorem integral_algWeight_mul (hinit : Finit ≠ 0) (n : ℕ) {g : S → ℝ} (hg : Measurable g) :
    ∫ ω, F.algWeight Fterm n ω * g (ω n).1 ∂(F.pathLaw Finit Fterm)
      = ∫ s, g s ∂(F.occ Fterm (normalize Finit) n) := by
  have hm := F.measurable_prod_cont Fterm n
  have hlt : ∀ᵐ ω ∂(F.pathLaw Finit Fterm), ∏ k ∈ Finset.range n, F.cont Fterm (ω k).1 < ∞ :=
    ae_of_all _ fun ω => (Finset.prod_le_one' fun k _ => F.cont_le_one Fterm _).trans_lt
      ENNReal.one_lt_top
  rw [← F.map_withDensity_algWeight Fterm Finit hinit n,
    integral_map (measurable_state n).aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm hlt]
  simp only [← F.algWeight_eq_toReal Fterm, smul_eq_mul]

omit [IsFiniteMeasure Finit] in
theorem integral_truncOccupation (μ₀ : Measure S) {g : S → ℝ} {tmax : ℕ}
    (hg : Integrable g (F.truncOccupation Fterm μ₀ tmax)) :
    ∫ s, g s ∂(F.truncOccupation Fterm μ₀ tmax)
      = ∑ n ∈ Finset.range tmax, ∫ s, g s ∂(F.occ Fterm μ₀ n) :=
  integral_finsetSum_measure (integrable_finsetSum_measure.1 hg)

/-- **(4) Algorithm 1's path functional is unbiased for the truncated occupation**:
`𝔼 ∑_{t ≤ t_max} p_t g(s_t) = ∑_{n < t_max} ∫ g d(occ n)`, `g` integrable (of any sign). -/
theorem integral_algPath (hinit : Finit ≠ 0) {g : S → ℝ} (hg : Measurable g) {tmax : ℕ}
    (hgi : Integrable g (F.truncOccupation Fterm (normalize Finit) tmax)) :
    Integrable (F.algPath Fterm g tmax) (F.pathLaw Finit Fterm) ∧
    ∫ ω, F.algPath Fterm g tmax ω ∂(F.pathLaw Finit Fterm)
      = ∑ n ∈ Finset.range tmax, ∫ s, g s ∂(F.occ Fterm (normalize Finit) n) ∧
    ∫ ω, F.algPath Fterm g tmax ω ∂(F.pathLaw Finit Fterm)
      = ∫ s, g s ∂(F.truncOccupation Fterm (normalize Finit) tmax) := by
  have hi : ∀ n ∈ Finset.range tmax,
      Integrable (fun ω => F.algWeight Fterm n ω * g (ω n).1) (F.pathLaw Finit Fterm) :=
    fun n hn => (F.integrable_algWeight_mul_iff Fterm Finit hinit n hg).2
      (integrable_finsetSum_measure.1 hgi n hn)
  have h2 : ∫ ω, F.algPath Fterm g tmax ω ∂(F.pathLaw Finit Fterm)
      = ∑ n ∈ Finset.range tmax, ∫ s, g s ∂(F.occ Fterm (normalize Finit) n) := by
    unfold algPath
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun n _ => F.integral_algWeight_mul Fterm Finit hinit n hg
  exact ⟨integrable_finsetSum _ hi, h2, by rw [h2, F.integral_truncOccupation Fterm _ hgi]⟩

/-- **(4), the flag form**: `𝔼 ∑_{t ≤ min(τ, t_max)} g(s_t)` is the same mean. -/
theorem integral_flagPath (hinit : Finit ≠ 0) {g : S → ℝ} (hg : Measurable g) {tmax : ℕ}
    (hgi : Integrable g (F.truncOccupation Fterm (normalize Finit) tmax)) :
    ∫ ω, flagPath g tmax ω ∂(F.pathLaw Finit Fterm)
      = ∫ s, g s ∂(F.truncOccupation Fterm (normalize Finit) tmax) := by
  have hms : ∀ n : ℕ, MeasurableSet {ω : ℕ → S × Bool | (n : ℕ∞) ≤ stopIndex ω} := fun n =>
    measurable_stopIndex (MeasurableSet.of_discrete (s := Set.Ici (n : ℕ∞)))
  have hmap := F.map_restrict_le_stopIndex Fterm Finit hinit
  unfold flagPath
  rw [integral_finsetSum, F.integral_truncOccupation Fterm _ hgi]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_indicator (hms n), ← hmap n,
      integral_map (measurable_state n).aemeasurable hg.aestronglyMeasurable]
  · intro n hn
    rw [integrable_indicator_iff (hms n)]
    have h := integrable_finsetSum_measure.1 hgi n hn
    rw [← hmap n, integrable_map_measure hg.aestronglyMeasurable
      (measurable_state n).aemeasurable] at h
    exact h

/-- What holds a.e. for the truncated occupation holds along the path wherever the weight is not
zero. -/
theorem ae_algWeight_eq_zero_or (hinit : Finit ≠ 0) {p : S → Prop} {tmax : ℕ}
    (hp : ∀ᵐ s ∂(F.truncOccupation Fterm (normalize Finit) tmax), p s) :
    ∀ᵐ ω ∂(F.pathLaw Finit Fterm), ∀ n, n < tmax → F.algWeight Fterm n ω = 0 ∨ p (ω n).1 := by
  rw [ae_truncOccupation_iff] at hp
  refine ae_all_iff.2 fun n => ?_
  by_cases hn : n < tmax
  swap
  · exact ae_of_all _ fun ω h => absurd h hn
  have h1 := hp n hn
  have hm := F.measurable_prod_cont Fterm n
  rw [← F.map_withDensity_algWeight Fterm Finit hinit n] at h1
  have h2 := ae_of_ae_map (measurable_state n).aemeasurable h1
  rw [ae_withDensity_iff hm] at h2
  filter_upwards [h2] with ω hω _
  by_cases h0 : ∏ k ∈ Finset.range n, F.cont Fterm (ω k).1 = 0
  · left; rw [F.algWeight_eq_toReal Fterm, h0, ENNReal.toReal_zero]
  · exact Or.inr (hω h0)

/-- **The weights as products of density ratios**: if `cont = h` a.e. for the truncated
occupation, then almost surely `p_t = ∏_{t' < t} h(s_{t'})` for every `t ≤ t_max + 1`. -/
theorem ae_algWeight_eq_prod (hinit : Finit ≠ 0) {h : S → ℝ} {tmax : ℕ}
    (hh : ∀ᵐ s ∂(F.truncOccupation Fterm (normalize Finit) tmax), (F.cont Fterm s).toReal = h s) :
    ∀ᵐ ω ∂(F.pathLaw Finit Fterm), ∀ n ≤ tmax,
      F.algWeight Fterm n ω = ∏ k ∈ Finset.range n, h (ω k).1 := by
  have key : ∀ᵐ ω ∂(F.pathLaw Finit Fterm), ∀ n, n < tmax →
      F.algWeight Fterm n ω = 0 ∨ (F.cont Fterm (ω n).1).toReal = h (ω n).1 :=
    F.ae_algWeight_eq_zero_or Fterm Finit hinit (p := fun s => (F.cont Fterm s).toReal = h s) hh
  filter_upwards [key] with ω hω n
  induction n with
  | zero => intro _; simp [algWeight]
  | succ n ih =>
    intro hn
    have ih' := ih (Nat.le_of_succ_le hn)
    rw [algWeight, Finset.prod_range_succ, Finset.prod_range_succ, ← ih']
    change F.algWeight Fterm n ω * _ = _
    rcases hω n hn with h0 | h1
    · rw [h0, zero_mul, zero_mul]
    · rw [h1]

/-- **(3), almost surely**: `0 ≤ g ≤ K` a.e. for the truncated occupation suffices (`g = δf_init` is
a density, defined a.e.). -/
theorem ae_algPath_mem_Icc (hinit : Finit ≠ 0) {g : S → ℝ} {K : ℝ} {tmax : ℕ}
    (hg : ∀ᵐ s ∂(F.truncOccupation Fterm (normalize Finit) tmax), g s ∈ Set.Icc 0 K) :
    ∀ᵐ ω ∂(F.pathLaw Finit Fterm), F.algPath Fterm g tmax ω ∈ Set.Icc 0 (tmax * K) := by
  rcases Nat.eq_zero_or_pos tmax with h0 | hpos
  · subst h0; exact ae_of_all _ fun ω => by simp [algPath]
  have hK : 0 ≤ K := by
    have hne : F.truncOccupation Fterm (normalize Finit) tmax ≠ 0 := fun h => by
      have := Measure.le_iff'.1 (F.le_truncOccupation Fterm (normalize Finit) hpos) Set.univ
      rw [h, normalize_univ Finit hinit] at this
      simp at this
    haveI : NeZero (F.truncOccupation Fterm (normalize Finit) tmax) := ⟨hne⟩
    exact le_of_ae_mem_Icc hg
  have key : ∀ᵐ ω ∂(F.pathLaw Finit Fterm), ∀ n, n < tmax →
      F.algWeight Fterm n ω = 0 ∨ g (ω n).1 ∈ Set.Icc 0 K :=
    F.ae_algWeight_eq_zero_or Fterm Finit hinit (p := fun s => g s ∈ Set.Icc 0 K) hg
  filter_upwards [key] with ω hω
  have hterm : ∀ n ∈ Finset.range tmax, F.algWeight Fterm n ω * g (ω n).1 ∈ Set.Icc 0 K := by
    intro n hn
    have hw := F.algWeight_mem_Icc Fterm n ω
    rcases hω n (Finset.mem_range.1 hn) with h | h
    · rw [h, zero_mul]; exact ⟨le_rfl, hK⟩
    · exact ⟨mul_nonneg hw.1 h.1, (mul_le_of_le_one_left h.1 hw.2).trans h.2⟩
  exact ⟨Finset.sum_nonneg fun n hn => (hterm n hn).1,
    (Finset.sum_le_card_nsmul _ _ K fun n hn => (hterm n hn).2).trans (by simp)⟩

end Path

/-! ## (5) The bias of truncation -/

section Bias

variable (Finit : Measure S)

/-- **(5), no finiteness assumed**: `∫ g dQ = ∑_{n < t_max} ∫ g d(occ n) + ∑_{n ≥ t_max} ∫ g d(occ n)`
in `[0, ∞]`, and the tail is at most `K ∑_{n ≥ t_max} P(τ > n)` for `g ≤ K`. -/
theorem lintegral_occupation_eq_add_tail (g : S → ℝ≥0∞) (tmax : ℕ) :
    ∫⁻ s, g s ∂(F.occupation Fterm (normalize Finit))
        = ∫⁻ s, g s ∂(F.truncOccupation Fterm (normalize Finit) tmax)
          + ∑' n, ∫⁻ s, g s ∂(F.occ Fterm (normalize Finit) (n + tmax)) ∧
    ∀ K : ℝ≥0∞, (∀ᵐ s ∂(F.occupation Fterm (normalize Finit)), g s ≤ K) →
      ∑' n, ∫⁻ s, g s ∂(F.occ Fterm (normalize Finit) (n + tmax))
        ≤ K * ∑' n, F.tailProb Finit Fterm (n + tmax) := by
  refine ⟨?_, fun K hK => ?_⟩
  · rw [occupation, lintegral_sum_measure, truncOccupation, lintegral_finsetSum_measure,
      Summable.sum_add_tsum_nat_add' ENNReal.summable]
  · rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    have h := (Measure.absolutelyContinuous_of_le
      (Measure.le_sum (F.occ Fterm (normalize Finit)) (n + tmax))).ae_le hK
    calc ∫⁻ s, g s ∂(F.occ Fterm (normalize Finit) (n + tmax))
        ≤ ∫⁻ _, K ∂(F.occ Fterm (normalize Finit) (n + tmax)) := lintegral_mono_ae h
      _ = _ := lintegral_const _

theorem isFiniteMeasure_occupation_of_expectedTau (hE : F.expectedTau Finit Fterm ≠ ∞) :
    IsFiniteMeasure (F.occupation Fterm (normalize Finit)) :=
  ⟨by rw [← expectedTau_eq_occupation]; exact lt_top_iff_ne_top.2 hE⟩

/-- **(5) The bias of truncation** (`𝔼(τ) < ∞`, which flow matching gives): for `0 ≤ g ≤ K`,
`0 ≤ ∫ g dQ − ∑_{n < t_max} ∫ g d(occ n) ≤ K ∑_{n ≥ t_max} P(τ > n)`. -/
theorem truncation_bias [IsFiniteMeasure Finit] (hE : F.expectedTau Finit Fterm ≠ ∞) {g : S → ℝ} (hgm : Measurable g)
    {K : ℝ} (hg : ∀ᵐ s ∂(F.occupation Fterm (normalize Finit)), g s ∈ Set.Icc 0 K) (tmax : ℕ) :
    0 ≤ ∫ s, g s ∂(F.occupation Fterm (normalize Finit))
        - ∑ n ∈ Finset.range tmax, ∫ s, g s ∂(F.occ Fterm (normalize Finit) n) ∧
    ∫ s, g s ∂(F.occupation Fterm (normalize Finit))
        - ∑ n ∈ Finset.range tmax, ∫ s, g s ∂(F.occ Fterm (normalize Finit) n)
      ≤ K * (∑' n, F.tailProb Finit Fterm (n + tmax)).toReal := by
  haveI := F.isFiniteMeasure_occupation_of_expectedTau Fterm Finit hE
  have hgi : Integrable g (F.occupation Fterm (normalize Finit)) :=
    Integrable.of_mem_Icc 0 K hgm.aemeasurable hg
  have hs := hasSum_integral_measure hgi
  have hocc : ∀ n, ∀ᵐ s ∂(F.occ Fterm (normalize Finit) n), g s ∈ Set.Icc 0 K := fun n =>
    (Measure.absolutelyContinuous_of_le (Measure.le_sum (F.occ Fterm (normalize Finit)) n)).ae_le hg
  have e : ∫ s, g s ∂(F.occupation Fterm (normalize Finit))
        - ∑ n ∈ Finset.range tmax, ∫ s, g s ∂(F.occ Fterm (normalize Finit) n)
      = ∑' n, ∫ s, g s ∂(F.occ Fterm (normalize Finit) (n + tmax)) := by
    have h1 := hs.summable.sum_add_tsum_nat_add tmax
    rw [hs.tsum_eq] at h1
    change ∫ s, g s ∂(Measure.sum (F.occ Fterm (normalize Finit))) - _ = _
    rw [← h1, add_sub_cancel_left]
  have hne : ∀ n, F.tailProb Finit Fterm n ≠ ∞ := ENNReal.ne_top_of_tsum_ne_top hE
  have hsum : Summable fun n => (F.tailProb Finit Fterm n).toReal := ENNReal.summable_toReal hE
  rw [e]
  refine ⟨tsum_nonneg fun n => integral_nonneg_of_ae ((hocc _).mono fun s hs => hs.1), ?_⟩
  rw [ENNReal.tsum_toReal_eq fun n => hne _, ← tsum_mul_left]
  refine ((summable_nat_add_iff tmax).2 hs.summable).tsum_le_tsum (fun n => ?_)
    (((summable_nat_add_iff tmax).2 hsum).mul_left K)
  calc ∫ s, g s ∂(F.occ Fterm (normalize Finit) (n + tmax))
      ≤ ∫ _, K ∂(F.occ Fterm (normalize Finit) (n + tmax)) :=
        integral_mono_ae (Integrable.of_mem_Icc 0 K hgm.aemeasurable (hocc _))
          (integrable_const _) ((hocc _).mono fun s hs => hs.2)
    _ = K * (F.tailProb Finit Fterm (n + tmax)).toReal := by
        rw [integral_const, smul_eq_mul, mul_comm]; rfl

/-- The bound of (5) vanishes as `t_max → ∞` (no rate: `τ` has no tail bound beyond Markov's,
`measure_lt_stopTime_le`). -/
theorem tendsto_tsum_tailProb (hE : F.expectedTau Finit Fterm ≠ ∞) :
    Tendsto (fun tmax => ∑' n, F.tailProb Finit Fterm (n + tmax)) atTop (𝓝 0) :=
  ENNReal.tendsto_sum_nat_add _ hE

end Bias

end GenerativeFlow

/-! ## (6) The weak-FM term over the two buffers -/

section Estimate

variable (F F' : GenerativeFlow S) (Finit Finit' Fterm Fterm' : Measure S)

/-- **The law of the replay buffer** (`main.tex:392`): `B₁` independent paths of the sampler of `F`
from `F_init` to `F_term` and `B₂` of the sampler of `F'` from `F_init'` to `F_term'`. -/
noncomputable def bufferLaw (B₁ B₂ : ℕ) : Measure (Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) :=
  Measure.pi (Sum.elim (fun _ => F.pathLaw Finit Fterm) fun _ => F'.pathLaw Finit' Fterm')

/-- **The mean truncated occupation of the buffer's paths**,
`(B₁ ∑_{n < t_max} occ n + B₂ ∑_{n < t_max} occ' n)/(B₁ + B₂)`, unnormalized. -/
noncomputable def bufferOccupation (B₁ B₂ tmax : ℕ) : Measure S :=
  ((B₁ + B₂ : ℕ) : ℝ≥0∞)⁻¹ • ((B₁ : ℝ≥0∞) • F.truncOccupation Fterm (normalize Finit) tmax
    + (B₂ : ℝ≥0∞) • F'.truncOccupation Fterm' (normalize Finit') tmax)

/-- **`ν_train`** (`main.tex:366`; v2 l.471): the normalized `p_t`-weighted law of the states of the
buffer's paths. -/
noncomputable def trainLaw (B₁ B₂ tmax : ℕ) : Measure S :=
  normalize (bufferOccupation F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax)

/-- **`m`** (v2 l.471): the expected mean over the buffer's paths of `∑_{t ≤ t_max} p_t`. -/
noncomputable def trainMass (B₁ B₂ tmax : ℕ) : ℝ :=
  (bufferOccupation F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax).real Set.univ

/-- **Algorithm 1's weak-FM term** `(b/(B₁ + B₂)) ∑_{paths} ∑_{t ≤ t_max} p_t g(s_t)`, `g = δf_init`
(`main.tex:395`, the weight `b` as in C-35). -/
noncomputable def weakFMEstimate (g : S → ℝ) (tmax : ℕ) (b : ℝ) {B₁ B₂ : ℕ}
    (ω : Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) : ℝ :=
  b / (B₁ + B₂ : ℕ) * (∑ i, F.algPath Fterm g tmax (ω (Sum.inl i))
    + ∑ j, F'.algPath Fterm' g tmax (ω (Sum.inr j)))

/-- **Algorithm 1's loss estimate**: the weak-FM term minus the `κ` batch mean of `log f`,
`f = f̂_term`. -/
noncomputable def klwfmEstimate (g f : S → ℝ) (tmax : ℕ) (b : ℝ) {B₁ B₂ m : ℕ}
    (ω : Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) (x : Fin m → S) : ℝ :=
  weakFMEstimate F F' Fterm Fterm' g tmax b ω - (m : ℝ)⁻¹ * ∑ j, Real.log (f (x j))

omit [MeasurableSpace S] in
theorem natCast_inv_ne_zero (n : ℕ) : ((n : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)

section Laws

variable [IsFiniteMeasure Finit] [IsFiniteMeasure Finit'] (B₁ B₂ tmax : ℕ)

instance isFiniteMeasure_bufferOccupation :
    IsFiniteMeasure (bufferOccupation F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax) := by
  rcases Nat.eq_zero_or_pos (B₁ + B₂) with h | h
  · obtain ⟨h1, h2⟩ : B₁ = 0 ∧ B₂ = 0 := by omega
    subst h1 h2
    simp only [bufferOccupation, Nat.cast_zero, zero_smul, add_zero, smul_zero]
    infer_instance
  · refine ⟨?_⟩
    simp only [bufferOccupation, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by exact_mod_cast h)) ?_
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top _ _),
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top _ _)⟩

/-- `μ(𝒮) ∫ g d(μ/μ(𝒮)) = ∫ g dμ`. -/
theorem real_univ_mul_integral_normalize (μ : Measure S) [IsFiniteMeasure μ] (g : S → ℝ) :
    μ.real Set.univ * ∫ s, g s ∂(normalize μ) = ∫ s, g s ∂μ := by
  by_cases h : μ = 0
  · subst h; simp
  have h0 : μ.real Set.univ ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    exact ⟨fun h' => h (Measure.measure_univ_eq_zero.1 h'), measure_ne_top _ _⟩
  rw [normalize, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def,
    mul_inv_cancel_left₀ h0]

theorem bufferOccupation_ac_trainLaw :
    bufferOccupation F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
      ≪ trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax :=
  Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))

omit [IsFiniteMeasure Finit] [IsFiniteMeasure Finit'] in
theorem truncOccupation_ac_bufferOccupation :
    (0 < B₁ → F.truncOccupation Fterm (normalize Finit) tmax
      ≪ bufferOccupation F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax) ∧
    (0 < B₂ → F'.truncOccupation Fterm' (normalize Finit') tmax
      ≪ bufferOccupation F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax) := by
  have h : ∀ (k : ℕ), 0 < k → ((k : ℕ) : ℝ≥0∞) ≠ 0 := fun k hk => by exact_mod_cast hk.ne'
  refine ⟨fun hB => ?_, fun hB => ?_⟩
  · exact ((Measure.absolutelyContinuous_smul (h _ hB)).trans
      (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))).trans
      (Measure.absolutelyContinuous_smul (natCast_inv_ne_zero _))
  · exact ((Measure.absolutelyContinuous_smul (h _ hB)).trans
      (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))).trans
      (Measure.absolutelyContinuous_smul (natCast_inv_ne_zero _))

/-- **`m ≥ 1`** (v2 l.471, `p_1 = 1`), as soon as there is a path and `t_max ≥ 1`. -/
theorem one_le_trainMass (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0) (hB : 0 < B₁ + B₂)
    (ht : 0 < tmax) : 1 ≤ trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax := by
  have h1 : 1 ≤ F.truncOccupation Fterm (normalize Finit) tmax Set.univ := by
    rw [← normalize_univ Finit hinit]
    exact Measure.le_iff'.1 (F.le_truncOccupation Fterm (normalize Finit) ht) _
  have h2 : 1 ≤ F'.truncOccupation Fterm' (normalize Finit') tmax Set.univ := by
    rw [← normalize_univ Finit' hinit']
    exact Measure.le_iff'.1 (F'.le_truncOccupation Fterm' (normalize Finit') ht) _
  have h : 1 ≤ bufferOccupation F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax Set.univ := by
    simp only [bufferOccupation, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    have hN : ((B₁ + B₂ : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB.ne'
    calc (1 : ℝ≥0∞) = ((B₁ + B₂ : ℕ) : ℝ≥0∞)⁻¹ * (B₁ * 1 + B₂ * 1) := by
          rw [mul_one, mul_one, ← Nat.cast_add,
            ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top _)]
      _ ≤ _ := by gcongr
  rw [trainMass, measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

end Laws

section WeakFM

variable [IsFiniteMeasure Finit] [IsFiniteMeasure Finit'] {B₁ B₂ tmax : ℕ} {g : S → ℝ} {K : ℝ}

/-- The path functionals of the buffer, as one family. -/
noncomputable def bufferPath (g : S → ℝ) (tmax : ℕ) (B₁ B₂ : ℕ) :
    Fin B₁ ⊕ Fin B₂ → (ℕ → S × Bool) → ℝ :=
  Sum.elim (fun _ => F.algPath Fterm g tmax) fun _ => F'.algPath Fterm' g tmax

theorem isProbabilityMeasure_bufferFamily (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0)
    (i : Fin B₁ ⊕ Fin B₂) : IsProbabilityMeasure
      (Sum.elim (fun _ => F.pathLaw Finit Fterm) (fun _ => F'.pathLaw Finit' Fterm') i) := by
  rcases i with i | i
  · exact F.isProbabilityMeasure_pathLaw Finit Fterm hinit
  · exact F'.isProbabilityMeasure_pathLaw Finit' Fterm' hinit'

theorem isProbabilityMeasure_bufferLaw (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0) :
    IsProbabilityMeasure (bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂) := by
  haveI := isProbabilityMeasure_bufferFamily F F' Finit Finit' Fterm Fterm' (B₁ := B₁) (B₂ := B₂)
    hinit hinit'
  unfold bufferLaw; infer_instance

omit [IsFiniteMeasure Finit] [IsFiniteMeasure Finit'] in
theorem measurable_bufferPath (hg : Measurable g) (i : Fin B₁ ⊕ Fin B₂) :
    Measurable (bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i) := by
  rcases i with i | i
  · exact F.measurable_algPath Fterm hg tmax
  · exact F'.measurable_algPath Fterm' hg tmax

/-- Each path functional of the buffer lies in `[0, t_max K]` and has mean the truncated
occupation's, when `0 ≤ g ≤ K` `ν_train`-a.e. -/
theorem bufferPath_spec (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0) (hg : Measurable g)
    (hK : ∀ᵐ s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax), g s ∈ Set.Icc 0 K)
    (i : Fin B₁ ⊕ Fin B₂) :
    (∀ᵐ ω ∂(Sum.elim (fun _ => F.pathLaw Finit Fterm) (fun _ => F'.pathLaw Finit' Fterm') i :
        Measure (ℕ → S × Bool)),
      bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i ω ∈ Set.Icc 0 (tmax * K)) ∧
    ∫ ω, bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i ω
        ∂(Sum.elim (fun _ => F.pathLaw Finit Fterm) (fun _ => F'.pathLaw Finit' Fterm') i :
          Measure (ℕ → S × Bool))
      = Sum.elim (fun _ => ∫ s, g s ∂(F.truncOccupation Fterm (normalize Finit) tmax))
          (fun _ => ∫ s, g s ∂(F'.truncOccupation Fterm' (normalize Finit') tmax)) i := by
  have hac := bufferOccupation_ac_trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
  have hac' := truncOccupation_ac_bufferOccupation F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
  rcases i with i | i
  · have h := ((hac'.1 (Nat.zero_lt_of_lt i.2)).trans hac).ae_le hK
    exact ⟨F.ae_algPath_mem_Icc Fterm Finit hinit h,
      (F.integral_algPath Fterm Finit hinit hg
        (Integrable.of_mem_Icc 0 K hg.aemeasurable h)).2.2⟩
  · have h := ((hac'.2 (Nat.zero_lt_of_lt i.2)).trans hac).ae_le hK
    exact ⟨F'.ae_algPath_mem_Icc Fterm' Finit' hinit' h,
      (F'.integral_algPath Fterm' Finit' hinit' hg
        (Integrable.of_mem_Icc 0 K hg.aemeasurable h)).2.2⟩

theorem trainMass_mul_integral (hg : Measurable g)
    (hK : ∀ᵐ s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax), g s ∈ Set.Icc 0 K) :
    trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
        * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax)
      = ((B₁ + B₂ : ℕ) : ℝ)⁻¹
        * (B₁ * ∫ s, g s ∂(F.truncOccupation Fterm (normalize Finit) tmax)
          + B₂ * ∫ s, g s ∂(F'.truncOccupation Fterm' (normalize Finit') tmax)) := by
  rw [trainMass, trainLaw, real_univ_mul_integral_normalize]
  rcases Nat.eq_zero_or_pos (B₁ + B₂) with h | h
  · obtain ⟨h1, h2⟩ : B₁ = 0 ∧ B₂ = 0 := by omega
    subst h1 h2
    simp [bufferOccupation]
  have hgi : Integrable g (bufferOccupation F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax) :=
    Integrable.of_mem_Icc 0 K hg.aemeasurable
      ((bufferOccupation_ac_trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax).ae_le hK)
  have h2 := (integrable_smul_measure (natCast_inv_ne_zero _)
    (ENNReal.inv_ne_top.2 (by exact_mod_cast h.ne'))).1 hgi
  obtain ⟨h3, h4⟩ := integrable_add_measure.1 h2
  rw [bufferOccupation, integral_smul_measure, integral_add_measure h3 h4, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_inv]
  simp only [ENNReal.toReal_natCast, smul_eq_mul]

/-- **The deviation of the weak-FM term is `b` times an empirical mean's** over the
`B₁ + B₂` independent paths. -/
theorem weakFMEstimate_sub_mean (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0) (hg : Measurable g)
    (hK : ∀ᵐ s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax), g s ∈ Set.Icc 0 K)
    (b : ℝ) (ω : Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) :
    weakFMEstimate F F' Fterm Fterm' g tmax b ω
        - b * trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
          * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax)
      = b * ((Fintype.card (Fin B₁ ⊕ Fin B₂) : ℝ)⁻¹
        * ∑ i, (bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i (ω i)
          - ∫ ω', bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i ω'
              ∂(Sum.elim (fun _ => F.pathLaw Finit Fterm) (fun _ => F'.pathLaw Finit' Fterm') i :
                Measure (ℕ → S × Bool)))) := by
  simp only [fun i => (bufferPath_spec F F' Finit Finit' Fterm Fterm' (B₁ := B₁) (B₂ := B₂)
    hinit hinit' hg hK i).2]
  rw [mul_assoc, trainMass_mul_integral F F' Finit Finit' Fterm Fterm' hg hK,
    Finset.sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, weakFMEstimate]
  simp only [bufferPath, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **(6) The mean of the weak-FM term** is `b m ∫ g dν_train`: Algorithm 1's term is a
Monte-Carlo estimate of Eq. (15)'s with `b` replaced by `b m` (v2 l.471, C-65); it is
`(b/(B₁ + B₂)) (B₁ ∑_{n < t_max} ∫ g d(occ n) + B₂ ∑_{n < t_max} ∫ g d(occ' n))`. -/
theorem integral_weakFMEstimate (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0) (hg : Measurable g)
    (hK : ∀ᵐ s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax), g s ∈ Set.Icc 0 K)
    (b : ℝ) :
    Integrable (weakFMEstimate F F' Fterm Fterm' g tmax b)
      (bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂) ∧
    ∫ ω, weakFMEstimate F F' Fterm Fterm' g tmax b ω
        ∂(bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂)
      = b * trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
          * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax) ∧
    ∫ ω, weakFMEstimate F F' Fterm Fterm' g tmax b ω
        ∂(bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂)
      = b / (B₁ + B₂ : ℕ)
        * (B₁ * ∫ s, g s ∂(F.truncOccupation Fterm (normalize Finit) tmax)
          + B₂ * ∫ s, g s ∂(F'.truncOccupation Fterm' (normalize Finit') tmax)) := by
  haveI := isProbabilityMeasure_bufferFamily F F' Finit Finit' Fterm Fterm' (B₁ := B₁) (B₂ := B₂)
    hinit hinit'
  haveI := isProbabilityMeasure_bufferLaw F F' Finit Finit' Fterm Fterm' (B₁ := B₁) (B₂ := B₂)
    hinit hinit'
  have hs := bufferPath_spec F F' Finit Finit' Fterm Fterm' (B₁ := B₁) (B₂ := B₂)
    hinit hinit' hg hK
  have hm := measurable_bufferPath F F' Fterm Fterm' (B₁ := B₁) (B₂ := B₂) (tmax := tmax) hg
  have hi : ∀ i, Integrable (fun ω : Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool =>
      bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i (ω i))
      (bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂) := fun i =>
    integrable_comp_eval (Integrable.of_mem_Icc 0 (tmax * K) (hm i).aemeasurable (hs i).1)
  have hdev := weakFMEstimate_sub_mean F F' Finit Finit' Fterm Fterm' hinit hinit' hg hK b
  have he : weakFMEstimate F F' Fterm Fterm' g tmax b (B₁ := B₁) (B₂ := B₂) = fun ω =>
      b * ((Fintype.card (Fin B₁ ⊕ Fin B₂) : ℝ)⁻¹
        * ∑ i, (bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i (ω i)
          - ∫ ω', bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i ω'
              ∂(Sum.elim (fun _ => F.pathLaw Finit Fterm) (fun _ => F'.pathLaw Finit' Fterm') i :
                Measure (ℕ → S × Bool))))
        + b * trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
          * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax) := by
    funext ω; rw [← hdev ω]; ring
  have hi' : Integrable (fun ω : Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool =>
      b * ((Fintype.card (Fin B₁ ⊕ Fin B₂) : ℝ)⁻¹
        * ∑ i, (bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i (ω i)
          - ∫ ω', bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i ω'
              ∂(Sum.elim (fun _ => F.pathLaw Finit Fterm) (fun _ => F'.pathLaw Finit' Fterm') i :
                Measure (ℕ → S × Bool)))))
      (bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂) :=
    ((integrable_finsetSum _ fun i _ => (hi i).sub (integrable_const _)).const_mul _).const_mul _
  have hmean : ∫ ω, weakFMEstimate F F' Fterm Fterm' g tmax b ω
        ∂(bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂)
      = b * trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
          * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax) := by
    have hsub : ∀ i, Integrable (fun ω : Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool =>
        bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i (ω i)
          - ∫ ω', bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i ω'
              ∂(Sum.elim (fun _ => F.pathLaw Finit Fterm) (fun _ => F'.pathLaw Finit' Fterm') i :
                Measure (ℕ → S × Bool)))
          (bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂) := fun i =>
      (hi i).sub (integrable_const _)
    have h0 : ∀ i, ∫ ω : Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool,
        (bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i (ω i)
          - ∫ ω', bufferPath F F' Fterm Fterm' g tmax B₁ B₂ i ω'
              ∂(Sum.elim (fun _ => F.pathLaw Finit Fterm) (fun _ => F'.pathLaw Finit' Fterm') i :
                Measure (ℕ → S × Bool)))
          ∂(bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂) = 0 := fun i => by
      rw [integral_sub (hi i) (integrable_const _), integral_const, probReal_univ, one_smul,
        bufferLaw, integral_comp_eval (hm i).aestronglyMeasurable, sub_self]
    rw [he, integral_add hi' (integrable_const _), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => hsub i,
      Finset.sum_eq_zero fun i _ => h0 i,
      mul_zero, mul_zero, zero_add, integral_const, probReal_univ, one_smul]
  refine ⟨by rw [he]; exact hi'.add (integrable_const _), hmean, ?_⟩
  rw [hmean, mul_assoc, trainMass_mul_integral F F' Finit Finit' Fterm Fterm' hg hK]
  ring

/-- **(6) The sample complexity of the weak-FM term**: for `0 ≤ g ≤ K` `ν_train`-a.e. and `η ≥ 0`,
`P(|L̂_w − 𝔼 L̂_w| ≥ η) ≤ 2 exp(−2(B₁ + B₂)η²/(b t_max K)²)`; no Markov structure is used. -/
theorem weakFMEstimate_hoeffding (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0) (hg : Measurable g)
    (hK : ∀ᵐ s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax), g s ∈ Set.Icc 0 K)
    (b : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    (bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂).real
        {ω | η ≤ |weakFMEstimate F F' Fterm Fterm' g tmax b ω
          - b * trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
            * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax)|}
      ≤ 2 * Real.exp (-2 * (B₁ + B₂ : ℕ) * η ^ 2 / (b * tmax * K) ^ 2) := by
  haveI := isProbabilityMeasure_bufferFamily F F' Finit Finit' Fterm Fterm' (B₁ := B₁) (B₂ := B₂)
    hinit hinit'
  haveI := isProbabilityMeasure_bufferLaw F F' Finit Finit' Fterm Fterm' (B₁ := B₁) (B₂ := B₂)
    hinit hinit'
  simp only [weakFMEstimate_sub_mean F F' Finit Finit' Fterm Fterm' hinit hinit' hg hK b]
  rcases eq_or_ne b 0 with hb | hb
  · refine measureReal_le_one.trans ?_
    simp [hb]
  have hb' : 0 < |b| := abs_pos.2 hb
  have h := hoeffding_pi
    (Sum.elim (fun _ : Fin B₁ => F.pathLaw Finit Fterm) fun _ : Fin B₂ => F'.pathLaw Finit' Fterm')
    (fun i => (measurable_bufferPath F F' Fterm Fterm' (tmax := tmax) hg i).aemeasurable)
    (fun i => (bufferPath_spec F F' Finit Finit' Fterm Fterm' hinit hinit' hg hK i).1)
    (η := η / |b|) (by positivity)
  simp only [abs_mul b, ← div_le_iff₀' hb']
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, sub_zero, div_pow, sq_abs]
  congr 2
  rw [mul_assoc b, mul_pow b, mul_div_assoc', div_div]

/-- **(6) at `B₁ = B₂ = B`**, Algorithm 1's buffer: `2 exp(−4Bη²/(b t_max K)²)`. -/
theorem weakFMEstimate_hoeffding_two_mul {B : ℕ} (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0)
    (hg : Measurable g)
    (hK : ∀ᵐ s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B B tmax), g s ∈ Set.Icc 0 K)
    (b : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    (bufferLaw F F' Finit Finit' Fterm Fterm' B B).real
        {ω | η ≤ |weakFMEstimate F F' Fterm Fterm' g tmax b ω
          - b * trainMass F F' Finit Finit' Fterm Fterm' B B tmax
            * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B B tmax)|}
      ≤ 2 * Real.exp (-4 * B * η ^ 2 / (b * tmax * K) ^ 2) := by
  refine (weakFMEstimate_hoeffding F F' Finit Finit' Fterm Fterm' hinit hinit' hg hK b hη).trans
    (le_of_eq ?_)
  congr 3
  push_cast; ring

/-- The sample size of (6): `(b t_max K)² log(2/δ) ≤ 2 (B₁ + B₂) η²` gives failure probability at
most `δ` (`B₁ + B₂ = 0` and `b t_max K = 0` included). -/
theorem weakFMEstimate_confidence (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0) (hg : Measurable g)
    (hK : ∀ᵐ s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax), g s ∈ Set.Icc 0 K)
    (b : ℝ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hsize : (b * tmax * K) ^ 2 * Real.log (2 / δ) ≤ 2 * (B₁ + B₂ : ℕ) * η ^ 2) :
    (bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂).real
        {ω | η ≤ |weakFMEstimate F F' Fterm Fterm' g tmax b ω
          - b * trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
            * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax)|} ≤ δ := by
  haveI := isProbabilityMeasure_bufferFamily F F' Finit Finit' Fterm Fterm' (B₁ := B₁) (B₂ := B₂)
    hinit hinit'
  simp only [weakFMEstimate_sub_mean F F' Finit Finit' Fterm Fterm' hinit hinit' hg hK b]
  have hcard : Fintype.card (Fin B₁ ⊕ Fin B₂) = B₁ + B₂ := by simp
  rcases eq_or_ne b 0 with hb | hb
  · simp only [hb, zero_mul, abs_zero, not_le.2 hη, Set.setOf_false, measureReal_empty]
    exact hδ.le
  rcases Nat.eq_zero_or_pos (B₁ + B₂) with h0 | hpos
  · simp only [hcard, h0, Nat.cast_zero, inv_zero, zero_mul, mul_zero, abs_zero, not_le.2 hη,
      Set.setOf_false, measureReal_empty]
    exact hδ.le
  have hb' : 0 < |b| := abs_pos.2 hb
  simp only [abs_mul b, ← div_le_iff₀' hb']
  refine hoeffding_pi_confidence
    (Sum.elim (fun _ : Fin B₁ => F.pathLaw Finit Fterm) fun _ : Fin B₂ => F'.pathLaw Finit' Fterm')
    (fun i => (measurable_bufferPath F F' Fterm Fterm' (tmax := tmax) hg i).aemeasurable)
    (fun i => (bufferPath_spec F F' Finit Finit' Fterm Fterm' hinit hinit' hg hK i).1)
    (hcard ▸ hpos) (by positivity) hδ ?_
  rw [hcard, sub_zero, div_pow, sq_abs, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc (tmax * K) ^ 2 * Real.log (2 / δ) * b ^ 2 = (b * tmax * K) ^ 2 * Real.log (2 / δ) := by ring
    _ ≤ _ := hsize

/-! ## (8) The whole estimate: sample sizes by the union bound -/

variable {κ : Measure S} [IsProbabilityMeasure κ] {f : S → ℝ} {a a' : ℝ} {m : ℕ}

omit [IsFiniteMeasure Finit] [IsFiniteMeasure Finit'] in
theorem measurable_weakFMEstimate (hg : Measurable g) (b : ℝ) :
    Measurable (weakFMEstimate F F' Fterm Fterm' g tmax b (B₁ := B₁) (B₂ := B₂)) := by
  unfold weakFMEstimate
  refine measurable_const.mul (Measurable.add ?_ ?_)
  · exact Finset.measurable_fun_sum _ fun i _ =>
      (F.measurable_algPath Fterm hg tmax).comp (measurable_pi_apply _)
  · exact Finset.measurable_fun_sum _ fun i _ =>
      (F'.measurable_algPath Fterm' hg tmax).comp (measurable_pi_apply _)

/-- **(8) The mean of Algorithm 1's loss estimate is Eq. (15)'s loss with `b` replaced by `b m`**,
`𝔼 L̂ = b m ∫ g dν_train − ∫ log f dκ`, whatever the dependence between the buffer and the
`κ` batch (`P` any coupling), for a non-empty batch. -/
theorem integral_klwfmEstimate (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0) (hg : Measurable g)
    (hK : ∀ᵐ s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax), g s ∈ Set.Icc 0 K)
    (hfm : Measurable f) (ha : 0 < a) (hf : ∀ᵐ x ∂κ, f x ∈ Set.Icc a a') (hm : 0 < m) (b : ℝ)
    (P : Measure ((Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) × (Fin m → S)))
    (hP₁ : P.map Prod.fst = bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂)
    (hP₂ : P.map Prod.snd = Measure.pi fun _ => κ) :
    ∫ p, klwfmEstimate F F' Fterm Fterm' g f tmax b p.1 p.2 ∂P
      = b * trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
          * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax)
        - ∫ s, Real.log (f s) ∂κ := by
  obtain ⟨hWi, hW, -⟩ := integral_weakFMEstimate F F' Finit Finit' Fterm Fterm' (B₁ := B₁)
    (B₂ := B₂) hinit hinit' hg hK b
  have hlm : Measurable fun s => Real.log (f s) := Real.measurable_log.comp hfm
  have hli : Integrable (fun s => Real.log (f s)) κ :=
    Integrable.of_mem_Icc _ _ hlm.aemeasurable (ae_log_mem_Icc ha hf)
  have hLi : ∀ j : Fin m, Integrable (fun x : Fin m → S => Real.log (f (x j)))
      (Measure.pi fun _ => κ) := fun j =>
    integrable_comp_eval (μ := fun _ : Fin m => κ) (f := fun s => Real.log (f s)) hli
  have hBi : Integrable (fun x : Fin m → S => (m : ℝ)⁻¹ * ∑ j, Real.log (f (x j)))
      (Measure.pi fun _ => κ) := (integrable_finsetSum _ fun j _ => hLi j).const_mul _
  have hB : ∫ x : Fin m → S, (m : ℝ)⁻¹ * ∑ j, Real.log (f (x j)) ∂(Measure.pi fun _ => κ)
      = ∫ s, Real.log (f s) ∂κ := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hLi j]
    simp only [fun j : Fin m => integral_comp_eval (μ := fun _ : Fin m => κ) (i := j)
      (f := fun s => Real.log (f s)) hlm.aestronglyMeasurable]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hm']
  rw [← hP₁] at hWi hW
  rw [← hP₂] at hBi hB
  have h1 : Integrable (fun p : (Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) × (Fin m → S) =>
      weakFMEstimate F F' Fterm Fterm' g tmax b p.1) P := hWi.comp_measurable measurable_fst
  have h2 : Integrable (fun p : (Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) × (Fin m → S) =>
      (m : ℝ)⁻¹ * ∑ j, Real.log (f (p.2 j))) P := hBi.comp_measurable measurable_snd
  unfold klwfmEstimate
  rw [integral_sub h1 h2]
  rw [integral_map measurable_fst.aemeasurable hWi.aestronglyMeasurable] at hW
  rw [integral_map measurable_snd.aemeasurable hBi.aestronglyMeasurable] at hB
  rw [hW, hB]

/-- **(8) Sample sizes for Algorithm 1's loss estimate**: with `B₁ + B₂` paths and a `κ` batch of
`m > 0`, `(b t_max K)² log(4/δ) ≤ 2 (B₁ + B₂) η²` and `log(a'/a)² log(4/δ) ≤ 2 m η²` give
`|L̂ − 𝔼 L̂| < 2η` with probability at least `1 − δ`, `𝔼 L̂` being the loss of Eq. (15) with `b`
replaced by `b m` (`integral_klwfmEstimate`). The buffer and the batch need not be independent. -/
theorem klwfmEstimate_confidence (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0) (hg : Measurable g)
    (hK : ∀ᵐ s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax), g s ∈ Set.Icc 0 K)
    (hfm : AEMeasurable f κ) (ha : 0 < a) (hf : ∀ᵐ x ∂κ, f x ∈ Set.Icc a a') (hm : 0 < m) (b : ℝ)
    (P : Measure ((Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) × (Fin m → S)))
    (hP₁ : P.map Prod.fst = bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂)
    (hP₂ : P.map Prod.snd = Measure.pi fun _ => κ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hB : (b * tmax * K) ^ 2 * Real.log (4 / δ) ≤ 2 * (B₁ + B₂ : ℕ) * η ^ 2)
    (hmη : Real.log (a' / a) ^ 2 * Real.log (4 / δ) ≤ 2 * m * η ^ 2) :
    1 - δ ≤ P.real {p | |klwfmEstimate F F' Fterm Fterm' g f tmax b p.1 p.2
      - (b * trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
          * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax)
        - ∫ s, Real.log (f s) ∂κ)| < 2 * η} := by
  have hPp : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h : P.map Prod.snd Set.univ = 1 := by rw [hP₂]; exact measure_univ
    rwa [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ] at h
  haveI := isProbabilityMeasure_bufferLaw F F' Finit Finit' Fterm Fterm' (B₁ := B₁) (B₂ := B₂)
    hinit hinit'
  have hl : 2 / (δ / 2) = 4 / δ := by field_simp; norm_num
  have h1 := weakFMEstimate_confidence F F' Finit Finit' Fterm Fterm' hinit hinit' hg hK b hη
    (half_pos hδ) (by rwa [hl])
  have ha' : 0 < a' := ha.trans_le (le_of_ae_mem_Icc hf)
  have h2 := hoeffding_pi_confidence (fun _ : Fin m => κ) (g := fun _ s => Real.log (f s))
    (fun _ => Real.measurable_log.comp_aemeasurable hfm) (fun _ => ae_log_mem_Icc ha hf)
    (by simpa using hm) hη (half_pos hδ)
    (by rwa [hl, Fintype.card_fin, ← Real.log_div ha'.ne' ha.ne'])
  simp only [Fintype.card_fin] at h2
  set A := {ω : Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool |
    η ≤ |weakFMEstimate F F' Fterm Fterm' g tmax b ω
      - b * trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
        * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax)|} with hA
  set C := {x : Fin m → S |
    η ≤ |(m : ℝ)⁻¹ * ∑ j, (Real.log (f (x j)) - ∫ s, Real.log (f s) ∂κ)|} with hC
  have h1' : P.real (Prod.fst ⁻¹' A) ≤ δ / 2 := by
    refine le_trans ?_ h1
    rw [← hP₁]
    haveI : IsFiniteMeasure (P.map Prod.fst) := by rw [hP₁]; infer_instance
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply measurable_fst.aemeasurable _)
  have h2' : P.real (Prod.snd ⁻¹' C) ≤ δ / 2 := by
    refine le_trans ?_ h2
    rw [← hP₂]
    haveI : IsFiniteMeasure (P.map Prod.snd) := by rw [hP₂]; infer_instance
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply measurable_snd.aemeasurable _)
  set E := {p : (Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) × (Fin m → S) |
    |klwfmEstimate F F' Fterm Fterm' g f tmax b p.1 p.2
      - (b * trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
          * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax)
        - ∫ s, Real.log (f s) ∂κ)| < 2 * η} with hE
  have hcover : (Set.univ : Set ((Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) × (Fin m → S)))
      ⊆ E ∪ (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' C) := by
    intro p _
    by_contra hp
    simp only [Set.mem_union, not_or, Set.mem_preimage, hA, hC, hE, Set.mem_setOf_eq, not_le,
      not_lt] at hp
    obtain ⟨h3, h4, h5⟩ := hp
    rw [inv_mul_sum_sub_const hm] at h5
    refine absurd h3 (not_le.2 ?_)
    rw [abs_lt] at h4 h5 ⊢
    unfold klwfmEstimate
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  have h := (measureReal_mono hcover (μ := P)).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h
  linarith [measureReal_union_le (μ := P) (Prod.fst ⁻¹' A) (Prod.snd ⁻¹' C)]

/-- **(8) as the roadmap writes it**, `B` paths in each buffer: `B ≥ (b t_max K)² log(4/δ)/(4η²)`
and `m ≥ log(a'/a)² log(4/δ)/(2η²)`, `m > 0`. -/
theorem klwfmEstimate_sample_sizes {B : ℕ} (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0)
    (hg : Measurable g)
    (hK : ∀ᵐ s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B B tmax), g s ∈ Set.Icc 0 K)
    (hfm : AEMeasurable f κ) (ha : 0 < a) (hf : ∀ᵐ x ∂κ, f x ∈ Set.Icc a a') (hm : 0 < m) (b : ℝ)
    (P : Measure ((Fin B ⊕ Fin B → ℕ → S × Bool) × (Fin m → S)))
    (hP₁ : P.map Prod.fst = bufferLaw F F' Finit Finit' Fterm Fterm' B B)
    (hP₂ : P.map Prod.snd = Measure.pi fun _ => κ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hB : (b * tmax * K) ^ 2 * Real.log (4 / δ) / (4 * η ^ 2) ≤ B)
    (hmη : Real.log (a' / a) ^ 2 * Real.log (4 / δ) / (2 * η ^ 2) ≤ m) :
    1 - δ ≤ P.real {p | |klwfmEstimate F F' Fterm Fterm' g f tmax b p.1 p.2
      - (b * trainMass F F' Finit Finit' Fterm Fterm' B B tmax
          * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B B tmax)
        - ∫ s, Real.log (f s) ∂κ)| < 2 * η} := by
  rw [div_le_iff₀ (by positivity)] at hB hmη
  exact klwfmEstimate_confidence F F' Finit Finit' Fterm Fterm' hinit hinit' hg hK hfm ha hf hm b
    P hP₁ hP₂ hη hδ (by push_cast; linarith) (by linarith)

/-- **(8) as the roadmap states it, centred at `𝔼 L̂`, for every batch size, `m = 0` included**
(an empty batch contributes `0`, which is its own mean): the sizes of `klwfmEstimate_confidence`
give `|L̂ − 𝔼 L̂| < 2η` with probability at least `1 − δ`. For `m > 0`, `𝔼 L̂` is the loss
(`integral_klwfmEstimate`); for `m = 0` it is not (`not_kappaBatchSizeAtLoss`). -/
theorem klwfmEstimate_confidence_mean (hinit : Finit ≠ 0) (hinit' : Finit' ≠ 0)
    (hg : Measurable g)
    (hK : ∀ᵐ s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax), g s ∈ Set.Icc 0 K)
    (hfm : Measurable f) (ha : 0 < a) (hf : ∀ᵐ x ∂κ, f x ∈ Set.Icc a a') (b : ℝ)
    (P : Measure ((Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) × (Fin m → S)))
    (hP₁ : P.map Prod.fst = bufferLaw F F' Finit Finit' Fterm Fterm' B₁ B₂)
    (hP₂ : P.map Prod.snd = Measure.pi fun _ => κ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hB : (b * tmax * K) ^ 2 * Real.log (4 / δ) ≤ 2 * (B₁ + B₂ : ℕ) * η ^ 2)
    (hmη : Real.log (a' / a) ^ 2 * Real.log (4 / δ) ≤ 2 * m * η ^ 2) :
    1 - δ ≤ P.real {p | |klwfmEstimate F F' Fterm Fterm' g f tmax b p.1 p.2
      - ∫ q, klwfmEstimate F F' Fterm Fterm' g f tmax b q.1 q.2 ∂P| < 2 * η} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  swap
  · rw [integral_klwfmEstimate F F' Finit Finit' Fterm Fterm' hinit hinit' hg hK hfm ha hf hm b
      P hP₁ hP₂]
    exact klwfmEstimate_confidence F F' Finit Finit' Fterm Fterm' hinit hinit' hg hK
      hfm.aemeasurable ha hf hm b P hP₁ hP₂ hη hδ hB hmη
  haveI := isProbabilityMeasure_bufferLaw F F' Finit Finit' Fterm Fterm' (B₁ := B₁) (B₂ := B₂)
    hinit hinit'
  haveI : IsProbabilityMeasure (P.map Prod.fst) := by rw [hP₁]; infer_instance
  haveI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map Prod.fst
  have hWm := measurable_weakFMEstimate F F' Fterm Fterm' (B₁ := B₁) (B₂ := B₂) (tmax := tmax) hg b
  have hW := (integral_weakFMEstimate F F' Finit Finit' Fterm Fterm' (B₁ := B₁) (B₂ := B₂)
    hinit hinit' hg hK b).2.1
  rw [← hP₁, integral_map measurable_fst.aemeasurable hWm.aestronglyMeasurable] at hW
  have hl : 2 / (δ / 2) = 4 / δ := by field_simp; norm_num
  have h1 := weakFMEstimate_confidence F F' Finit Finit' Fterm Fterm' hinit hinit' hg hK b hη
    (half_pos hδ) (by rwa [hl])
  simp only [klwfmEstimate, CharP.cast_eq_zero, inv_zero, zero_mul, sub_zero]
  rw [hW]
  set c := b * trainMass F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax
    * ∫ s, g s ∂(trainLaw F F' Finit Finit' Fterm Fterm' B₁ B₂ tmax)
  have h2 : P.real (Prod.fst ⁻¹' {ω : Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool |
      η ≤ |weakFMEstimate F F' Fterm Fterm' g tmax b ω - c|}) ≤ δ / 2 := by
    refine le_trans ?_ h1
    rw [← hP₁]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (Measure.le_map_apply measurable_fst.aemeasurable _)
  have hcover : (Set.univ : Set ((Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) × (Fin 0 → S)))
      ⊆ {p | |weakFMEstimate F F' Fterm Fterm' g tmax b p.1 - c| < 2 * η}
        ∪ Prod.fst ⁻¹' {ω | η ≤ |weakFMEstimate F F' Fterm Fterm' g tmax b ω - c|} := by
    intro p _
    rcases lt_or_ge |weakFMEstimate F F' Fterm Fterm' g tmax b p.1 - c| η with h | h
    · exact Or.inl (h.trans (by linarith))
    · exact Or.inr h
  have h := (measureReal_mono hcover (μ := P)).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h
  linarith

end WeakFM

end Estimate

/-! ## (9) From the estimated loss to the sampling error -/

section Control

variable (lam : Measure S) [SigmaFinite lam] (F F' : GenerativeFlow S) {Finit κ : Measure S}
  [IsProbabilityMeasure Finit] [IsProbabilityMeasure κ] (Finit' Fterm' : Measure S)
  [IsFiniteMeasure Finit']

/-- **(9) The estimated loss bounds the sampling error**: under the hypotheses of
`loss_controls_sampling` with `ν_train` the buffer's own law, `λ ≤ N ν_train` and `b ≥ 1 + N`, and
the sample sizes of (8), with probability at least `1 − δ` over the buffer and the batch,
`TV(s_τ ‖ κ) ≤ (1/√2) √(L̂ + 2η − H(κ)) + min(1, N (L̂ + 2η − H(κ)))`, `L̂` the computed loss.
The backward sampler `F'` is arbitrary (Algorithm 1's: `algorithm1_controls_sampling`). -/
theorem estimatedLoss_controls_sampling (hinit : Finit ≪ lam) (hout : F.outflow ≪ lam)
    (hin : InflowAC lam F) (hκ : κ ≪ lam) (hent : Integrable (fun s => Real.log (dens lam κ s)) κ)
    (hinit' : Finit' ≠ 0) {B₁ B₂ m tmax : ℕ} (N : ℝ≥0) {b : ℝ} (hb : 1 + (N : ℝ) ≤ b)
    (hN : lam ≤ (N : ℝ≥0∞) • trainLaw F F' Finit Finit' (kappaHat F.policy F.outflow Finit) Fterm'
      B₁ B₂ tmax) {K : ℝ}
    (hK : ∀ᵐ s ∂(trainLaw F F' Finit Finit' (kappaHat F.policy F.outflow Finit) Fterm' B₁ B₂ tmax),
      deltaFinitDensity lam F.policy F.outflow Finit s ≤ K) {a a' : ℝ} (ha : 0 < a)
    (hf : ∀ᵐ x ∂κ, ftermHatDensity lam F.policy F.outflow Finit x ∈ Set.Icc a a') (hm : 0 < m)
    (P : Measure ((Fin B₁ ⊕ Fin B₂ → ℕ → S × Bool) × (Fin m → S)))
    (hP₁ : P.map Prod.fst
      = bufferLaw F F' Finit Finit' (kappaHat F.policy F.outflow Finit) Fterm' B₁ B₂)
    (hP₂ : P.map Prod.snd = Measure.pi fun _ => κ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hB : (b * tmax * K) ^ 2 * Real.log (4 / δ) ≤ 2 * (B₁ + B₂ : ℕ) * η ^ 2)
    (hmη : Real.log (a' / a) ^ 2 * Real.log (4 / δ) ≤ 2 * m * η ^ 2) :
    1 - δ ≤ P.real {p |
      tvDist ((F.pathLaw Finit (kappaHat F.policy F.outflow Finit)).map sampledState) κ
        ≤ ENNReal.ofReal (1 / Real.sqrt 2
            * Real.sqrt (klwfmEstimate F F' (kappaHat F.policy F.outflow Finit) Fterm'
                (deltaFinitDensity lam F.policy F.outflow Finit)
                (ftermHatDensity lam F.policy F.outflow Finit) tmax b p.1 p.2
                + 2 * η - entropy lam κ)
          + min 1 (N * (klwfmEstimate F F' (kappaHat F.policy F.outflow Finit) Fterm'
                (deltaFinitDensity lam F.policy F.outflow Finit)
                (ftermHatDensity lam F.policy F.outflow Finit) tmax b p.1 p.2
                + 2 * η - entropy lam κ)))} := by
  set T := kappaHat F.policy F.outflow Finit with hT
  set g := deltaFinitDensity lam F.policy F.outflow Finit with hgdef
  set f := ftermHatDensity lam F.policy F.outflow Finit with hfdef
  have hinit0 : Finit ≠ 0 := IsProbabilityMeasure.ne_zero _
  have hgm : Measurable g := measurable_deltaFinitDensity lam F.policy F.outflow Finit
  have hfm : Measurable f := measurable_ftermHatDensity lam F.policy F.outflow Finit
  have hK' : ∀ᵐ s ∂(trainLaw F F' Finit Finit' T Fterm' B₁ B₂ tmax), g s ∈ Set.Icc 0 K :=
    hK.mono fun s hs => ⟨le_max_left _ _, hs⟩
  have hlam0 : lam ≠ 0 := fun h => by
    rw [h] at hκ
    exact IsProbabilityMeasure.ne_zero κ (Measure.absolutelyContinuous_zero_iff.1 hκ)
  have hocc0 : bufferOccupation F F' Finit Finit' T Fterm' B₁ B₂ tmax ≠ 0 := fun h => by
    rw [trainLaw, h, normalize, smul_zero, smul_zero] at hN
    exact hlam0 (le_antisymm hN (Measure.zero_le _))
  have hBpos : 0 < B₁ + B₂ := by
    by_contra h
    obtain ⟨h1, h2⟩ : B₁ = 0 ∧ B₂ = 0 := by omega
    subst h1 h2
    exact hocc0 (by simp [bufferOccupation])
  have htpos : 0 < tmax := by
    by_contra h
    obtain rfl : tmax = 0 := by omega
    exact hocc0 (by simp [bufferOccupation, GenerativeFlow.truncOccupation])
  have hmass := one_le_trainMass F F' Finit Finit' T Fterm' B₁ B₂ tmax hinit0 hinit' hBpos htpos
  have hb0 : 0 ≤ b := by linarith [N.coe_nonneg]
  have hbm : 1 + (N : ℝ) ≤ b * trainMass F F' Finit Finit' T Fterm' B₁ B₂ tmax :=
    hb.trans (le_mul_of_one_le_right hb0 hmass)
  haveI : IsFiniteMeasure (trainLaw F F' Finit Finit' T Fterm' B₁ B₂ tmax) := by
    unfold trainLaw; infer_instance
  have hfin : LossFinite lam (trainLaw F F' Finit Finit' T Fterm' B₁ B₂ tmax) F Finit κ :=
    ⟨hf.mono fun s hs => ha.trans_le hs.1,
      Integrable.of_mem_Icc _ _ (Real.measurable_log.comp hfm).aemeasurable (ae_log_mem_Icc ha hf),
      Integrable.of_mem_Icc 0 K hgm.aemeasurable hK'⟩
  have hctl := loss_controls_sampling lam F (trainLaw F F' Finit Finit' T Fterm' B₁ B₂ tmax) N
    (b * trainMass F F' Finit Finit' T Fterm' B₁ B₂ tmax) hinit hout hin hκ hent hN hbm
    (by rw [klwfmLoss_of_finite hfin]; exact EReal.coe_ne_top _)
  haveI : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h : P.map Prod.snd Set.univ = 1 := by rw [hP₂]; exact measure_univ
    rwa [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ] at h
  refine (klwfmEstimate_confidence F F' Finit Finit' T Fterm' hinit0 hinit' hgm hK'
    hfm.aemeasurable ha hf hm b P hP₁ hP₂ hη hδ hB hmη).trans (measureReal_mono fun p hp => ?_)
  rw [Set.mem_setOf_eq, abs_lt] at hp
  have hp' := hp.1
  have hle : klwfmLossReal lam (trainLaw F F' Finit Finit' T Fterm' B₁ B₂ tmax)
      (b * trainMass F F' Finit Finit' T Fterm' B₁ B₂ tmax) F Finit κ
      ≤ klwfmEstimate F F' T Fterm' g f tmax b p.1 p.2 + 2 * η := by
    unfold klwfmLossReal
    linarith
  refine hctl.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

end Control

/-! ## Algorithm 1's own samplers and weights -/

section AlgorithmOne

variable (lam : Measure S) [SigmaFinite lam] (F : GenerativeFlow S) {Finit : Measure S}
  [IsProbabilityMeasure Finit]

/-- `F_init + δF_init + F_in = κ̂ + F_out` (inline as `hV` in the proof of
`reverse_isFlowMatching_iff`, `EGF/Loss.lean:1180–1185`). -/
theorem finit_add_inferenceDefect_add_inflow (F : GenerativeFlow S) (Finit : Measure S)
    [IsProbabilityMeasure Finit] :
    Finit + inferenceDefect F.policy F.outflow Finit + F.outflow.bind F.policy
      = kappaHat F.policy F.outflow Finit + F.outflow := by
  have h := isFlowMatching_virtual F.policy F.outflow Finit (kappaHat F.policy F.outflow Finit)
  unfold IsFlowMatching virtualInit at h
  rw [virtualTerm_kappaHat, initialError_kappaHat] at h
  exact h

/-- **(5) applies to Algorithm 1's forward sampler**: from `F_init` towards `κ̂`, `𝔼(τ) < ∞` with no
flow-matching hypothesis. -/
theorem expectedTau_kappaHat_ne_top (F : GenerativeFlow S) (Finit : Measure S)
    [IsProbabilityMeasure Finit] :
    F.expectedTau Finit (kappaHat F.policy F.outflow Finit) ≠ ∞ := by
  rw [F.expectedTau_eq_occupation]
  exact F.occupation_normalize_ne_top (finit_add_inferenceDefect_add_inflow F Finit)

/-- **The forward weights are Algorithm 1's** (`main.tex:399`): almost surely, for every `n`,
`p_{n+1} = ∏_{k ≤ n} f_out/(f̂_term + f_out)(s_k)`, whose factor is `(1 + f̂_term/f_out)⁻¹` where
`f_out > 0` (`algForwardFactor_eq`). -/
theorem ae_algWeight_eq_forward (hinit : Finit ≪ lam) (hout : F.outflow ≪ lam)
    (hin : InflowAC lam F) :
    ∀ᵐ ω ∂(F.pathLaw Finit (kappaHat F.policy F.outflow Finit)), ∀ n,
      F.algWeight (kappaHat F.policy F.outflow Finit) n ω
        = ∏ k ∈ Finset.range n, dens lam F.outflow (ω k).1
            / (ftermHatDensity lam F.policy F.outflow Finit (ω k).1
              + dens lam F.outflow (ω k).1) := by
  have hocc := F.occupation_ac_of_matched Finit _ (finit_add_inferenceDefect_add_inflow F Finit)
  refine ae_all_iff.2 fun n => ?_
  have hc : ∀ᵐ s ∂(F.truncOccupation (kappaHat F.policy F.outflow Finit) (normalize Finit) n),
      F.cont (kappaHat F.policy F.outflow Finit) s = ENNReal.ofReal (dens lam F.outflow s
        / (ftermHatDensity lam F.policy F.outflow Finit s + dens lam F.outflow s)) :=
    ((Measure.absolutelyContinuous_of_le
    (F.truncOccupation_le_occupation (kappaHat F.policy F.outflow Finit) (normalize Finit) n)).trans
    hocc).ae_le (cont_kappaHat_ae_eq lam F hinit hout hin)
  have h := F.ae_algWeight_eq_prod (kappaHat F.policy F.outflow Finit) Finit
    (IsProbabilityMeasure.ne_zero _) (tmax := n)
    (h := fun s => dens lam F.outflow s
      / (ftermHatDensity lam F.policy F.outflow Finit s + dens lam F.outflow s))
    (hc.mono fun s hs => by
      rw [hs, ENNReal.toReal_ofReal]
      exact div_nonneg ENNReal.toReal_nonneg
        (add_nonneg (le_max_left _ _) ENNReal.toReal_nonneg))
  exact h.mono fun ω hω => hω n le_rfl

/-- `occ` from `μ` is absolutely continuous with respect to `occ` from `μ'` when `μ ≪ μ'`. -/
theorem GenerativeFlow.occ_ac_occ (F : GenerativeFlow S) (Fterm : Measure S) {μ μ' : Measure S}
    (h : μ ≪ μ') (n : ℕ) : F.occ Fterm μ n ≪ F.occ Fterm μ' n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have hm : Measurable fun x => F.cont Fterm x * F.policy x A :=
      (F.measurable_cont Fterm).mul (F.policy.measurable_coe hA)
    rw [F.occ_succ, F.step_apply Fterm _ hA, lintegral_eq_zero_iff hm] at h0 ⊢
    exact ih.ae_le h0

/-- **The backward weights are Algorithm 1's, corrected** (`main.tex:400`, C-38): for the reversed
flow `(B, F_in)`, `B` a backward policy, run from `κ` with `f̂_term > 0` `κ`-a.e., almost surely
`p_{n+1} = ∏_{k ≤ n} f_in/(f_init + δf_init + f_in)(s_k)`, whose factor is
`(1 + (f_init + δf_init)/f_in)⁻¹` where `f_in > 0` (`algBackwardFactorReversed_eq`). -/
theorem ae_algWeight_eq_backward (hinit : Finit ≪ lam) (hout : F.outflow ≪ lam)
    (hin : InflowAC lam F) {B : Kernel S S} [IsMarkovKernel B]
    (hB : IsBackwardPolicy F.policy F.outflow B) {κ : Measure S} [IsProbabilityMeasure κ]
    (hκ : κ ≪ lam) (hpos : ∀ᵐ s ∂κ, 0 < ftermHatDensity lam F.policy F.outflow Finit s) :
    ∀ᵐ ω ∂((F.reverse B).pathLaw κ (Finit + inferenceDefect F.policy F.outflow Finit)), ∀ n,
      (F.reverse B).algWeight (Finit + inferenceDefect F.policy F.outflow Finit) n ω
        = ∏ k ∈ Finset.range n, dens lam (inflow F.policy F.outflow) (ω k).1
            / (dens lam Finit (ω k).1 + deltaFinitDensity lam F.policy F.outflow Finit (ω k).1
              + dens lam (inflow F.policy F.outflow) (ω k).1) := by
  set T := Finit + inferenceDefect F.policy F.outflow Finit with hT
  set R := F.reverse B with hR
  have hκκ : κ ≪ kappaHat F.policy F.outflow Finit :=
    (ac_kappaHat_iff lam F hinit hout hin hκ).2 hpos
  have hn : normalize κ ≪ normalize (kappaHat F.policy F.outflow Finit) := by
    unfold normalize
    exact (Measure.smul_absolutelyContinuous.trans hκκ).trans
      (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)))
  have hocc : R.occupation T (normalize (kappaHat F.policy F.outflow Finit)) ≪ R.stopBase T :=
    R.occupation_ac_of_isFlowMatching _ T ((reverse_isFlowMatching_iff F hB).2 rfl)
  have hc0 := reverse_cont_ae_eq lam F (B := B) hinit hout hin
  refine ae_all_iff.2 fun n => ?_
  have hc : ∀ᵐ s ∂(R.truncOccupation T (normalize κ) n), (R.cont T s).toReal
      = dens lam (inflow F.policy F.outflow) s
        / (dens lam Finit s + deltaFinitDensity lam F.policy F.outflow Finit s
          + dens lam (inflow F.policy F.outflow) s) := by
    rw [R.ae_truncOccupation_iff]
    intro k _
    have hk := ((R.occ_ac_occ T hn k).trans (Measure.absolutelyContinuous_of_le
      (Measure.le_sum (R.occ T (normalize (kappaHat F.policy F.outflow Finit))) k))).trans hocc
    filter_upwards [hk.ae_le hc0] with s hs
    rw [hs, ENNReal.toReal_ofReal]
    exact div_nonneg ENNReal.toReal_nonneg (add_nonneg
      (add_nonneg ENNReal.toReal_nonneg (le_max_left _ _)) ENNReal.toReal_nonneg)
  have h := R.ae_algWeight_eq_prod T κ (IsProbabilityMeasure.ne_zero _) (tmax := n)
    (h := fun s => dens lam (inflow F.policy F.outflow) s
      / (dens lam Finit s + deltaFinitDensity lam F.policy F.outflow Finit s
        + dens lam (inflow F.policy F.outflow) s)) hc
  exact h.mono fun ω hω => hω n le_rfl

/-- **(9) for Algorithm 1's own buffer** (`main.tex:392`; v2 l.463, C-38): `B` forward paths of
`(F_init, π)` towards `κ̂` and `B` paths of the reversed flow `(π_←, F_in)` from `κ` towards
`F_init + δF_init`; `L̂` the computed loss. With probability at least `1 − δ`,
`TV(s_τ ‖ κ) ≤ (1/√2) √(L̂ + 2η − H(κ)) + min(1, N (L̂ + 2η − H(κ)))`. (The bound holds for any
Markov kernel `πb`; the paper's is a backward policy.) -/
theorem algorithm1_controls_sampling {κ : Measure S} [IsProbabilityMeasure κ]
    (πb : Kernel S S) [IsMarkovKernel πb]
    (hinit : Finit ≪ lam) (hout : F.outflow ≪ lam)
    (hin : InflowAC lam F) (hκ : κ ≪ lam) (hent : Integrable (fun s => Real.log (dens lam κ s)) κ)
    {B m tmax : ℕ} (N : ℝ≥0) {b : ℝ} (hb : 1 + (N : ℝ) ≤ b)
    (hN : lam ≤ (N : ℝ≥0∞) • trainLaw F (F.reverse πb) Finit κ (kappaHat F.policy F.outflow Finit)
      (Finit + inferenceDefect F.policy F.outflow Finit) B B tmax) {K : ℝ}
    (hK : ∀ᵐ s ∂(trainLaw F (F.reverse πb) Finit κ (kappaHat F.policy F.outflow Finit)
      (Finit + inferenceDefect F.policy F.outflow Finit) B B tmax),
      deltaFinitDensity lam F.policy F.outflow Finit s ≤ K) {a a' : ℝ} (ha : 0 < a)
    (hf : ∀ᵐ x ∂κ, ftermHatDensity lam F.policy F.outflow Finit x ∈ Set.Icc a a') (hm : 0 < m)
    (P : Measure ((Fin B ⊕ Fin B → ℕ → S × Bool) × (Fin m → S)))
    (hP₁ : P.map Prod.fst
      = bufferLaw F (F.reverse πb) Finit κ (kappaHat F.policy F.outflow Finit)
        (Finit + inferenceDefect F.policy F.outflow Finit) B B)
    (hP₂ : P.map Prod.snd = Measure.pi fun _ => κ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hB : (b * tmax * K) ^ 2 * Real.log (4 / δ) / (4 * η ^ 2) ≤ B)
    (hmη : Real.log (a' / a) ^ 2 * Real.log (4 / δ) / (2 * η ^ 2) ≤ m) :
    1 - δ ≤ P.real {p |
      tvDist ((F.pathLaw Finit (kappaHat F.policy F.outflow Finit)).map sampledState) κ
        ≤ ENNReal.ofReal (1 / Real.sqrt 2
            * Real.sqrt (klwfmEstimate F (F.reverse πb) (kappaHat F.policy F.outflow Finit)
                (Finit + inferenceDefect F.policy F.outflow Finit)
                (deltaFinitDensity lam F.policy F.outflow Finit)
                (ftermHatDensity lam F.policy F.outflow Finit) tmax b p.1 p.2
                + 2 * η - entropy lam κ)
          + min 1 (N * (klwfmEstimate F (F.reverse πb) (kappaHat F.policy F.outflow Finit)
                (Finit + inferenceDefect F.policy F.outflow Finit)
                (deltaFinitDensity lam F.policy F.outflow Finit)
                (ftermHatDensity lam F.policy F.outflow Finit) tmax b p.1 p.2
                + 2 * η - entropy lam κ)))} := by
  rw [div_le_iff₀ (by positivity)] at hB hmη
  exact estimatedLoss_controls_sampling lam F (F.reverse πb) κ
    (Finit + inferenceDefect F.policy F.outflow Finit) hinit hout hin hκ hent
    (IsProbabilityMeasure.ne_zero _) N hb hN hK ha hf hm P hP₁ hP₂ hη hδ
    (by push_cast; linarith) (by linarith)

end AlgorithmOne

/-! ## The hypotheses hold together: a flow on `Bool` with `δf_init ≠ 0` and `t_max = 2` -/

namespace EstimateBool

/-- The swap on `Bool` with `F_out = (1/9) δ_false`; `F_init = κ = δ_true`. -/
noncomputable abbrev flow : GenerativeFlow Bool := SwapM.flow (1 / 9)

/-- `κ̂`, the forward sampler's terminal. -/
noncomputable abbrev fwdTerm : Measure Bool :=
  kappaHat flow.policy flow.outflow (Measure.dirac true)

/-- `F_init + δF_init`, the reversed sampler's terminal. -/
noncomputable abbrev bwdTerm : Measure Bool :=
  Measure.dirac true + inferenceDefect flow.policy flow.outflow (Measure.dirac true)

/-- `δf_init = 1/9` at `false`: the penalty is not zero. -/
theorem deltaFinit_eq (b : Bool) :
    deltaFinitDensity Measure.count flow.policy flow.outflow (Measure.dirac true) b
      = if b then 0 else 1 / 9 := by
  cases b
  · rw [deltaFinitDensity, SwapM.defect_false]; norm_num
  · rw [deltaFinitDensity, SwapM.defect_true]; norm_num

theorem ftermHat_true : ftermHatDensity Measure.count flow.policy flow.outflow
    (Measure.dirac true) true = 10 / 9 := by
  rw [SwapM.ftermHat_true]; norm_num

theorem inflow_eq : inflow flow.policy flow.outflow = ((1 / 9 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true := by
  rw [Measure.ext_iff_singleton]
  intro b
  rw [SwapM.inflow_apply]
  cases b <;> simp

/-- The swap is a backward policy of the swap. -/
theorem isBackwardPolicy_swap : IsBackwardPolicy flow.policy flow.outflow flow.policy := by
  intro X Y hX hY
  have ho : flow.outflow = ((1 / 9 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false := rfl
  have hp : ∀ b, flow.policy b = Measure.dirac (!b) := fun b =>
    Kernel.deterministic_apply (measurable_of_countable _) b
  rw [inflow_eq, ho, Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure,
    lintegral_smul_measure, ← lintegral_indicator hY, ← lintegral_indicator hX, lintegral_dirac,
    lintegral_dirac]
  congr 1
  by_cases h1 : true ∈ Y <;> by_cases h2 : false ∈ X <;> simp [Set.indicator, h1, h2, hp]

/-- What holds a.e. holds at an atom. -/
theorem of_ae_of_ne_zero {μ : Measure Bool} {p : Bool → Prop} {b : Bool} (hb : μ {b} ≠ 0)
    (h : ∀ᵐ x ∂μ, p x) : p b := by
  by_contra hp
  exact hb (measure_mono_null (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hp)
    (ae_iff.1 h))

/-- The forward sampler stops at once: `cont(true) = 0`. -/
theorem cont_forward : flow.cont fwdTerm true = 0 := by
  have h := cont_kappaHat_ae_eq Measure.count flow (Finit := Measure.dirac true) (Swap.ac_count _)
    (Swap.ac_count _) (Swap.ac_count _)
  have hb : flow.stopBase fwdTerm {true} ≠ 0 := by
    have hk := (ac_kappaHat_iff Measure.count flow (Finit := Measure.dirac true)
      (κ := Measure.dirac true) (Swap.ac_count _) (Swap.ac_count _) (Swap.ac_count _)
      (Swap.ac_count _)).2 (by
        rw [ae_dirac_eq, eventually_pure, ftermHat_true]; norm_num)
    intro h0
    rw [GenerativeFlow.stopBase, Measure.add_apply, add_eq_zero] at h0
    simpa using hk h0.1
  rw [of_ae_of_ne_zero hb h]
  beta_reduce
  rw [dens_count_bool]
  simp [flow, SwapM.flow]

/-- **A weight that is not `1`**: the backward sampler moves on from `true` with probability
`1/10`, so `p_2 = 1/10` on the backward paths. -/
theorem cont_backward :
    (flow.reverse flow.policy).cont bwdTerm true = ENNReal.ofReal (1 / 10) := by
  have h := reverse_cont_ae_eq Measure.count flow (B := flow.policy) (Finit := Measure.dirac true)
    (Swap.ac_count _) (Swap.ac_count _) (Swap.ac_count _)
  have hb : (flow.reverse flow.policy).stopBase bwdTerm {true} ≠ 0 := by
    intro h0
    rw [GenerativeFlow.stopBase, Measure.add_apply, Measure.add_apply, add_eq_zero,
      add_eq_zero] at h0
    simpa using h0.1.1
  rw [of_ae_of_ne_zero hb h]
  beta_reduce
  rw [deltaFinit_eq, dens_count_bool, dens_count_bool, SwapM.inflow_apply]
  congr 1
  simp
  norm_num

theorem truncOccupation_two (G : GenerativeFlow Bool) (hG : G.policy = flow.policy)
    (T : Measure Bool) : G.truncOccupation T (normalize (Measure.dirac true)) 2
      = Measure.dirac true + G.cont T true • Measure.dirac false := by
  have hn : normalize (Measure.dirac true) = Measure.dirac true := by
    rw [normalize, measure_univ, inv_one, one_smul]
  rw [hn, GenerativeFlow.truncOccupation, Finset.sum_range_succ, Finset.sum_range_one,
    G.occ_zero, G.occ_succ, G.occ_zero]
  congr 1
  ext s hs
  rw [G.step_apply T _ hs, lintegral_dirac, hG, Measure.smul_apply, smul_eq_mul]
  congr 2

/-- The buffer's occupation at `t_max = 2`: `δ_true + (1/20) δ_false`. -/
theorem bufferOccupation_eq {B : ℕ} (hB : 0 < B) :
    bufferOccupation flow (flow.reverse flow.policy) (Measure.dirac true) (Measure.dirac true)
        fwdTerm bwdTerm B B 2
      = Measure.dirac true + ENNReal.ofReal (1 / 20) • Measure.dirac false := by
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [bufferOccupation, truncOccupation_two flow rfl,
    truncOccupation_two (flow.reverse flow.policy) rfl, cont_forward,
    cont_backward, Measure.ext_iff_singleton]
  intro b
  have hN : ((B + B : ℕ) : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by exact_mod_cast (by omega))
  simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul, zero_mul, add_zero]
  cases b
  · simp only [Measure.dirac_apply, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply,
      mul_one, reduceCtorEq, not_false_eq_true, Set.indicator_of_notMem, mul_zero, zero_add]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast; field_simp; norm_num
  · simp only [Measure.dirac_apply, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply,
      mul_one, reduceCtorEq, not_false_eq_true, Set.indicator_of_notMem, mul_zero, add_zero]
    rw [← Nat.cast_add]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega)) (ENNReal.natCast_ne_top _)

/-- `λ ≤ 21 ν_train` at `t_max = 2` (`ν_train = (20/21) δ_true + (1/21) δ_false`). -/
theorem count_le {B : ℕ} (hB : 0 < B) : (Measure.count : Measure Bool)
    ≤ ((21 : ℝ≥0) : ℝ≥0∞) • trainLaw flow (flow.reverse flow.policy) (Measure.dirac true)
      (Measure.dirac true) fwdTerm bwdTerm B B 2 := by
  have hu : (Measure.dirac true + ENNReal.ofReal (1 / 20) • Measure.dirac false : Measure Bool)
      Set.univ = ENNReal.ofReal (21 / 20) := by
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [trainLaw, bufferOccupation_eq hB, normalize, hu, Measure.le_iff]
  intro s hs
  rw [← Measure.tsum_indicator_apply_singleton _ s hs,
    ← Measure.tsum_indicator_apply_singleton _ s hs]
  refine ENNReal.tsum_le_tsum fun b => Set.indicator_le_indicator ?_
  have hi : (ENNReal.ofReal (21 / 20))⁻¹ = ENNReal.ofReal (20 / 21) := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have h21 : ((21 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 21 := by
    rw [ENNReal.ofReal]; norm_num
  rw [hi, h21, Measure.count_singleton]
  simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  cases b
  · simp only [Measure.dirac_apply, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply,
      mul_one, reduceCtorEq, not_false_eq_true, Set.indicator_of_notMem, zero_add]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · simp only [Measure.dirac_apply, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply,
      mul_one, reduceCtorEq, not_false_eq_true, Set.indicator_of_notMem, mul_zero, add_zero]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- `log 8 ≤ 7` and `log 2 ≤ 1`. -/
theorem log_bounds : Real.log (4 / (1 / 2)) ≤ 7 ∧ 0 ≤ Real.log (4 / (1 / 2)) ∧
    Real.log (2 / 1) ^ 2 ≤ 1 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / (1 / 2) by norm_num)
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 1 by norm_num)
  have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 / 1 by norm_num)
  refine ⟨by linarith, Real.log_nonneg (by norm_num), ?_⟩
  nlinarith

/-- The loss at `b = 22`: `b m ∫ δf_init dν_train − ∫ log f̂_term dκ = 11/90 − log(10/9) ≤ 1/45`. -/
theorem loss_le {B : ℕ} (hB : 0 < B) :
    22 * trainMass flow (flow.reverse flow.policy) (Measure.dirac true) (Measure.dirac true)
          fwdTerm bwdTerm B B 2
        * ∫ s, deltaFinitDensity Measure.count flow.policy flow.outflow (Measure.dirac true) s
            ∂(trainLaw flow (flow.reverse flow.policy) (Measure.dirac true) (Measure.dirac true)
              fwdTerm bwdTerm B B 2)
      - ∫ s, Real.log (ftermHatDensity Measure.count flow.policy flow.outflow
          (Measure.dirac true) s) ∂(Measure.dirac true) ≤ 1 / 45 := by
  haveI : IsFiniteMeasure (Measure.dirac true + ENNReal.ofReal (1 / 20) • Measure.dirac false :
      Measure Bool) := by rw [← bufferOccupation_eq hB]; infer_instance
  rw [mul_assoc, trainMass, trainLaw, real_univ_mul_integral_normalize, bufferOccupation_eq hB,
    integral_bool, integral_dirac, ftermHat_true, deltaFinit_eq, deltaFinit_eq]
  have hl := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
  have h1 : ((Measure.dirac true + ENNReal.ofReal (1 / 20) • Measure.dirac false : Measure Bool)
      {false}).toReal = 1 / 20 := by
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul, Measure.dirac_apply,
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply,
      mul_one, reduceCtorEq, not_false_eq_true, Set.indicator_of_notMem, zero_add]
    exact ENNReal.toReal_ofReal (by norm_num)
  rw [h1]
  norm_num at hl ⊢
  linarith

/-- The computed bound of (9) at this instance, `η = 1/400`, `N = 21`, `b = 22`, `t_max = 2`. -/
noncomputable def bound {B m : ℕ} (p : (Fin B ⊕ Fin B → ℕ → Bool × Bool) × (Fin m → Bool)) :
    ℝ≥0∞ :=
  ENNReal.ofReal (1 / Real.sqrt 2
      * Real.sqrt (klwfmEstimate flow (flow.reverse flow.policy) fwdTerm bwdTerm
          (deltaFinitDensity Measure.count flow.policy flow.outflow (Measure.dirac true))
          (ftermHatDensity Measure.count flow.policy flow.outflow (Measure.dirac true)) 2 22 p.1 p.2
          + 2 * (1 / 400) - entropy Measure.count (Measure.dirac true))
    + min 1 ((21 : ℝ≥0) * (klwfmEstimate flow (flow.reverse flow.policy) fwdTerm bwdTerm
          (deltaFinitDensity Measure.count flow.policy flow.outflow (Measure.dirac true))
          (ftermHatDensity Measure.count flow.policy flow.outflow (Measure.dirac true)) 2 22 p.1 p.2
          + 2 * (1 / 400) - entropy Measure.count (Measure.dirac true))))

/-- **Every hypothesis of `algorithm1_controls_sampling` holds at once, and its bound is not
trivial**: on `Bool` with the counting measure `λ`, the swap with `F_out = (1/9) δ_false`,
`F_init = κ = δ_true`, the swap as backward policy, `t_max = 2`, `N = 21`, `b = 22`, `K = 1/9`,
`f̂_term ∈ [1, 2]` `κ`-a.e., `η = 1/400`, `δ = ½`, and any `B ≥ 7·10⁶`, `m ≥ 6·10⁵`. The penalty is
not zero, the backward weight `p_2` is `1/10` (without it `false`, hence `λ`, is not covered), and
the computed bound is `< 1` with probability at least `½`. The sample sizes are Hoeffding's and
large; the sampler of this flow is exact (it stops at `s_1 = true`), so the instance does not show
the bound sharp. -/
theorem algorithm1_controls_sampling_inhabited :
    ((Measure.dirac true : Measure Bool) ≪ Measure.count ∧ flow.outflow ≪ Measure.count ∧
      InflowAC Measure.count flow ∧
      Integrable (fun s => Real.log (dens Measure.count (Measure.dirac true) s))
        (Measure.dirac true) ∧
      IsBackwardPolicy flow.policy flow.outflow flow.policy) ∧
    deltaFinitDensity Measure.count flow.policy flow.outflow (Measure.dirac true) false = 1 / 9 ∧
    (flow.reverse flow.policy).cont bwdTerm true = ENNReal.ofReal (1 / 10) ∧
    1 + ((21 : ℝ≥0) : ℝ) ≤ 22 ∧
    (∀ᵐ x ∂(Measure.dirac true : Measure Bool), ftermHatDensity Measure.count flow.policy
      flow.outflow (Measure.dirac true) x ∈ Set.Icc 1 2) ∧
    ∀ B m : ℕ, 7000000 ≤ B → 600000 ≤ m →
      (Measure.count : Measure Bool) ≤ ((21 : ℝ≥0) : ℝ≥0∞) • trainLaw flow
        (flow.reverse flow.policy) (Measure.dirac true) (Measure.dirac true) fwdTerm bwdTerm B B 2 ∧
      (∀ᵐ s ∂(trainLaw flow (flow.reverse flow.policy) (Measure.dirac true) (Measure.dirac true)
        fwdTerm bwdTerm B B 2), deltaFinitDensity Measure.count flow.policy flow.outflow
          (Measure.dirac true) s ≤ 1 / 9) ∧
      (22 * ((2 : ℕ) : ℝ) * (1 / 9)) ^ 2 * Real.log (4 / (1 / 2)) / (4 * (1 / 400) ^ 2) ≤ B ∧
      Real.log (2 / 1) ^ 2 * Real.log (4 / (1 / 2)) / (2 * (1 / 400) ^ 2) ≤ m ∧
      ∃ P : Measure ((Fin B ⊕ Fin B → ℕ → Bool × Bool) × (Fin m → Bool)),
        IsProbabilityMeasure P ∧
        P.map Prod.fst = bufferLaw flow (flow.reverse flow.policy) (Measure.dirac true)
          (Measure.dirac true) fwdTerm bwdTerm B B ∧
        P.map Prod.snd = Measure.pi (fun _ => Measure.dirac true) ∧
        1 - 1 / 2 ≤ P.real {p | tvDist ((flow.pathLaw (Measure.dirac true) fwdTerm).map
          sampledState) (Measure.dirac true) ≤ bound p} ∧
        1 - 1 / 2 ≤ P.real {p | bound p < 1} := by
  have hf : ∀ᵐ x ∂(Measure.dirac true : Measure Bool), ftermHatDensity Measure.count flow.policy
      flow.outflow (Measure.dirac true) x ∈ Set.Icc 1 2 := by
    rw [ae_dirac_eq, eventually_pure, ftermHat_true]; norm_num
  have hδ : ∀ s, deltaFinitDensity Measure.count flow.policy flow.outflow (Measure.dirac true) s
      ∈ Set.Icc 0 (1 / 9) := fun s => by rw [deltaFinit_eq]; cases s <;> norm_num
  refine ⟨⟨Swap.ac_count _, Swap.ac_count _, Swap.ac_count _, Integrable.of_finite,
    isBackwardPolicy_swap⟩, by rw [deltaFinit_eq]; simp, cont_backward, by norm_num, hf, ?_⟩
  intro B m hB hm
  have hB0 : 0 < B := by omega
  have hm0 : 0 < m := by omega
  have hBr : (7000000 : ℝ) ≤ B := by exact_mod_cast hB
  have hmr : (600000 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h7, h0, h2⟩ := log_bounds
  have hs1 : (22 * ((2 : ℕ) : ℝ) * (1 / 9)) ^ 2 * Real.log (4 / (1 / 2)) / (4 * (1 / 400) ^ 2)
      ≤ B := by
    refine le_trans ?_ hBr
    rw [div_le_iff₀ (by norm_num)]
    push_cast; nlinarith
  have hs2 : Real.log (2 / 1) ^ 2 * Real.log (4 / (1 / 2)) / (2 * (1 / 400) ^ 2) ≤ m := by
    refine le_trans ?_ hmr
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [mul_le_mul h2 h7 h0 zero_le_one]
  haveI := isProbabilityMeasure_bufferLaw flow (flow.reverse flow.policy) (Measure.dirac true)
    (Measure.dirac true) fwdTerm bwdTerm (B₁ := B) (B₂ := B)
    (IsProbabilityMeasure.ne_zero _) (IsProbabilityMeasure.ne_zero _)
  have hK := ae_of_all (trainLaw flow (flow.reverse flow.policy) (Measure.dirac true)
    (Measure.dirac true) fwdTerm bwdTerm B B 2) fun s => (hδ s).2
  refine ⟨count_le hB0, hK, hs1, hs2,
    (bufferLaw flow (flow.reverse flow.policy) (Measure.dirac true) (Measure.dirac true)
      fwdTerm bwdTerm B B).prod (Measure.pi fun _ : Fin m => Measure.dirac true),
    inferInstance, Measure.fst_prod, Measure.snd_prod, ?_, ?_⟩
  · exact algorithm1_controls_sampling Measure.count flow flow.policy (Swap.ac_count _)
      (Swap.ac_count _) (Swap.ac_count _) (Swap.ac_count _) Integrable.of_finite 21 (b := 22)
      (by norm_num) (count_le hB0) (K := 1 / 9) hK (a := 1) (a' := 2)
      one_pos hf hm0 _ Measure.fst_prod Measure.snd_prod (by norm_num) (by norm_num) hs1 hs2
  · refine (klwfmEstimate_sample_sizes flow (flow.reverse flow.policy) (Measure.dirac true)
      (Measure.dirac true) fwdTerm bwdTerm (tmax := 2) (K := 1 / 9)
      (g := deltaFinitDensity Measure.count flow.policy flow.outflow (Measure.dirac true))
      (f := ftermHatDensity Measure.count flow.policy flow.outflow (Measure.dirac true))
      (a := 1) (a' := 2)
      (IsProbabilityMeasure.ne_zero _) (IsProbabilityMeasure.ne_zero _) (measurable_of_countable _)
      (ae_of_all _ hδ) (measurable_of_countable _).aemeasurable one_pos hf hm0 22 _
      Measure.fst_prod Measure.snd_prod (by norm_num) (by norm_num) hs1 hs2).trans
      (measureReal_mono fun p hp => ?_)
    rw [Set.mem_setOf_eq, abs_lt] at hp
    have hL := loss_le hB0
    have hp2 := hp.2
    rw [Set.mem_setOf_eq, bound, SwapM.entropy_eq, sub_zero]
    set x := klwfmEstimate flow (flow.reverse flow.policy) fwdTerm bwdTerm
      (deltaFinitDensity Measure.count flow.policy flow.outflow (Measure.dirac true))
      (ftermHatDensity Measure.count flow.policy flow.outflow (Measure.dirac true)) 2 22 p.1 p.2
      + 2 * (1 / 400) with hx
    have hx1 : x ≤ 0.0324 := by
      norm_num at hp2 hL hx ⊢
      linarith
    have hsq : Real.sqrt x ≤ 0.18 := Real.sqrt_le_iff.2 ⟨by norm_num, hx1.trans (by norm_num)⟩
    have h12 : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact Real.one_le_sqrt.2 (by norm_num)
    have hm1 : 1 / Real.sqrt 2 * Real.sqrt x ≤ 0.18 :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) h12).trans hsq
    have hm2 : min 1 (((21 : ℝ≥0) : ℝ) * x) ≤ 21 * 0.0324 := by
      refine (min_le_right _ _).trans ?_
      push_cast; linarith
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)

end EstimateBool

/-! ## The planned (5) needs `𝔼(τ) < ∞`; the centre at the loss needs `m > 0` -/

/-- The planned (5) in real integrals without `𝔼(τ) < ∞`. -/
def TruncationBiasPlanned (F : GenerativeFlow S) (Finit Fterm : Measure S) (g : S → ℝ) (K : ℝ)
    (tmax : ℕ) : Prop :=
  0 ≤ ∫ s, g s ∂(F.occupation Fterm (normalize Finit))
      - ∑ n ∈ Finset.range tmax, ∫ s, g s ∂(F.occ Fterm (normalize Finit) n) ∧
  ∫ s, g s ∂(F.occupation Fterm (normalize Finit))
      - ∑ n ∈ Finset.range tmax, ∫ s, g s ∂(F.occ Fterm (normalize Finit) n)
    ≤ K * (∑' n, F.tailProb Finit Fterm (n + tmax)).toReal

namespace EstimateUnit

/-- The flow on a point that never stops: `F_out = δ`, `F_term = 0`. -/
noncomputable def flow : GenerativeFlow Unit where
  policy := Kernel.id
  outflow := Measure.dirac ()
  isMarkovKernel_policy := inferInstance
  isFiniteMeasure_outflow := inferInstance

theorem cont_eq (x : Unit) : flow.cont 0 x = 1 := by
  have h := flow.cont_ae_eq 0
  have hs : flow.stopBase 0 = Measure.dirac () := by simp [GenerativeFlow.stopBase, flow]
  have h2 := Measure.rnDeriv_self (Measure.dirac ())
  rw [hs] at h
  have h3 := h.trans h2
  rw [EventuallyEq, ae_dirac_eq, eventually_pure] at h3
  exact h3

theorem occ_eq (n : ℕ) : flow.occ 0 (Measure.dirac ()) n = Measure.dirac () := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc : flow.cont 0 = 1 := funext fun x => cont_eq x
    rw [GenerativeFlow.occ_succ, ih, GenerativeFlow.step, hc, withDensity_one]
    rw [Measure.dirac_bind (Kernel.measurable _)]
    exact Kernel.id_apply _

/-- **`𝔼(τ) < ∞` is needed in (5)**: for the flow that never stops, `g = K = 1`, `t_max = 1`, the
occupation is infinite, `∫ g dQ` is not defined (`0` in Lean) and the planned lower bound fails.
`lintegral_occupation_eq_add_tail` is the form with no hypothesis. -/
theorem not_truncationBiasPlanned :
    ¬ TruncationBiasPlanned flow (Measure.dirac ()) 0 (fun _ => 1) 1 1 := by
  have hn : normalize (Measure.dirac ()) = Measure.dirac () := by
    rw [normalize, measure_univ, inv_one, one_smul]
  have htop : flow.occupation 0 (Measure.dirac ()) Set.univ = ∞ := by
    rw [flow.occupation_apply 0 _ MeasurableSet.univ]
    simp only [occ_eq, measure_univ]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  rintro ⟨h, -⟩
  rw [hn, integral_const, measureReal_def, htop, Finset.sum_range_one, occ_eq] at h
  simp at h
  norm_num at h

end EstimateUnit

/-- The batch size of (8) with the centre at the loss's own term `𝔼_κ log f` instead of the mean of
the batch, `m = 0` allowed. This is not the roadmap's (8), which is centred at `𝔼 L̂` and holds for
every `m` (`klwfmEstimate_confidence_mean`). -/
def KappaBatchSizeAtLoss (κ : Measure S) (f : S → ℝ) (a a' : ℝ) : Prop :=
  ∀ (m : ℕ) (η δ : ℝ), 0 < η → 0 < δ →
    Real.log (a' / a) ^ 2 * Real.log (4 / δ) / (2 * η ^ 2) ≤ m →
    (Measure.pi fun _ : Fin m => κ).real
      {x | η ≤ |(m : ℝ)⁻¹ * ∑ j, Real.log (f (x j)) - ∫ s, Real.log (f s) ∂κ|} ≤ δ / 2

/-- **`m > 0` is needed for the centre at the loss** `b m 𝔼_ν g − 𝔼_κ log f` (`klwfmEstimate_confidence`,
and (9)): for `f ≡ 2` (`a = a' = 2`) the batch size allows `m = 0`, whose empty mean `0` misses
`log 2`. -/
theorem not_kappaBatchSizeAtLoss :
    ¬ KappaBatchSizeAtLoss (Measure.dirac ()) (fun _ => 2) 2 2 := by
  intro h
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := h 0 (Real.log 2) 1 hl one_pos (by simp)
  have e : {x : Fin 0 → Unit | Real.log 2 ≤ |((0 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 0,
      Real.log ((fun _ => 2 : Unit → ℝ) (x j)) - ∫ s, Real.log ((fun _ => 2 : Unit → ℝ) s)
        ∂(Measure.dirac ())|} = Set.univ := by
    ext x
    simp [abs_of_pos hl]
  rw [e, probReal_univ] at h1
  norm_num at h1

end EGF
