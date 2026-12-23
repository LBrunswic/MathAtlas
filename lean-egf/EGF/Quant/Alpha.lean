import EGF.Quant.Families
import EGF.Alpha.Torus

/-!
# Quantitative universality for state-dependent weights: `660/(23a)` for `λ`-preserving weights `≥ a`, `e^{2B}·2640/23` for edge-symmetric logits in `[−B, B]`, near-uniform weights under a density bound

`theo:universality_true` — `main.tex:775` (statement `main.tex:775–776`, proof `main.tex:778–804`;
not marked: a quantitative form at three classes of policies, for the new iteration, DEC-303,
DEC-305; the label is marked in `EGF/Universality.lean`; see SCOPE)

> Let $(\Statespace,\lambda)$ be a measured Polish space and let $\ForwardPolicyStar$ be a Markov
> kernel acting on $\Statespace$. Assume that $\ForwardPolicyStar$ is ergodic on
> $(\Statespace,\lambda)$ with summable $L^2$-mixing coefficients, then for any probability
> distributions $\Finit,\Fterm \ll \lambda$ with density in $L^2(\lambda)$ and any
> $\varepsilon>0$, there exists $\foutstar\in L^2(\lambda)$ such that the generative flow
> $(\ForwardPolicyStar,\foutstar)$ from $\Finit$ to $\Fterm$ is such that
> $\delta\Finit(\Statespace)+\delta\Fterm(\Statespace)<\varepsilon$. (`main.tex:775–776`)

Notation: `λ` the reference probability (`volume` on `𝕋²`), `λ̂` the invariant probability of the
policy `π(x) = ∑ᵢ αᵢ(x) δ_{Φᵢx}`, `φ = dF_init/dλ − dF_term/dλ`, `‖φ‖ = ‖φ‖_{L²(λ)}`,
`F_term ≤ Mλ`, `log⁺ = max(0, log)`. In class 3, `δ = ∑ᵢ δᵢ` is the **sum** of the deviations
`|αᵢ − wᵢ| ≤ δᵢ`, not a bound on each, and `δ < 1 − ρ` is assumed (`δ < 23/2640` at the minimal
moves).

## What is proved (no `sorry`)

`HasQuantRateWith π λ r D K`: for all such `F_init`, `F_term`, `M` and all `ε > 0`, an outflow of
defect `≤ ε` and mass `≤ B = rM · K log⁺(D‖φ‖/ε)`; so `𝔼τ ≤ B + 1 + ε/2` and
`TV(s_τ, F_term) ≤ ε` (`IsQuantSampler`). `HasQuantRate` is `r = D = 1`. With an integer number of
steps, `B = rM⌈K log(D‖φ‖/ε)⌉₊` (`HasQuantRateWith.ceil`).

| class | gap, and where | `r` (on `M`) | `D` (on `‖φ‖`) | `K` | at `S^{±1}, T^{±1}` |
|---|---|---|---|---|---|
| (1) `λ`-preserving, `αᵢ ≥ c wᵢ` | `c(1 − ρ)` on `L²₀(λ)` | 1 | 1 | `1/(c(1 − ρ))` | `K = 660/(23a)`, `αᵢ ≥ a` |
| (2) conductances in `[a, A]` | `(a/A)(1 − ρ)` on `L²₀(λ̂)` | `A/a` | `√(A/a)` | `(A/a)/(1 − ρ)` | `r = e^{2B}`, `D = e^B`, `K = (2640/23)e^{2B}` |
| (3) `\|αᵢ − wᵢ\| ≤ δᵢ`, `δ = ∑ᵢδᵢ < 1 − ρ`, **and `dλ̂/dλ ≥ m > 0`** | decay `(ρ + δ)ⁿ` in `L²(λ)` | `1/m` | 1 | `1/(1 − ρ − δ)` | `K = 1/(23/2640 − δ)`, `δ < 23/2640` |

| | |
|---|---|
| `eLpNorm_densityDiff_le_sqrt_mul`, `le_smul_of_le_smul`, `HasQuantRate.of_dominated` | from `λ̂` to `λ`: `λ ≤ rλ̂` gives `‖φ̂‖_{L²(λ̂)} ≤ √r ‖φ‖_{L²(λ)}` and `F_term ≤ rM λ̂` |
| `IsEGFPolicy.hasQuantRate_of_isLambdaPreserving` (`…_pow`), `hasQuantRateWith_condKernel`, `IsEGFPolicy.hasQuantRateWith_softmax`, `IsEGFPolicy.nearConst_hasQuantRateWith` | (1)–(3), any space |
| `IsEGFPolicy.nearConst_hasQuantSampler`, `TorusNearUniform.hasQuantSampler`, `affineToroidalFamily_minimalMoves_quant_nearUniform` | (3) with **no** bound on `dλ̂/dλ`, for the targets `F_term ≤ M̂λ̂` |
| `affineToroidalFamily_alpha_hasQuantRate`, **`affineToroidalFamily_minimalMoves_quant`** | the torus family: every parameter whose head is in the class |
| `exists_nonconstant_…_worked` (three) | non-constant heads in each class, with numbers |

Worked at `F_init = λ`, `F_term ≤ 10λ`, `ε = 1/100`, non-constant weights: class 1 at `a = 1/8`,
`𝔼τ ≤ 13071 + 1/200`; class 2 at `e^{2B} = 2`, `27721 + 1/200`; class 3 at edge-symmetric
logits in `[−1/480, 1/480]`, `12624 + 1/200` (uniform weights: `6521 + 1/200`, `minimalMoves_worked`).

At the gap `1807/94400` in place of `23/2640` (`EGF.Quant.SharpConstants`), same heads and data:
`5941`, `12601`, `3807` (uniform weights: `2961`), each `+ 1/200`; class 3 grows to
`δ < 1807/94400`.

## Hypothesis checklist

| paper | here |
|---|---|
| `π` ergodic with summable mixing | ⚠ strengthened: an EGF policy of `λ`-preserving moves in one of the three classes, with a norm gap of a constant-weight operator (proved on `𝕋²`) |
| `λ` | ⚠ strengthened: a probability |
| `F_init, F_term ≪ λ`, densities in `L²(λ)` | `F_init ≪ λ` and `φ ∈ L²(λ)` only; ⚠ added: `F_term ≤ Mλ` |
| `f_out ∈ L²(λ)` | ⚠ changed: some finite `F_out ≪ λ`, no `L²` density claimed, nor membership in the model |
| defect `< ε` | `≤ ε`, for every `ε > 0` |
| class 3 | ⚠ **added hypothesis**: `h ≥ m > 0` a.e., `λ̂ = hλ`; or `F_term ≤ M̂λ̂` instead of `F_term ≤ Mλ` |

## SCOPE (disclosed)

No `sorry`, no cited input, no corrections entry. `theo:universality_true` is not marked. The
numbers are upper bounds from certified contractions, not true lengths. Class 3 for targets
`F_term ≤ Mλ` and no lower bound on `h = dλ̂/dλ` is **open**: the gap bounds `‖h − 1‖₂` and gives
`h ∈ L^q` for some `q > 2`, and `1/h ∈ L^q` for `ρ² < m^q` if `αᵢ ≥ m wᵢ`, `m > 0`, `w ≥ 0`
(`EGF/Alpha/DensityTails.lean`), but no essential lower bound is proved. In
class 2 `K` and `r` each carry `e^{2B}`, hence `e^{4B}·2640/23` in front of `M`. Nothing says
a trained head lies in a class. Nothing is ported from GFNBounds; `hasQuantSampler_of_geometric`
and `IsQuantSampler.length_le` repeat arguments of `EGF/Quant/Families.lean` in a more general form.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-alpha` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

noncomputable section

/-! ## The rate relative to `λ` when the invariant measure is another one -/

section Rate

variable {S : Type*} [MeasurableSpace S]

/-- **Quantitative universality of `π` at rate `K`, with a mass factor `r` and a norm factor `D`.**
For all probabilities `F_init ≪ λ`, `F_term ≤ Mλ` with `φ = dF_init/dλ − dF_term/dλ ∈ L²(λ)` and all
`ε > 0`, some outflow is ε-flow-matching with length budget
`B = r M · K log(D ‖φ‖_{L²(λ)}/ε)` (`0` if `D ‖φ‖ ≤ ε`), so `𝔼τ ≤ B + 1 + ε/2` (`IsQuantSampler`).
`M` and `‖φ‖` refer to `λ`, never to the invariant measure of `π`. At `r = D = 1` this is
`HasQuantRate π λ K` (`hasQuantRateWith_one`). -/
def HasQuantRateWith (π : Kernel S S) (lam : Measure S) (r D K : ℝ) : Prop :=
  ∀ (Finit Fterm : Measure S) [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] (M : ℝ≥0),
    Finit ≪ lam → Fterm ≤ (M : ℝ≥0∞) • lam → MemLp (densityDiff lam Finit Fterm) 2 lam →
    ∀ ε : ℝ, 0 < ε → HasQuantSampler π lam Finit Fterm (ENNReal.ofReal ε)
      (ENNReal.ofReal (r * M) * ENNReal.ofReal
        (K * Real.log (D * (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal / ε)))

/-- `HasQuantRate` is the case `r = D = 1`. -/
theorem hasQuantRateWith_one {π : Kernel S S} {lam : Measure S} {K : ℝ} :
    HasQuantRateWith π lam 1 1 K ↔ HasQuantRate π lam K := by
  simp only [HasQuantRateWith, HasQuantRate, one_mul, ENNReal.ofReal_coe_nnreal]

/-- **The planned form, with an integer number of steps**: length budget
`r M ⌈K log(D ‖φ‖₂/ε)⌉`, so `𝔼τ ≤ r M ⌈K log(D ‖φ‖₂/ε)⌉ + 1 + ε/2`; the ceiling is the
natural-number one, `0` on negative reals. -/
theorem HasQuantRateWith.ceil {π : Kernel S S} {lam : Measure S} {r D K : ℝ}
    (h : HasQuantRateWith π lam r D K) (Finit Fterm : Measure S) [IsProbabilityMeasure Finit]
    [IsProbabilityMeasure Fterm] {M : ℝ≥0} (hinit : Finit ≪ lam)
    (hM : Fterm ≤ (M : ℝ≥0∞) • lam) (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) {ε : ℝ}
    (hε : 0 < ε) :
    HasQuantSampler π lam Finit Fterm (ENNReal.ofReal ε)
      (ENNReal.ofReal (r * M) * (⌈K * Real.log
        (D * (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal / ε)⌉₊ : ℝ≥0∞)) := by
  refine (h Finit Fterm M hinit hM hL2 ε hε).mono ?_
  gcongr
  exact ENNReal.ofReal_le_natCast.2 (Nat.le_ceil _)

/-- The certificate for a reference measure `λ̂ ≪ λ` is one for `λ` (only `F_out ≪ λ̂` mentions it). -/
theorem IsQuantSampler.of_ac {F : GenerativeFlow S} {lam lamHat Finit Fterm : Measure S}
    {ε B : ℝ≥0∞} (h : IsQuantSampler F lamHat Finit Fterm ε B) (hac : lamHat ≪ lam) :
    IsQuantSampler F lam Finit Fterm ε B :=
  ⟨h.1.trans hac, h.2⟩

/-- `κ λ ≤ λ̂`, `κ > 0`, gives `λ ≤ κ⁻¹ λ̂`. -/
theorem le_ofReal_inv_smul {lam lamHat : Measure S} {κ : ℝ} (hκ : 0 < κ)
    (h : ENNReal.ofReal κ • lam ≤ lamHat) : lam ≤ ENNReal.ofReal κ⁻¹ • lamHat := by
  refine Measure.le_iff'.2 fun s => ?_
  have hs := h s
  rw [Measure.smul_apply, smul_eq_mul] at hs ⊢
  calc lam s = ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ * lam s) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hκ).le, inv_mul_cancel₀ hκ.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

/-- **Change of the reference measure in the target bound**: `F_term ≤ Mλ` and `λ ≤ r λ̂` give
`F_term ≤ (rM) λ̂`. -/
theorem le_smul_of_le_smul {lam lamHat Fterm : Measure S} {r : ℝ} {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • lam) (hr : lam ≤ ENNReal.ofReal r • lamHat) :
    Fterm ≤ ((r * M).toNNReal : ℝ≥0∞) • lamHat := by
  refine Measure.le_iff'.2 fun s => ?_
  have h1 := hM s
  have h2 := hr s
  rw [Measure.smul_apply, smul_eq_mul] at h1 h2 ⊢
  calc Fterm s ≤ M * lam s := h1
    _ ≤ M * (ENNReal.ofReal r * lamHat s) := by gcongr
    _ = _ := by
        rw [← mul_assoc]
        congr 1
        change _ = ENNReal.ofReal (r * M)
        rw [mul_comm r, ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Change of the reference measure in the norm**: if `λ ≤ r λ̂` then
`‖d(F_init − F_term)/dλ̂‖_{L²(λ̂)} ≤ √r ‖d(F_init − F_term)/dλ‖_{L²(λ)}`. -/
theorem eLpNorm_densityDiff_le_sqrt_mul {lam lamHat Finit Fterm : Measure S} [IsFiniteMeasure lam]
    [IsFiniteMeasure lamHat] [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] {r : ℝ}
    (hr : lam ≤ ENNReal.ofReal r • lamHat) (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam) :
    eLpNorm (densityDiff lamHat Finit Fterm) 2 lamHat
      ≤ ENNReal.ofReal (Real.sqrt r) * eLpNorm (densityDiff lam Finit Fterm) 2 lam := by
  have hac : lam ≪ lamHat := Measure.absolutelyContinuous_of_le_smul hr
  have hum : Measurable (lam.rnDeriv lamHat) := Measure.measurable_rnDeriv _ _
  have hu : lam.rnDeriv lamHat ≤ᵐ[lamHat] fun _ => ENNReal.ofReal r := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hum fun s hs _ => ?_
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    simpa using hr s
  have hφm : Measurable (densityDiff lam Finit Fterm) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
      (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have h2 : eLpNorm (densityDiff lamHat Finit Fterm) 2 lamHat ^ 2
      ≤ ENNReal.ofReal r * eLpNorm (densityDiff lam Finit Fterm) 2 lam ^ 2 := by
    rw [eLpNorm_two_sq_eq_lintegral, eLpNorm_two_sq_eq_lintegral,
      ← lintegral_rnDeriv_mul hac (hφm.pow_const 2).ennreal_ofReal.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := lamHat) hinit,
      Measure.rnDeriv_mul_rnDeriv (κ := lamHat) hterm, hu, Measure.rnDeriv_lt_top lam lamHat]
      with x h0 h1 hx ht
    have e : densityDiff lamHat Finit Fterm x
        = densityDiff lam Finit Fterm x * (lam.rnDeriv lamHat x).toReal := by
      simp only [densityDiff, ← h0, ← h1, Pi.mul_apply, ENNReal.toReal_mul]
      ring
    calc ENNReal.ofReal (densityDiff lamHat Finit Fterm x ^ 2)
        = lam.rnDeriv lamHat x * (lam.rnDeriv lamHat x
            * ENNReal.ofReal (densityDiff lam Finit Fterm x ^ 2)) := by
          rw [e, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal ht.ne]
          ring
      _ ≤ _ := by gcongr
  have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_half, sq_rpow_half,
    ofReal_rpow_half] at h3

/-- **From a rate relative to the invariant probability `λ̂` to one relative to `λ`**: `λ̂ ≪ λ` and
`λ ≤ r λ̂` turn the rate `K` of `(π, λ̂)` into the same `K` with mass factor `r` and norm factor
`√r`. -/
theorem HasQuantRate.of_dominated {π : Kernel S S} {lam lamHat : Measure S} [IsProbabilityMeasure lam]
    [IsProbabilityMeasure lamHat] {K : ℝ} (h : HasQuantRate π lamHat K) (hK : 0 ≤ K)
    (hac : lamHat ≪ lam) {r : ℝ} (hr : lam ≤ ENNReal.ofReal r • lamHat) :
    HasQuantRateWith π lam r (Real.sqrt r) K := by
  intro Finit Fterm _ _ M hinit hM hL2 ε hε
  have hterm : Fterm ≪ lam := Measure.absolutelyContinuous_of_le_smul hM
  have hN := eLpNorm_densityDiff_le_sqrt_mul hr hinit hterm
  have htop : ENNReal.ofReal (Real.sqrt r) * eLpNorm (densityDiff lam Finit Fterm) 2 lam ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL2.2.ne
  have hφm : Measurable (densityDiff lamHat Finit Fterm) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
      (Measure.measurable_rnDeriv _ _).ennreal_toReal
  obtain ⟨F, hF, hQ⟩ := h Finit Fterm _
    (hinit.trans (Measure.absolutelyContinuous_of_le_smul hr)) (le_smul_of_le_smul hM hr)
    ⟨hφm.aestronglyMeasurable, hN.trans_lt htop.lt_top⟩ ε hε
  refine ⟨F, hF, (hQ.of_ac hac).mono ?_⟩
  change ENNReal.ofReal (r * M) * _ ≤ _
  gcongr ENNReal.ofReal (r * M) * ?_
  have hN' := ENNReal.toReal_mono htop hN
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg r)] at hN'
  rcases (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm (densityDiff lamHat Finit Fterm) 2 lamHat).toReal).eq_or_lt
    with h0 | h0
  · rw [← h0, zero_div, Real.log_zero, mul_zero, ENNReal.ofReal_zero]; exact zero_le
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos h0 hε) (div_le_div_of_nonneg_right hN' hε.le)) hK)

/-- **A geometric bound on the total variation gives the sampler** (the second half of
`hasQuantRate_of_powContraction`, for one pair `F_init`, `F_term`): if
`‖F_init πᵐ − F_term πᵐ‖_TV ≤ cᵐ a`, `0 ≤ c < 1`, and `F_term ≤ Mλ̂`, `F_init ≪ λ̂` for an invariant
probability `λ̂`, then the length budget is `M log(a/ε)/(1 − c)`. The number `a` need not be a
norm in `L²(λ̂)`. -/
theorem hasQuantSampler_of_geometric (π : Kernel S S) [IsMarkovKernel π] {lamHat : Measure S}
    [IsProbabilityMeasure lamHat] (hinv : lamHat.bind π = lamHat) {Finit Fterm : Measure S}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] (hinit : Finit ≪ lamHat) {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • lamHat) {c a : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (ha0 : 0 ≤ a)
    (hdec : ∀ m : ℕ, tvMass (pushIter π m Finit) (pushIter π m Fterm) ≤ ENNReal.ofReal (c ^ m * a))
    {ε : ℝ} (hε : 0 < ε) :
    HasQuantSampler π lamHat Finit Fterm (ENNReal.ofReal ε)
      (M * ENNReal.ofReal (1 / (1 - c) * Real.log (a / ε))) := by
  have h1c : 0 < 1 - c := by linarith
  set y := max 0 (Real.log (a / ε) / (1 - c)) with hy
  obtain ⟨F, hF, h1, h2, h3⟩ := exists_outflow_of_geometric (N₀ := 1) π hinv hinit hM hc0 ha0
    (fun m => by simpa only [one_mul] using hdec m) (le_max_left 0 (Real.log (a / ε) / (1 - c)))
  refine ⟨F, hF, isQuantSampler_of_errors_le F h1 (h2.le.trans ?_) (h3.trans ?_)⟩
  · gcongr M * ?_
    refine le_of_eq ?_
    rw [Nat.cast_one, one_mul, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le]
    congr 1; ring
  · refine ENNReal.ofReal_le_ofReal ?_
    rcases ha0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hε.le
    · have hle : Real.log (a / ε) ≤ (1 - c) * y := by
        have := le_max_right 0 (Real.log (a / ε) / (1 - c))
        rw [← hy, div_le_iff₀ h1c] at this; linarith
      calc Real.exp (-((1 - c) * y)) * a ≤ Real.exp (-Real.log (a / ε)) * a := by gcongr
        _ = ε := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- **Reading a certificate**: a length budget `B ≤ y` gives `𝔼τ ≤ y + 1 + ε/2`, and stopping at any
`t` with `y + 1 + ε/2 ≤ ε (t + 1)` costs at most `ε`: `P(τ > t) ≤ ε`, `TV(s_{τ∧t}, F_term) ≤ 2ε`. -/
theorem IsQuantSampler.length_le {F : GenerativeFlow S} {lam Finit Fterm : Measure S} {ε y : ℝ}
    {B : ℝ≥0∞} (h : IsQuantSampler F lam Finit Fterm (ENNReal.ofReal ε) B) (hε : 0 < ε) (hy : 0 ≤ y)
    (hB : B ≤ ENNReal.ofReal y) :
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm))
        ≤ ENNReal.ofReal (y + 1 + ε / 2) ∧
      ∀ t : ℕ, y + 1 + ε / 2 ≤ ε * (t + 1) →
        F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm) {ω | (t : ℕ∞) < stopTime ω}
            ≤ ENNReal.ofReal ε ∧
          tvDist ((F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)).map
            (truncatedSample t)) Fterm ≤ ENNReal.ofReal (2 * ε) := by
  obtain ⟨-, -, -, -, h5, -, h7⟩ := h.mono hB
  have e : ENNReal.ofReal y + 1 + ENNReal.ofReal ε / 2 = ENNReal.ofReal (y + 1 + ε / 2) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hy one_pos.le,
      ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (y := 2) two_pos, ENNReal.ofReal_ofNat]
  rw [e] at h5 h7
  refine ⟨h5, fun t ht => ?_⟩
  have hle : ENNReal.ofReal (y + 1 + ε / 2) / ((t : ℝ≥0∞) + 1) ≤ ENNReal.ofReal ε := by
    rw [show (t : ℝ≥0∞) + 1 = ENNReal.ofReal (t + 1) by
      rw [ENNReal.ofReal_add (by positivity) one_pos.le, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one], ← ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ht)
  refine ⟨(h7 t).1.trans hle, (h7 t).2.trans ?_⟩
  calc _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by gcongr
    _ = ENNReal.ofReal (2 * ε) := by rw [← ENNReal.ofReal_add hε.le hε.le, two_mul]

end Rate

/-! ## The three classes over any space -/

section Classes

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} [IsProbabilityMeasure lam] {p : ℕ}
  {Φ : Fin p → X ≃ᵐ X} {α : Fin p → X → ℝ} {π : Kernel X X}

/-- **(1) The `λ`-preserving class, from a contracting power**: `S_α = 1` a.e., `αᵢ ≥ c wᵢ`,
`0 < c ≤ 1`, and `‖P_w^{N₀}‖ ≤ θ < 1` on `L²₀(λ)` give the rate `N₀/(c^{N₀}(1 − θ))`. The invariant
measure is `λ`: no factor on `M` or `‖φ‖`. -/
theorem IsEGFPolicy.hasQuantRate_of_isLambdaPreserving_pow
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hpres : IsLambdaPreserving lam Φ α) {w : Fin p → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hc : ∀ i x, c * w i ≤ α i x) {N₀ : ℕ}
    (hN₀ : 0 < N₀) {θ : ℝ} (hθ1 : θ < 1) (hθ : PowContraction (markovOp₀ ℝ w hΦ) N₀ θ) :
    HasQuantRate π lam (N₀ / (c ^ N₀ * (1 - θ))) := by
  haveI := hπ.isMarkovKernel
  have hinv : lam.bind π = lam := hπ.invariant_of_isLambdaPreserving hΦ hpres
  have hpos : 0 < c ^ N₀ * (1 - θ) := mul_pos (pow_pos hc0 _) (by linarith)
  have h := hasQuantRate_of_powContraction π lam hinv hN₀ (by linarith)
    (hπ.powContraction_transferOp₀_of_powContraction hΦ hinv hw0 hw1 hc0.le hc1 hc hθ)
  rwa [sub_sub_cancel] at h

/-- **(1) The `λ`-preserving class**: `S_α = 1` a.e., `αᵢ ≥ c wᵢ` and `‖P_w‖ ≤ ρ < 1` on `L²₀(λ)`
give the rate `1/(c(1 − ρ))`: `𝔼τ ≤ M log⁺(‖φ‖_{L²(λ)}/ε)/(c(1 − ρ)) + 1 + ε/2`. -/
theorem IsEGFPolicy.hasQuantRate_of_isLambdaPreserving
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hpres : IsLambdaPreserving lam Φ α) {w : Fin p → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hc : ∀ i x, c * w i ≤ α i x) {ρ : ℝ}
    (hρ1 : ρ < 1) (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ) :
    HasQuantRate π lam (1 / (c * (1 - ρ))) := by
  have h := hπ.hasQuantRate_of_isLambdaPreserving_pow hΦ hpres hw0 hw1 hc0 hc1 hc one_pos hρ1
    hρ.powContraction_one
  rwa [pow_one, Nat.cast_one] at h

/-- **(2) The conductance class**: edge-symmetric `0 < a ≤ cᵢ ≤ A` and `‖P_u‖ ≤ ρ < 1` on `L²₀(λ)`
give the rate `(A/a)/(1 − ρ)`, mass factor `A/a` and norm factor `(A/a)^{1/2}`:
`𝔼τ ≤ M (A/a) · (A/a) log⁺((A/a)^{1/2} ‖φ‖_{L²(λ)}/ε)/(1 − ρ) + 1 + ε/2`. The gap
`1 − (a/A)(1 − ρ)` is on `L²₀(λ̂)`, `λ̂ = condMeasure λ c`; `F_term ≤ Mλ` and `φ` refer to `λ`. -/
theorem hasQuantRateWith_condKernel {bar : Fin p → Fin p} {c : Fin p → X → ℝ}
    (hc : IsConductanceFamily bar Φ c) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {a A : ℝ}
    (ha : 0 < a) (hac : ∀ i x, a ≤ c i x) (hcA : ∀ i x, c i x ≤ A) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : NormGap (markovOp₀ ℝ (fun _ : Fin p => (1 / p : ℝ)) hΦ) ρ) :
    HasQuantRateWith (condKernel hc) lam (A / a) (Real.sqrt (A / a)) (A / a / (1 - ρ)) := by
  obtain ⟨hP, -, ⟨hlow, -⟩, hac', -, hT, hlt, -⟩ := mixing_universal_condKernel hc hΦ ha hac hcA
    hρ1 hρ
  obtain ⟨x₀⟩ : Nonempty X := Measure.nonempty_of_neZero lam
  have hA : 0 < A := ha.trans_le ((hac ⟨0, hc.pos x₀⟩ x₀).trans (hcA _ x₀))
  have h1 : 0 < 1 - ρ := by linarith
  have hK := hasQuantRate_of_powContraction _ _ (invariant_condMeasure hc hΦ) one_pos hlt
    hT.powContraction_one
  have e : ((1 : ℕ) : ℝ) / (1 - (1 - a / A * (1 - ρ))) = A / a / (1 - ρ) := by
    rw [Nat.cast_one, sub_sub_cancel]; field_simp
  rw [e] at hK
  have hr := le_ofReal_inv_smul (div_pos ha hA) hlow
  rw [inv_div] at hr
  exact hK.of_dominated (by positivity) hac' hr

/-- **(2) A softmax head with edge-symmetric logits in `[−B, B]`**: `A/a = e^{2B}`, so the rate
is `e^{2B}/(1 − ρ)`, the mass factor `e^{2B}` and the norm factor `e^B`. -/
theorem IsEGFPolicy.hasQuantRateWith_softmax {bar : Fin p → Fin p} {s : Fin p → X → ℝ} {B : ℝ}
    (hbar : Function.Involutive bar) (hsymm : ∀ i x, Φ (bar i) x = (Φ i).symm x)
    (hs : ∀ i, Measurable (s i)) (hedge : ∀ i x, s (bar i) (Φ i x) = s i x)
    (hB : ∀ i x, |s i x| ≤ B)
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) (softmaxWeights s))
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : NormGap (markovOp₀ ℝ (fun _ : Fin p => (1 / p : ℝ)) hΦ) ρ) :
    HasQuantRateWith π lam (Real.exp (2 * B)) (Real.exp B) (Real.exp (2 * B) / (1 - ρ)) := by
  haveI : NeZero p := ⟨by
    rintro rfl
    obtain ⟨x⟩ := Measure.nonempty_of_neZero lam
    simpa using hπ.weight_sum x⟩
  have hc := isConductanceFamily_exp hbar hsymm hs hedge
  obtain rfl : π = condKernel hc := IsEGFPolicy.eq_condKernel hc hπ
  have h := hasQuantRateWith_condKernel hc hΦ (Real.exp_pos (-B))
    (fun i x => Real.exp_le_exp.2 (abs_le.1 (hB i x)).1)
    (fun i x => Real.exp_le_exp.2 (abs_le.1 (hB i x)).2) hρ1 hρ
  have e : Real.exp B / Real.exp (-B) = Real.exp (2 * B) := by
    rw [← Real.exp_sub]; congr 1; ring
  have e' : Real.sqrt (Real.exp (2 * B)) = Real.exp B := by
    rw [show 2 * B = B + B by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos B).le]
  rwa [e, e'] at h

/-- **Total variation decay for near-constant weights, in the norm of `λ`**: `|αᵢ − wᵢ| ≤ δᵢ` a.e.
and `‖P_w‖ ≤ ρ` on `L²₀(λ)` give `‖F_init πⁿ − F_term πⁿ‖_TV ≤ (ρ + δ)ⁿ ‖φ‖_{L²(λ)}`. No invariant
measure enters. -/
theorem IsEGFPolicy.nearConst_tvMass_pushIter_le (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {w δ : Fin p → ℝ}
    (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i) {ρ : ℝ} (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ)
    {Finit Fterm : Measure X} [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm]
    (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam) (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam)
    (n : ℕ) :
    tvMass (pushIter π n Finit) (pushIter π n Fterm)
      ≤ ENNReal.ofReal ((ρ + ∑ i, δ i) ^ n
        * (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal) := by
  haveI := hπ.isMarkovKernel
  have hκ := normGap_transferOpW₀ hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum hδ hρ
  have hκ0 : 0 ≤ ρ + ∑ i, δ i := (norm_nonneg
    (transferOpW₀ hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum)).trans hκ
  have hγ : ∀ n, mixingCoeff π lam lam n
      ≤ ENNReal.ofReal (1 * ((ρ + ∑ i, δ i) ^ 2) ^ n) := fun n => by
    have h := hπ.mixingCoeff_le_of_normGap hΦ hκ (lamHat := lam) (M := 1) (by simp) n
    rwa [pow_mul] at h
  have h := tvMass_pushIter_le_of_decay π lam
    (bind_ac_of_map_ac lam hπ fun i => map_ac_of_measurePreserving (hΦ i)) hinit hterm
    (by rw [measure_univ, measure_univ]) hL2 hγ n
  rwa [one_mul, ← pow_mul, mul_comm 2 n, pow_mul, Real.sqrt_sq (pow_nonneg hκ0 n),
    ← ENNReal.ofReal_toReal hL2.2.ne, ← ENNReal.ofReal_mul (pow_nonneg hκ0 n)] at h

/-- **(3) The near-constant class, with the target dominated by the invariant probability**
`λ̂ ≪ λ`: `F_term ≤ M̂ λ̂` and `F_init ≪ λ̂` give the length budget
`M̂ log⁺(‖φ‖_{L²(λ)}/ε)/(1 − ρ − δ)`. No bound on the density of `λ̂`; `M̂` refers to `λ̂`, `φ` and its
norm to `λ`. -/
theorem IsEGFPolicy.nearConst_hasQuantSampler (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {w δ : Fin p → ℝ}
    (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i) {ρ : ℝ} (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ)
    (hlt : ρ + ∑ i, δ i < 1) {lamHat : Measure X} [IsProbabilityMeasure lamHat]
    (hinv : lamHat.bind π = lamHat) (hac : lamHat ≪ lam) (Finit Fterm : Measure X)
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] (hinit : Finit ≪ lamHat) {Mhat : ℝ≥0}
    (hM : Fterm ≤ (Mhat : ℝ≥0∞) • lamHat) (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam)
    {ε : ℝ} (hε : 0 < ε) :
    HasQuantSampler π lam Finit Fterm (ENNReal.ofReal ε)
      (Mhat * ENNReal.ofReal (1 / (1 - ρ - ∑ i, δ i)
        * Real.log ((eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal / ε))) := by
  haveI := hπ.isMarkovKernel
  have hκ0 : 0 ≤ ρ + ∑ i, δ i := (norm_nonneg (transferOpW₀ hΦ hπ.measurable_weight
    hπ.weight_nonneg hπ.weight_sum)).trans
      (normGap_transferOpW₀ hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum hδ hρ)
  obtain ⟨F, hF, h⟩ := hasQuantSampler_of_geometric π hinv hinit hM hκ0 hlt ENNReal.toReal_nonneg
    (fun n => hπ.nearConst_tvMass_pushIter_le hΦ hδ hρ (hinit.trans hac)
      ((Measure.absolutelyContinuous_of_le_smul hM).trans hac) hL2 n) hε
  rw [← sub_sub] at h
  exact ⟨F, hF, h.of_ac hac⟩

/-- **(3) The near-constant class, under the added hypothesis `λ ≤ r λ̂`** (`dλ̂/dλ ≥ 1/r`): the
rate `1/(1 − ρ − δ)` with mass factor `r` and **no** norm factor, since the decay is in `L²(λ)`:
`𝔼τ ≤ r M log⁺(‖φ‖_{L²(λ)}/ε)/(1 − ρ − δ) + 1 + ε/2`. -/
theorem IsEGFPolicy.nearConst_hasQuantRateWith (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {w δ : Fin p → ℝ}
    (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i) {ρ : ℝ} (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ)
    (hlt : ρ + ∑ i, δ i < 1) {lamHat : Measure X} [IsProbabilityMeasure lamHat]
    (hinv : lamHat.bind π = lamHat) (hac : lamHat ≪ lam) {r : ℝ}
    (hr : lam ≤ ENNReal.ofReal r • lamHat) :
    HasQuantRateWith π lam r 1 (1 / (1 - ρ - ∑ i, δ i)) := by
  intro Finit Fterm _ _ M hinit hM hL2 ε hε
  have h := hπ.nearConst_hasQuantSampler hΦ hδ hρ hlt hinv hac Finit Fterm
    (hinit.trans (Measure.absolutelyContinuous_of_le_smul hr)) (le_smul_of_le_smul hM hr) hL2 hε
  rw [one_mul]
  exact h

end Classes

/-! ## The torus -/

section Torus

variable {d p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ}

/-- **(1) on `𝕋^d`**: `λ`-preserving weights `αᵢ ≥ a`, any translations: rate `1/(p a g)`. -/
theorem TorusPreservingClass.hasQuantRate {hA : ∀ i, IsUnit (A i).det}
    {b : Fin p → UnitAddTorus (Fin d)} {a : ℝ} {α : Fin p → UnitAddTorus (Fin d) → ℝ}
    (h : TorusPreservingClass hA b a α) {g : ℝ} (hg0 : 0 < g) (hg : HasUniformTorusGap hA g)
    {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) α) :
    HasQuantRate π volume (1 / (p * a * g)) := by
  haveI := hπ.isMarkovKernel
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by
    rintro rfl
    simpa using hπ.weight_sum 0))
  obtain ⟨-, hinv, hT, -⟩ := h.mixing_universal hg0 hg hπ
  have hpos : 0 < p * a * g := mul_pos (mul_pos hp h.pos) hg0
  have hK := hasQuantRate_of_powContraction π volume hinv one_pos (by linarith)
    hT.powContraction_one
  rwa [Nat.cast_one, sub_sub_cancel] at hK

/-- **(2) on `𝕋^d`**: edge-symmetric softmax logits in `[−B, B]`, paired translations: rate
`e^{2B}/g`, mass factor `e^{2B}`, norm factor `e^B`. -/
theorem TorusEdgeLogits.hasQuantRateWith (hA : ∀ i, IsUnit (A i).det)
    {b : Fin p → UnitAddTorus (Fin d)} {bar : Fin p → Fin p} {B : ℝ}
    {s : Fin p → UnitAddTorus (Fin d) → ℝ} (h : TorusEdgeLogits A b bar B s) {g : ℝ} (hg0 : 0 < g)
    (hg : HasUniformTorusGap hA g)
    {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) (softmaxWeights s)) :
    HasQuantRateWith π volume (Real.exp (2 * B)) (Real.exp B) (Real.exp (2 * B) / g) := by
  have hπ' : IsEGFPolicy π (fun i => ⇑(torusMoves hA b i)) (softmaxWeights s) := hπ
  have hR := hπ'.hasQuantRateWith_softmax h.involutive
    ((isPairedTranslation_iff hA h.pairing b).1 h.paired) h.measurable h.edge_symm h.bound
    (measurePreserving_torusAffineMEquiv hA b) (by linarith) (hg b)
  rwa [sub_sub_cancel] at hR

/-- **(3) on `𝕋^d`, target dominated by `λ̂`**: near-uniform weights, `δ = ∑ᵢδᵢ < g`, and an
invariant probability `λ̂ ≪ λ` (it exists and is unique: `TorusNearUniform.invariant_universal`):
`F_term ≤ M̂ λ̂` gives the budget `M̂ log⁺(‖φ‖_{L²(λ)}/ε)/(g − δ)`. No lower bound on `dλ̂/dλ`. -/
theorem TorusNearUniform.hasQuantSampler (hA : ∀ i, IsUnit (A i).det)
    {b : Fin p → UnitAddTorus (Fin d)} {g : ℝ} {dev : Fin p → ℝ}
    {α : Fin p → UnitAddTorus (Fin d) → ℝ} (h : TorusNearUniform g dev α)
    (hg : HasUniformTorusGap hA g) {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) α)
    {lamHat : Measure (UnitAddTorus (Fin d))} [IsProbabilityMeasure lamHat]
    (hinv : lamHat.bind π = lamHat) (hac : lamHat ≪ volume)
    (Finit Fterm : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure Finit]
    [IsProbabilityMeasure Fterm] (hinit : Finit ≪ lamHat) {Mhat : ℝ≥0}
    (hM : Fterm ≤ (Mhat : ℝ≥0∞) • lamHat) (hL2 : MemLp (densityDiff volume Finit Fterm) 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    HasQuantSampler π volume Finit Fterm (ENNReal.ofReal ε)
      (Mhat * ENNReal.ofReal (1 / (g - ∑ i, dev i)
        * Real.log ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε))) := by
  have hπ' : IsEGFPolicy π (fun i => ⇑(torusMoves hA b i)) α := hπ
  have hR := hπ'.nearConst_hasQuantSampler (measurePreserving_torusAffineMEquiv hA b)
    (w := fun _ => (1 / p : ℝ)) h.dev_ae (hg b) (by linarith [h.sum_lt]) hinv hac Finit Fterm hinit
    hM hL2 hε
  rwa [sub_sub_cancel] at hR

/-- **(3) on `𝕋^d`, under the added hypothesis `h ≥ m > 0` a.e.** on the density of the invariant
probability `λ̂ = hλ`: rate `1/(g − δ)`, mass factor `1/m`, norm factor `1`. -/
theorem TorusNearUniform.hasQuantRateWith (hA : ∀ i, IsUnit (A i).det)
    {b : Fin p → UnitAddTorus (Fin d)} {g : ℝ} {dev : Fin p → ℝ}
    {α : Fin p → UnitAddTorus (Fin d) → ℝ} (hα : TorusNearUniform g dev α)
    (hg : HasUniformTorusGap hA g) {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) α) {h : UnitAddTorus (Fin d) → ℝ}
    (hP : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (h x)))
    (hinv : (volume.withDensity fun x => ENNReal.ofReal (h x)).bind π
      = volume.withDensity fun x => ENNReal.ofReal (h x))
    {m : ℝ} (hm : 0 < m) (hlow : ∀ᵐ x, m ≤ h x) :
    HasQuantRateWith π volume (1 / m) 1 (1 / (g - ∑ i, dev i)) := by
  have hπ' : IsEGFPolicy π (fun i => ⇑(torusMoves hA b i)) α := hπ
  have hle : ENNReal.ofReal m • (volume : Measure (UnitAddTorus (Fin d)))
      ≤ volume.withDensity fun x => ENNReal.ofReal (h x) := by
    rw [← withDensity_const]
    exact withDensity_mono (hlow.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
  have hr := le_ofReal_inv_smul hm hle
  rw [← one_div] at hr
  have hR := hπ'.nearConst_hasQuantRateWith (measurePreserving_torusAffineMEquiv hA b)
    (w := fun _ => (1 / p : ℝ)) hα.dev_ae (hg b) (by linarith [hα.sum_lt]) hinv
    (withDensity_absolutelyContinuous _ _) hr
  rwa [sub_sub_cancel] at hR

/-- **The affine toroidal family, any moves with a gap `g` at every translation**: for **every**
parameter `θ` of a model `M`, the policy of the flow of `θ` has the rate of each class its head
lies in. Class 3 has the added hypothesis `h ≥ m > 0` a.e. on the invariant density. -/
theorem affineToroidalFamily_alpha_hasQuantRate (hA : ∀ i, IsUnit (A i).det) {g : ℝ} (hg0 : 0 < g)
    (hg : HasUniformTorusGap hA g) (M : AffineToroidalModel d p) :
    ∀ θ : M.Θ,
      (∀ a, TorusPreservingClass hA (M.b θ) a (M.α θ) →
        HasQuantRate (M.flow A θ).policy volume (1 / (p * a * g))) ∧
      (∀ bar B s, TorusEdgeLogits A (M.b θ) bar B s → M.α θ = softmaxWeights s →
        HasQuantRateWith (M.flow A θ).policy volume (Real.exp (2 * B)) (Real.exp B)
          (Real.exp (2 * B) / g)) ∧
      ∀ dev, TorusNearUniform g dev (M.α θ) → ∀ (h : UnitAddTorus (Fin d) → ℝ) (m : ℝ),
        IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (h x)) →
        (volume.withDensity fun x => ENNReal.ofReal (h x)).bind (M.flow A θ).policy
          = volume.withDensity (fun x => ENNReal.ofReal (h x)) →
        0 < m → (∀ᵐ x, m ≤ h x) →
        HasQuantRateWith (M.flow A θ).policy volume (1 / m) 1 (1 / (g - ∑ i, dev i)) := by
  intro θ
  have hπ := isEGFPolicy_flow M A θ
  refine ⟨fun a h => h.hasQuantRate hg0 hg hπ, fun bar B s h hs => ?_,
    fun dev hα h m hP hinv hm hlow => hα.hasQuantRateWith hA hg hπ hP hinv hm hlow⟩
  rw [hs] at hπ
  exact h.hasQuantRateWith hA hg0 hg hπ

end Torus

/-! ## EGF's minimal four moves `S^{±1}x + b`, `T^{±1}x + b`: `g = 23/2640` -/

section Minimal

/-- **(1) at the minimal four moves**: `λ`-preserving weights `αᵢ ≥ a`, every translation: rate
**`660/(23a)`** (`4a · 23/2640 = 23a/660`). -/
theorem minimalMoves_preserving_hasQuantRate {b : Fin 4 → UnitAddTorus (Fin 2)} {a : ℝ}
    {α : Fin 4 → UnitAddTorus (Fin 2) → ℝ} (h : TorusPreservingClass isUnit_det_minimalMoves b a α)
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) α) :
    HasQuantRate π volume (660 / (23 * a)) := by
  have hK := h.hasQuantRate (by norm_num) hasUniformTorusGap_minimalMoves hπ
  have ha := h.pos
  have e : 1 / (((4 : ℕ) : ℝ) * a * (23 / 2640)) = 660 / (23 * a) := by
    push_cast; field_simp; norm_num
  rwa [e] at hK

/-- **(2) at the minimal four moves**: edge-symmetric softmax logits in `[−B, B]`, paired
translations: rate **`(2640/23) e^{2B}`**, mass factor `e^{2B}`, norm factor `e^B`. -/
theorem minimalMoves_edgeLogits_hasQuantRateWith {b : Fin 4 → UnitAddTorus (Fin 2)} {B : ℝ}
    {s : Fin 4 → UnitAddTorus (Fin 2) → ℝ} (h : TorusEdgeLogits minimalMoves b burgerPairing B s)
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) (softmaxWeights s)) :
    HasQuantRateWith π volume (Real.exp (2 * B)) (Real.exp B) (2640 / 23 * Real.exp (2 * B)) := by
  have hK := h.hasQuantRateWith isUnit_det_minimalMoves (by norm_num)
    hasUniformTorusGap_minimalMoves hπ
  have e : Real.exp (2 * B) / (23 / 2640) = 2640 / 23 * Real.exp (2 * B) := by ring
  rwa [e] at hK

/-- **The affine toroidal family with a softmax head, at the minimal four moves, the planned
form.** For **every** parameter `θ` of a model `M`, all probabilities `F_init ≪ λ`,
`F_term ≤ Mλ` with `φ ∈ L²(λ)`, all `ε > 0`, the policy of the flow of `θ` has an
ε-flow-matching outflow of length budget `B` (so `𝔼τ ≤ B + 1 + ε/2`, `IsQuantSampler` (v)):
* class 1 (`α_θ` `λ`-preserving, `≥ a`): `B = M ⌈660/(23a) · log(‖φ‖/ε)⌉`;
* class 2 (`α_θ` the softmax of edge-symmetric logits in `[−B₀, B₀]`, `b_θ` paired):
  `B = M e^{2B₀} ⌈(2640/23) e^{2B₀} log(e^{B₀}‖φ‖/ε)⌉`;
* class 3 (`|α_θ − 1/4| ≤ δᵢ`, `δ = ∑δᵢ < 23/2640`) **with the added hypothesis `h ≥ m > 0` a.e.**
  on the density of the invariant probability `hλ`: `B = (M/m) ⌈log(‖φ‖/ε)/(23/2640 − δ)⌉`.
Every `M`, `φ`, norm is relative to `λ = volume`. -/
theorem affineToroidalFamily_minimalMoves_quant (M : AffineToroidalModel 2 4) :
    ∀ θ : M.Θ, ∀ (Finit Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Finit]
      [IsProbabilityMeasure Fterm] (M₀ : ℝ≥0), Finit ≪ volume → Fterm ≤ (M₀ : ℝ≥0∞) • volume →
      MemLp (densityDiff volume Finit Fterm) 2 volume → ∀ ε : ℝ, 0 < ε →
      (∀ a, TorusPreservingClass isUnit_det_minimalMoves (M.b θ) a (M.α θ) →
        HasQuantSampler (M.flow minimalMoves θ).policy volume Finit Fterm (ENNReal.ofReal ε)
          (M₀ * (⌈660 / (23 * a) * Real.log
            ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε)⌉₊ : ℝ≥0∞))) ∧
      (∀ B s, TorusEdgeLogits minimalMoves (M.b θ) burgerPairing B s → M.α θ = softmaxWeights s →
        HasQuantSampler (M.flow minimalMoves θ).policy volume Finit Fterm (ENNReal.ofReal ε)
          (ENNReal.ofReal (Real.exp (2 * B) * M₀) *
            (⌈2640 / 23 * Real.exp (2 * B) * Real.log (Real.exp B *
              (eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε)⌉₊ : ℝ≥0∞))) ∧
      ∀ dev, TorusNearUniform (23 / 2640) dev (M.α θ) →
        ∀ (h : UnitAddTorus (Fin 2) → ℝ) (m : ℝ),
        IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (h x)) →
        (volume.withDensity fun x => ENNReal.ofReal (h x)).bind (M.flow minimalMoves θ).policy
          = volume.withDensity (fun x => ENNReal.ofReal (h x)) →
        0 < m → (∀ᵐ x, m ≤ h x) →
        HasQuantSampler (M.flow minimalMoves θ).policy volume Finit Fterm (ENNReal.ofReal ε)
          (ENNReal.ofReal (1 / m * M₀) *
            (⌈1 / (23 / 2640 - ∑ i, dev i) * Real.log (1 *
              (eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε)⌉₊ : ℝ≥0∞)) := by
  intro θ Finit Fterm _ _ M₀ hi hM hL2 ε hε
  have hπ := isEGFPolicy_flow M minimalMoves θ
  refine ⟨fun a h => (minimalMoves_preserving_hasQuantRate h hπ).ceil Finit Fterm hi hM hL2 hε,
    fun B s h hs => ?_, fun dev hα h m hP hinv hm hlow =>
      (hα.hasQuantRateWith isUnit_det_minimalMoves hasUniformTorusGap_minimalMoves hπ hP hinv hm
        hlow).ceil Finit Fterm hi hM hL2 hε⟩
  rw [hs] at hπ
  exact (minimalMoves_edgeLogits_hasQuantRateWith h hπ).ceil Finit Fterm hi hM hL2 hε

/-- **Class 3 in the family, with no lower bound on the invariant density**: for **every** parameter
`θ` whose head is near uniform (`δ = ∑δᵢ < 23/2640`), the invariant probability `λ̂ = hλ ~ λ`
(the only one `≪ λ`) is such that every probability `F_term ≤ M̂ λ̂` is reached from every
`F_init ≪ λ` with `φ ∈ L²(λ)`, with length budget `M̂ log⁺(‖φ‖_{L²(λ)}/ε)/(23/2640 − δ)`. `M̂` is
relative to `λ̂`; `φ` and its norm to `λ`. -/
theorem affineToroidalFamily_minimalMoves_quant_nearUniform (M : AffineToroidalModel 2 4) :
    ∀ θ : M.Θ, ∀ dev, TorusNearUniform (23 / 2640) dev (M.α θ) →
      ∃ lamHat : Measure (UnitAddTorus (Fin 2)), IsProbabilityMeasure lamHat ∧
        lamHat.bind (M.flow minimalMoves θ).policy = lamHat ∧ lamHat ≪ volume ∧
        volume ≪ lamHat ∧
        (∀ μ : Measure (UnitAddTorus (Fin 2)), IsProbabilityMeasure μ →
          μ.bind (M.flow minimalMoves θ).policy = μ → μ ≪ volume → μ = lamHat) ∧
        ∀ (Finit Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Finit]
          [IsProbabilityMeasure Fterm] (Mhat : ℝ≥0), Finit ≪ volume →
          Fterm ≤ (Mhat : ℝ≥0∞) • lamHat → MemLp (densityDiff volume Finit Fterm) 2 volume →
          ∀ ε : ℝ, 0 < ε →
          HasQuantSampler (M.flow minimalMoves θ).policy volume Finit Fterm (ENNReal.ofReal ε)
            (Mhat * ENNReal.ofReal (1 / (23 / 2640 - ∑ i, dev i) * Real.log
              ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε))) := by
  intro θ dev hα
  have hπ := isEGFPolicy_flow M minimalMoves θ
  obtain ⟨h, -, -, -, -, -, hP, hinv, huniq, hca, -⟩ := minimalMoves_nearUniform hα hπ
  have hac := withDensity_absolutelyContinuous (volume : Measure (UnitAddTorus (Fin 2)))
    fun x => ENNReal.ofReal (h x)
  exact ⟨_, hP, hinv, hac, hca, huniq, fun Finit Fterm _ _ Mhat hi hM hL2 ε hε =>
    hα.hasQuantSampler isUnit_det_minimalMoves hasUniformTorusGap_minimalMoves hπ hinv hac Finit
      Fterm (hi.trans hca) hM hL2 hε⟩

end Minimal

/-! ## Worked numbers at non-constant weights: `F_init = λ`, `F_term ≤ 10λ`, `ε = 1/100` -/

section Worked

set_option exponentiation.threshold 3000 in
/-- `3 (1 − 23/5280)^1307 ≤ 1/100 < 3 (1 − 23/5280)^1306`: the least count, for `a = 1/8`. -/
theorem worked_count_preserving :
    3 * (1 - 23 / 5280 : ℝ) ^ 1307 ≤ 1 / 100 ∧ 1 / 100 < 3 * (1 - 23 / 5280 : ℝ) ^ 1306 := by
  constructor <;> norm_num

set_option exponentiation.threshold 3000 in
/-- `√2 · 3 (1 − 23/5280)^1386 ≤ 1/100`: the count for logits in `[−(log 2)/2, (log 2)/2]`. -/
theorem worked_count_edgeLogits :
    Real.sqrt 2 * 3 * (1 - 23 / 5280 : ℝ) ^ 1386 ≤ 1 / 100 := by
  have h2 : (Real.sqrt 2 * 3 * (1 - 23 / 5280 : ℝ) ^ 1386) ^ 2 ≤ (1 / 100) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul]
    norm_num
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h2

set_option exponentiation.threshold 3000 in
/-- `3 (1 − 23/2640 + 1/239)^1257 ≤ 1/100`: the count for logits in `[−1/480, 1/480]`, class 3. -/
theorem worked_count_nearUniform :
    3 * (1 - 23 / 2640 + 1 / 239 : ℝ) ^ 1257 ≤ 1 / 100 := by
  norm_num

/-- **Class 1, a non-constant instance with its numbers, at every choice of the four
translations**: `α = (1/4 + u/4, 1/4 − u/4, 1/4, 1/4)`, `u(x) = ‖2x − e‖`, is continuous,
non-constant, `λ`-preserving and `≥ 1/8`. For every parameter of the model with this head: rate
`5280/23 ≈ 229.6`; and from `F_init = λ` to any probability `F_term ≤ 10λ`, at `ε = 1/100`, a
sampler with `𝔼τ ≤ 13071 + 1/200`, which may be stopped at any `t ≥ 1 307 100`, at total variation
`≤ 2/100` from `F_term`. -/
theorem exists_nonconstant_preserving_worked (b : Fin 4 → UnitAddTorus (Fin 2)) :
    ∃ (α : Fin 4 → UnitAddTorus (Fin 2) → ℝ) (hm : ∀ i, Measurable (α i))
      (h0 : ∀ i x, 0 < α i x) (h1 : ∀ x, ∑ i, α i x = 1),
      (∃ e, α = tiltWeights (1 / 4) fun x => ‖(2 : ℕ) • x - e‖) ∧
      (∀ i, Continuous (α i)) ∧ IsNonconstantHead α ∧
      TorusPreservingClass isUnit_det_minimalMoves b (1 / 8) α ∧
      ∀ θ : (fixedHeadModel b α hm h0 h1).Θ,
        HasQuantRate ((fixedHeadModel b α hm h0 h1).flow minimalMoves θ).policy volume
          (5280 / 23) ∧
        ∀ (Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Fterm],
          Fterm ≤ (10 : ℝ≥0∞) • volume →
          ∃ F : GenerativeFlow (UnitAddTorus (Fin 2)),
            F.policy = ((fixedHeadModel b α hm h0 h1).flow minimalMoves θ).policy ∧
            IsQuantSampler F volume volume Fterm (ENNReal.ofReal (1 / 100))
              (ENNReal.ofReal 13070) ∧
            ∫⁻ ω, (stopTime ω : ℝ≥0∞)
                ∂(F.pathLaw volume (virtualTerm F.policy F.outflow volume Fterm))
              ≤ ENNReal.ofReal (13071 + 1 / 200) ∧
            ∀ t : ℕ, 1307100 ≤ t →
              tvDist ((F.pathLaw volume (virtualTerm F.policy F.outflow volume Fterm)).map
                (truncatedSample t)) Fterm ≤ ENNReal.ofReal (2 / 100) := by
  obtain ⟨α, hm, h0, h1, he, hc, hn, hcl, -, -⟩ := exists_nonconstant_preserving b
  refine ⟨α, hm, h0, h1, he, hc, hn, hcl, fun θ => ?_⟩
  have hπ := isEGFPolicy_flow (fixedHeadModel b α hm h0 h1) minimalMoves θ
  refine ⟨?_, fun Fterm _ hM => ?_⟩
  · have h := minimalMoves_preserving_hasQuantRate hcl hπ
    rwa [show (660 / (23 * (1 / 8)) : ℝ) = 5280 / 23 by norm_num] at h
  · obtain ⟨-, hinv, hT, -⟩ := minimalMoves_lambdaPreserving hcl hπ
    rw [show (1 : ℝ) - 23 * (1 / 8) / 660 = 1 - 23 / 5280 by norm_num] at hT
    obtain ⟨g1, g2⟩ := norm_densityDiff_le_three volume Fterm hM
    have hQ := isQuantSampler_truncatedFlow (M := 10) _ volume hinv
      Measure.AbsolutelyContinuous.rfl (by simpa using hM) g1 one_pos hT.powContraction_one g2
      1307 1306 worked_count_preserving.1 rfl
    have hQ' := hQ.mono (B' := ENNReal.ofReal 13070) (le_of_eq (by norm_num))
    obtain ⟨l1, l2⟩ := hQ'.length_le (by norm_num) (by norm_num) le_rfl
    refine ⟨_, ?_, hQ', l1.trans (le_of_eq (by norm_num)), fun t ht => ?_⟩
    · rfl
    have ht' : (1307100 : ℝ) ≤ t := by exact_mod_cast ht
    exact (l2 t (by linarith)).2.trans (le_of_eq (by norm_num))

/-- **Class 2, a non-constant instance with its numbers, at every choice of the two free
translations**: `B = (log 2)/2`, so `A/a = e^{2B} = 2`; the logits `(v, v ∘ Φ₀⁻¹, 0, 0)`,
`v(x) = (log 2)‖x − q‖`, `q` a fixed point of `Φ₀`, are edge-symmetric in `[−B, B]`, the head is
non-constant, `λ̂ = condMeasure λ (exp s)` is not `λ`. For every parameter of the model with this
head: rate `5280/23` with mass factor `2` and norm factor `√2`; and from `F_init = λ` to any
probability `F_term ≤ 10λ`, at `ε = 1/100`, a sampler with `𝔼τ ≤ 27721 + 1/200`, which may be
stopped at any `t ≥ 2 772 100`, at total variation `≤ 2/100` from `F_term`. The factors come from
`λ ≤ 2λ̂`, a fact of the proof, not a clause of the statement. -/
theorem exists_nonconstant_edgeLogits_worked (c : Fin 2 → UnitAddTorus (Fin 2)) :
    ∃ (s : Fin 4 → UnitAddTorus (Fin 2) → ℝ) (hm : ∀ i, Measurable (softmaxWeights s i))
      (h0 : ∀ i x, 0 < softmaxWeights s i x) (h1 : ∀ x, ∑ i, softmaxWeights s i x = 1),
      (∃ q, torusAffine matS (c 0) q = q ∧
        s = edgeLogits (pairedTranslations c) fun x => 2 * (Real.log 2 / 2) * ‖x - q‖) ∧
      (∀ i, Continuous (s i)) ∧ IsNonconstantHead (softmaxWeights s) ∧
      TorusEdgeLogits minimalMoves (pairedTranslations c) burgerPairing (Real.log 2 / 2) s ∧
      condMeasure volume (fun i x => Real.exp (s i x)) ≠ volume ∧
      ∀ θ : (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1).Θ,
        HasQuantRateWith ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0
          h1).flow minimalMoves θ).policy volume 2 (Real.sqrt 2) (5280 / 23) ∧
        ∀ (Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Fterm],
          Fterm ≤ (10 : ℝ≥0∞) • volume →
          ∃ F : GenerativeFlow (UnitAddTorus (Fin 2)),
            F.policy = ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0
              h1).flow minimalMoves θ).policy ∧
            IsQuantSampler F volume volume Fterm (ENNReal.ofReal (1 / 100))
              (ENNReal.ofReal 27720) ∧
            ∫⁻ ω, (stopTime ω : ℝ≥0∞)
                ∂(F.pathLaw volume (virtualTerm F.policy F.outflow volume Fterm))
              ≤ ENNReal.ofReal (27721 + 1 / 200) ∧
            ∀ t : ℕ, 2772100 ≤ t →
              tvDist ((F.pathLaw volume (virtualTerm F.policy F.outflow volume Fterm)).map
                (truncatedSample t)) Fterm ≤ ENNReal.ofReal (2 / 100) := by
  have hB0 : 0 < Real.log 2 / 2 := by have := Real.log_pos one_lt_two; linarith
  obtain ⟨s, hm, h0, h1, hq, hc, hn, hcl, hne, -, -⟩ := exists_nonconstant_edgeLogits c hB0
  have e1 : Real.exp (2 * (Real.log 2 / 2)) = 2 := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log two_pos]
  have e2 : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos]; congr 1; ring
  refine ⟨s, hm, h0, h1, hq, hc, hn, hcl, hne, fun θ => ?_⟩
  have hπ := isEGFPolicy_flow (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1)
    minimalMoves θ
  refine ⟨?_, fun Fterm _ hM => ?_⟩
  · have h := minimalMoves_edgeLogits_hasQuantRateWith hcl hπ
    rwa [e1, e2, show (2640 / 23 * 2 : ℝ) = 5280 / 23 by norm_num] at h
  · obtain ⟨hP, hd, hac, hca, hinv, hT, -⟩ := minimalMoves_edgeLogits hcl hπ
    rw [Real.exp_neg, e1, show (1 : ℝ) - 2⁻¹ * (23 / 2640) = 1 - 23 / 5280 by norm_num] at hT
    set lamHat := condMeasure volume fun i x => Real.exp (s i x) with hl
    have hlow : ENNReal.ofReal 2⁻¹ • (volume : Measure (UnitAddTorus (Fin 2))) ≤ lamHat := by
      rw [hl, condMeasure, ← withDensity_const]
      refine withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
      have := (hd x).1
      rwa [Real.exp_neg, e1] at this
    have hr := le_ofReal_inv_smul (by norm_num) hlow
    rw [inv_inv] at hr
    obtain ⟨g1, g2⟩ := norm_densityDiff_le_three volume Fterm hM
    have hN := eLpNorm_densityDiff_le_sqrt_mul hr (Finit := volume) (Fterm := Fterm)
      Measure.AbsolutelyContinuous.rfl (Measure.absolutelyContinuous_of_le_smul hM)
    have htop : ENNReal.ofReal (Real.sqrt 2)
        * eLpNorm (densityDiff volume volume Fterm) 2 volume ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top g1.2.ne
    have hN' := ENNReal.toReal_mono htop hN
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)] at hN'
    have hφm : Measurable (densityDiff lamHat volume Fterm) :=
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
        (Measure.measurable_rnDeriv _ _).ennreal_toReal
    have hM' := le_smul_of_le_smul (M := 10) (Fterm := Fterm) (by simpa using hM) hr
    have hQ := isQuantSampler_truncatedFlow _ lamHat hinv hca hM'
      ⟨hφm.aestronglyMeasurable, hN.trans_lt htop.lt_top⟩ one_pos hT.powContraction_one
      (hN'.trans (mul_le_mul_of_nonneg_left g2 (Real.sqrt_nonneg 2)))
      1386 1385 worked_count_edgeLogits rfl
    have hQ' := (hQ.of_ac hac).mono (B' := ENNReal.ofReal 27720) (le_of_eq (by norm_num))
    obtain ⟨l1, l2⟩ := hQ'.length_le (by norm_num) (by norm_num) le_rfl
    refine ⟨_, ?_, hQ', l1.trans (le_of_eq (by norm_num)), fun t ht => ?_⟩
    · rfl
    have ht' : (2772100 : ℝ) ≤ t := by exact_mod_cast ht
    exact (l2 t (by linarith)).2.trans (le_of_eq (by norm_num))

/-- **Class 3, a non-constant instance with its numbers, the added hypothesis included**:
edge-symmetric logits in `[−1/480, 1/480]` (class 2) give a non-constant head in class 3, with
`δ = ∑ᵢδᵢ ≤ 1/239`, `λπ ≠ λ`, and an invariant probability `hλ` with **`h ≥ 239/240`** a.e. For
every parameter of the model with this head: rate `1/(23/2640 − δ)` with mass factor `240/239` and
norm factor `1`; and from `F_init = λ` to any probability `F_term ≤ 10λ`, at `ε = 1/100`, a sampler
with `𝔼τ ≤ 12624 + 1/200`, which may be stopped at any `t ≥ 1 262 400`, at total variation
`≤ 2/100` from `F_term`. The proof's witness, not a clause of the statement: `h = condDensity` of
the conductances `exp s`, `δ = e^{1/240} − 1`. -/
theorem exists_nonconstant_nearUniform_worked (c : Fin 2 → UnitAddTorus (Fin 2)) :
    ∃ (s : Fin 4 → UnitAddTorus (Fin 2) → ℝ) (hm : ∀ i, Measurable (softmaxWeights s i))
      (h0 : ∀ i x, 0 < softmaxWeights s i x) (h1 : ∀ x, ∑ i, softmaxWeights s i x = 1)
      (dev : Fin 4 → ℝ) (h : UnitAddTorus (Fin 2) → ℝ),
      (∀ i, Continuous (s i)) ∧ IsNonconstantHead (softmaxWeights s) ∧
      TorusEdgeLogits minimalMoves (pairedTranslations c) burgerPairing (1 / 480) s ∧
      TorusNearUniform (23 / 2640) dev (softmaxWeights s) ∧ ∑ i, dev i ≤ 1 / 239 ∧
      IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
      (∀ᵐ x, 239 / 240 ≤ h x) ∧
      ∀ θ : (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1).Θ,
        (volume.withDensity fun x => ENNReal.ofReal (h x)).bind
            ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1).flow
              minimalMoves θ).policy = volume.withDensity (fun x => ENNReal.ofReal (h x)) ∧
        volume.bind ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1).flow
          minimalMoves θ).policy ≠ volume ∧
        HasQuantRateWith ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0
          h1).flow minimalMoves θ).policy volume (240 / 239) 1 (1 / (23 / 2640 - ∑ i, dev i)) ∧
        ∀ (Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Fterm],
          Fterm ≤ (10 : ℝ≥0∞) • volume →
          ∃ F : GenerativeFlow (UnitAddTorus (Fin 2)),
            F.policy = ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0
              h1).flow minimalMoves θ).policy ∧
            IsQuantSampler F volume volume Fterm (ENNReal.ofReal (1 / 100))
              (ENNReal.ofReal 12623) ∧
            ∫⁻ ω, (stopTime ω : ℝ≥0∞)
                ∂(F.pathLaw volume (virtualTerm F.policy F.outflow volume Fterm))
              ≤ ENNReal.ofReal (12624 + 1 / 200) ∧
            ∀ t : ℕ, 1262400 ≤ t →
              tvDist ((F.pathLaw volume (virtualTerm F.policy F.outflow volume Fterm)).map
                (truncatedSample t)) Fterm ≤ ENNReal.ofReal (2 / 100) := by
  obtain ⟨s, hm, h0, h1, -, hc, hn, hcl, -, -, hF⟩ :=
    exists_nonconstant_edgeLogits c (B := 1 / 480) (by norm_num)
  have hexp : Real.exp (2 * (1 / 480)) - 1 ≤ 1 / 239 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := 2 * (1 / 480)) (by norm_num)
      (by norm_num)
    have e : (1 : ℝ) / (1 - 2 * (1 / 480)) - 1 = 1 / 239 := by norm_num
    linarith
  have hsum : ∑ _ : Fin 4, (Real.exp (2 * (1 / 480)) - 1) / (4 : ℕ) ≤ 1 / 239 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (by norm_num)]
    exact hexp
  have hnu : TorusNearUniform (23 / 2640) (fun _ => (Real.exp (2 * (1 / 480)) - 1) / (4 : ℕ))
      (softmaxWeights s) := torusNearUniform_softmaxWeights hcl.bound (by linarith)
  set lamHat := condMeasure volume fun i x => Real.exp (s i x) with hl
  have key := fun θ => minimalMoves_edgeLogits hcl (isEGFPolicy_flow
    (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1) minimalMoves θ)
  obtain ⟨hP, hd, hac, hca, -⟩ := key
    ⟨0, MemLp.zero, fun _ => le_rfl⟩
  have hlow : ∀ x, 239 / 240 ≤ condDensity volume (fun i x => Real.exp (s i x)) x := fun x => by
    have h := Real.add_one_le_exp (-(2 * (1 / 480 : ℝ)))
    have := (hd x).1
    linarith
  refine ⟨s, hm, h0, h1, _, _, hc, hn, hcl, hnu, hsum, hP, ae_of_all _ hlow, fun θ => ?_⟩
  have hπ := isEGFPolicy_flow (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1)
    minimalMoves θ
  obtain ⟨-, -, -, -, hinv, -⟩ := key θ
  refine ⟨hinv, (hF _ ⟨θ, rfl⟩).2.2, ?_, fun Fterm _ hM => ?_⟩
  · have h := hnu.hasQuantRateWith isUnit_det_minimalMoves hasUniformTorusGap_minimalMoves hπ hP
      hinv (by norm_num : (0 : ℝ) < 239 / 240) (ae_of_all _ hlow)
    rwa [one_div_div] at h
  · have hle : ENNReal.ofReal (239 / 240) • (volume : Measure (UnitAddTorus (Fin 2))) ≤ lamHat := by
      rw [hl, condMeasure, ← withDensity_const]
      exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hlow x))
    have hr := le_ofReal_inv_smul (by norm_num) hle
    rw [inv_div] at hr
    obtain ⟨g1, g2⟩ := norm_densityDiff_le_three volume Fterm hM
    have hM' := le_smul_of_le_smul (M := 10) (Fterm := Fterm) (by simpa using hM) hr
    have hπ' : IsEGFPolicy _ (fun i => ⇑(torusMoves isUnit_det_minimalMoves
      (pairedTranslations c) i)) (softmaxWeights s) := hπ
    have hdec := hπ'.nearConst_tvMass_pushIter_le (measurePreserving_torusAffineMEquiv
      isUnit_det_minimalMoves (pairedTranslations c)) (w := fun _ => (1 / (4 : ℕ) : ℝ)) hnu.dev_ae
      (hasUniformTorusGap_minimalMoves _) (Finit := volume) (Fterm := Fterm)
      Measure.AbsolutelyContinuous.rfl (Measure.absolutelyContinuous_of_le_smul hM) g1 (1256 + 1)
    have hδ0 : 0 ≤ ∑ _ : Fin 4, (Real.exp (2 * (1 / 480)) - 1) / (4 : ℕ) :=
      Finset.sum_nonneg fun _ _ => div_nonneg
        (by linarith [Real.add_one_le_exp (2 * (1 / 480 : ℝ))]) (by norm_num)
    have hfin : (1 - 23 / 2640 + ∑ _ : Fin 4, (Real.exp (2 * (1 / 480)) - 1) / (4 : ℕ)) ^ (1256 + 1)
        * (eLpNorm (densityDiff volume volume Fterm) 2 volume).toReal ≤ 1 / 100 := by
      refine le_trans ?_ worked_count_nearUniform
      rw [mul_comm]
      gcongr
    set Q := ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1).flow
      minimalMoves θ).policy with hQdef
    have hQ := (quantitative_universality_of_tvMass_le Q lamHat hinv volume Fterm hca hM' 1256
      (hdec.trans (ENNReal.ofReal_le_ofReal hfin)))
    have hQ := isQuantSampler_of_errors_le (truncatedFlow Q lamHat _ 1256 volume Fterm) hQ.1
      hQ.2.1.le hQ.2.2.1
    have hQ' := (hQ.of_ac hac).mono (B' := ENNReal.ofReal 12623) (by
      change ((1256 : ℕ) + 1 : ℝ≥0∞) * ENNReal.ofReal _ ≤ _
      rw [show ((1256 : ℕ) + 1 : ℝ≥0∞) = ENNReal.ofReal 1257 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num))
    obtain ⟨l1, l2⟩ := hQ'.length_le (by norm_num) (by norm_num) le_rfl
    refine ⟨_, ?_, hQ', l1.trans (le_of_eq (by norm_num)), fun t ht => ?_⟩
    · rfl
    have ht' : (1262400 : ℝ) ≤ t := by exact_mod_cast ht
    exact (l2 t (by linarith)).2.trans (le_of_eq (by norm_num))

end Worked

end

end EGF
