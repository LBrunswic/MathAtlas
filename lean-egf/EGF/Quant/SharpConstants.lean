import EGF.SpectralGap.FourMovesSharp
import EGF.Alpha.DensityTails
import EGF.Quant.Families
import EGF.Quant.Alpha
import EGF.Quant.PathAverage
import EGF.Quant.LowerBound

/-!
# The worked sampling times on `𝕋²` at the gaps `1807/94400` and `(3 − 2√2)/4`

`theo:universality_tori` — `main.tex:291` (not marked: quantitative forms at two families of moves
on `𝕋²`, for the new iteration, DEC-303, DEC-305 (2); see SCOPE)

> Any affine toroidal family is a universal EGF family provided mild technical assumptions on the
> $(\Phi_i)_{i=1}^p$. (`main.tex:291`)

Notation: `λ = volume` on `𝕋²`; **ST4** EGF's minimal four moves `S^{±1}x + bᵢ`,
`T^{±1}x + bᵢ` (`minimalMoves`), **TU4** the unit shears (`burgerMoves 1 1`);
`φ = dF_init/dλ − dF_term/dλ`, `‖φ‖ = ‖φ‖_{L²(λ)}`; `δ = ∑ᵢδᵢ`. "Every translation" is every `b`.
The method is that of the files this one instantiates.

## What is proved (no `sorry`; one theorem has the cited Prop `FanJiangSunHoeffding` as hypothesis)

**Uniform weights `1/4`, every translation.** The columns `T + 1` and `𝔼τ` are at `F_init = λ`, any
probability `F_term ≤ 10λ`, `ε = 1/100`; `old` is the graduated constant.

| | old | here | declaration |
|---|---|---|---|
| ST4, gap on `L²₀(λ)` | `23/2640` | `1807/94400` | `minimalMoves_normGap_transferOp₀_sharp` |
| ST4, rate `K` (`F_init ≪ λ`, `F_term ≤ Mλ`, `φ ∈ L²(λ)`) | `2640/23 ≈ 114.8` | `94400/1807 ≈ 52.24` | `ablST4_hasQuantRate_sharp`, `minimalMoves_quantitative_universality_sharp` |
| ST4, `T + 1`; `𝔼τ ≤` | 652; `6521 + 1/200` | **296**; **`2961 + 1/200`** | `minimalMoves_worked_sharp`, `ablation_worked_sharp` |
| TU4, gap on `L²₀(λ)` | `(3 − 2√2)/8`; `51/2378` | `(3 − 2√2)/4` | `unitShears_normGap_transferOp₀_sharp` |
| TU4, rate `K` (same hypotheses) | `8(3 + 2√2)`; `2378/51 ≈ 46.6` | `4(3 + 2√2) ≈ 23.31` | `ablTU4_hasQuantRate_sharp`, `unitShears_quantitative_universality_sharp` |
| TU4, `T + 1`; `𝔼τ ≤` | 264; `2641 + 1/200` | **131**; **`1311 + 1/200`** | `unitShears_worked_sharp`, `ablation_worked_sharp` |
| `F_init = λ`, any probability `F_term ≤ 2λ`, `ε = 2⁻ᵏ`: `T + 1 ≥` | ST4 `80k` | ST4 `37k`, TU4 `17k` | `quantitative_uniform_two_sharp` |
| `B̂ = ∑‖L₀ⁿ‖ ≤` | ST4 `2640/23` | ST4 `94400/1807`, TU4 `4(3 + 2√2)` | `B_le_sharp`, `HasUniformTorusGap.green` |
| factor `(1 + c)/(1 − c)` of the variance of `∑_{j<n} g(X_j)`: stationary start, `g ∈ L²(λ)` measurable of mean zero | ST4 `5257/23 ≈ 228.57` | ST4 `186993/1807 ≈ 103.48`, TU4 `23 + 16√2 ≈ 45.63` | `pathAlpha_sharp`, `chain_variance_le_sharp` |
| ST4, `ν ≤ 2λ` a probability start, `f` measurable, `\|f\| ≤ 1`: burn-in; `n ≥`; mean square error | 476; 820; `229.6/n` | 216; 169; `104.5/n` | `minimalMoves_mse_two_sharp`, `minimalMoves_mse_halfTorus_sharp` |
| ST4, `1/γ_ps` | `≤ 57.643` | `< 26.374` | `minimalMoves_pseudoSpectralGap_sharp` |
| ST4, sample size factor, `ν ≤ Mλ` a probability start, `f` measurable into `[a, b]`, **under `FanJiangSunHoeffding`** | `5257/46 ≈ 114.28` | `186993/3614 ≈ 51.74` | `minimalMoves_sample_size_sharp` |

**State-dependent weights at ST4** (`EGF.Quant.Alpha`; `(r, D, K)` of `HasQuantRateWith`: budget
`rM K log⁺(D‖φ‖/ε)` for probabilities `F_init ≪ λ`, `F_term ≤ Mλ` with `φ ∈ L²(λ)`), for every
parameter of an affine toroidal model whose head is in the class
(`affineToroidalFamily_alpha_hasQuantRate` at `g = 1807/94400`; with `K log(D‖φ‖/ε)` rounded up to
an integer, `affineToroidalFamily_minimalMoves_quant_sharp`); the last two columns at
one non-constant head per
class (`exists_nonconstant_…_worked_sharp`), `F_init = λ`, any probability `F_term ≤ 10λ`,
`ε = 1/100`:

| class | `(r, D)` | `K`, old | `K`, here | `𝔼τ ≤`, old | `𝔼τ ≤`, here |
|---|---|---|---|---|---|
| (1) `λ`-preserving, `αᵢ ≥ a > 0`; every translation | `(1, 1)` | `660/(23a)` | `23600/(1807a)` | `13071 + 1/200` | **`5941 + 1/200`** (`a = 1/8`) |
| (2) softmax of edge-symmetric logits in `[−B, B]`; paired translations | `(e^{2B}, e^B)` | `(2640/23)e^{2B}` | `(94400/1807)e^{2B}` | `27721 + 1/200` | **`12601 + 1/200`** (`e^{2B} = 2`) |
| (3) `\|αᵢ − 1/4\| ≤ δᵢ` a.e., **and an invariant probability `hλ` with `h ≥ m > 0` a.e.**; every translation | `(1/m, 1)` | `1/(23/2640 − δ)`, `δ < 23/2640` | `1/(1807/94400 − δ)`, `δ < 1807/94400` | `12624 + 1/200` | **`3807 + 1/200`** (edge-symmetric logits in `[−1/480, 1/480]`, paired translations) |

| | |
|---|---|
| `exists_nonconstant_nearUniform_sharp` | class 3 grew: at every translation and every `0 < t < 1807/94400`, a continuous non-constant head with `δ = t`, `λπ ≠ λ`, which for `t ≥ 23/2640` is in the old class for no `δ` |
| `affineToroidalFamily_minimalMoves_quant_nearUniform_sharp` | class 3 without a bound on `h`, for the targets `F_term ≤ M̂λ̂`, `λ̂` the invariant probability `≪ λ`; `F_init ≪ λ`, `φ ∈ L²(λ)`, `δ < 1807/94400` |
| `minimalMoves_nearUniform_of_logits_sharp` | softmax weights of logits `\|sᵢ\| ≤ 1/107` satisfy `δ < 1807/94400` (old: `1/240`, `23/2640`) |
| `minimalMoves_alpha_gaps_sharp` | the operator gaps of classes 1 and 2, `1807a/23600` and `e^{−2B}·1807/94400`, and `‖h − 1‖₂ ≤ δ/(1807/94400 − δ)` in class 3 |
| `hasUniformTorusGap_unitShears_sharp`, `affineToroidalFamily_unitShears_hasQuantRate_sharp` | the three classes at TU4, same hypotheses, `g = (3 − 2√2)/4` |
| `two_sided_sharp`, `uniform_side_by_side_sharp`, `nonconstant_side_by_side_sharp` | beside the lower bounds of `EGF.Quant.LowerBound`, `F_init = λ`; the first: uniform weights, target `ν_M`, every `M ≥ 1`, `ε ∈ (0, 1]`; the others, target `ν₁₀`, `ε = 1/100`: ST4 and TU4 at uniform weights `[5.3955, 2961.005]` and `[5.3955, 1311.005]`, one non-constant head in each of the classes 1 (`a = 1/8`), 2 (`e^{2B} = 2`), 3 (logits in `[−1/480, 1/480]`) at ST4, the last two at paired translations, `[5.3955, 5941.005]`, `[2.94525, 12601.005]`, `[5.375, 3807.005]` |

## Hypothesis checklist

| paper | here |
|---|---|
| affine toroidal family, "mild technical assumptions" | ⚠ strengthened: `d = 2`, the two families ST4 and TU4 (the generic lemmas: any `d`, `p`, moves with a `HasUniformTorusGap`) |
| softmax head | ⚠ strengthened: uniform weights, or a head in one of the three classes; ⚠ added in class 3 for the targets `F_term ≤ Mλ`: an invariant probability `hλ` with `h ≥ m > 0` a.e. |
| `F_init, F_term ≪ λ` | ⚠ strengthened: `φ ∈ L²(λ)` and `F_term ≤ Mλ`; in the worked numbers `F_init = λ`, `M = 10` |
| the outflow is the model's scalar head | ⚠ changed: some finite `F_out ≪ λ`, not claimed to lie in a model class |

## SCOPE (disclosed)

`theo:universality_tori` is not marked; no corrections entry. The numbers are upper bounds from
certified contractions, not the samplers' true lengths. Sharper since, in `EGF.Quant.UniformCost`:
ST4 at uniform weights, same data, `𝔼τ ≤ 2229.51` (`EGF.minimalMoves_worked_clipped`); at zero
translations, for the centred square in place of `ν₁₀`, also `𝔼τ ≥ 33.129`
(`EGF.square_side_by_side`). `296` and `131` are the least `T + 1` that
the bound `3cᵀ⁺¹ ≤ 1/100` certifies; the general formula gives `298` and `133` (`ceil_sharp`).
`1/200` is half of `ε`. Class 3's budget, below `3805.9`, is rounded up to `3806`. The heads of the
worked numbers are those of `EGF.Quant.Alpha`; that of class 3 was already in the old class. No
non-constant head is exhibited at TU4. The other families of `EGF.Quant.Families` keep their
constants there. `EGF.Quant.LInfty`'s bound on `‖(I − L₀)⁻¹‖` is sharpened by
`HasUniformTorusGap.green`; the gap of `EGF.Quant.ExactGeneric` at constant weights is not restated.
Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-sharp-constants` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

noncomputable section

/-! ## (0) The two gaps -/

section Gaps

/-- **The unit shears as an input of the three classes**: `‖P_u|L²₀(λ; ℝ)‖ ≤ 1 − (3 − 2√2)/4`,
uniform weights `1/4`, every translation (`unitShears_normGap_sharp`; `(1 + 2√2)/4`). The graduated
`hasUniformTorusGap_burgerMoves` has `(3 − 2√2)/8` there. -/
theorem hasUniformTorusGap_unitShears_sharp :
    HasUniformTorusGap (isUnit_det_burgerMoves 1 1) ((3 - 2 * Real.sqrt 2) / 4) :=
  hasUniformTorusGap_of_complex _ (c := (1 + 2 * Real.sqrt 2) / 4)
    (by linarith [sqrt_two_bounds_four.2]) (by ring) unitShears_normGap_sharp

/-- `0 < (3 − 2√2)/4 ≤ 1/4`, and `1/((3 − 2√2)/4) = 4(3 + 2√2) ≈ 23.314`. -/
theorem unitShearsGap_mem : 0 < (3 - 2 * Real.sqrt 2) / 4 ∧
    (3 - 2 * Real.sqrt 2) / 4 ≤ 1 / (4 : ℕ) ∧
    1 / ((3 - 2 * Real.sqrt 2) / 4) = 4 * (3 + 2 * Real.sqrt 2) ∧
    (23313 / 1000 : ℝ) < 4 * (3 + 2 * Real.sqrt 2) ∧
    4 * (3 + 2 * Real.sqrt 2) < 23314 / 1000 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds_four
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : 0 < 3 - 2 * Real.sqrt 2 := by linarith
  refine ⟨by linarith, by push_cast; linarith, ?_, by linarith, by linarith⟩
  rw [div_eq_iff (by linarith)]
  linear_combination 4 * h

/-- `1807/94400 ≤ 1/4`. -/
theorem minimalSharpGap_le : (1807 / 94400 : ℝ) ≤ 1 / (4 : ℕ) := by norm_num

variable {d p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ}

/-- **The transfer of the uniform kernel**: a uniform torus gap `g` gives `‖L₀|L²₀(λ)‖ ≤ 1 − g`,
every translation. -/
theorem HasUniformTorusGap.normGap_transferOp₀ [NeZero p] {hA : ∀ i, IsUnit (A i).det} {g : ℝ}
    (hg : HasUniformTorusGap hA g) (b : Fin p → UnitAddTorus (Fin d)) :
    NormGap (transferOp₀ (torusUniformKernel A b) volume (bind_torusUniformKernel hA b))
      (1 - g) := by
  have h : PowContraction (markovOp₀ ℂ (fun _ : Fin p => 1 / (p : ℝ))
      (fun i => measurePreserving_torusAffine (hA i) (b i))) 1 (1 - g) := by
    rw [PowContraction, norm_markovOp₀_pow_complex, pow_one]
    exact hg b
  have h' := powContraction_transferOp₀_torusUniformKernel hA b h
  rwa [PowContraction, pow_one] at h'

end Gaps

/-! ## (1), (2) Uniform weights: the rate, the step count, the worked numbers -/

section Uniform

variable {d p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin d) (Fin d) ℤ} {hA : ∀ i, IsUnit (A i).det}
  {g : ℝ}

/-- **Uniform weights, a uniform torus gap `g > 0`**: rate `1/g`, every translation. -/
theorem HasUniformTorusGap.hasQuantRate (hg0 : 0 < g) (hg : HasUniformTorusGap hA g)
    (b : Fin p → UnitAddTorus (Fin d)) :
    HasQuantRate (torusUniformKernel A b) volume (1 / g) := by
  have h := hasQuantRate_of_powContraction _ _ (bind_torusUniformKernel hA b) one_pos
    (by linarith) (hg.normGap_transferOp₀ b).powContraction_one
  rwa [Nat.cast_one, sub_sub_cancel] at h

/-- `(1/g) log(a/ε) ≤ n` gives `a (1 − g)ⁿ ≤ ε`. -/
theorem mul_one_sub_pow_le {a g ε : ℝ} (ha : 0 ≤ a) (hg0 : 0 < g) (hg1 : 0 ≤ 1 - g) (hε : 0 < ε)
    {n : ℕ} (h : 1 / g * Real.log (a / ε) ≤ n) : a * (1 - g) ^ n ≤ ε := by
  rcases ha.eq_or_lt with rfl | h0
  · rw [zero_mul]; exact hε.le
  have h1 : (1 - g) ^ n ≤ Real.exp (-Real.log (a / ε)) := by
    refine (pow_le_pow_left₀ hg1 (Real.one_sub_le_exp_neg g) n).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [one_div, inv_mul_le_iff₀ hg0] at h
    linarith
  calc a * (1 - g) ^ n ≤ a * Real.exp (-Real.log (a / ε)) := by gcongr
    _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- **The truncated outflow at an explicit step count**, uniform weights, a uniform torus gap
`g > 0`, every translation, probabilities `F_init ≪ λ`, `F_term ≤ Mλ` with `φ ∈ L²(λ)`:
`T + 1 ≥ (1/g) log(‖φ‖₂/ε)` gives the certificate `IsQuantSampler` at
length budget `(T + 1)M` for the flow of the truncated outflow, whose mass is exactly
`(T + 1)M`. -/
theorem HasUniformTorusGap.quantitative_universality (hg0 : 0 < g) (hg : HasUniformTorusGap hA g)
    (b : Fin p → UnitAddTorus (Fin d)) (Finit Fterm : Measure (UnitAddTorus (Fin d)))
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] (hinit : Finit ≪ volume) {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • volume) (hL2 : MemLp (densityDiff volume Finit Fterm) 2 volume)
    {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (hT : 1 / g * Real.log ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε)
      ≤ T + 1) :
    IsQuantSampler (truncatedFlow (torusUniformKernel A b) volume M T Finit Fterm) volume Finit
        Fterm (ENNReal.ofReal ε) (((T : ℝ≥0∞) + 1) * M) ∧
      (truncatedFlow (torusUniformKernel A b) volume M T Finit Fterm).outflow Set.univ
        = ((T : ℝ≥0∞) + 1) * M := by
  have hn := hg.normGap_transferOp₀ b
  have hg1 : 0 ≤ 1 - g := (norm_nonneg (transferOp₀ (torusUniformKernel A b) volume
    (bind_torusUniformKernel hA b))).trans hn
  have hinv := bind_torusUniformKernel hA b
  refine ⟨isQuantSampler_truncatedFlow _ volume hinv hinit hM hL2 one_pos hn.powContraction_one
    le_rfl (T + 1) T ?_ (one_mul _).symm, truncatedOutflow_univ _ volume hinv Finit Fterm hM T⟩
  exact mul_one_sub_pow_le ENNReal.toReal_nonneg hg0 hg1 hε
    (by push_cast; exact hT)

/-- **(1) EGF's minimal four moves**, uniform weights, every translation, probabilities
`F_init ≪ λ`, `F_term ≤ Mλ` with `φ ∈ L²(λ)`:
`T + 1 ≥ (94400/1807) log(‖φ‖₂/ε)` steps suffice (`94400/1807 ≈ 52.24`; `2640/23 ≈ 114.8` in
`minimalMoves_quantitative_universality`). `IsQuantSampler` contains the conclusions of
that theorem, and adds `τ < ∞` a.s. and the cost of stopping at any `t`. -/
theorem minimalMoves_quantitative_universality_sharp (b : Fin 4 → UnitAddTorus (Fin 2))
    (Finit Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Finit]
    [IsProbabilityMeasure Fterm] (hinit : Finit ≪ volume) {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • volume) (hL2 : MemLp (densityDiff volume Finit Fterm) 2 volume)
    {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (hT : 94400 / 1807
      * Real.log ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε) ≤ T + 1) :
    IsQuantSampler (truncatedFlow (torusUniformKernel minimalMoves b) volume M T Finit Fterm)
        volume Finit Fterm (ENNReal.ofReal ε) (((T : ℝ≥0∞) + 1) * M) ∧
      (truncatedFlow (torusUniformKernel minimalMoves b) volume M T Finit Fterm).outflow Set.univ
        = ((T : ℝ≥0∞) + 1) * M :=
  hasUniformTorusGap_minimalMoves_sharp.quantitative_universality (by norm_num) b Finit Fterm
    hinit hM hL2 hε T (by rwa [one_div_div])

/-- **(2) The unit shears**, uniform weights, every translation, probabilities `F_init ≪ λ`,
`F_term ≤ Mλ` with `φ ∈ L²(λ)`: `T + 1 ≥ 4(3 + 2√2) log(‖φ‖₂/ε)`
steps suffice (`4(3 + 2√2) ≈ 23.31`, half of the `8/(3 − 2√2)` of
`burgerMoves_quantitative_universality`). -/
theorem unitShears_quantitative_universality_sharp (b : Fin 4 → UnitAddTorus (Fin 2))
    (Finit Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Finit]
    [IsProbabilityMeasure Fterm] (hinit : Finit ≪ volume) {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • volume) (hL2 : MemLp (densityDiff volume Finit Fterm) 2 volume)
    {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (hT : 4 * (3 + 2 * Real.sqrt 2)
      * Real.log ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε) ≤ T + 1) :
    IsQuantSampler (truncatedFlow (torusUniformKernel (burgerMoves 1 1) b) volume M T Finit Fterm)
        volume Finit Fterm (ENNReal.ofReal ε) (((T : ℝ≥0∞) + 1) * M) ∧
      (truncatedFlow (torusUniformKernel (burgerMoves 1 1) b) volume M T Finit Fterm).outflow
        Set.univ = ((T : ℝ≥0∞) + 1) * M :=
  hasUniformTorusGap_unitShears_sharp.quantitative_universality unitShearsGap_mem.1 b Finit Fterm
    hinit hM hL2 hε T (by rwa [unitShearsGap_mem.2.2.1])

/-- **(1) ST4, the minimal four moves**, uniform weights, every translation: rate
`94400/1807 ≈ 52.24` (`2640/23 ≈ 114.8` in `ablST4_hasQuantRate`). -/
theorem ablST4_hasQuantRate_sharp (b : Fin 4 → UnitAddTorus (Fin 2)) :
    HasQuantRate (torusUniformKernel ablST4.A b) volume (94400 / 1807) := by
  have h := hasUniformTorusGap_minimalMoves_sharp.hasQuantRate (by norm_num) b
  rwa [one_div_div, ← ablST4_A] at h

/-- **(2) TU4, the unit shears**, uniform weights, every translation: rate
`4(3 + 2√2) ≈ 23.31` (`2378/51 ≈ 46.6` in `ablTU4_hasQuantRate`). -/
theorem ablTU4_hasQuantRate_sharp (b : Fin 4 → UnitAddTorus (Fin 2)) :
    HasQuantRate (torusUniformKernel ablTU4.A b) volume (4 * (3 + 2 * Real.sqrt 2)) := by
  have h := hasUniformTorusGap_unitShears_sharp.hasQuantRate unitShearsGap_mem.1 b
  rwa [unitShearsGap_mem.2.2.1, ← ablTU4_A] at h

/-- **Uniform start, `F_term ≤ 2λ`, `ε = 2⁻ᵏ`**, uniform weights, a gap `g` with `log 2 ≤ m g`:
`T + 1 ≥ m k` steps, budget `2(T + 1)`. -/
theorem HasUniformTorusGap.uniform_two (hg0 : 0 < g) (hg : HasUniformTorusGap hA g) {m : ℕ}
    (hm : Real.log 2 ≤ m * g) (b : Fin p → UnitAddTorus (Fin d))
    (Fterm : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure Fterm]
    (hM : Fterm ≤ (2 : ℝ≥0∞) • volume) (k T : ℕ) (hT : m * k ≤ T + 1) :
    IsQuantSampler (truncatedFlow (torusUniformKernel A b) volume 2 T volume Fterm) volume volume
      Fterm (ENNReal.ofReal ((1 / 2) ^ k)) (((T : ℝ≥0∞) + 1) * 2) := by
  have hM' : Fterm ≤ ((2 : ℝ≥0) : ℝ≥0∞) • volume := by rw [ENNReal.coe_ofNat]; exact hM
  obtain ⟨hmem, hN⟩ := eLpNorm_densityDiff_self_le volume Fterm hM'
  have hN1 : (eLpNorm (densityDiff volume volume Fterm) 2 volume).toReal ≤ 1 :=
    hN.trans (le_of_eq (by norm_num))
  have hlog : Real.log ((eLpNorm (densityDiff volume volume Fterm) 2 volume).toReal / (1 / 2) ^ k)
      ≤ k * Real.log 2 := by
    rcases (ENNReal.toReal_nonneg :
      0 ≤ (eLpNorm (densityDiff volume volume Fterm) 2 volume).toReal).eq_or_lt with h0 | h0
    · rw [← h0, zero_div, Real.log_zero]
      exact mul_nonneg k.cast_nonneg (Real.log_nonneg one_le_two)
    · rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      rw [one_div, inv_pow, div_inv_eq_mul]
      exact mul_le_of_le_one_left (by positivity) hN1
  have h := (hg.quantitative_universality hg0 b volume Fterm .rfl hM' hmem
    (ε := (1 / 2) ^ k) (by positivity) T ?_).1
  · simpa using h
  · rw [one_div, inv_mul_le_iff₀ hg0]
    have hT' : (m : ℝ) * k ≤ T + 1 := by exact_mod_cast hT
    calc _ ≤ k * Real.log 2 := hlog
      _ ≤ k * (m * g) := by gcongr
      _ = g * (m * k) := by ring
      _ ≤ _ := by gcongr

/-- **`F_init = λ`, `F_term ≤ 2λ`, `ε = 2⁻ᵏ`**, uniform weights, every translation: `T + 1 ≥ 37k`
steps for the minimal four moves (`80k` in `minimalMoves_quantitative_uniform_two`) and `17k` for
the unit shears, at length budget `2(T + 1)`: `𝔼τ ≤ 2(T + 1) + 1 + 2⁻ᵏ/2`. -/
theorem quantitative_uniform_two_sharp (b : Fin 4 → UnitAddTorus (Fin 2))
    (Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Fterm]
    (hM : Fterm ≤ (2 : ℝ≥0∞) • volume) (k T : ℕ) :
    (37 * k ≤ T + 1 →
      IsQuantSampler (truncatedFlow (torusUniformKernel minimalMoves b) volume 2 T volume Fterm)
        volume volume Fterm (ENNReal.ofReal ((1 / 2) ^ k)) (((T : ℝ≥0∞) + 1) * 2)) ∧
    (17 * k ≤ T + 1 →
      IsQuantSampler
        (truncatedFlow (torusUniformKernel (burgerMoves 1 1) b) volume 2 T volume Fterm)
        volume volume Fterm (ENNReal.ofReal ((1 / 2) ^ k)) (((T : ℝ≥0∞) + 1) * 2)) := by
  have l2 := Real.log_two_lt_d9
  refine ⟨fun hT => hasUniformTorusGap_minimalMoves_sharp.uniform_two (by norm_num) (m := 37) ?_ b
    Fterm hM k T hT, fun hT => hasUniformTorusGap_unitShears_sharp.uniform_two unitShearsGap_mem.1
    (m := 17) ?_ b Fterm hM k T hT⟩
  · norm_num at l2 ⊢; linarith
  · have := sqrt_two_bounds_four.2
    norm_num at l2 ⊢; linarith

/-! ### `F_init = λ`, `F_term ≤ 10λ`, `ε = 1/100` -/

set_option exponentiation.threshold 1000 in
/-- `3 (92593/94400)^296 ≤ 1/100 < 3 (92593/94400)^295`: with the certified contraction and
`‖φ‖₂ ≤ 3`, `T + 1 = 296` is the least number of terms the bound certifies. -/
theorem worked_count_minimalMoves_sharp :
    3 * (1 - 1807 / 94400 : ℝ) ^ 296 ≤ 1 / 100 ∧
      1 / 100 < 3 * (1 - 1807 / 94400 : ℝ) ^ 295 := by
  constructor <;> norm_num

set_option exponentiation.threshold 1000 in
/-- `3 ((1 + 2√2)/4)^131 ≤ 1/100 < 3 ((1 + 2√2)/4)^130`: the least count for the unit shears. -/
theorem worked_count_unitShears_sharp :
    3 * (1 - (3 - 2 * Real.sqrt 2) / 4) ^ 131 ≤ 1 / 100 ∧
      1 / 100 < 3 * (1 - (3 - 2 * Real.sqrt 2) / 4) ^ 130 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds_four
  constructor
  · have h : (1 - (3 - 2 * Real.sqrt 2) / 4) ^ 131 ≤ (95711 / 100000 : ℝ) ^ 131 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
    norm_num
  · have h : (95710 / 100000 : ℝ) ^ 130 ≤ (1 - (3 - 2 * Real.sqrt 2) / 4) ^ 130 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
    norm_num

/-- **The worked bundle from a uniform torus gap**, uniform weights, every translation,
`F_init = λ`, any probability `F_term ≤ 10λ`, `ε = 1/100`: `3(1 − g)^{T+1} ≤ 1/100` gives the
conclusions of `minimalMoves_worked` at `T`. -/
theorem HasUniformTorusGap.worked (hg : HasUniformTorusGap hA g) (T : ℕ)
    (hk : 3 * (1 - g) ^ (T + 1) ≤ 1 / 100) (b : Fin p → UnitAddTorus (Fin d))
    (Fterm : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure Fterm]
    (hM : Fterm ≤ (10 : ℝ≥0∞) • volume) :
    let π := torusUniformKernel A b
    let F := truncatedFlow π volume 10 T volume Fterm
    let P := F.pathLaw volume (virtualTerm π F.outflow volume Fterm)
    F.outflow ≪ volume ∧ F.outflow Set.univ = ((T : ℝ≥0∞) + 1) * 10 ∧
    initialError π F.outflow volume Fterm Set.univ
      + terminalError π F.outflow volume Fterm Set.univ ≤ ENNReal.ofReal (1 / 100) ∧
    P {ω | stopTime ω = ⊤} = 0 ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (10 * (T + 1) + 1 + 1 / 200) ∧
    tvDist (P.map sampledState) Fterm ≤ ENNReal.ofReal (1 / 100) ∧
    ∀ t : ℕ, 1000 * (T + 1) + 100 ≤ t →
      P {ω | (t : ℕ∞) < stopTime ω} ≤ ENNReal.ofReal (1 / 100) ∧
      tvDist (P.map (truncatedSample t)) Fterm ≤ ENNReal.ofReal (2 / 100) := by
  obtain ⟨g1, g2⟩ := norm_densityDiff_le_three volume Fterm hM
  have h := isQuantSampler_truncatedFlow (M := 10) _ volume (bind_torusUniformKernel hA b)
    Measure.AbsolutelyContinuous.rfl (by simpa using hM) g1 one_pos
    (hg.normGap_transferOp₀ b).powContraction_one g2 (T + 1) T hk (one_mul _).symm
  have h' : IsQuantSampler (truncatedFlow (torusUniformKernel A b) volume 10 T volume Fterm)
      volume volume Fterm (ENNReal.ofReal (1 / 100)) ((T + 1 : ℕ) * 10) := by simpa using h
  obtain ⟨w1, w2⟩ := h'.worked
  obtain ⟨h1, -, h3, h4, -, h6, -⟩ := h'
  refine ⟨h1, ?_, h3, h4, w1.trans (le_of_eq (by push_cast; rfl)), h6, w2⟩
  have hu := truncatedOutflow_univ (M := 10) _ volume (bind_torusUniformKernel hA b) volume Fterm
    (by simpa using hM) T
  exact hu.trans (by simp)

/-- **(1) The worked numbers on `𝕋²`, minimal four moves**, uniform weights, every translation,
`F_init = λ`, any probability `F_term ≤ 10λ`, `ε = 1/100`: the truncated outflow with
`T + 1 = 296` terms has mass `2960`, defect `≤ 1/100`, `τ < ∞` a.s., **`𝔼τ ≤ 2961 + 1/200`**,
`TV(s_τ, F_term) ≤ 1/100`; stopping at any `t ≥ 296 100` adds at most `1/100`
(`minimalMoves_worked`: `652`, `6521 + 1/200`, `652 100`). -/
theorem minimalMoves_worked_sharp (b : Fin 4 → UnitAddTorus (Fin 2))
    (Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Fterm]
    (hM : Fterm ≤ (10 : ℝ≥0∞) • volume) :
    let π := torusUniformKernel minimalMoves b
    let F := truncatedFlow π volume 10 295 volume Fterm
    let P := F.pathLaw volume (virtualTerm π F.outflow volume Fterm)
    F.outflow ≪ volume ∧ F.outflow Set.univ = 2960 ∧
    initialError π F.outflow volume Fterm Set.univ
      + terminalError π F.outflow volume Fterm Set.univ ≤ ENNReal.ofReal (1 / 100) ∧
    P {ω | stopTime ω = ⊤} = 0 ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (2961 + 1 / 200) ∧
    tvDist (P.map sampledState) Fterm ≤ ENNReal.ofReal (1 / 100) ∧
    ∀ t : ℕ, 296100 ≤ t → P {ω | (t : ℕ∞) < stopTime ω} ≤ ENNReal.ofReal (1 / 100) ∧
      tvDist (P.map (truncatedSample t)) Fterm ≤ ENNReal.ofReal (2 / 100) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hasUniformTorusGap_minimalMoves_sharp.worked 295
    worked_count_minimalMoves_sharp.1 b Fterm hM
  exact ⟨h1, h2.trans (by norm_num), h3, h4, h5.trans (le_of_eq (by norm_num)), h6,
    fun t ht => h7 t (by omega)⟩

/-- **(2) The worked numbers on `𝕋²`, unit shears (TU4)**, same data: `T + 1 = 131` terms, mass
`1310`, **`𝔼τ ≤ 1311 + 1/200`**, truncation at any `t ≥ 131 100` (`ablation_worked`: `264` terms,
hence `2641 + 1/200`). -/
theorem unitShears_worked_sharp (b : Fin 4 → UnitAddTorus (Fin 2))
    (Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Fterm]
    (hM : Fterm ≤ (10 : ℝ≥0∞) • volume) :
    let π := torusUniformKernel (burgerMoves 1 1) b
    let F := truncatedFlow π volume 10 130 volume Fterm
    let P := F.pathLaw volume (virtualTerm π F.outflow volume Fterm)
    F.outflow ≪ volume ∧ F.outflow Set.univ = 1310 ∧
    initialError π F.outflow volume Fterm Set.univ
      + terminalError π F.outflow volume Fterm Set.univ ≤ ENNReal.ofReal (1 / 100) ∧
    P {ω | stopTime ω = ⊤} = 0 ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (1311 + 1 / 200) ∧
    tvDist (P.map sampledState) Fterm ≤ ENNReal.ofReal (1 / 100) ∧
    ∀ t : ℕ, 131100 ≤ t → P {ω | (t : ℕ∞) < stopTime ω} ≤ ENNReal.ofReal (1 / 100) ∧
      tvDist (P.map (truncatedSample t)) Fterm ≤ ENNReal.ofReal (2 / 100) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hasUniformTorusGap_unitShears_sharp.worked 130
    worked_count_unitShears_sharp.1 b Fterm hM
  exact ⟨h1, h2.trans (by norm_num), h3, h4, h5.trans (le_of_eq (by norm_num)), h6,
    fun t ht => h7 t (by omega)⟩

set_option exponentiation.threshold 1000 in
/-- **The counts of the general formula** through `log(1/c) ≥ 1 − c`, at `‖φ‖₂ = 3`, `ε = 1/100`:
`⌈(94400/1807) log 300⌉ = 298` and `⌈4(3 + 2√2) log 300⌉ = 133`, against `296` and `131` from `c`
itself (`ceil_minimalMoves`: `655` against `652`). -/
theorem ceil_sharp : ⌈(94400 / 1807 : ℝ) * Real.log (3 / (1 / 100))⌉₊ = 298 ∧
    ⌈4 * (3 + 2 * Real.sqrt 2) * Real.log (3 / (1 / 100))⌉₊ = 133 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have h1 := log_three_hundred_bounds.1
  have h2 : Real.log 300 ≤ 395 / 48 * Real.log 2 := by
    have h : Real.log ((300 : ℝ) ^ 48) ≤ Real.log ((2 : ℝ) ^ 395) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have b1 : (5699 / 1000 : ℝ) ≤ Real.log 300 := by norm_num at l1 ⊢; linarith
  have b2 : Real.log 300 ≤ 57042 / 10000 := by norm_num at l2 ⊢; linarith
  obtain ⟨-, -, -, k1, k2⟩ := unitShearsGap_mem
  rw [show (3 / (1 / 100) : ℝ) = 300 by norm_num, Nat.ceil_eq_iff (by norm_num),
    Nat.ceil_eq_iff (by norm_num)]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; nlinarith
  · push_cast; nlinarith

/-- **The two rows of `ablation_worked` that change**: ST4 with `296` terms (`652`), TU4 with `131`
(`264`); uniform weights, every translation, `F_init = λ`, `F_term ≤ 10λ`, `ε = 1/100`. -/
theorem ablation_worked_sharp (Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Fterm]
    (hM : Fterm ≤ (10 : ℝ≥0∞) • volume) :
    (∀ b, HasQuantSampler (torusUniformKernel ablST4.A b) volume volume Fterm
      (ENNReal.ofReal (1 / 100)) ((296 : ℕ) * 10)) ∧
    ∀ b, HasQuantSampler (torusUniformKernel ablTU4.A b) volume volume Fterm
      (ENNReal.ofReal (1 / 100)) ((131 : ℕ) * 10) := by
  constructor <;> intro b
  · exact ⟨_, rfl, TorusFamily.worked ablST4_valid (fun _ => by norm_num [ablST4]) b one_pos
      (ablST4_sharp.1 b).powContraction_one 296 295
      (le_trans (le_of_eq (by norm_num)) worked_count_minimalMoves_sharp.1) rfl Fterm hM⟩
  · exact ⟨_, rfl, TorusFamily.worked ablTU4_valid (fun _ => by norm_num [ablTU4]) b one_pos
      (ablTU4_sharp.1 b).powContraction_one 131 130
      (le_trans (le_of_eq (by ring)) worked_count_unitShears_sharp.1) rfl Fterm hM⟩

end Uniform

/-! ## (3) The three classes of state-dependent weights -/

section Alpha

/-! ### The worked sampler, in one predicate -/

/-- **The worked sampler of a policy `π` from `F_init = λ` at `ε = 1/100`**: every probability
`F_term ≤ 10λ` is reached by a flow of policy `π` with length budget `y` (`IsQuantSampler`: defect
`≤ 1/100`, `τ < ∞` a.s., `TV(s_τ, F_term) ≤ 1/100`), `𝔼τ ≤ y + 1 + 1/200`, and stopping at any
`t ≥ t₀` is within `2/100` of `F_term`. The outflow is some finite measure `≪ λ`; it is not claimed
to lie in a model class. -/
def HasWorkedSampler {S : Type*} [MeasurableSpace S] (π : Kernel S S) (lam : Measure S) (y : ℝ)
    (t₀ : ℕ) : Prop :=
  ∀ (Fterm : Measure S) [IsProbabilityMeasure Fterm], Fterm ≤ (10 : ℝ≥0∞) • lam →
    ∃ F : GenerativeFlow S, F.policy = π ∧
      IsQuantSampler F lam lam Fterm (ENNReal.ofReal (1 / 100)) (ENNReal.ofReal y) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞)
          ∂(F.pathLaw lam (virtualTerm F.policy F.outflow lam Fterm))
        ≤ ENNReal.ofReal (y + 1 + 1 / 200) ∧
      ∀ t : ℕ, t₀ ≤ t →
        tvDist ((F.pathLaw lam (virtualTerm F.policy F.outflow lam Fterm)).map
          (truncatedSample t)) Fterm ≤ ENNReal.ofReal (2 / 100)

theorem hasWorkedSampler_of {S : Type*} [MeasurableSpace S] {π : Kernel S S} {lam : Measure S}
    {y : ℝ} {t₀ : ℕ} (hy : 0 ≤ y) (ht : 100 * (y + 1) + 1 / 2 ≤ t₀ + 1)
    (h : ∀ (Fterm : Measure S) [IsProbabilityMeasure Fterm], Fterm ≤ (10 : ℝ≥0∞) • lam →
      HasQuantSampler π lam lam Fterm (ENNReal.ofReal (1 / 100)) (ENNReal.ofReal y)) :
    HasWorkedSampler π lam y t₀ := by
  intro Fterm _ hM
  obtain ⟨F, hF, hQ⟩ := h Fterm hM
  obtain ⟨l1, l2⟩ := hQ.length_le (by norm_num) hy le_rfl
  refine ⟨F, hF, hQ, l1.trans (le_of_eq (by norm_num)), fun t htt => ?_⟩
  have h' : (t₀ : ℝ) ≤ t := by exact_mod_cast htt
  exact (l2 t (by linarith)).2.trans (le_of_eq (by norm_num))

/-- **Worked sampler from an invariant probability `λ̂ ≪ λ` with `λ ≤ r λ̂`** and a contraction `c`
on `L²₀(λ̂)`: `√r · 3 cᵏ ≤ 1/100` gives the budget `10 r k`. -/
theorem hasWorkedSampler_of_dominated {S : Type*} [MeasurableSpace S] (π : Kernel S S)
    [IsMarkovKernel π] {lam lamHat : Measure S} [IsProbabilityMeasure lam]
    [IsProbabilityMeasure lamHat] (hinv : lamHat.bind π = lamHat) (hac : lamHat ≪ lam) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : lam ≤ ENNReal.ofReal r • lamHat) {c : ℝ}
    (hc : NormGap (transferOp₀ π lamHat hinv) c) {k t₀ : ℕ}
    (hk : Real.sqrt r * 3 * c ^ k ≤ 1 / 100) (hk0 : 0 < k)
    (ht : 100 * (r * 10 * k + 1) + 1 / 2 ≤ (t₀ : ℝ) + 1) :
    HasWorkedSampler π lam (r * 10 * k) t₀ := by
  refine hasWorkedSampler_of (by positivity) ht fun Fterm _ hM => ?_
  obtain ⟨T, rfl⟩ : ∃ T, k = T + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g1, g2⟩ := norm_densityDiff_le_three lam Fterm hM
  have hN := eLpNorm_densityDiff_le_sqrt_mul hr (Finit := lam) (Fterm := Fterm)
    Measure.AbsolutelyContinuous.rfl (Measure.absolutelyContinuous_of_le_smul hM)
  have htop : ENNReal.ofReal (Real.sqrt r) * eLpNorm (densityDiff lam lam Fterm) 2 lam ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top g1.2.ne
  have hN' := ENNReal.toReal_mono htop hN
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg r)] at hN'
  have hφm : Measurable (densityDiff lamHat lam Fterm) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
      (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hQ := isQuantSampler_truncatedFlow _ lamHat hinv
    (Measure.absolutelyContinuous_of_le_smul hr)
    (le_smul_of_le_smul (M := 10) (by simpa using hM) hr)
    ⟨hφm.aestronglyMeasurable, hN.trans_lt htop.lt_top⟩ one_pos hc.powContraction_one
    (hN'.trans (mul_le_mul_of_nonneg_left g2 (Real.sqrt_nonneg r))) (T + 1) T hk
    (one_mul _).symm
  refine ⟨_, rfl, (hQ.of_ac hac).mono (le_of_eq ?_)⟩
  rw [show ((T : ℝ≥0∞) + 1) = ENNReal.ofReal ((T + 1 : ℕ) : ℝ) by
    rw [ENNReal.ofReal_natCast]; push_cast; rfl]
  change _ * ENNReal.ofReal (r * ((10 : ℝ≥0) : ℝ)) = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; push_cast; ring

variable {d p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ}

/-- **Class 1**: `λ`-preserving weights `αᵢ ≥ a`, a uniform torus gap `g > 0`, any translations:
`3 (1 − p a g)ᵏ ≤ 1/100` gives the worked sampler at budget `10 k`. -/
theorem TorusPreservingClass.hasWorkedSampler {hA : ∀ i, IsUnit (A i).det}
    {b : Fin p → UnitAddTorus (Fin d)} {a : ℝ} {α : Fin p → UnitAddTorus (Fin d) → ℝ}
    (h : TorusPreservingClass hA b a α) {g : ℝ} (hg0 : 0 < g) (hg : HasUniformTorusGap hA g)
    {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) α) {k t₀ : ℕ} (hk0 : 0 < k)
    (hk : 3 * (1 - p * a * g) ^ k ≤ 1 / 100) (ht : 100 * (10 * k + 1) + 1 / 2 ≤ (t₀ : ℝ) + 1) :
    HasWorkedSampler π volume (10 * k) t₀ := by
  haveI := hπ.isMarkovKernel
  obtain ⟨-, hinv, hT, -⟩ := h.mixing_universal hg0 hg hπ
  have h := hasWorkedSampler_of_dominated π hinv .rfl zero_le_one (by simp) hT
    (by rw [Real.sqrt_one, one_mul]; exact hk) hk0 (t₀ := t₀) (by rw [one_mul]; exact ht)
  rwa [one_mul] at h

/-- **Class 2**: edge-symmetric softmax logits in `[−B, B]`, paired translations, a uniform torus
gap `g > 0`: `e^B · 3 (1 − e^{−2B} g)ᵏ ≤ 1/100` gives the worked sampler at budget
`10 e^{2B} k`. -/
theorem TorusEdgeLogits.hasWorkedSampler (hA : ∀ i, IsUnit (A i).det)
    {b : Fin p → UnitAddTorus (Fin d)} {bar : Fin p → Fin p} {B : ℝ}
    {s : Fin p → UnitAddTorus (Fin d) → ℝ} (h : TorusEdgeLogits A b bar B s) {g : ℝ} (hg0 : 0 < g)
    (hg : HasUniformTorusGap hA g) {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) (softmaxWeights s)) {k t₀ : ℕ}
    (hk0 : 0 < k) (hk : Real.exp B * 3 * (1 - Real.exp (-(2 * B)) * g) ^ k ≤ 1 / 100)
    (ht : 100 * (Real.exp (2 * B) * 10 * k + 1) + 1 / 2 ≤ (t₀ : ℝ) + 1) :
    HasWorkedSampler π volume (Real.exp (2 * B) * 10 * k) t₀ := by
  haveI := hπ.isMarkovKernel
  obtain ⟨hP, hd, hac, -, hinv, hT, -⟩ := h.mixing_universal hA hg0 hg hπ
  have hlow : ENNReal.ofReal (Real.exp (-(2 * B))) • (volume : Measure (UnitAddTorus (Fin d)))
      ≤ condMeasure volume fun i x => Real.exp (s i x) := by
    rw [condMeasure, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hd x).1)
  have hr := le_ofReal_inv_smul (Real.exp_pos _) hlow
  rw [← Real.exp_neg, neg_neg] at hr
  have e : Real.sqrt (Real.exp (2 * B)) = Real.exp B := by
    rw [show 2 * B = B + B by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos B).le]
  exact hasWorkedSampler_of_dominated π hinv hac (Real.exp_pos _).le hr hT (by rwa [e]) hk0 ht

/-- **Class 3 under the added hypothesis `h ≥ m > 0` a.e.** on the density of an invariant
probability `hλ`: near-uniform weights, `δ = ∑ᵢδᵢ < g`, `3 (1 − g + δ)ᵏ ≤ 1/100` give the worked
sampler at budget `10 k/m`. -/
theorem TorusNearUniform.hasWorkedSampler (hA : ∀ i, IsUnit (A i).det)
    {b : Fin p → UnitAddTorus (Fin d)} {g : ℝ} {dev : Fin p → ℝ}
    {α : Fin p → UnitAddTorus (Fin d) → ℝ} (hα : TorusNearUniform g dev α)
    (hg : HasUniformTorusGap hA g) {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) α) {h : UnitAddTorus (Fin d) → ℝ}
    (hP : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (h x)))
    (hinv : (volume.withDensity fun x => ENNReal.ofReal (h x)).bind π
      = volume.withDensity fun x => ENNReal.ofReal (h x))
    {m : ℝ} (hm : 0 < m) (hlow : ∀ᵐ x, m ≤ h x) {k t₀ : ℕ} (hk0 : 0 < k)
    (hk : 3 * (1 - g + ∑ i, dev i) ^ k ≤ 1 / 100)
    (ht : 100 * (1 / m * 10 * k + 1) + 1 / 2 ≤ (t₀ : ℝ) + 1) :
    HasWorkedSampler π volume (1 / m * 10 * k) t₀ := by
  haveI := hπ.isMarkovKernel
  have hπ' : IsEGFPolicy π (fun i => ⇑(torusMoves hA b i)) α := hπ
  refine hasWorkedSampler_of (by positivity) ht fun Fterm _ hM => ?_
  obtain ⟨T, rfl⟩ : ∃ T, k = T + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g1, g2⟩ := norm_densityDiff_le_three volume Fterm hM
  have hle : ENNReal.ofReal m • (volume : Measure (UnitAddTorus (Fin d)))
      ≤ volume.withDensity fun x => ENNReal.ofReal (h x) := by
    rw [← withDensity_const]
    exact withDensity_mono (hlow.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
  have hr := le_ofReal_inv_smul hm hle
  rw [← one_div] at hr
  have hdec := hπ'.nearConst_tvMass_pushIter_le (measurePreserving_torusAffineMEquiv hA b)
    (w := fun _ => (1 / p : ℝ)) hα.dev_ae (hg b) (Finit := volume) (Fterm := Fterm)
    Measure.AbsolutelyContinuous.rfl (Measure.absolutelyContinuous_of_le_smul hM) g1 (T + 1)
  have hκ0 : 0 ≤ 1 - g + ∑ i, dev i := (norm_nonneg (transferOpW₀
    (measurePreserving_torusAffineMEquiv hA b) hπ'.measurable_weight hπ'.weight_nonneg
    hπ'.weight_sum)).trans (normGap_transferOpW₀ (measurePreserving_torusAffineMEquiv hA b)
      hπ'.measurable_weight hπ'.weight_nonneg hπ'.weight_sum (w := fun _ => (1 / p : ℝ))
      hα.dev_ae (hg b))
  have hfin : (1 - g + ∑ i, dev i) ^ (T + 1)
      * (eLpNorm (densityDiff volume volume Fterm) 2 volume).toReal ≤ 1 / 100 := by
    refine le_trans ?_ hk
    rw [mul_comm]
    gcongr
  have hQ := quantitative_universality_of_tvMass_le π _ hinv volume Fterm
    (Measure.absolutelyContinuous_of_le_smul hr)
    (le_smul_of_le_smul (M := 10) (by simpa using hM) hr) T
    (hdec.trans (ENNReal.ofReal_le_ofReal hfin))
  have hQ := isQuantSampler_of_errors_le (truncatedFlow π _ _ T volume Fterm) hQ.1
    hQ.2.1.le hQ.2.2.1
  refine ⟨_, rfl, (hQ.of_ac (withDensity_absolutelyContinuous _ _)).mono (le_of_eq ?_)⟩
  rw [show ((T : ℝ≥0∞) + 1) = ENNReal.ofReal ((T + 1 : ℕ) : ℝ) by
    rw [ENNReal.ofReal_natCast]; push_cast; rfl]
  change _ * ENNReal.ofReal (1 / m * ((10 : ℝ≥0) : ℝ)) = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; push_cast; ring

/-! ### The minimal four moves at `g = 1807/94400` -/

section AlphaMinimal

/-- **The gaps of the three classes at the minimal four moves**, `g = 1807/94400` in place of the
`23/2640` of `minimalMoves_lambdaPreserving`, `minimalMoves_edgeLogits`, `minimalMoves_nearUniform`:
* (1) `λ`-preserving weights `≥ a`, every translation: `‖T_α|L²₀(λ)‖ ≤ 1 − 1807a/23600`;
* (2) edge-symmetric softmax logits in `[−B, B]`, paired translations:
  `‖T_α|L²₀(λ̂)‖ ≤ 1 − e^{−2B} · 1807/94400`, `λ̂ = condMeasure λ (exp s)`;
* (3) `|αᵢ − 1/4| ≤ δᵢ` a.e., `δ = ∑ᵢδᵢ < 1807/94400`, every translation: an invariant probability
  `hλ`, the only one `≪ λ`, with `‖h − 1‖₂ ≤ δ/(1807/94400 − δ)`; the policy is universal. -/
theorem minimalMoves_alpha_gaps_sharp {b : Fin 4 → UnitAddTorus (Fin 2)}
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))} [IsMarkovKernel π] :
    (∀ (a : ℝ) (α : Fin 4 → UnitAddTorus (Fin 2) → ℝ),
      TorusPreservingClass isUnit_det_minimalMoves b a α →
      IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) α →
      ∃ hinv : (volume : Measure (UnitAddTorus (Fin 2))).bind π = volume,
        NormGap (transferOp₀ π volume hinv) (1 - 1807 * a / 23600)) ∧
    (∀ (B : ℝ) (s : Fin 4 → UnitAddTorus (Fin 2) → ℝ),
      TorusEdgeLogits minimalMoves b burgerPairing B s →
      IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) (softmaxWeights s) →
      ∃ hinv : (condMeasure volume fun i x => Real.exp (s i x)).bind π
          = condMeasure volume fun i x => Real.exp (s i x),
        NormGap (transferOp₀ π (condMeasure volume fun i x => Real.exp (s i x)) hinv)
          (1 - Real.exp (-(2 * B)) * (1807 / 94400))) ∧
    ∀ (dev : Fin 4 → ℝ) (α : Fin 4 → UnitAddTorus (Fin 2) → ℝ),
      TorusNearUniform (1807 / 94400) dev α →
      IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) α →
      (∃ h : UnitAddTorus (Fin 2) → ℝ, Measurable h ∧ (∀ x, 0 ≤ h x) ∧
        eLpNorm (fun x => h x - 1) 2 volume
          ≤ ENNReal.ofReal ((∑ i, dev i) / (1807 / 94400 - ∑ i, dev i)) ∧
        IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
        (volume.withDensity fun x => ENNReal.ofReal (h x)).bind π
          = volume.withDensity (fun x => ENNReal.ofReal (h x)) ∧
        ∀ μ : Measure (UnitAddTorus (Fin 2)), IsProbabilityMeasure μ → μ.bind π = μ →
          μ ≪ volume → μ = volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
      IsUniversalPolicy volume π := by
  refine ⟨fun a α h hπ => ?_, fun B s h hπ => ?_, fun dev α h hπ => ?_⟩
  · obtain ⟨-, hinv, hT, -⟩ :=
      h.mixing_universal (by norm_num) hasUniformTorusGap_minimalMoves_sharp hπ
    have e : (1 : ℝ) - (4 : ℕ) * a * (1807 / 94400) = 1 - 1807 * a / 23600 := by push_cast; ring
    rw [e] at hT
    exact ⟨hinv, hT⟩
  · obtain ⟨-, -, -, -, hinv, hT, -⟩ := h.mixing_universal isUnit_det_minimalMoves (by norm_num)
      hasUniformTorusGap_minimalMoves_sharp hπ
    exact ⟨hinv, hT⟩
  · obtain ⟨f, f1, f2, -, -, f5, f6, f7, f8, -, -, hu, -⟩ := h.invariant_universal
      isUnit_det_minimalMoves minimalSharpGap_le hasUniformTorusGap_minimalMoves_sharp hπ
    exact ⟨⟨f, f1, f2, f5, f6, f7, f8⟩, hu⟩

/-- **(1) at the minimal four moves**: `λ`-preserving weights `αᵢ ≥ a`, every translation: rate
**`23600/(1807a) ≈ 13.06/a`** (`660/(23a) ≈ 28.70/a` in `minimalMoves_preserving_hasQuantRate`). -/
theorem minimalMoves_preserving_hasQuantRate_sharp {b : Fin 4 → UnitAddTorus (Fin 2)} {a : ℝ}
    {α : Fin 4 → UnitAddTorus (Fin 2) → ℝ} (h : TorusPreservingClass isUnit_det_minimalMoves b a α)
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) α) :
    HasQuantRate π volume (23600 / (1807 * a)) := by
  have hK := h.hasQuantRate (by norm_num) hasUniformTorusGap_minimalMoves_sharp hπ
  have ha := h.pos
  have e : 1 / (((4 : ℕ) : ℝ) * a * (1807 / 94400)) = 23600 / (1807 * a) := by
    push_cast; field_simp; norm_num
  rwa [e] at hK

/-- **(2) at the minimal four moves**: edge-symmetric softmax logits in `[−B, B]`, paired
translations: rate **`(94400/1807) e^{2B}`**, mass factor `e^{2B}`, norm factor `e^B`
(`(2640/23) e^{2B}` in `minimalMoves_edgeLogits_hasQuantRateWith`). -/
theorem minimalMoves_edgeLogits_hasQuantRateWith_sharp {b : Fin 4 → UnitAddTorus (Fin 2)} {B : ℝ}
    {s : Fin 4 → UnitAddTorus (Fin 2) → ℝ} (h : TorusEdgeLogits minimalMoves b burgerPairing B s)
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) (softmaxWeights s)) :
    HasQuantRateWith π volume (Real.exp (2 * B)) (Real.exp B)
      (94400 / 1807 * Real.exp (2 * B)) := by
  have hK := h.hasQuantRateWith isUnit_det_minimalMoves (by norm_num)
    hasUniformTorusGap_minimalMoves_sharp hπ
  have e : Real.exp (2 * B) / (1807 / 94400) = 94400 / 1807 * Real.exp (2 * B) := by ring
  rwa [e] at hK

/-- **The affine toroidal family at the minimal four moves**, `g = 1807/94400`. For **every**
parameter `θ` of a model `M`, all probabilities `F_init ≪ λ`, `F_term ≤ M₀λ` with `φ ∈ L²(λ)`, all
`ε > 0`, the policy of the flow of `θ` has an ε-flow-matching outflow (some finite `F_out ≪ λ`, not
claimed to be the model's) of length budget `B` (so `𝔼τ ≤ B + 1 + ε/2`):
* class 1 (`α_θ` `λ`-preserving, `≥ a`): `B = M₀ ⌈23600/(1807a) · log(‖φ‖/ε)⌉`;
* class 2 (`α_θ` the softmax of edge-symmetric logits in `[−B₀, B₀]`, `b_θ` paired):
  `B = M₀ e^{2B₀} ⌈(94400/1807) e^{2B₀} log(e^{B₀}‖φ‖/ε)⌉`;
* class 3 (`|α_θ − 1/4| ≤ δᵢ` a.e., `δ = ∑δᵢ < 1807/94400`) **with the added hypothesis
  `h ≥ m > 0` a.e.** on the density of an invariant probability `hλ`:
  `B = (M₀/m) ⌈log(‖φ‖/ε)/(1807/94400 − δ)⌉`. -/
theorem affineToroidalFamily_minimalMoves_quant_sharp (M : AffineToroidalModel 2 4) :
    ∀ θ : M.Θ, ∀ (Finit Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Finit]
      [IsProbabilityMeasure Fterm] (M₀ : ℝ≥0), Finit ≪ volume → Fterm ≤ (M₀ : ℝ≥0∞) • volume →
      MemLp (densityDiff volume Finit Fterm) 2 volume → ∀ ε : ℝ, 0 < ε →
      (∀ a, TorusPreservingClass isUnit_det_minimalMoves (M.b θ) a (M.α θ) →
        HasQuantSampler (M.flow minimalMoves θ).policy volume Finit Fterm (ENNReal.ofReal ε)
          (M₀ * (⌈23600 / (1807 * a) * Real.log
            ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε)⌉₊ : ℝ≥0∞))) ∧
      (∀ B s, TorusEdgeLogits minimalMoves (M.b θ) burgerPairing B s → M.α θ = softmaxWeights s →
        HasQuantSampler (M.flow minimalMoves θ).policy volume Finit Fterm (ENNReal.ofReal ε)
          (ENNReal.ofReal (Real.exp (2 * B) * M₀) *
            (⌈94400 / 1807 * Real.exp (2 * B) * Real.log (Real.exp B *
              (eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε)⌉₊ : ℝ≥0∞))) ∧
      ∀ dev, TorusNearUniform (1807 / 94400) dev (M.α θ) →
        ∀ (h : UnitAddTorus (Fin 2) → ℝ) (m : ℝ),
        IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (h x)) →
        (volume.withDensity fun x => ENNReal.ofReal (h x)).bind (M.flow minimalMoves θ).policy
          = volume.withDensity (fun x => ENNReal.ofReal (h x)) →
        0 < m → (∀ᵐ x, m ≤ h x) →
        HasQuantSampler (M.flow minimalMoves θ).policy volume Finit Fterm (ENNReal.ofReal ε)
          (ENNReal.ofReal (1 / m * M₀) *
            (⌈1 / (1807 / 94400 - ∑ i, dev i) * Real.log (1 *
              (eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε)⌉₊ : ℝ≥0∞)) := by
  intro θ Finit Fterm _ _ M₀ hi hM hL2 ε hε
  have hπ := isEGFPolicy_flow M minimalMoves θ
  refine ⟨fun a h => (minimalMoves_preserving_hasQuantRate_sharp h hπ).ceil Finit Fterm hi hM hL2
    hε, fun B s h hs => ?_, fun dev hα h m hP hinv hm hlow =>
      (hα.hasQuantRateWith isUnit_det_minimalMoves hasUniformTorusGap_minimalMoves_sharp hπ hP hinv
        hm hlow).ceil Finit Fterm hi hM hL2 hε⟩
  rw [hs] at hπ
  exact (minimalMoves_edgeLogits_hasQuantRateWith_sharp h hπ).ceil Finit Fterm hi hM hL2 hε

/-- **Class 3 in the family, no lower bound on the invariant density, for the targets
`F_term ≤ M̂λ̂`**: every parameter `θ` whose head is near uniform, `δ = ∑δᵢ < 1807/94400`
(`23/2640` in `affineToroidalFamily_minimalMoves_quant_nearUniform`); `λ̂` is the only invariant
probability `≪ λ`, and `λ ≪ λ̂`; budget `M̂ log⁺(‖φ‖_{L²(λ)}/ε)/(1807/94400 − δ)` for `F_init ≪ λ`,
`φ ∈ L²(λ)`. `M̂` is relative to `λ̂`, `φ` and its norm to `λ`. -/
theorem affineToroidalFamily_minimalMoves_quant_nearUniform_sharp (M : AffineToroidalModel 2 4) :
    ∀ θ : M.Θ, ∀ dev, TorusNearUniform (1807 / 94400) dev (M.α θ) →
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
            (Mhat * ENNReal.ofReal (1 / (1807 / 94400 - ∑ i, dev i) * Real.log
              ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε))) := by
  intro θ dev hα
  have hπ := isEGFPolicy_flow M minimalMoves θ
  obtain ⟨h, -, -, -, -, -, hP, hinv, huniq, hca, -⟩ := hα.invariant_universal
    isUnit_det_minimalMoves minimalSharpGap_le hasUniformTorusGap_minimalMoves_sharp hπ
  have hac := withDensity_absolutelyContinuous (volume : Measure (UnitAddTorus (Fin 2)))
    fun x => ENNReal.ofReal (h x)
  exact ⟨_, hP, hinv, hac, hca, huniq, fun Finit Fterm _ _ Mhat hi hM hL2 ε hε =>
    hα.hasQuantSampler isUnit_det_minimalMoves hasUniformTorusGap_minimalMoves_sharp hπ hinv hac
      Finit Fterm (hi.trans hca) hM hL2 hε⟩

/-- **The room of class 3, in logits**: any softmax head with four logits `|sᵢ| ≤ 1/107` is
in class 3 at `1807/94400` (`1/240` at `23/2640`, `minimalMoves_nearUniform_of_logits`); no edge
symmetry. -/
theorem minimalMoves_nearUniform_of_logits_sharp {s : Fin 4 → UnitAddTorus (Fin 2) → ℝ}
    (hs : ∀ i x, |s i x| ≤ 1 / 107) :
    TorusNearUniform (1807 / 94400) (fun _ => (Real.exp (2 * (1 / 107)) - 1) / (4 : ℕ))
      (softmaxWeights s) := by
  refine torusNearUniform_softmaxWeights hs ?_
  have h := Real.exp_bound_div_one_sub_of_interval (x := 2 * (1 / 107)) (by norm_num) (by norm_num)
  have e : (1 : ℝ) / (1 - 2 * (1 / 107)) - 1 < 1807 / 94400 := by norm_num
  linarith

/-- The tilted weights are affine in the tilt. -/
theorem tiltWeights_rescale {t t' : ℝ} (ht : t ≠ 0) (u : UnitAddTorus (Fin 2) → ℝ) (i : Fin 4)
    (x : UnitAddTorus (Fin 2)) :
    tiltWeights t' u i x = 1 / 4 + t' / t * (tiltWeights t u i x - 1 / 4) := by
  fin_cases i
  · change 1 / 4 + t' * u x = 1 / 4 + t' / t * (1 / 4 + t * u x - 1 / 4)
    field_simp; ring
  · change 1 / 4 - t' * u x = 1 / 4 + t' / t * (1 / 4 - t * u x - 1 / 4)
    field_simp; ring
  · change (1 / 4 : ℝ) = 1 / 4 + t' / t * (1 / 4 - 1 / 4)
    ring
  · change (1 / 4 : ℝ) = 1 / 4 + t' / t * (1 / 4 - 1 / 4)
    ring

/-- **A tilt by the distance to `q` does not fit in less than its size**: if
`α = (1/4 + t‖x − q‖, 1/4 − t‖x − q‖, 1/4, 1/4)`, is within `δᵢ` of `1/4` a.e., then `t ≤ ∑ᵢδᵢ`. -/
theorem le_sum_of_tiltWeights {t g : ℝ} (q : UnitAddTorus (Fin 2)) {dev : Fin 4 → ℝ}
    (h : TorusNearUniform g dev (tiltWeights t fun x => ‖x - q‖)) : t ≤ ∑ i, dev i := by
  have key : ∀ i, (∀ᵐ x : UnitAddTorus (Fin 2), t * ‖x - q‖ ≤ dev i) → t / 2 ≤ dev i :=
    fun i hi => by
      have hcl : IsClosed {x : UnitAddTorus (Fin 2) | t * ‖x - q‖ ≤ dev i} :=
        isClosed_le (continuous_const.mul (continuous_id.sub continuous_const).norm)
          continuous_const
      have hall := (hcl.closure_eq ▸ (Measure.dense_of_ae hi).closure_eq :
        {x : UnitAddTorus (Fin 2) | t * ‖x - q‖ ≤ dev i} = Set.univ)
      have hx : (fun _ => ((1 / 2 : ℝ) : UnitAddCircle)) + q ∈
          {x : UnitAddTorus (Fin 2) | t * ‖x - q‖ ≤ dev i} := by rw [hall]; trivial
      have hn : ‖(fun _ => ((1 / 2 : ℝ) : UnitAddCircle) : UnitAddTorus (Fin 2))‖ = 1 / 2 := by
        rw [pi_norm_const]
        simpa using AddCircle.norm_half_period_eq (1 : ℝ)
      rw [Set.mem_setOf_eq, add_sub_cancel_right, hn] at hx
      linarith
  have hnn : ∀ i, 0 ≤ dev i := fun i => by
    obtain ⟨x, hx⟩ := (h.dev_ae i).exists
    exact (abs_nonneg _).trans hx
  have h0 : t / 2 ≤ dev 0 := key 0 (by
    filter_upwards [h.dev_ae 0] with x hx
    have hx' : |1 / 4 + t * ‖x - q‖ - 1 / (4 : ℕ)| ≤ dev 0 := hx
    have := (abs_le.1 hx').2
    push_cast at this; linarith)
  have h1 : t / 2 ≤ dev 1 := key 1 (by
    filter_upwards [h.dev_ae 1] with x hx
    have hx' : |1 / 4 - t * ‖x - q‖ - 1 / (4 : ℕ)| ≤ dev 1 := hx
    have := (abs_le.1 hx').1
    push_cast at this; linarith)
  rw [Fin.sum_univ_four]
  linarith [hnn 2, hnn 3]

/-- **The larger class 3 is inhabited, and it is strictly larger**: for every choice of the four
translations and every size `0 < t < 1807/94400`, the head
`α = (1/4 + t u, 1/4 − t u, 1/4, 1/4)`, `u(x) = ‖x − q‖` for some `q ∈ 𝕋²`, is continuous,
positive, of sum `1`, non-constant, within `(t/2, t/2, 0, 0)` of `1/4`, of sum `t`; **if
`t ≥ 23/2640` it is in class 3 at `23/2640` for no `δ`**. The family of the model with this head is
ε-universal, and none of its policies preserves `λ`. -/
theorem exists_nonconstant_nearUniform_sharp (b : Fin 4 → UnitAddTorus (Fin 2)) {t : ℝ}
    (ht0 : 0 < t) (ht : t < 1807 / 94400) :
    ∃ (α : Fin 4 → UnitAddTorus (Fin 2) → ℝ) (hm : ∀ i, Measurable (α i))
      (h0 : ∀ i x, 0 < α i x) (h1 : ∀ x, ∑ i, α i x = 1),
      (∃ q, α = tiltWeights t fun x => ‖x - q‖) ∧
      (∀ i, Continuous (α i)) ∧ IsNonconstantHead α ∧
      TorusNearUniform (1807 / 94400) ![t / 2, t / 2, 0, 0] α ∧
      ∑ i, (![t / 2, t / 2, 0, 0] : Fin 4 → ℝ) i = t ∧
      (23 / 2640 ≤ t → ¬ ∃ dev, TorusNearUniform (23 / 2640) dev α) ∧
      IsUniversalFamilyEps volume
        (affineToroidalFamily minimalMoves (fixedHeadModel b α hm h0 h1)) ∧
      ∀ F ∈ affineToroidalFamily minimalMoves (fixedHeadModel b α hm h0 h1),
        IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (b i)) α ∧
        volume.bind F.policy ≠ volume := by
  obtain ⟨α', hm', h0', h1', ⟨q, rfl⟩, -, hn', -, -, -, hF'⟩ :=
    exists_nonconstant_nearUniform b (t := 1 / 800) (by norm_num) (by norm_num)
  set u : UnitAddTorus (Fin 2) → ℝ := fun x => ‖x - q‖ with hu
  have huc : Continuous u := (continuous_id.sub continuous_const).norm
  have hab := abs_tiltWeights_sub_le ht0.le (u := u) (fun _ => norm_nonneg _)
    (fun _ => norm_torus_le _)
  have hc := continuous_tiltWeights t huc
  have hsum : ∑ i, (![t / 2, t / 2, 0, 0] : Fin 4 → ℝ) i = t := by
    rw [Fin.sum_univ_four]
    change t / 2 + t / 2 + 0 + 0 = t
    ring
  have hpos : ∀ i x, 0 < tiltWeights t u i x := fun i x => by
    have h := abs_le.1 (hab i x)
    have h' : (![t / 2, t / 2, 0, 0] : Fin 4 → ℝ) i ≤ t / 2 := by
      fin_cases i
      · exact le_rfl
      · exact le_rfl
      · change (0 : ℝ) ≤ t / 2; linarith
      · change (0 : ℝ) ≤ t / 2; linarith
    linarith [h.1]
  have hclass : TorusNearUniform (1807 / 94400) ![t / 2, t / 2, 0, 0] (tiltWeights t u) :=
    ⟨fun i => ae_of_all _ fun x => by exact_mod_cast hab i x, hsum.trans_lt ht⟩
  refine ⟨tiltWeights t u, fun i => (hc i).measurable, hpos, sum_tiltWeights _ _, ⟨q, rfl⟩, hc,
    ?_, hclass, hsum, ?_, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    refine hn' ⟨fun i => 1 / 4 + 1 / 800 / t * (w i - 1 / 4), fun i => ?_⟩
    filter_upwards [hw i] with x hx
    rw [tiltWeights_rescale ht0.ne' u i x, hx]
  · rintro h23 ⟨dev, hdev⟩
    exact absurd (le_sum_of_tiltWeights q hdev) (not_le.2 (hdev.sum_lt.trans_le h23))
  · exact InTorusAlphaClass.isUniversalFamilyEps_fixedHeadModel (by norm_num) minimalSharpGap_le
      hasUniformTorusGap_minimalMoves_sharp (Or.inr (Or.inr ⟨_, hclass⟩)) _ _ _
  · rintro F ⟨θ, rfl⟩
    have hπ := isEGFPolicy_flow (fixedHeadModel b (tiltWeights t u)
      (fun i => (hc i).measurable) hpos (sum_tiltWeights _ _)) minimalMoves θ
    refine ⟨hπ, fun hinv => ?_⟩
    have hΦ := measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b
    obtain ⟨hπ₁, hne⟩ := hF' _ ⟨⟨0, MemLp.zero, fun _ => le_rfl⟩, rfl⟩
    have hπ₁' : IsEGFPolicy _ (fun i => ⇑(torusMoves isUnit_det_minimalMoves b i)) _ := hπ₁
    have hπ' : IsEGFPolicy _ (fun i => ⇑(torusMoves isUnit_det_minimalMoves b i)) _ := hπ
    refine hne ((hπ₁'.invariant_iff_isLambdaPreserving hΦ).2 ?_)
    filter_upwards [(hπ'.invariant_iff_isLambdaPreserving hΦ).1 hinv] with y hy
    have hy' : weightPushSum (torusMoves isUnit_det_minimalMoves b) (tiltWeights t u) y = 1 := hy
    rw [weightPushSum_tiltWeights] at hy'
    change weightPushSum (torusMoves isUnit_det_minimalMoves b) (tiltWeights (1 / 800) u) y = 1
    rw [weightPushSum_tiltWeights]
    have := (mul_eq_zero.1 (add_eq_left.1 hy')).resolve_left ht0.ne'
    rw [this, mul_zero, add_zero]

/-! ### Worked numbers at non-constant weights -/

theorem HasWorkedSampler.mono {S : Type*} [MeasurableSpace S] {π : Kernel S S} {lam : Measure S}
    {y y' : ℝ} {t₀ : ℕ} (h : HasWorkedSampler π lam y t₀) (hy : y ≤ y') :
    HasWorkedSampler π lam y' t₀ := by
  intro Fterm _ hM
  obtain ⟨F, hF, h1, h2, h3⟩ := h Fterm hM
  exact ⟨F, hF, h1.mono (ENNReal.ofReal_le_ofReal hy),
    h2.trans (ENNReal.ofReal_le_ofReal (by linarith)), h3⟩

set_option exponentiation.threshold 3000 in
/-- `3 (1 − 1807/188800)^594 ≤ 1/100 < 3 (1 − 1807/188800)^593`: the least count, at `a = 1/8`. -/
theorem worked_count_preserving_sharp :
    3 * (1 - 1807 / 188800 : ℝ) ^ 594 ≤ 1 / 100 ∧
      1 / 100 < 3 * (1 - 1807 / 188800 : ℝ) ^ 593 := by
  constructor <;> norm_num

set_option exponentiation.threshold 3000 in
/-- `√2 · 3 (1 − 1807/188800)^630 ≤ 1/100`: the count for logits in `[−(log 2)/2, (log 2)/2]`. -/
theorem worked_count_edgeLogits_sharp :
    Real.sqrt 2 * 3 * (1 - 1807 / 188800 : ℝ) ^ 630 ≤ 1 / 100 := by
  have h2 : (Real.sqrt 2 * 3 * (1 - 1807 / 188800 : ℝ) ^ 630) ^ 2 ≤ (1 / 100) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul]
    norm_num
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h2

set_option exponentiation.threshold 3000 in
/-- `3 (1 − 1807/94400 + 1/239)^379 ≤ 1/100`: the count for logits in `[−1/480, 1/480]`. -/
theorem worked_count_nearUniform_sharp :
    3 * (1 - 1807 / 94400 + 1 / 239 : ℝ) ^ 379 ≤ 1 / 100 := by
  norm_num

/-- **Class 1, the non-constant head of `exists_nonconstant_preserving_worked`, at every choice of
the four translations** (`λ`-preserving, `≥ 1/8`): for every parameter of the model with this head,
rate `188800/1807 ≈ 104.5` (`5280/23 ≈ 229.6`); from `F_init = λ` to any probability
`F_term ≤ 10λ`, at `ε = 1/100`, **`𝔼τ ≤ 5941 + 1/200`** (`13071 + 1/200`), truncation at any
`t ≥ 594 100` (`1 307 100`). -/
theorem exists_nonconstant_preserving_worked_sharp (b : Fin 4 → UnitAddTorus (Fin 2)) :
    ∃ (α : Fin 4 → UnitAddTorus (Fin 2) → ℝ) (hm : ∀ i, Measurable (α i))
      (h0 : ∀ i x, 0 < α i x) (h1 : ∀ x, ∑ i, α i x = 1),
      (∃ e, α = tiltWeights (1 / 4) fun x => ‖(2 : ℕ) • x - e‖) ∧
      (∀ i, Continuous (α i)) ∧ IsNonconstantHead α ∧
      TorusPreservingClass isUnit_det_minimalMoves b (1 / 8) α ∧
      ∀ θ : (fixedHeadModel b α hm h0 h1).Θ,
        HasQuantRate ((fixedHeadModel b α hm h0 h1).flow minimalMoves θ).policy volume
          (188800 / 1807) ∧
        HasWorkedSampler ((fixedHeadModel b α hm h0 h1).flow minimalMoves θ).policy volume 5940
          594100 := by
  obtain ⟨α, hm, h0, h1, he, hc, hn, hcl, -, -⟩ := exists_nonconstant_preserving b
  refine ⟨α, hm, h0, h1, he, hc, hn, hcl, fun θ => ?_⟩
  have hπ := isEGFPolicy_flow (fixedHeadModel b α hm h0 h1) minimalMoves θ
  constructor
  · have h := minimalMoves_preserving_hasQuantRate_sharp hcl hπ
    rwa [show (23600 / (1807 * (1 / 8)) : ℝ) = 188800 / 1807 by norm_num] at h
  · have h := hcl.hasWorkedSampler (by norm_num) hasUniformTorusGap_minimalMoves_sharp hπ
      (k := 594) (t₀ := 594100) (by norm_num)
      (le_trans (le_of_eq (by norm_num)) worked_count_preserving_sharp.1) (by norm_num)
    rwa [show (10 * ((594 : ℕ) : ℝ)) = 5940 by norm_num] at h

/-- **Class 2, the non-constant head of `exists_nonconstant_edgeLogits_worked`, at every choice of
the two free translations** (edge-symmetric logits in `[−(log 2)/2, (log 2)/2]`): for every
parameter of the model with this head, rate `188800/1807` with mass factor `2` and norm factor
`√2`; from `F_init = λ` to any probability `F_term ≤ 10λ`, at `ε = 1/100`,
**`𝔼τ ≤ 12601 + 1/200`** (`27721 + 1/200`), truncation at any `t ≥ 1 260 100` (`2 772 100`). -/
theorem exists_nonconstant_edgeLogits_worked_sharp (c : Fin 2 → UnitAddTorus (Fin 2)) :
    ∃ (s : Fin 4 → UnitAddTorus (Fin 2) → ℝ) (hm : ∀ i, Measurable (softmaxWeights s i))
      (h0 : ∀ i x, 0 < softmaxWeights s i x) (h1 : ∀ x, ∑ i, softmaxWeights s i x = 1),
      (∃ q, torusAffine matS (c 0) q = q ∧
        s = edgeLogits (pairedTranslations c) fun x => 2 * (Real.log 2 / 2) * ‖x - q‖) ∧
      (∀ i, Continuous (s i)) ∧ IsNonconstantHead (softmaxWeights s) ∧
      TorusEdgeLogits minimalMoves (pairedTranslations c) burgerPairing (Real.log 2 / 2) s ∧
      condMeasure volume (fun i x => Real.exp (s i x)) ≠ volume ∧
      ∀ θ : (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1).Θ,
        HasQuantRateWith ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0
          h1).flow minimalMoves θ).policy volume 2 (Real.sqrt 2) (188800 / 1807) ∧
        HasWorkedSampler ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0
          h1).flow minimalMoves θ).policy volume 12600 1260100 := by
  have hB0 : 0 < Real.log 2 / 2 := by have := Real.log_pos one_lt_two; linarith
  obtain ⟨s, hm, h0, h1, hq, hc, hn, hcl, hne, -, -⟩ := exists_nonconstant_edgeLogits c hB0
  have e1 : Real.exp (2 * (Real.log 2 / 2)) = 2 := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log two_pos]
  have e2 : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos]; congr 1; ring
  refine ⟨s, hm, h0, h1, hq, hc, hn, hcl, hne, fun θ => ?_⟩
  have hπ := isEGFPolicy_flow (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1)
    minimalMoves θ
  constructor
  · have h := minimalMoves_edgeLogits_hasQuantRateWith_sharp hcl hπ
    rwa [e1, e2, show (94400 / 1807 * 2 : ℝ) = 188800 / 1807 by norm_num] at h
  · have h := hcl.hasWorkedSampler isUnit_det_minimalMoves (by norm_num)
      hasUniformTorusGap_minimalMoves_sharp hπ (k := 630) (t₀ := 1260100) (by norm_num)
      (by
        rw [e2, Real.exp_neg, e1, show (1 : ℝ) - 2⁻¹ * (1807 / 94400) = 1 - 1807 / 188800 by
          norm_num]
        exact worked_count_edgeLogits_sharp)
      (by rw [e1]; norm_num)
    rwa [e1, show (2 * 10 * ((630 : ℕ) : ℝ)) = 12600 by norm_num] at h

/-- **Class 3, a non-constant head (in the proof, that of `exists_nonconstant_nearUniform_worked`),
at every choice of the two free translations, the added hypothesis included**:
edge-symmetric logits in
`[−1/480, 1/480]`, `δ = ∑ᵢδᵢ ≤ 1/239`, an invariant probability `hλ` with **`h ≥ 239/240`** a.e.,
`λπ ≠ λ`. For every parameter of the model with this head: rate `1/(1807/94400 − δ)` with mass
factor `240/239` and norm factor `1`; from `F_init = λ` to any probability `F_term ≤ 10λ`, at
`ε = 1/100`, **`𝔼τ ≤ 3807 + 1/200`** (`12624 + 1/200`), truncation at any `t ≥ 380 700`
(`1 262 400`). -/
theorem exists_nonconstant_nearUniform_worked_sharp (c : Fin 2 → UnitAddTorus (Fin 2)) :
    ∃ (s : Fin 4 → UnitAddTorus (Fin 2) → ℝ) (hm : ∀ i, Measurable (softmaxWeights s i))
      (h0 : ∀ i x, 0 < softmaxWeights s i x) (h1 : ∀ x, ∑ i, softmaxWeights s i x = 1)
      (dev : Fin 4 → ℝ) (h : UnitAddTorus (Fin 2) → ℝ),
      (∀ i, Continuous (s i)) ∧ IsNonconstantHead (softmaxWeights s) ∧
      TorusEdgeLogits minimalMoves (pairedTranslations c) burgerPairing (1 / 480) s ∧
      TorusNearUniform (1807 / 94400) dev (softmaxWeights s) ∧ ∑ i, dev i ≤ 1 / 239 ∧
      IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
      (∀ᵐ x, 239 / 240 ≤ h x) ∧
      ∀ θ : (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1).Θ,
        (volume.withDensity fun x => ENNReal.ofReal (h x)).bind
            ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1).flow
              minimalMoves θ).policy = volume.withDensity (fun x => ENNReal.ofReal (h x)) ∧
        volume.bind ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1).flow
          minimalMoves θ).policy ≠ volume ∧
        HasQuantRateWith ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0
          h1).flow minimalMoves θ).policy volume (240 / 239) 1
          (1 / (1807 / 94400 - ∑ i, dev i)) ∧
        HasWorkedSampler ((fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0
          h1).flow minimalMoves θ).policy volume 3806 380700 := by
  obtain ⟨s, hm, h0, h1, dev, h, hc, hn, hcl, hnu, hsum, hP, hlow, hF⟩ :=
    exists_nonconstant_nearUniform_worked c
  have hnu' : TorusNearUniform (1807 / 94400) dev (softmaxWeights s) :=
    ⟨hnu.dev_ae, hnu.sum_lt.trans (by norm_num)⟩
  refine ⟨s, hm, h0, h1, dev, h, hc, hn, hcl, hnu', hsum, hP, hlow, fun θ => ?_⟩
  obtain ⟨hinv, hne, -⟩ := hF θ
  have hπ := isEGFPolicy_flow (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1)
    minimalMoves θ
  refine ⟨hinv, hne, ?_, ?_⟩
  · have h := hnu'.hasQuantRateWith isUnit_det_minimalMoves hasUniformTorusGap_minimalMoves_sharp
      hπ hP hinv (by norm_num : (0 : ℝ) < 239 / 240) hlow
    rwa [one_div_div] at h
  · have hd0 : 0 ≤ ∑ i, dev i := Finset.sum_nonneg fun i _ => by
      obtain ⟨x, hx⟩ := (hnu.dev_ae i).exists
      exact (abs_nonneg _).trans hx
    refine (hnu'.hasWorkedSampler isUnit_det_minimalMoves hasUniformTorusGap_minimalMoves_sharp hπ
      hP hinv (by norm_num : (0 : ℝ) < 239 / 240) hlow (k := 379) (t₀ := 380700) (by norm_num) ?_
      (by norm_num)).mono (by norm_num)
    refine le_trans ?_ worked_count_nearUniform_sharp
    gcongr

end AlphaMinimal

/-! ### The unit shears at `g = (3 − 2√2)/4` -/

/-- **The three classes at the unit shears**, for **every** parameter `θ` of a model `M`:
`(r, D, K)` is `(1, 1, (3 + 2√2)/a)` for `λ`-preserving weights `≥ a`;
`(e^{2B}, e^B, 4(3 + 2√2) e^{2B})` for the softmax of edge-symmetric logits in
`[−B, B]` at paired translations; and `(1/m, 1, 1/((3 − 2√2)/4 − δ))` for `|αᵢ − 1/4| ≤ δᵢ` a.e.,
`δ = ∑ᵢδᵢ < (3 − 2√2)/4 ≈ 0.0429`, **under the added hypothesis `h ≥ m > 0` a.e.** on the density
of an invariant probability `hλ`. -/
theorem affineToroidalFamily_unitShears_hasQuantRate_sharp (M : AffineToroidalModel 2 4) :
    ∀ θ : M.Θ,
      (∀ a, TorusPreservingClass (isUnit_det_burgerMoves 1 1) (M.b θ) a (M.α θ) →
        HasQuantRate (M.flow (burgerMoves 1 1) θ).policy volume ((3 + 2 * Real.sqrt 2) / a)) ∧
      (∀ bar B s, TorusEdgeLogits (burgerMoves 1 1) (M.b θ) bar B s → M.α θ = softmaxWeights s →
        HasQuantRateWith (M.flow (burgerMoves 1 1) θ).policy volume (Real.exp (2 * B))
          (Real.exp B) (4 * (3 + 2 * Real.sqrt 2) * Real.exp (2 * B))) ∧
      ∀ dev, TorusNearUniform ((3 - 2 * Real.sqrt 2) / 4) dev (M.α θ) →
        ∀ (h : UnitAddTorus (Fin 2) → ℝ) (m : ℝ),
        IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (h x)) →
        (volume.withDensity fun x => ENNReal.ofReal (h x)).bind (M.flow (burgerMoves 1 1) θ).policy
          = volume.withDensity (fun x => ENNReal.ofReal (h x)) →
        0 < m → (∀ᵐ x, m ≤ h x) →
        HasQuantRateWith (M.flow (burgerMoves 1 1) θ).policy volume (1 / m) 1
          (1 / ((3 - 2 * Real.sqrt 2) / 4 - ∑ i, dev i)) := by
  intro θ
  obtain ⟨h1, h2, h3⟩ := affineToroidalFamily_alpha_hasQuantRate (isUnit_det_burgerMoves 1 1)
    unitShearsGap_mem.1 hasUniformTorusGap_unitShears_sharp M θ
  have e := unitShearsGap_mem.2.2.1
  refine ⟨fun a h => ?_, fun bar B s h hs => ?_, h3⟩
  · have hK := h1 a h
    rwa [show 1 / (((4 : ℕ) : ℝ) * a * ((3 - 2 * Real.sqrt 2) / 4)) = (3 + 2 * Real.sqrt 2) / a by
      rw [← one_div_mul_one_div, e]; have := h.pos; push_cast; field_simp] at hK
  · have hK := h2 bar B s h hs
    rwa [← mul_one_div, e, mul_comm (Real.exp (2 * B))] at hK

end Alpha

/-! ## (4) Averages along one path, uniform weights -/

section Path

/-- **The mean square error after a burn-in**, for a chain with invariant probability `λ`,
`‖L₀‖ ≤ β < 1`, from `ν ≤ Mλ`, for measurable `|f| ≤ F`:
`≤ α(β) F²/n + 2 ((1 + β)/(1 − β)²) F² √(M − 1) β^{n₀}/n²`, `α(β) = (1 + β)/(1 − β)`. -/
theorem mse_burnIn_le_of_le_smul {X : Type*} [MeasurableSpace X] {pi : Kernel X X}
    [IsMarkovKernel pi] {lam : Measure X} [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {β : ℝ} (hβ1 : β < 1) (hβ : NormGap (transferOp₀ pi lam hinv) β) (ν : Measure X)
    [IsProbabilityMeasure ν] {M : ℝ≥0} (hM : ν ≤ (M : ℝ≥0∞) • lam) {f : X → ℝ}
    (hf : Measurable f) {F : ℝ} (hF0 : 0 ≤ F) (hF : ∀ x, |f x| ≤ F) (n₀ : ℕ) {n : ℕ}
    (hn : 0 < n) :
    ∫ ω, (pathAverage f n₀ n ω - ∫ y, f y ∂lam) ^ 2 ∂(chainPathLaw pi ν)
      ≤ pathAlpha β * F ^ 2 / n
        + 2 * ((1 + β) / (1 - β) ^ 2) * F ^ 2 * Real.sqrt (M - 1) * β ^ n₀ / n ^ 2 := by
  have hβ0 : 0 ≤ β := (norm_nonneg (transferOp₀ pi lam hinv)).trans hβ
  have h1β : 0 < 1 - β := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hL2, hd⟩ := sqrt_integral_rnDeriv_sub_one_sq_le hM
  obtain ⟨hG, hV⟩ := centered_bounds (lam := lam) hf (ae_of_all _ hF)
  have h := mse_burnIn_le hinv (Measure.absolutelyContinuous_of_le_smul hM) hL2 hβ1 hβ hf hG n₀ hn
  have hs : Real.sqrt (∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam) ≤ F :=
    (Real.sqrt_le_sqrt hV).trans (Real.sqrt_sq hF0).le
  refine h.trans (add_le_add ?_ ?_)
  · calc _ ≤ (1 + β) / (n * (1 - β)) * F ^ 2 := by gcongr
      _ = _ := by unfold pathAlpha; field_simp
  · calc _ ≤ (1 + β) * β ^ n₀ * (2 * F) * F * Real.sqrt (M - 1) / (n ^ 2 * (1 - β) ^ 2) := by
          gcongr
      _ = _ := by field_simp

/-- **`‖L₀‖ ≤ 92593/94400` on `𝕋²`**, minimal four moves, uniform weights, every translation
(`2617/2640` in `minimalMoves_normGap_transferOp₀`). -/
theorem minimalMoves_normGap_transferOp₀_sharp (b : Fin 4 → UnitAddTorus (Fin 2)) :
    NormGap (transferOp₀ (torusUniformKernel minimalMoves b) volume
      (bind_torusUniformKernel isUnit_det_minimalMoves b)) (92593 / 94400) := by
  have h := hasUniformTorusGap_minimalMoves_sharp.normGap_transferOp₀ b
  rwa [show (1 - 1807 / 94400 : ℝ) = 92593 / 94400 by norm_num] at h

/-- **`‖L₀‖ ≤ (1 + 2√2)/4` on `𝕋²`**, unit shears, uniform weights, every translation. -/
theorem unitShears_normGap_transferOp₀_sharp (b : Fin 4 → UnitAddTorus (Fin 2)) :
    NormGap (transferOp₀ (torusUniformKernel (burgerMoves 1 1) b) volume
      (bind_torusUniformKernel (isUnit_det_burgerMoves 1 1) b))
      ((1 + 2 * Real.sqrt 2) / 4) := by
  have h := hasUniformTorusGap_unitShears_sharp.normGap_transferOp₀ b
  rwa [show 1 - (3 - 2 * Real.sqrt 2) / 4 = (1 + 2 * Real.sqrt 2) / 4 by ring] at h

/-- **The path-average factors**: `α(92593/94400) = 186993/1807 ≈ 103.48` (`5257/23 ≈ 228.57`,
`pathAlpha_minimalMoves`), more than halved, and `α((1 + 2√2)/4) = 23 + 16√2 ≈ 45.63`. -/
theorem pathAlpha_sharp :
    pathAlpha (92593 / 94400) = 186993 / 1807 ∧
      pathAlpha ((1 + 2 * Real.sqrt 2) / 4) = 23 + 16 * Real.sqrt 2 ∧
      (103482 / 1000 : ℝ) < 186993 / 1807 ∧ (186993 / 1807 : ℝ) < 103483 / 1000 ∧
      (2 * (186993 / 1807) : ℝ) < 5257 / 23 ∧
      45627 / 1000 < 23 + 16 * Real.sqrt 2 ∧ 23 + 16 * Real.sqrt 2 < 45628 / 1000 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds_four
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨by norm_num [pathAlpha], ?_, by norm_num, by norm_num, by norm_num, by linarith,
    by linarith⟩
  rw [pathAlpha, div_eq_iff (by linarith)]
  linear_combination 8 * h

/-- **The stationary variance on `𝕋²`**, uniform weights, every translation, `g ∈ L²(λ)` measurable
of mean zero: `𝔼_λ (∑_{j<n} g(X_j))² ≤ (186993/1807) n ‖g‖₂²` for the minimal four moves
(`5257/23` in `minimalMoves_chain_variance_le`), `(23 + 16√2) n ‖g‖₂²` for the unit shears. -/
theorem chain_variance_le_sharp (b : Fin 4 → UnitAddTorus (Fin 2))
    {g : UnitAddTorus (Fin 2) → ℝ} (hgm : Measurable g) (hg : MemLp g 2 volume)
    (hg0 : ∫ x, g x = 0) (n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range n, g (ω j)) ^ 2
        ∂(chainPathLaw (torusUniformKernel minimalMoves b) volume)
      ≤ 186993 / 1807 * n * ∫ x, g x ^ 2 ∧
    ∫ ω, (∑ j ∈ Finset.range n, g (ω j)) ^ 2
        ∂(chainPathLaw (torusUniformKernel (burgerMoves 1 1) b) volume)
      ≤ (23 + 16 * Real.sqrt 2) * n * ∫ x, g x ^ 2 := by
  have h1 := chain_variance_le_of_normGap (bind_torusUniformKernel isUnit_det_minimalMoves b)
    (by norm_num) (minimalMoves_normGap_transferOp₀_sharp b) hgm hg hg0 n
  have h2 := chain_variance_le_of_normGap
    (bind_torusUniformKernel (isUnit_det_burgerMoves 1 1) b)
    (by linarith [sqrt_two_bounds_four.2]) (unitShears_normGap_transferOp₀_sharp b) hgm hg hg0 n
  rw [pathAlpha_sharp.1] at h1
  rw [pathAlpha_sharp.2.1] at h2
  exact ⟨h1.trans (le_of_eq (by ring)), h2.trans (le_of_eq (by ring))⟩

/-- **The mean square error after a burn-in on `𝕋²`**, minimal four moves, uniform weights, every
translation, from `ν ≤ M vol`, for measurable `|f| ≤ F`:
`≤ (186993/1807) F²/n + 2 (17652139200/3265249) F² √(M − 1) (92593/94400)^{n₀}/n²`
(`17652139200/3265249 = (1 + c)/(1 − c)² ≈ 5406.1`; `26235.3` in
`minimalMoves_mse_burnIn_le`). -/
theorem minimalMoves_mse_burnIn_le_sharp (b : Fin 4 → UnitAddTorus (Fin 2))
    (ν : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure ν] {M : ℝ≥0}
    (hM : ν ≤ (M : ℝ≥0∞) • volume) {f : UnitAddTorus (Fin 2) → ℝ} (hf : Measurable f) {F : ℝ}
    (hF : ∀ x, |f x| ≤ F) (n₀ : ℕ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (pathAverage f n₀ n ω - ∫ y, f y) ^ 2
        ∂(chainPathLaw (torusUniformKernel minimalMoves b) ν)
      ≤ 186993 / 1807 * F ^ 2 / n
        + 2 * (17652139200 / 3265249) * F ^ 2 * Real.sqrt (M - 1) * (92593 / 94400) ^ n₀
          / n ^ 2 := by
  have h := mse_burnIn_le_of_le_smul (bind_torusUniformKernel isUnit_det_minimalMoves b)
    (by norm_num) (minimalMoves_normGap_transferOp₀_sharp b) ν hM hf
    ((abs_nonneg _).trans (hF 0)) hF n₀ hn
  rwa [pathAlpha_sharp.1, show ((1 + 92593 / 94400) / (1 - 92593 / 94400) ^ 2 : ℝ)
    = 17652139200 / 3265249 by norm_num] at h

/-- **Explicit numbers for path averages on `𝕋²`**, minimal four moves, uniform weights, every
translation: from any law of density `≤ 2`, for measurable `|f| ≤ 1`, after `n₀ ≥ 216` steps of
burn-in and for `n ≥ 169`, the mean square error is `≤ 104.5/n` and the deviation is `≥ ε` with
probability `≤ 104.5/(nε²)` (`476`, `820`, `229.6` in `minimalMoves_mse_two`). No cited Prop. -/
theorem minimalMoves_mse_two_sharp (b : Fin 4 → UnitAddTorus (Fin 2))
    (ν : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure ν]
    (hM : ν ≤ (2 : ℝ≥0∞) • volume) {f : UnitAddTorus (Fin 2) → ℝ} (hf : Measurable f)
    (hF : ∀ x, |f x| ≤ 1) {n₀ n : ℕ} (hn₀ : 216 ≤ n₀) (hn : 169 ≤ n) :
    ∫ ω, (pathAverage f n₀ n ω - ∫ y, f y) ^ 2
        ∂(chainPathLaw (torusUniformKernel minimalMoves b) ν) ≤ 104.5 / (n : ℝ) ∧
    ∀ ε : ℝ, 0 < ε → (chainPathLaw (torusUniformKernel minimalMoves b) ν).real
        {ω | ε ≤ |pathAverage f n₀ n ω - ∫ y, f y|} ≤ 104.5 / ((n : ℝ) * ε ^ 2) := by
  have hM' : ν ≤ ((2 : ℝ≥0) : ℝ≥0∞) • volume := by simpa using hM
  have hn' : (169 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h := minimalMoves_mse_burnIn_le_sharp b ν hM' hf hF n₀ (show 0 < n by omega)
  have hc : (92593 / 94400 : ℝ) ^ n₀ ≤ 1 / 64 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn₀).trans (by norm_num)
  have hsq : Real.sqrt (((2 : ℝ≥0) : ℝ) - 1) = 1 := by norm_num
  rw [hsq] at h
  have hmse : ∫ ω, (pathAverage f n₀ n ω - ∫ y, f y) ^ 2
      ∂(chainPathLaw (torusUniformKernel minimalMoves b) ν) ≤ 104.5 / (n : ℝ) := by
    refine h.trans ?_
    have h1 : 2 * (17652139200 / 3265249) * (1 : ℝ) ^ 2 * 1 * (92593 / 94400) ^ n₀ / (n : ℝ) ^ 2
        ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn0]
      have h2 : 2 * (17652139200 / 3265249) * (1 : ℝ) ^ 2 * 1 * (92593 / 94400) ^ n₀ ≤ n := by
        linarith
      calc _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_right h2 hn0.le
        _ = _ := by ring
    calc _ ≤ 186993 / 1807 * (1 : ℝ) ^ 2 / (n : ℝ) + 1 / (n : ℝ) := by linarith
      _ = (186993 / 1807 + 1) / (n : ℝ) := by ring
      _ ≤ 104.5 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn0.le
  refine ⟨hmse, fun ε hε => ?_⟩
  refine (measureReal_abs_ge_le_of_sq (integrable_sq_pathAverage_sub
    (bind_torusUniformKernel isUnit_det_minimalMoves b)
    (Measure.absolutelyContinuous_of_le_smul hM) hf
    (centered_bounds (lam := volume) hf (ae_of_all _ hF)).1 n₀ (show 0 < n by omega)) hε).trans ?_
  calc _ ≤ 104.5 / (n : ℝ) / ε ^ 2 := by gcongr
    _ = _ := by rw [div_div]

/-- **The instance of `minimalMoves_mse_halfTorus`**: started from the uniform law on the half torus
`H = {‖x₀‖ ≤ 1/4}` (not the stationary law), `f = 1_H`, burn-in `216`, `n ≥ 169`: mean square
error `≤ 104.5/n` about `vol(H) = 1/2` (`476`, `820`, `229.6/n`). -/
theorem minimalMoves_mse_halfTorus_sharp (b : Fin 4 → UnitAddTorus (Fin 2)) {n : ℕ}
    (hn : 169 ≤ n) :
    ∫ ω, (pathAverage (halfTorus.indicator (1 : UnitAddTorus (Fin 2) → ℝ)) 216 n ω - 1 / 2) ^ 2
        ∂(chainPathLaw (torusUniformKernel minimalMoves b)
          ((2 : ℝ≥0∞) • volume.restrict halfTorus)) ≤ 104.5 / (n : ℝ) := by
  haveI : IsProbabilityMeasure ((2 : ℝ≥0∞) • (volume : Measure (UnitAddTorus (Fin 2))).restrict
      halfTorus) := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, volume_halfTorus, smul_eq_mul, one_div]
    exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  have hle : (2 : ℝ≥0∞) • (volume : Measure (UnitAddTorus (Fin 2))).restrict halfTorus
      ≤ (2 : ℝ≥0∞) • volume := by
    gcongr; exact Measure.restrict_le_self
  have h := (minimalMoves_mse_two_sharp b _ hle
    (f := halfTorus.indicator 1) (measurable_one.indicator measurableSet_halfTorus)
    (fun x => by by_cases hx : x ∈ halfTorus <;> simp [hx]) le_rfl hn).1
  have hm : ∫ y, halfTorus.indicator (1 : UnitAddTorus (Fin 2) → ℝ) y = 1 / 2 := by
    rw [integral_indicator_one measurableSet_halfTorus, measureReal_def, volume_halfTorus]
    norm_num
  rwa [hm] at h

/-- **The pseudo-spectral gap on `𝕋²`** (the norm reading of `EGF.pseudoSpectralGap`), minimal four
moves, uniform weights, every translation: `γ_ps ≥ 1807 · 186993/94400² ≈ 0.03792`, so
`1/γ_ps < 26.374` (`57.643` in `minimalMoves_pseudoSpectralGap`). -/
theorem minimalMoves_pseudoSpectralGap_sharp (b : Fin 4 → UnitAddTorus (Fin 2)) :
    (1807 * 186993 / 94400 ^ 2 : ℝ) ≤ pseudoSpectralGap (torusUniformKernel minimalMoves b) volume
        (bind_torusUniformKernel isUnit_det_minimalMoves b) ∧
    1 / pseudoSpectralGap (torusUniformKernel minimalMoves b) volume
        (bind_torusUniformKernel isUnit_det_minimalMoves b) < 26.374 := by
  have h := le_pseudoSpectralGap_of_powContraction
    (bind_torusUniformKernel isUnit_det_minimalMoves b) one_pos
    (minimalMoves_normGap_transferOp₀_sharp b).powContraction_one
  have h1 : (1807 * 186993 / 94400 ^ 2 : ℝ) ≤ pseudoSpectralGap (torusUniformKernel minimalMoves b)
      volume (bind_torusUniformKernel isUnit_det_minimalMoves b) :=
    le_trans (le_of_eq (by norm_num)) h
  exact ⟨h1, (one_div_le_one_div_of_le (by norm_num) h1).trans_lt (by norm_num)⟩

/-- **The sample size on `𝕋²`, under the cited `FanJiangSunHoeffding`**, minimal four moves, uniform
weights, every translation: from `ν ≤ M vol`, for `f` measurable into `[a, b]`,
`n ≥ (186993/3614)(b − a)² log(2M/δ)/ε²` (`186993/3614 ≈ 51.74`; `5257/46 ≈ 114.28` in
`minimalMoves_sample_size`) gives `P_ν(|n⁻¹∑_{i<n} f(X_i) − ∫f| ≥ ε) ≤ δ`; no burn-in. -/
theorem minimalMoves_sample_size_sharp (hFJS : FanJiangSunHoeffding.{0})
    (t : Fin 4 → UnitAddTorus (Fin 2)) (ν : Measure (UnitAddTorus (Fin 2)))
    [IsProbabilityMeasure ν] {M : ℝ≥0} (hM : ν ≤ (M : ℝ≥0∞) • volume) {n : ℕ} (hn : 0 < n)
    {a b : ℝ} (hlt : a < b) {f : UnitAddTorus (Fin 2) → ℝ} (hf : Measurable f)
    (hab : ∀ x, f x ∈ Set.Icc a b) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hN : 186993 / 3614 * (b - a) ^ 2 * Real.log (2 * M / δ) / ε ^ 2 ≤ n) :
    (chainPathLaw (torusUniformKernel minimalMoves t) ν).real
        {ω | ε ≤ |pathAverage f 0 n ω - ∫ y, f y|} ≤ δ := by
  refine hFJS.sample_size hM (bind_torusUniformKernel isUnit_det_minimalMoves t)
    (β := 92593 / 94400) (by norm_num) (minimalMoves_normGap_transferOp₀_sharp t) hn hlt hf hab hε
    hδ ?_
  rw [pathAlpha_sharp.1, show (186993 / 1807 / 2 : ℝ) = 186993 / 3614 by norm_num]
  exact hN

end Path

/-! ## The Green operator, uniform weights -/

section Green

variable {d p : ℕ} [NeZero p] {A : Fin p → Matrix (Fin d) (Fin d) ℤ} {hA : ∀ i, IsUnit (A i).det}
  {g : ℝ}

/-- **The Green operator from a uniform torus gap `g > 0`**, uniform weights, every translation:
`β̂` is summable, `B̂ ≤ 1/g`, `‖h − Πh‖ ≤ (1/g)‖(I − L)h‖` on `L²(λ)`, and `I − L₀` has a two-sided
inverse on `L²₀(λ)` of norm `≤ 1/g`. -/
theorem HasUniformTorusGap.green (hg0 : 0 < g) (hg : HasUniformTorusGap hA g)
    (b : Fin p → UnitAddTorus (Fin d)) :
    Summable (Mixing.beta (Markov.densityActionL2 (torusUniformKernel A b) volume
        (bind_torusUniformKernel hA b)) (meanProj volume)) ∧
    Mixing.B (Markov.densityActionL2 (torusUniformKernel A b) volume
        (bind_torusUniformKernel hA b)) (meanProj volume) ≤ 1 / g ∧
    (∀ h : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))),
      ‖h - meanProj volume h‖ ≤ 1 / g * ‖(1 - Markov.densityActionL2
        (torusUniformKernel A b) volume (bind_torusUniformKernel hA b)) h‖) ∧
    ∃ R : L2Zero ℝ (volume : Measure (UnitAddTorus (Fin d))) →L[ℝ] L2Zero ℝ volume,
      (1 - transferOp₀ (torusUniformKernel A b) volume (bind_torusUniformKernel hA b)) * R = 1 ∧
      R * (1 - transferOp₀ (torusUniformKernel A b) volume (bind_torusUniformKernel hA b)) = 1 ∧
      ‖R‖ ≤ 1 / g := by
  have hinv := bind_torusUniformKernel hA b
  have hn := hg.normGap_transferOp₀ b
  have hsum := summable_beta_of_powContraction _ hinv one_pos (by linarith) hn.powContraction_one
  have hB := B_le_of_powContraction _ hinv one_pos (by linarith) hn.powContraction_one
  rw [Nat.cast_one, sub_sub_cancel] at hB
  refine ⟨hsum, hB, fun h => (norm_sub_meanProj_le_B_mul _ hinv hsum h).trans
    (mul_le_mul_of_nonneg_right hB (norm_nonneg _)), ?_⟩
  obtain ⟨R, h1, h2, h3⟩ := (NormGap.oneSidedGap hn).exists_inverse_one_sub (by linarith)
  exact ⟨R, h1, h2, h3.trans (le_of_eq (by rw [sub_sub_cancel]))⟩

/-- **`B̂` on `𝕋²`**, uniform weights, every translation: `B̂ ≤ 94400/1807 ≈ 52.24` for the minimal
four moves (`2640/23` in `minimalMoves_B_le`), `B̂ ≤ 4(3 + 2√2) ≈ 23.31` for the unit shears; the
same constants bound `‖(I − L₀)⁻¹‖` on `L²₀` (`HasUniformTorusGap.green`). -/
theorem B_le_sharp (b : Fin 4 → UnitAddTorus (Fin 2)) :
    Mixing.B (Markov.densityActionL2 (torusUniformKernel minimalMoves b) volume
        (bind_torusUniformKernel isUnit_det_minimalMoves b)) (meanProj volume) ≤ 94400 / 1807 ∧
    Mixing.B (Markov.densityActionL2 (torusUniformKernel (burgerMoves 1 1) b) volume
        (bind_torusUniformKernel (isUnit_det_burgerMoves 1 1) b)) (meanProj volume)
      ≤ 4 * (3 + 2 * Real.sqrt 2) := by
  have h1 := (hasUniformTorusGap_minimalMoves_sharp.green (by norm_num) b).2.1
  have h2 := (hasUniformTorusGap_unitShears_sharp.green unitShearsGap_mem.1 b).2.1
  rw [one_div_div] at h1
  rw [unitShearsGap_mem.2.2.1] at h2
  exact ⟨h1, h2⟩

end Green

/-! ## Beside the lower bounds: `F_init = λ`, `ν₁₀ = 10 · 1_band λ`, `ε = 1/100` -/

section TwoSides

/-- **Uniform weights, every translation, every `M ≥ 1`, `ε ∈ (0, 1]`**: from `λ` to within `ε` of
`ν_M`, a flow of the policy with `(1 − ε)² M/2 + (1 − ε)/2 ≤ 𝔼τ ≤ M K log⁺(√(M − 1)/ε) + 1 + ε/2`,
at `K = 94400/1807` for the minimal four moves (`2640/23` in `minimalMoves_two_sided`) and
`K = 4(3 + 2√2)` for the unit shears. -/
theorem two_sided_sharp (b : Fin 4 → UnitAddTorus (Fin 2)) {M : ℝ≥0} (hM : 1 ≤ M) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
      F.policy = torusUniformKernel minimalMoves b ∧
      tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 M) ≤ ENNReal.ofReal ε ∧
      ENNReal.ofReal ((1 - ε) ^ 2 * M / 2 + (1 - ε) / 2)
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)
        ≤ ENNReal.ofReal
          (M * max 0 (94400 / 1807 * Real.log (Real.sqrt (M - 1) / ε)) + 1 + ε / 2)) ∧
    ∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
      F.policy = torusUniformKernel (burgerMoves 1 1) b ∧
      tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 M) ≤ ENNReal.ofReal ε ∧
      ENNReal.ofReal ((1 - ε) ^ 2 * M / 2 + (1 - ε) / 2)
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)
        ≤ ENNReal.ofReal (M * max 0 (4 * (3 + 2 * Real.sqrt 2)
          * Real.log (Real.sqrt (M - 1) / ε)) + 1 + ε / 2) := by
  have h1 := hasUniformTorusGap_minimalMoves_sharp.hasQuantRate (by norm_num) b
  have h2 := hasUniformTorusGap_unitShears_sharp.hasQuantRate unitShearsGap_mem.1 b
  rw [one_div_div] at h1
  rw [unitShearsGap_mem.2.2.1] at h2
  exact ⟨(h1.two_sided (by norm_num) (bind_torusUniformKernel isUnit_det_minimalMoves b) hM hε0
    hε1).2, (h2.two_sided (by positivity)
      (bind_torusUniformKernel (isUnit_det_burgerMoves 1 1) b) hM hε0 hε1).2⟩

/-- **Side by side, uniform weights, every translation**, for the very flows of
`minimalMoves_worked_sharp` and `unitShears_worked_sharp`, to `ν₁₀ ≤ 10λ` at `ε = 1/100`: both are
within `1/100` of `ν₁₀`, with `5.3955 ≤ 𝔼τ ≤ 2961.005` for the minimal four moves (`6521.005` in
`minimalMoves_side_by_side`) and `5.3955 ≤ 𝔼τ ≤ 1311.005` for the unit shears. -/
theorem uniform_side_by_side_sharp (b : Fin 4 → UnitAddTorus (Fin 2)) :
    (let F := truncatedFlow (torusUniformKernel minimalMoves b) volume 10 295 volume
        (torusTarget 2 10)
      let P := F.pathLaw volume (virtualTerm F.policy F.outflow volume (torusTarget 2 10))
      tvDist (P.map sampledState) (torusTarget 2 10) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (10791 / 2000) ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (2961 + 1 / 200)) ∧
    let F := truncatedFlow (torusUniformKernel (burgerMoves 1 1) b) volume 10 130 volume
      (torusTarget 2 10)
    let P := F.pathLaw volume (virtualTerm F.policy F.outflow volume (torusTarget 2 10))
    tvDist (P.map sampledState) (torusTarget 2 10) ≤ ENNReal.ofReal (1 / 100) ∧
    ENNReal.ofReal (10791 / 2000) ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (1311 + 1 / 200) := by
  have hM : (1 : ℝ≥0) ≤ 10 := by norm_num
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := 2) hM
  have hle' : torusTarget 2 10 ≤ (10 : ℝ≥0∞) • volume := by simpa using hle
  constructor
  · obtain ⟨-, -, -, -, h5, h6, -⟩ := minimalMoves_worked_sharp b (torusTarget 2 10) hle'
    exact ⟨h6, le_trans (ENNReal.ofReal_le_ofReal (by norm_num))
      ((torus_factor_M_unavoidable hM _ _ (by norm_num) (by norm_num) h6).1
        (bind_torusUniformKernel isUnit_det_minimalMoves b).le), h5⟩
  · obtain ⟨-, -, -, -, h5, h6, -⟩ := unitShears_worked_sharp b (torusTarget 2 10) hle'
    exact ⟨h6, le_trans (ENNReal.ofReal_le_ofReal (by norm_num))
      ((torus_factor_M_unavoidable hM _ _ (by norm_num) (by norm_num) h6).1
        (bind_torusUniformKernel (isUnit_det_burgerMoves 1 1) b).le), h5⟩

/-- **A worked sampler beside its lower bounds**: a policy `π` on `𝕋^d` with a worked sampler at
budget `y` has a flow from `λ` within `1/100` of `ν₁₀` with `𝔼τ ≤ y + 1 + 1/200`; `𝔼τ ≥ 5.3955` if
`λπ ≤ λ`, and `𝔼τ ≥ 4.9005 e^{−2B} + 0.495` if `π` has edge-symmetric softmax logits in `[−B, B]` at
paired unimodular moves. -/
theorem HasWorkedSampler.side_by_side {d : ℕ} [NeZero d]
    {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))} {y : ℝ} {t₀ : ℕ}
    (h : HasWorkedSampler π volume y t₀) :
    ∃ (F : GenerativeFlow (UnitAddTorus (Fin d))) (Fterm : Measure (UnitAddTorus (Fin d))),
      F.policy = π ∧
      tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget d 10)
        ≤ ENNReal.ofReal (1 / 100) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ≤ ENNReal.ofReal (y + 1 + 1 / 200) ∧
      (volume.bind π ≤ volume →
        ENNReal.ofReal (10791 / 2000) ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)) ∧
      ∀ {p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ} {b : Fin p → UnitAddTorus (Fin d)}
        {bar : Fin p → Fin p} {B : ℝ} {s : Fin p → UnitAddTorus (Fin d) → ℝ},
        (∀ i, IsUnit (A i).det) → TorusEdgeLogits A b bar B s →
        IsEGFPolicy π (fun i => torusAffine (A i) (b i)) (softmaxWeights s) →
        ENNReal.ofReal (9801 / 2000 * Real.exp (-(2 * B)) + 99 / 200)
          ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := by
  have hM : (1 : ℝ≥0) ≤ 10 := by norm_num
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := d) hM
  obtain ⟨F, rfl, hQ, hE, -⟩ := h (torusTarget d 10) (by simpa using hle)
  have h6 := hQ.2.2.2.2.2.1
  have hlow := torus_factor_M_unavoidable hM F _ (by norm_num) (by norm_num) h6
  refine ⟨F, _, rfl, h6, hE, fun hinv => le_trans (ENNReal.ofReal_le_ofReal (by norm_num))
    (hlow.1 hinv), fun hA hs hπ => le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    (hlow.2.1 hA hs hπ)⟩
  push_cast; ring

/-- **A non-constant head in each class, both sides** (in the proof, the worked ones), ST4,
`F_init = λ`, target `ν₁₀`, `ε = 1/100`:
* a `λ`-preserving head `≥ 1/8`, every translation: `5.3955 ≤ 𝔼τ ≤ 5941.005` (`13071.005` in
  `preserving_side_by_side`);
* an edge-symmetric head with logits in `[−(log 2)/2, (log 2)/2]`, every two free translations:
  `2.94525 ≤ 𝔼τ ≤ 12601.005` (`27721.005` in `edgeLogits_side_by_side`);
* an edge-symmetric head with logits in `[−1/480, 1/480]`, every two free translations:
  `5.375 ≤ 𝔼τ ≤ 3807.005`. -/
theorem nonconstant_side_by_side_sharp :
    (∀ b : Fin 4 → UnitAddTorus (Fin 2), ∃ α : Fin 4 → UnitAddTorus (Fin 2) → ℝ,
      IsNonconstantHead α ∧ TorusPreservingClass isUnit_det_minimalMoves b (1 / 8) α ∧
      ∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
        IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (b i)) α ∧
        tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 10)
          ≤ ENNReal.ofReal (1 / 100) ∧
        ENNReal.ofReal (10791 / 2000) ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ∧
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)
          ≤ ENNReal.ofReal (5941 + 1 / 200)) ∧
    (∀ c : Fin 2 → UnitAddTorus (Fin 2), ∃ s : Fin 4 → UnitAddTorus (Fin 2) → ℝ,
      IsNonconstantHead (softmaxWeights s) ∧
      TorusEdgeLogits minimalMoves (pairedTranslations c) burgerPairing (Real.log 2 / 2) s ∧
      ∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
        IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (pairedTranslations c i))
          (softmaxWeights s) ∧
        tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 10)
          ≤ ENNReal.ofReal (1 / 100) ∧
        ENNReal.ofReal (11781 / 4000) ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ∧
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)
          ≤ ENNReal.ofReal (12601 + 1 / 200)) ∧
    ∀ c : Fin 2 → UnitAddTorus (Fin 2), ∃ s : Fin 4 → UnitAddTorus (Fin 2) → ℝ,
      IsNonconstantHead (softmaxWeights s) ∧
      TorusEdgeLogits minimalMoves (pairedTranslations c) burgerPairing (1 / 480) s ∧
      ∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
        IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (pairedTranslations c i))
          (softmaxWeights s) ∧
        tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 10)
          ≤ ENNReal.ofReal (1 / 100) ∧
        ENNReal.ofReal (43 / 8) ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ∧
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)
          ≤ ENNReal.ofReal (3807 + 1 / 200) := by
  refine ⟨fun b => ?_, fun c => ?_, fun c => ?_⟩
  · obtain ⟨α, hm, h0, h1, -, -, hn, hcl, hF⟩ := exists_nonconstant_preserving_worked_sharp b
    let θ : (fixedHeadModel b α hm h0 h1).Θ := ⟨0, MemLp.zero, fun _ => le_rfl⟩
    have hπ := isEGFPolicy_flow (fixedHeadModel b α hm h0 h1) minimalMoves θ
    have hπ' : IsEGFPolicy _ (fun i => ⇑(torusMoves isUnit_det_minimalMoves b i)) α := hπ
    obtain ⟨F, Ft, hFπ, h6, hE, hlow, -⟩ := (hF θ).2.side_by_side
    have hinv := (hπ'.invariant_of_isLambdaPreserving
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b) hcl.preserving).le
    exact ⟨α, hn, hcl, F, Ft, by rw [hFπ]; exact hπ, h6, hlow hinv,
      hE.trans (le_of_eq (by norm_num))⟩
  · obtain ⟨s, hm, h0, h1, -, -, hn, hcl, -, hF⟩ := exists_nonconstant_edgeLogits_worked_sharp c
    let θ : (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1).Θ :=
      ⟨0, MemLp.zero, fun _ => le_rfl⟩
    have hπ := isEGFPolicy_flow (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1)
      minimalMoves θ
    obtain ⟨F, Ft, hFπ, h6, hE, -, hlow⟩ := (hF θ).2.side_by_side
    have h := hlow isUnit_det_minimalMoves hcl hπ
    have e : Real.exp (-(2 * (Real.log 2 / 2))) = 1 / 2 := by
      rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [e] at h
    exact ⟨s, hn, hcl, F, Ft, by rw [hFπ]; exact hπ, h6,
      le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) h, hE.trans (le_of_eq (by norm_num))⟩
  · obtain ⟨s, hm, h0, h1, _, _, -, hn, hcl, -, -, -, -, hF⟩ :=
      exists_nonconstant_nearUniform_worked_sharp c
    let θ : (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1).Θ :=
      ⟨0, MemLp.zero, fun _ => le_rfl⟩
    have hπ := isEGFPolicy_flow (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1)
      minimalMoves θ
    obtain ⟨F, Ft, hFπ, h6, hE, -, hlow⟩ := (hF θ).2.2.2.side_by_side
    have h := hlow isUnit_det_minimalMoves hcl hπ
    have e := Real.add_one_le_exp (-(2 * (1 / 480 : ℝ)))
    exact ⟨s, hn, hcl, F, Ft, by rw [hFπ]; exact hπ, h6,
      le_trans (ENNReal.ofReal_le_ofReal (by linarith)) h, hE.trans (le_of_eq (by norm_num))⟩

end TwoSides

end

end EGF
