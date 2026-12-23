import EGF.Alpha.NearConstant
import EGF.Alpha.Kozlov
import EGF.Alpha.Torus
import EGF.Quant.LInfty
import EGF.SpectralGap.FourMovesSharp

/-!
# `1/h ∈ L^q(λ)` for an invariant density `h` and weights bounded below, under a norm gap

`theo:universality_true` — `main.tex:775` (not marked: this file bounds the density of the measure
which the corrected form C-29 takes as a hypothesis; the label is marked in `EGF/Universality.lean`;
see SCOPE)

> Assume that $\ForwardPolicyStar$ is ergodic on $(\Statespace,\lambda)$ with summable
> $L^2$-mixing coefficients (`main.tex:775`)

> A Markov kernel $\pi$ on $(\Statespace,\lambda)$ is summably $L^2$-mixing if $\pi$ admits an
> invariant measure $\widehat \lambda$ equivalent to $\lambda$ (`main.tex:262`)

Setting of every row on a policy: `λ` a probability, `π(s) = ∑ᵢ αⁱ(s) δ_{Φᵢ(s)}` (`main.tex:219`)
with invertible `λ`-preserving moves; `w` constant weights of sum `1` with `‖P_w|L²₀(λ)‖ ≤ ρ < 1`;
`h ≥ 0` measurable, not a.e. `0`, `L_α h = h` a.e. (`L_α = EGF.transferFun`). `h` is **not** assumed
integrable unless a row says so.

## What is proved (no `sorry`)

| | |
|---|---|
| `odds_le_of_mapsTo`; planned form `measureReal_le_of_mapsTo` | expansion: if every `Φᵢ` with `wᵢ ≠ 0` maps `A` into `B` a.e., `odds(A) ≤ ρ² odds(B)`, `odds(A) = λ(A)/(1 − λ(A))`; `w` of any sign |
| `harnack_low_odds`, `harnack_high_odds`, `harnack_low_tail`, `harnack_high_tail`; planned form `harnack_tails_planned` | if `a h ≤ h∘Φᵢ` a.e. for every `i`, `a > 0`: `λ{h < aⁿu} ≤ θ/(1 − θ) ρ²ⁿ`, `θ = λ{h < u} < 1`, and `λ{v < aⁿh} ≤ θ'/(1 − θ') ρ²ⁿ`, `θ' = λ{v < h} < 1` |
| `harnack_lintegral_rpow_neg_le`, `harnack_lintegral_rpow_le`, `harnack_moments`, `fixed_two_sided_tails` | hence, for `αᵢ ≥ a` a.e., `0 < a < 1`: `h > 0` a.e. and `h^{±q} ∈ L¹(λ)` for `q > 0`, `ρ² < a^q`, with explicit bounds |
| `sum_sq_le_sq_of_normGap`, `lt_one_of_sq_lt_rpow`, `integrable_rpow_of_le_one`, `minimalMoves_harnack_exponent_lt_one` | **the planned high tail is no gain for an integrable `h`**: with `w ≥ 0`, `a > 0`, `pa ≤ 1` and sets of arbitrarily small positive measure, `ρ² < a^q` forces `q < 1`, where `h^q ∈ L¹` is trivial |
| `super_lintegral_rpow_neg_le`, `fixed_rpow_neg`, `IsEGFPolicy.invariant_rpow_neg` | **the better low tail**: `αᵢ ≥ m wᵢ` a.e., `m > 0`, `w ≥ 0`: `1/h ∈ L^q(λ)` for every `q ≥ 0` with `ρ² < m^q`, by a reverse Hölder inequality, with an explicit bound; `αᵢ ≥ a`, `w = 1/p` give `m = pa` in place of `a` |
| `sub_high_tail`, `fixed_rpow` | **the better high tail**: `αᵢ ≤ M wᵢ` a.e., `w ≥ 0`, and `h ∈ L²(λ)`: `h ∈ L^q(λ)` for every `q > 0` with `M^q ρ² < 1`, beyond `q = 2` if `Mρ < 1` |
| `nearConst_fixed_rpow`, `nearConst_fixed_rpow_neg`, `IsEGFPolicy.nearConst_moments`, `chebyshev_tails` | near-constant weights, `∣αᵢ − wᵢ∣ ≤ δᵢ` a.e., `δ = ∑ᵢ δᵢ`, `ρ + δ < 1`: if `h ∈ L²` (as for the invariant probability), `h ∈ L^q` for `q > 0` with `(1 + δ)^q(ρ + δ)² < (1 + δ)²`, so for some `q > 2`; if also `δᵢ ≤ wᵢ`, `1/h ∈ L^q` for `q ≥ 0` with `(ρ + δ)² < (1 − δ)^q(1 − δ)²`; for the invariant probability `hλ`, `λ{h < 1/2} ≤ 4η²`, `η = δ/(1 − ρ − δ)` |
| `HasUniformTorusGap.invariant_rpow_neg`, `eighth_exponents`, `minimalMoves_eighth`, `sanov_eighth` | `h = dμ/dλ` of a non-zero finite invariant `μ ≪ λ`, every translation. `𝕋^d`, uniform gap `g > 0`, `αᵢ ≥ a > 0` a.e.: `1/h ∈ L^q` for `q ≥ 0`, `(1 − g)² < (pa)^q`. `𝕋²`, `αᵢ ≥ 1/8` a.e.: `1/h ∈ L^{1/18}` for the minimal four moves, `L^{2/5}` for Sanov's shears |
| `minimalMoves_nearUniform_moments`, `exists_nonconstant_densityTails` | minimal four moves, `∣αᵢ − 1/4∣ ≤ 1/1600` a.e.: `h, 1/h ∈ L^15(λ)` and `λ{h < t} ≤ 52t⁴`, `t > 0`; a non-constant `α` meeting the hypotheses, `λπ ≠ λ` |

## How informative the exponents are

At the minimal four moves (`ρ = 92593/94400`, `EGF.minimalMoves_normGap_sharp`) and `αᵢ ≥ 1/8`: the
planned exponent (`ρ² < a^q`) lies between `1/54` and `1/53`, the improved one (`ρ² < (4a)^q`, low
tail only) between `1/18` and `1/17`. Both say that `h` is not too small in a very weak sense; no
rate of practical use follows. The planned **high** tail says nothing on an integrable `h`
beyond Markov's inequality. For weights within `1/1600` of `1/4` the exponent is `15` on both
sides, against `2` for the high tail and none for the low tail (`λ{h < t}` bounded by
`(η/(1 − t))²`, `η < 361/2400`) from `‖h − 1‖₂ ≤ η` alone. The admissible `q` tend to `∞` as the
weights tend to positive constants with a norm gap.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `(𝒮, λ)`, `λ` finite (v2 at `c48e1dd`, l.903) | ⚠ strengthened: `λ` a probability (a normalization) |
| a finite invariant `λ̂ ~ λ` | ⚠ weakened: any measurable `h ≥ 0`, not a.e. `0`, `L_α h = h`; `h ∈ L²(λ)` only for `h ∈ L^q`, `M^q ρ² < 1` |
| added (B.1 is for any kernel) | ⚠ strengthened: invertible `λ`-preserving moves, `NormGap (markovOp₀ ℝ w hΦ) ρ`, `ρ < 1`, `∑ᵢ wᵢ = 1`; and one of `αᵢ ≥ a`; `m wᵢ ≤ αᵢ` with `w ≥ 0`; `αᵢ ≤ M wᵢ` with `w ≥ 0`; `∣αᵢ − wᵢ∣ ≤ δᵢ` (and `δᵢ ≤ wᵢ` for `1/h`), a.e. |
| near-constancy (the plan's (5)) | not used for the tails from `αᵢ ≥ a` or `αᵢ ≥ m wᵢ` |

## SCOPE (disclosed)

No `sorry`, no cited input. Not marked: `theo:universality_true` is certified in its printed form by
`EGF.main_universality`; this file is a strengthening for the new iteration (DEC-303) and anchors
no corrections entry. No essential bound on `h` or `1/h` is proved or refuted, and no exponent is
claimed optimal. The plan's statements (1)–(6) are true; the rate `κ` of its (3) is replaced by
`ρ² ≤ κ` (with the constant `θ/(1 − θ)` for `θ`), and the planned form is
kept. For weights only bounded below, no
high tail better than Markov's is proved for an integrable `h`; for a non-integrable `h` the
high tail is new, but no such `h` is exhibited. In Lean `h^{−q}` is `0` where `h = 0`, for `q ≠ 0`:
a null set, by the positivity stated beside it. No sampling-time bound is drawn. This file gets
the existence of `h` only for near-constant weights (`EGF.IsEGFPolicy.nearConst_invariant`); a floor
`a < 1/11` does not give a finite invariant `μ ≪ λ`, `μ ≠ 0`, at the minimal four moves with a
common fixed point (`EGF.TorusSink.no_invariant`, `EGF/Alpha/TorusSink.lean`); at the floor `1/8` of
`minimalMoves_eighth` the question is open here. Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-alpha-density-tails` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-! ## The gap on functions -/

section Gap

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} [IsProbabilityMeasure lam] {p : ℕ}
  {Ψ : Fin p → X → X} {w : Fin p → ℝ} {ρ : ℝ}

omit [IsProbabilityMeasure lam] in
/-- The average `x ↦ ∑ᵢ wᵢ f(Ψᵢ x)` of an `L²` function is in `L²`. -/
theorem memLp_moveAvg (hΨ : ∀ i, MeasurePreserving (Ψ i) lam lam) (w : Fin p → ℝ) {f : X → ℝ}
    (hf : MemLp f 2 lam) : MemLp (fun x => ∑ i, w i * f (Ψ i x)) 2 lam :=
  memLp_finsetSum _ fun i _ => (hf.comp_measurePreserving (hΨ i)).const_mul (w i)

omit [IsProbabilityMeasure lam] in
/-- The average has the integral of `f`, for weights of sum `1`. -/
theorem integral_moveAvg (hΨ : ∀ i, MeasurePreserving (Ψ i) lam lam) (hw1 : ∑ i, w i = 1)
    {f : X → ℝ} (hf : Integrable f lam) :
    ∫ x, ∑ i, w i * f (Ψ i x) ∂lam = ∫ x, f x ∂lam := by
  have h : ∀ i, Integrable (fun x => f (Ψ i x)) lam := fun i =>
    (hΨ i).integrable_comp_of_integrable hf
  rw [integral_finsetSum _ fun i _ => (h i).const_mul _]
  have e : ∀ i, ∫ x, w i * f (Ψ i x) ∂lam = w i * ∫ x, f x ∂lam := fun i => by
    rw [integral_const_mul]
    congr 1
    have := integral_map (μ := lam) (hΨ i).aemeasurable (f := f)
      (by rw [(hΨ i).map_eq]; exact hf.1)
    rw [(hΨ i).map_eq] at this
    exact this.symm
  simp only [e]
  rw [← Finset.sum_mul, hw1, one_mul]

/-- **The gap on functions**: `∫ (∑ᵢ wᵢ f∘Ψᵢ − c)² dλ ≤ ρ² ∫ (f − c)² dλ` with `c = ∫ f dλ`, for
`f ∈ L²(λ)` and weights of sum `1` and any sign. -/
theorem integral_sq_moveAvg_sub_le (hΨ : ∀ i, MeasurePreserving (Ψ i) lam lam)
    (hw1 : ∑ i, w i = 1) (hρ : NormGap (markovOp₀ ℝ w hΨ) ρ) {f : X → ℝ} (hf : MemLp f 2 lam) :
    ∫ x, (∑ i, w i * f (Ψ i x) - ∫ y, f y ∂lam) ^ 2 ∂lam ≤
      ρ ^ 2 * ∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam := by
  set c := ∫ y, f y ∂lam with hc
  have hg : MemLp (fun x => f x - c) 2 lam := hf.sub (memLp_const c)
  have hg0 : ∫ x, (f x - c) ∂lam = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _)]; simp [hc]
  set F : L2Zero ℝ lam := ⟨hg.toLp _, toLp_mem_L2Zero hg hg0⟩ with hF
  have sqn : ∀ G : Lp ℝ 2 lam, ‖G‖ ^ 2 = ∫ x, (G x) ^ 2 ∂lam := fun G => by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have h1 : ‖markovOp₀ ℝ w hΨ F‖ ≤ ρ * ‖F‖ := ContinuousLinearMap.le_of_opNorm_le _ hρ F
  have h2 : ‖markovOp₀ ℝ w hΨ F‖ ^ 2 ≤ ρ ^ 2 * ‖F‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [Submodule.coe_norm, Submodule.coe_norm, coe_markovOp₀_apply, sqn, sqn] at h2
  have hFf : ((F : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] fun x => f x - c := hg.coeFn_toLp
  have e1 : ∫ x, ((F : Lp ℝ 2 lam) x) ^ 2 ∂lam = ∫ x, (f x - c) ^ 2 ∂lam :=
    integral_congr_ae (hFf.mono fun x hx => by simp only [hx])
  have e2 : ∫ x, (markovOp ℝ w hΨ (F : Lp ℝ 2 lam) x) ^ 2 ∂lam =
      ∫ x, (∑ i, w i * f (Ψ i x) - c) ^ 2 ∂lam := by
    refine integral_congr_ae ?_
    have h3 : ∀ i, (fun x => (F : Lp ℝ 2 lam) (Ψ i x)) =ᵐ[lam] fun x => f (Ψ i x) - c := fun i =>
      (hΨ i).quasiMeasurePreserving.ae_eq_comp hFf
    filter_upwards [coeFn_markovOp w hΨ (F : Lp ℝ 2 lam), ae_all_iff.2 h3] with x hx hx3
    rw [hx]
    simp only [hx3, RCLike.ofReal_real_eq_id, id]
    congr 1
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  rwa [e1, e2] at h2

/-- `∫ (f − c)² = ∫ f² − c²`, `c = ∫ f`. -/
theorem integral_sub_mean_sq {f : X → ℝ} (hf : MemLp f 2 lam) :
    ∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam = ∫ x, f x ^ 2 ∂lam - (∫ y, f y ∂lam) ^ 2 := by
  set c := ∫ y, f y ∂lam with hc
  have h1 := hf.integrable one_le_two
  have e : ∀ x, (f x - c) ^ 2 = f x ^ 2 - 2 * c * f x + c ^ 2 := fun x => by ring
  have h2 : Integrable (fun x => f x ^ 2 - 2 * c * f x) lam :=
    hf.integrable_sq.sub (h1.const_mul _)
  simp only [e]
  rw [integral_add h2 (integrable_const _),
    integral_sub hf.integrable_sq (h1.const_mul _), integral_const_mul, ← hc]
  simp
  ring

/-- **The gap on functions, second moments**: `∫ (∑ᵢ wᵢ f∘Ψᵢ)² ≤ (∫f)² + ρ² (∫f² − (∫f)²)`. -/
theorem integral_moveAvg_sq_le (hΨ : ∀ i, MeasurePreserving (Ψ i) lam lam)
    (hw1 : ∑ i, w i = 1) (hρ : NormGap (markovOp₀ ℝ w hΨ) ρ) {f : X → ℝ} (hf : MemLp f 2 lam) :
    ∫ x, (∑ i, w i * f (Ψ i x)) ^ 2 ∂lam ≤
      (∫ x, f x ∂lam) ^ 2 + ρ ^ 2 * (∫ x, f x ^ 2 ∂lam - (∫ x, f x ∂lam) ^ 2) := by
  have h := integral_sq_moveAvg_sub_le hΨ hw1 hρ hf
  rw [integral_sub_mean_sq hf] at h
  have h2 := integral_sub_mean_sq (memLp_moveAvg hΨ w hf)
  rw [integral_moveAvg hΨ hw1 (hf.integrable one_le_two)] at h2
  linarith

/-- The gap of a family is the gap of the inverse family. -/
theorem normGap_symm {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ) :
    NormGap (markovOp₀ ℝ w fun i => MeasurePreserving.symm (Φ i) (hΦ i)) ρ := by
  rw [← adjoint_markovOp₀ w Φ hΦ]
  exact normGap_adjoint_iff.2 hρ

/-! ## Expansion: the odds of a set contract -/

/-- **Expansion, in odds**: if every `Ψᵢ` with `wᵢ ≠ 0` maps `A` into `B` (a.e.), then
`λ(A)(1 − λ(B)) ≤ ρ² λ(B)(1 − λ(A))`, i.e. `odds(A) ≤ ρ² odds(B)`. Weights of sum `1`, any sign. -/
theorem odds_le_of_mapsTo (hΨ : ∀ i, MeasurePreserving (Ψ i) lam lam)
    (hw1 : ∑ i, w i = 1) (hρ : NormGap (markovOp₀ ℝ w hΨ) ρ) {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : ∀ i, w i ≠ 0 → ∀ᵐ x ∂lam, x ∈ A → Ψ i x ∈ B) :
    lam.real A * (1 - lam.real B) ≤ ρ ^ 2 * (lam.real B * (1 - lam.real A)) := by
  set f : X → ℝ := B.indicator fun _ => (1 : ℝ) with hf
  have hfL : MemLp f 2 lam := (memLp_const 1).indicator hB
  set a := lam.real A with ha
  set b := lam.real B with hb
  have hfi : ∫ x, f x ∂lam = b := by rw [hf, integral_indicator_const _ hB]; simp [hb]
  have hfi2 : ∫ x, f x ^ 2 ∂lam = b := by
    rw [← hfi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ B <;> simp [hf, hx]
  have hv := integral_sq_moveAvg_sub_le hΨ hw1 hρ hfL
  rw [integral_sub_mean_sq hfL, hfi, hfi2] at hv
  set g : X → ℝ := fun x => ∑ i, w i * f (Ψ i x) with hg
  have hgL : MemLp g 2 lam := memLp_moveAvg hΨ w hfL
  have hgi : ∫ x, g x ∂lam = b := by
    rw [hg, integral_moveAvg hΨ hw1 (hfL.integrable one_le_two), hfi]
  -- Cantelli with the shift `t = ρ² b`
  set t := ρ ^ 2 * b with ht
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hb1 : b ≤ 1 := measureReal_le_one
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  have ht0 : 0 ≤ t := mul_nonneg (sq_nonneg _) hb0
  have hgb : MemLp (fun x => g x - b) 2 lam := hgL.sub (memLp_const b)
  have hgbt : MemLp (fun x => g x - b + t) 2 lam := hgb.add (memLp_const t)
  have hone : ∀ᵐ x ∂lam, x ∈ A → g x = 1 := by
    have hAB' : ∀ i, ∀ᵐ x ∂lam, w i ≠ 0 → x ∈ A → Ψ i x ∈ B := fun i => by
      by_cases hi : w i = 0
      · exact ae_of_all _ fun x h => absurd hi h
      · exact (hAB i hi).mono fun x hx _ => hx
    filter_upwards [ae_all_iff.2 hAB'] with x hx hxA
    simp only [hg, hf]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hw1
    by_cases hi : w i = 0
    · rw [hi, zero_mul]
    · rw [Set.indicator_of_mem (hx i hi hxA), mul_one]
  have h1 : a * (1 - b + t) ^ 2 ≤ ∫ x, (g x - b + t) ^ 2 ∂lam := by
    have e : ∫ x, A.indicator (fun _ => (1 - b + t) ^ 2) x ∂lam = a * (1 - b + t) ^ 2 := by
      rw [integral_indicator_const _ hA, smul_eq_mul]
    rw [← e]
    refine integral_mono_ae ((integrable_const _).indicator hA) hgbt.integrable_sq ?_
    filter_upwards [hone] with x hx
    by_cases hxA : x ∈ A
    · simp only [Set.indicator_of_mem hxA, hx hxA]; exact le_rfl
    · simp only [Set.indicator_of_notMem hxA]; positivity
  have h2 : ∫ x, (g x - b + t) ^ 2 ∂lam = ∫ x, (g x - b) ^ 2 ∂lam + t ^ 2 := by
    have e : ∀ x, (g x - b + t) ^ 2 = (g x - b) ^ 2 + 2 * t * (g x - b) + t ^ 2 := fun x => by ring
    have h3 : Integrable (fun x => (g x - b) ^ 2 + 2 * t * (g x - b)) lam :=
      hgb.integrable_sq.add ((hgb.integrable one_le_two).const_mul _)
    simp only [e]
    rw [integral_add h3 (integrable_const _), integral_add hgb.integrable_sq
      ((hgb.integrable one_le_two).const_mul _), integral_const_mul,
      integral_sub (hgL.integrable one_le_two) (integrable_const _), hgi]
    simp
  have h3 : a * (1 - b + t) ^ 2 ≤ t * (1 - b + t) := by nlinarith
  rcases eq_or_lt_of_le (show 0 ≤ 1 - b + t by linarith) with h0 | h0
  · have : b = 1 := by linarith
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ha1)]
  · have h4 : a * (1 - b + t) ≤ t := by
      refine le_of_mul_le_mul_right ?_ h0
      nlinarith
    simp only [ht] at h4
    nlinarith

/-- **The planned form of the expansion**, weaker than `odds_le_of_mapsTo`:
`λ(A) ≤ λ(B)(λ(B) + ρ²(1 − λ(B)))`. -/
theorem measureReal_le_of_mapsTo (hΨ : ∀ i, MeasurePreserving (Ψ i) lam lam)
    (hw1 : ∑ i, w i = 1) (hρ : NormGap (markovOp₀ ℝ w hΨ) ρ) {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : ∀ i, w i ≠ 0 → ∀ᵐ x ∂lam, x ∈ A → Ψ i x ∈ B) :
    lam.real A ≤ lam.real B * (lam.real B + ρ ^ 2 * (1 - lam.real B)) := by
  have h := odds_le_of_mapsTo hΨ hw1 hρ hA hB hAB
  set a := lam.real A
  set b := lam.real B
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hb1 : b ≤ 1 := measureReal_le_one
  have ha1 : a ≤ 1 := measureReal_le_one
  have hr : 0 ≤ ρ ^ 2 := sq_nonneg _
  generalize ρ ^ 2 = r at *
  rcases eq_or_lt_of_le hb1 with h1 | h1
  · rw [h1]; linarith
  · have hD : 0 < 1 - b + r * b := by nlinarith [mul_nonneg hr hb0]
    refine le_of_mul_le_mul_right ?_ hD
    have e : b * (b + r * (1 - b)) * (1 - b + r * b) - r * b = b * (b * (1 - b) * (1 - r) ^ 2) := by
      ring
    have : 0 ≤ b * (b * (1 - b) * (1 - r) ^ 2) := by
      have := sub_nonneg.2 hb1
      positivity
    nlinarith

/-- A set mapped into itself by every `Ψᵢ` with `wᵢ ≠ 0` is null or of full measure, if `ρ < 1`. -/
theorem measureReal_eq_zero_or_one_of_mapsTo (hΨ : ∀ i, MeasurePreserving (Ψ i) lam lam)
    (hw1 : ∑ i, w i = 1) (hρ : NormGap (markovOp₀ ℝ w hΨ) ρ) (hρ1 : ρ < 1) {A : Set X}
    (hA : MeasurableSet A) (hAA : ∀ i, w i ≠ 0 → ∀ᵐ x ∂lam, x ∈ A → Ψ i x ∈ A) :
    lam A = 0 ∨ lam Aᶜ = 0 := by
  have h1 := odds_le_of_mapsTo hΨ hw1 hρ hA hA hAA
  have hr : ρ ^ 2 < 1 := by
    have : 0 ≤ ρ := (norm_nonneg (markovOp₀ ℝ w hΨ)).trans hρ
    nlinarith
  set z := lam.real A with hz
  have hz0 : 0 ≤ z := measureReal_nonneg
  have hz1 : z ≤ 1 := measureReal_le_one
  have h2 : z * (1 - z) = 0 := by
    have := mul_nonneg hz0 (sub_nonneg.2 hz1)
    nlinarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact Or.inl ((measureReal_eq_zero_iff).1 h3)
  · refine Or.inr ((prob_compl_eq_zero_iff hA).2 ?_)
    rw [← ofReal_measureReal, ← hz, show z = 1 by linarith, ENNReal.ofReal_one]

/-! ## The two tails of a function with a Harnack inequality along the moves -/

omit [MeasurableSpace X] [IsProbabilityMeasure lam] in
/-- Iteration of a contraction of odds. -/
theorem odds_iterate {x : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (h1 : ∀ n, x n ≤ 1)
    (h : ∀ n, x (n + 1) * (1 - x n) ≤ r * (x n * (1 - x (n + 1)))) (n : ℕ) :
    x n * (1 - x 0) ≤ r ^ n * (x 0 * (1 - x n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_lt_of_le (h1 n) with hn | hn
    · rw [hn] at ih
      have h2 : x 0 = 1 := le_antisymm (h1 0) (by nlinarith)
      rw [h2, sub_self, mul_zero, one_mul]
      exact mul_nonneg (pow_nonneg hr _) (sub_nonneg.2 (h1 _))
    · have hd : 0 < 1 - x n := by linarith
      refine le_of_mul_le_mul_right ?_ hd
      have a1 := mul_le_mul_of_nonneg_right (h n) (sub_nonneg.2 (h1 0))
      have a2 := mul_le_mul_of_nonneg_left ih (mul_nonneg hr (sub_nonneg.2 (h1 (n + 1))))
      rw [pow_succ]
      nlinarith

section Harnack

variable {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw1 : ∑ i, w i = 1)
  (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ) {h : X → ℝ} (hm : Measurable h) {a : ℝ} (ha : 0 < a)
  (hh : ∀ i, ∀ᵐ x ∂lam, a * h x ≤ h (Φ i x))

include hΦ hh in
omit [IsProbabilityMeasure lam] in
/-- Harnack along the inverse moves: `a h(Φᵢ⁻¹x) ≤ h(x)`. -/
theorem harnack_symm (i : Fin p) : ∀ᵐ x ∂lam, a * h ((Φ i).symm x) ≤ h x := by
  filter_upwards [(MeasurePreserving.symm (Φ i) (hΦ i)).quasiMeasurePreserving.ae (hh i)] with x hx
  rwa [MeasurableEquiv.apply_symm_apply] at hx

include hΦ hw1 hρ hm ha hh in
/-- One step of the low tail: `odds{h < a v} ≤ ρ² odds{h < v}`. -/
theorem harnack_low_step (v : ℝ) :
    lam.real {x | h x < a * v} * (1 - lam.real {x | h x < v}) ≤
      ρ ^ 2 * (lam.real {x | h x < v} * (1 - lam.real {x | h x < a * v})) := by
  refine odds_le_of_mapsTo (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) hw1 (normGap_symm hΦ hρ)
    (measurableSet_lt hm measurable_const) (measurableSet_lt hm measurable_const) fun i _ => ?_
  filter_upwards [harnack_symm hΦ hh i] with x hx hxA
  exact lt_of_mul_lt_mul_left (hx.trans_lt hxA) ha.le

include hw1 hρ hm hh in
/-- One step of the high tail: `odds{v < a h} ≤ ρ² odds{v < h}`. -/
theorem harnack_high_step (v : ℝ) :
    lam.real {x | v < a * h x} * (1 - lam.real {x | v < h x}) ≤
      ρ ^ 2 * (lam.real {x | v < h x} * (1 - lam.real {x | v < a * h x})) := by
  refine odds_le_of_mapsTo hΦ hw1 hρ (measurableSet_lt measurable_const (hm.const_mul a))
    (measurableSet_lt measurable_const hm) fun i _ => ?_
  filter_upwards [hh i] with x hx hxA
  exact lt_of_lt_of_le hxA hx

include hΦ hw1 hρ hm ha hh in
/-- **The low tail, in odds**: `odds{h < aⁿ u} ≤ ρ²ⁿ odds{h < u}`. -/
theorem harnack_low_odds (u : ℝ) (n : ℕ) :
    lam.real {x | h x < a ^ n * u} * (1 - lam.real {x | h x < u}) ≤
      (ρ ^ 2) ^ n * (lam.real {x | h x < u} * (1 - lam.real {x | h x < a ^ n * u})) := by
  have := odds_iterate (x := fun n => lam.real {x | h x < a ^ n * u}) (sq_nonneg ρ)
    (fun _ => measureReal_le_one) (fun n => by
      have := harnack_low_step hΦ hw1 hρ hm ha hh (a ^ n * u)
      rwa [← mul_assoc, ← pow_succ'] at this) n
  simpa using this

include hw1 hρ hm ha hh in
/-- **The high tail, in odds**: `odds{v < aⁿ h} ≤ ρ²ⁿ odds{v < h}`. No integrability of `h`. -/
theorem harnack_high_odds (v : ℝ) (n : ℕ) :
    lam.real {x | v < a ^ n * h x} * (1 - lam.real {x | v < h x}) ≤
      (ρ ^ 2) ^ n * (lam.real {x | v < h x} * (1 - lam.real {x | v < a ^ n * h x})) := by
  have := odds_iterate (x := fun n => lam.real {x | v < a ^ n * h x}) (sq_nonneg ρ)
    (fun _ => measureReal_le_one) (fun n => by
      have hs := harnack_high_step hΦ hw1 hρ hm hh (v / a ^ n)
      have hn := pow_pos ha n
      have e1 : {x | v / a ^ n < a * h x} = {x | v < a ^ (n + 1) * h x} := by
        ext x; simp only [Set.mem_setOf_eq, div_lt_iff₀ hn]; ring_nf
      have e2 : {x | v / a ^ n < h x} = {x | v < a ^ n * h x} := by
        ext x; simp only [Set.mem_setOf_eq, div_lt_iff₀ hn]; ring_nf
      rwa [e1, e2] at hs) n
  simpa using this

/-- From odds to measures: `x(1 − θ) ≤ r θ(1 − x)` gives `x ≤ θ/(1 − θ) r`. -/
theorem le_of_odds {x θ r : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (h : x * (1 - θ) ≤ r * (θ * (1 - x))) : x ≤ θ / (1 - θ) * r := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hr (mul_nonneg hθ0 hx)]

include hΦ hw1 hρ hm ha hh in
/-- **The low tail**: `λ{h < aⁿ u} ≤ θ/(1 − θ) ρ²ⁿ`, `θ = λ{h < u} < 1`. -/
theorem harnack_low_tail {u : ℝ} (hu : lam.real {x | h x < u} < 1) (n : ℕ) :
    lam.real {x | h x < a ^ n * u} ≤
      lam.real {x | h x < u} / (1 - lam.real {x | h x < u}) * (ρ ^ 2) ^ n :=
  le_of_odds (by positivity) measureReal_nonneg measureReal_nonneg hu
    (harnack_low_odds hΦ hw1 hρ hm ha hh u n)

include hw1 hρ hm ha hh in
/-- **The high tail**: `λ{v < aⁿ h} ≤ θ/(1 − θ) ρ²ⁿ`, `θ = λ{v < h} < 1`. -/
theorem harnack_high_tail {v : ℝ} (hv : lam.real {x | v < h x} < 1) (n : ℕ) :
    lam.real {x | v < a ^ n * h x} ≤
      lam.real {x | v < h x} / (1 - lam.real {x | v < h x}) * (ρ ^ 2) ^ n :=
  le_of_odds (by positivity) measureReal_nonneg measureReal_nonneg hv
    (harnack_high_odds hΦ hw1 hρ hm ha hh v n)

/-- The iteration of the planned form: `x_{n+1} ≤ x_n (x_n + r(1 − x_n))` gives `x_n ≤ κⁿ x_0`
with `κ = 1 − (1 − r)(1 − x_0)`, for `0 ≤ r ≤ 1`. -/
theorem le_pow_of_step {x : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (h0 : ∀ n, 0 ≤ x n)
    (h1 : ∀ n, x n ≤ 1) (h : ∀ n, x (n + 1) ≤ x n * (x n + r * (1 - x n))) (n : ℕ) :
    x n ≤ (1 - (1 - r) * (1 - x 0)) ^ n * x 0 ∧ x n ≤ x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := h n
    have h2 : x n + r * (1 - x n) ≤ 1 - (1 - r) * (1 - x 0) := by nlinarith [ih.2]
    have h3 : 1 - (1 - r) * (1 - x 0) ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 (h1 0))]
    have h4 : 0 ≤ x n + r * (1 - x n) := add_nonneg (h0 n) (mul_nonneg hr (sub_nonneg.2 (h1 n)))
    have h5 := mul_le_mul_of_nonneg_left h2 (h0 n)
    refine ⟨?_, by nlinarith [h0 n, ih.2]⟩
    have h6 := mul_le_mul_of_nonneg_right ih.1 (h4.trans h2)
    rw [pow_succ]
    nlinarith

include hΦ hw1 hρ hm ha hh in
/-- **The planned form of the two tails**: with `κ(θ) = 1 − (1 − ρ²)(1 − θ)` and `ρ ≤ 1`,
`λ{h < aⁿ u} ≤ κ(λ{h < u})ⁿ λ{h < u}` and `λ{v < aⁿ h} ≤ κ(λ{v < h})ⁿ λ{v < h}`. The rate `κ`
is never below `ρ²`, the rate of `harnack_low_tail` and `harnack_high_tail`. -/
theorem harnack_tails_planned (hρ1 : ρ ≤ 1) (u v : ℝ) (n : ℕ) :
    lam.real {x | h x < a ^ n * u} ≤
        (1 - (1 - ρ ^ 2) * (1 - lam.real {x | h x < u})) ^ n * lam.real {x | h x < u} ∧
      lam.real {x | v < a ^ n * h x} ≤
        (1 - (1 - ρ ^ 2) * (1 - lam.real {x | v < h x})) ^ n * lam.real {x | v < h x} := by
  have hr1 : ρ ^ 2 ≤ 1 := pow_le_one₀ ((norm_nonneg (markovOp₀ ℝ w hΦ)).trans hρ) hρ1
  constructor
  · have := (le_pow_of_step (x := fun n => lam.real {x | h x < a ^ n * u}) (sq_nonneg ρ) hr1
      (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) (fun n =>
        measureReal_le_of_mapsTo (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) hw1
          (normGap_symm hΦ hρ) (measurableSet_lt hm measurable_const)
          (measurableSet_lt hm measurable_const) fun i _ => by
            filter_upwards [harnack_symm hΦ hh i] with x hx hxA
            have hxA' : h x < a ^ (n + 1) * u := hxA
            rw [pow_succ', mul_assoc] at hxA'
            exact lt_of_mul_lt_mul_left (hx.trans_lt hxA') ha.le) n).1
    simpa using this
  · have := (le_pow_of_step (x := fun n => lam.real {x | v < a ^ n * h x}) (sq_nonneg ρ) hr1
      (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) (fun n =>
        measureReal_le_of_mapsTo hΦ hw1 hρ (measurableSet_lt measurable_const (hm.const_mul _))
          (measurableSet_lt measurable_const (hm.const_mul _)) fun i _ => by
            filter_upwards [hh i] with x hx hxA
            have hxA' : v < a ^ (n + 1) * h x := hxA
            rw [pow_succ, mul_assoc] at hxA'
            exact lt_of_lt_of_le hxA' (mul_le_mul_of_nonneg_left hx (pow_pos ha n).le)) n).1
    simpa using this

include hΦ hw1 hρ hm ha hh in
/-- **Positivity by the expansion** (T-egf-alpha-kozlov (1) by another route): a non-negative `h`
with a Harnack inequality along the moves, `ρ < 1`, is a.e. positive unless it is a.e. zero. -/
theorem harnack_ae_pos (hρ1 : ρ < 1) (h0 : ∀ x, 0 ≤ h x) (hne : ¬ h =ᵐ[lam] 0) :
    ∀ᵐ x ∂lam, 0 < h x := by
  have hZ : MeasurableSet {x | h x = 0} := hm (measurableSet_singleton 0)
  rcases measureReal_eq_zero_or_one_of_mapsTo (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) hw1
    (normGap_symm hΦ hρ) hρ1 hZ fun i _ => by
      filter_upwards [harnack_symm hΦ hh i] with x hx hxA
      have hxA' : h x = 0 := hxA
      rw [hxA'] at hx
      exact le_antisymm (nonpos_of_mul_nonpos_right hx ha) (h0 _) with h4 | h4
  · have h5 : ∀ᵐ x ∂lam, h x ≠ 0 := by rw [ae_iff]; simpa using h4
    exact h5.mono fun x hx => lt_of_le_of_ne (h0 x) (Ne.symm hx)
  · exact absurd h4 hne

end Harnack

/-! ## From geometric tails to moments -/

/-- **Moments from a geometric tail**: if `λ{bⁿK < f} ≤ C κⁿ` for every `n`, `b > 1`, and
`b^q κ < 1`, `q > 0`, then `∫ f^q dλ ≤ K^q (1 + b^q C/(1 − b^q κ))`. -/
theorem lintegral_rpow_le_of_geometric {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {b K C κ q : ℝ} (hb : 1 < b) (hK : 0 < K) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hq : 0 < q)
    (hbq : b ^ q * κ < 1) (h : ∀ n : ℕ, lam.real {x | b ^ n * K < f x} ≤ C * κ ^ n) :
    ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂lam ≤
      ENNReal.ofReal (K ^ q * (1 + b ^ q * C / (1 - b ^ q * κ))) := by
  have hb0 : 0 < b := by linarith
  have hbq0 : 0 < b ^ q := Real.rpow_pos_of_pos hb0 q
  have hKq : 0 < K ^ q := Real.rpow_pos_of_pos hK q
  set c : ℕ → ℝ := fun n => (b ^ (n + 1) * K) ^ q with hc
  have hc' : ∀ n, c n = K ^ q * b ^ q * (b ^ q) ^ n := fun n => by
    rw [hc]
    simp only
    rw [Real.mul_rpow (by positivity) hK.le, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le,
      mul_comm ((n + 1 : ℕ) : ℝ) q, Real.rpow_mul hb0.le, Real.rpow_natCast, pow_succ]
    ring
  have hc0 : ∀ n, 0 ≤ c n := fun n => by rw [hc']; positivity
  set A : ℕ → Set X := fun n => {x | b ^ n * K < f x} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n => measurableSet_lt measurable_const hf
  have hpt : ∀ x, ENNReal.ofReal (f x ^ q) ≤
      ENNReal.ofReal (K ^ q) + ∑' n, (A n).indicator (fun _ => ENNReal.ofReal (c n)) x := by
    intro x
    rcases le_or_gt (f x) K with hx | hx
    · exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hf0 x) hx hq.le)).trans le_self_add
    · -- the level `n` with `bⁿK < f x ≤ bⁿ⁺¹K`
      have hex : ∃ n : ℕ, f x ≤ b ^ (n + 1) * K := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (f x / K) hb
        refine ⟨n, ?_⟩
        rw [← div_le_iff₀ hK]
        exact hn.le.trans (pow_le_pow_right₀ hb.le (Nat.le_succ n))
      classical
      set n := Nat.find hex with hn
      have h1 : f x ≤ b ^ (n + 1) * K := Nat.find_spec hex
      have h2 : b ^ n * K < f x := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · rw [h0]; simpa using hx
        · have := Nat.find_min hex (m := n - 1) (by omega)
          rw [not_le, Nat.sub_add_cancel h0] at this
          exact this
      calc ENNReal.ofReal (f x ^ q) ≤ ENNReal.ofReal (c n) :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hf0 x) h1 hq.le)
        _ = (A n).indicator (fun _ => ENNReal.ofReal (c n)) x := by
            rw [Set.indicator_of_mem (show x ∈ A n from h2)]
        _ ≤ ∑' n, (A n).indicator (fun _ => ENNReal.ofReal (c n)) x := ENNReal.le_tsum n
        _ ≤ _ := le_add_self
  have hterm : ∀ n, ∫⁻ x, (A n).indicator (fun _ => ENNReal.ofReal (c n)) x ∂lam ≤
      ENNReal.ofReal (K ^ q * b ^ q * C * (b ^ q * κ) ^ n) := fun n => by
    rw [lintegral_indicator_const (hAm n), ← ofReal_measureReal, ← ENNReal.ofReal_mul (hc0 n)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (h n) (hc0 n)).trans_eq ?_)
    rw [hc', mul_pow]; ring
  have hsum := (summable_geometric_of_lt_one (mul_nonneg hbq0.le hκ) hbq).mul_left
    (K ^ q * b ^ q * C)
  calc ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂lam
      ≤ ∫⁻ x, (ENNReal.ofReal (K ^ q) +
          ∑' n, (A n).indicator (fun _ => ENNReal.ofReal (c n)) x) ∂lam := lintegral_mono hpt
    _ = ENNReal.ofReal (K ^ q) +
          ∑' n, ∫⁻ x, (A n).indicator (fun _ => ENNReal.ofReal (c n)) x ∂lam := by
        rw [lintegral_add_left measurable_const, lintegral_tsum fun n =>
          (measurable_const.indicator (hAm n)).aemeasurable]
        simp
    _ ≤ ENNReal.ofReal (K ^ q) +
          ∑' n, ENNReal.ofReal (K ^ q * b ^ q * C * (b ^ q * κ) ^ n) := by
        gcongr with n; exact hterm n
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum, tsum_mul_left,
          tsum_geometric_of_lt_one (mul_nonneg hbq0.le hκ) hbq,
          ← ENNReal.ofReal_add hKq.le (mul_nonneg (by positivity)
            (inv_nonneg.2 (by linarith)))]
        congr 1
        rw [div_eq_mul_inv]; ring

omit [IsProbabilityMeasure lam] in
/-- A non-negative measurable function with a bounded lower integral is integrable. -/
theorem integrable_of_lintegral_ofReal_le {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {C : ℝ} (h : ∫⁻ x, ENNReal.ofReal (f x) ∂lam ≤ ENNReal.ofReal C) : Integrable f lam :=
  ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).2
    (h.trans_lt ENNReal.ofReal_lt_top)⟩

section HarnackMoments

variable {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw1 : ∑ i, w i = 1)
  (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ) {h : X → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x)
  {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (hh : ∀ i, ∀ᵐ x ∂lam, a * h x ≤ h (Φ i x)) {q : ℝ}
  (hq : 0 < q) (hqa : ρ ^ 2 < a ^ q)

include ha hqa in
omit [IsProbabilityMeasure lam] [MeasurableSpace X] in
/-- `ρ² < a^q` is `a^{−q}ρ² < 1`, for `a > 0`. -/
theorem inv_rpow_mul_lt_one : a⁻¹ ^ q * ρ ^ 2 < 1 := by
  rw [Real.inv_rpow ha.le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos ha q), mul_one]
  exact hqa

include hΦ hw1 hρ hm h0 ha ha1 hh hq hqa in
/-- **`1/h ∈ L^q(λ)` for `q > 0`, `ρ² < a^q`**, explicit: with `θ = λ{h < u} < 1`, `u > 0`,
`∫ h^{−q} dλ ≤ u^{−q}(1 + a^{−q} θ/(1 − θ)/(1 − a^{−q}ρ²))`. (`h^{−q}` is `0` in Lean where
`h = 0`: a null set, by `harnack_ae_pos`.) -/
theorem harnack_lintegral_rpow_neg_le {u : ℝ} (hu0 : 0 < u) (hu : lam.real {x | h x < u} < 1) :
    ∫⁻ x, ENNReal.ofReal (h x ^ (-q)) ∂lam ≤
      ENNReal.ofReal (u⁻¹ ^ q * (1 + a⁻¹ ^ q *
        (lam.real {x | h x < u} / (1 - lam.real {x | h x < u})) / (1 - a⁻¹ ^ q * ρ ^ 2))) := by
  have e : ∀ x, h x ^ (-q) = (h x)⁻¹ ^ q := fun x => by
    rw [Real.rpow_neg (h0 x), Real.inv_rpow (h0 x)]
  simp only [e]
  refine lintegral_rpow_le_of_geometric hm.inv (fun x => inv_nonneg.2 (h0 x))
    ((one_lt_inv₀ ha).2 ha1) (inv_pos.2 hu0)
    (div_nonneg measureReal_nonneg (sub_nonneg.2 hu.le)) (sq_nonneg ρ) hq
    (inv_rpow_mul_lt_one ha hqa) fun n => ?_
  refine le_trans (measureReal_mono fun x hx => ?_) (harnack_low_tail hΦ hw1 hρ hm ha hh hu n)
  have hx' : a⁻¹ ^ n * u⁻¹ < (h x)⁻¹ := hx
  rw [inv_pow, ← mul_inv] at hx'
  have hhx : 0 < h x := inv_pos.1 (lt_trans (by positivity) hx')
  exact (inv_lt_inv₀ (by positivity) hhx).1 hx'

include hw1 hρ hm h0 ha ha1 hh hq hqa in
/-- **`h ∈ L^q(λ)` for `q > 0`, `ρ² < a^q`**, explicit: with `θ = λ{v < h} < 1`, `v > 0`,
`∫ h^q dλ ≤ v^q(1 + a^{−q} θ/(1 − θ)/(1 − a^{−q}ρ²))`. No integrability of `h` is assumed; for an
integrable `h` and `q ≤ 1` the conclusion is trivial (`integrable_rpow_of_le_one`), and `q < 1` is
forced if `w ≥ 0`, `pa ≤ 1` and `λ` has sets of arbitrarily small positive measure
(`lt_one_of_sq_lt_rpow`). -/
theorem harnack_lintegral_rpow_le {v : ℝ} (hv0 : 0 < v) (hv : lam.real {x | v < h x} < 1) :
    ∫⁻ x, ENNReal.ofReal (h x ^ q) ∂lam ≤
      ENNReal.ofReal (v ^ q * (1 + a⁻¹ ^ q *
        (lam.real {x | v < h x} / (1 - lam.real {x | v < h x})) / (1 - a⁻¹ ^ q * ρ ^ 2))) := by
  refine lintegral_rpow_le_of_geometric hm h0 ((one_lt_inv₀ ha).2 ha1) hv0
    (div_nonneg measureReal_nonneg (sub_nonneg.2 hv.le)) (sq_nonneg ρ) hq
    (inv_rpow_mul_lt_one ha hqa) fun n => ?_
  refine le_trans (measureReal_mono fun x hx => ?_) (harnack_high_tail hΦ hw1 hρ hm ha hh hv n)
  have hx' : a⁻¹ ^ n * v < h x := hx
  rw [inv_pow, inv_mul_lt_iff₀ (pow_pos ha n)] at hx'
  exact hx'

omit [IsProbabilityMeasure lam] in
/-- `λ{h < 1/(n+1)} → 0` for `h > 0` a.e. -/
theorem tendsto_measureReal_lt_inv [IsFiniteMeasure lam] {h : X → ℝ} (hm : Measurable h)
    (hpos : ∀ᵐ x ∂lam, 0 < h x) :
    Tendsto (fun n : ℕ => lam.real {x | h x < 1 / ((n : ℝ) + 1)}) atTop (𝓝 0) := by
  have h1 := tendsto_measure_iInter_atTop (μ := lam)
    (s := fun n : ℕ => {x | h x < 1 / ((n : ℝ) + 1)})
    (fun n => (measurableSet_lt hm measurable_const).nullMeasurableSet)
    (fun i j hij x (hx : h x < _) => lt_of_lt_of_le hx (by
      have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
      exact one_div_le_one_div_of_le (by positivity) (by linarith))) ⟨0, measure_ne_top _ _⟩
  have h2 : lam (⋂ n : ℕ, {x | h x < 1 / ((n : ℝ) + 1)}) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hpos)
    simp only [Set.mem_iInter, Set.mem_setOf_eq] at hx
    show ¬ 0 < h x
    exact not_lt.2 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => (hx n).le)
  rw [h2] at h1
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rwa [ENNReal.toReal_zero] at h3

omit [IsProbabilityMeasure lam] in
/-- `λ{n < h} → 0`. -/
theorem tendsto_measureReal_nat_lt [IsFiniteMeasure lam] {h : X → ℝ} (hm : Measurable h) :
    Tendsto (fun n : ℕ => lam.real {x | (n : ℝ) < h x}) atTop (𝓝 0) := by
  have h1 := tendsto_measure_iInter_atTop (μ := lam) (s := fun n : ℕ => {x | (n : ℝ) < h x})
    (fun n => (measurableSet_lt measurable_const hm).nullMeasurableSet)
    (fun i j hij x (hx : _ < h x) => lt_of_le_of_lt (Nat.cast_le.2 hij) hx) ⟨0, measure_ne_top _ _⟩
  have h2 : (⋂ n : ℕ, {x | (n : ℝ) < h x}) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    exact exists_nat_ge (h x)
  rw [h2, measure_empty] at h1
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rwa [ENNReal.toReal_zero] at h3

include hΦ hw1 hρ hm h0 ha ha1 hh hq hqa in
/-- **Two-sided moments of a Harnack function**: `h ≥ 0`, not a.e. zero, `a h ≤ h∘Φᵢ` a.e.,
`ρ < 1`, `ρ² < a^q`: `h > 0` a.e., and `h^q`, `h^{−q}` are integrable. -/
theorem harnack_moments (hρ1 : ρ < 1) (hne : ¬ h =ᵐ[lam] 0) :
    (∀ᵐ x ∂lam, 0 < h x) ∧ Integrable (fun x => h x ^ (-q)) lam ∧
      Integrable (fun x => h x ^ q) lam := by
  have hpos := harnack_ae_pos hΦ hw1 hρ hm ha hh hρ1 h0 hne
  obtain ⟨n, hn⟩ := ((tendsto_measureReal_lt_inv hm hpos).eventually_lt_const
    (zero_lt_one' ℝ)).exists
  obtain ⟨k, hk⟩ := (((tendsto_measureReal_nat_lt (lam := lam) hm).comp
    (tendsto_add_atTop_nat 1)).eventually_lt_const (zero_lt_one' ℝ)).exists
  exact ⟨hpos,
    integrable_of_lintegral_ofReal_le (hm.pow_const _) (fun x => Real.rpow_nonneg (h0 x) _)
      (harnack_lintegral_rpow_neg_le hΦ hw1 hρ hm h0 ha ha1 hh hq hqa (by positivity) hn),
    integrable_of_lintegral_ofReal_le (hm.pow_const _) (fun x => Real.rpow_nonneg (h0 x) _)
      (harnack_lintegral_rpow_le hΦ hw1 hρ hm h0 ha ha1 hh hq hqa (v := ((k + 1 : ℕ) : ℝ))
        (by positivity) hk)⟩

end HarnackMoments

/-! ## What the high tail is worth: Markov's inequality already has exponent `1` -/

/-- An integrable `h ≥ 0` on a probability space has `h^q ∈ L¹` for every `0 ≤ q ≤ 1`: no gap. -/
theorem integrable_rpow_of_le_one {h : X → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x)
    (hi : Integrable h lam) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Integrable (fun x => h x ^ q) lam := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hi)
    (hm.pow_const q).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h0 x) q), Pi.add_apply]
  rcases le_total (h x) 1 with hx | hx
  · linarith [Real.rpow_le_one (h0 x) hx hq0, h0 x]
  · have := Real.rpow_le_rpow_of_exponent_le hx hq1
    rw [Real.rpow_one] at this
    linarith

/-- **A norm gap is at least `(∑ wᵢ²)^{1/2}`** on a space with sets of arbitrarily small positive
measure: `∑ᵢ wᵢ² ≤ ρ²`, for non-negative weights of sum `1`. -/
theorem sum_sq_le_sq_of_normGap (hs : HasSmallSets lam)
    (hΨ : ∀ i, MeasurePreserving (Ψ i) lam lam) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hρ : NormGap (markovOp₀ ℝ w hΨ) ρ) : ∑ i, w i ^ 2 ≤ ρ ^ 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨B, hB, hB0, hBε⟩ := hs (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  set f : X → ℝ := B.indicator fun _ => (1 : ℝ) with hf
  have hfL : MemLp f 2 lam := (memLp_const 1).indicator hB
  have hf0 : ∀ x, 0 ≤ f x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hfsq : ∀ x, f x ^ 2 = f x := fun x => by by_cases hx : x ∈ B <;> simp [hf, hx]
  set b := lam.real B with hb
  have hb0 : 0 < b := ENNReal.toReal_pos hB0.ne' (measure_ne_top _ _)
  have hbε : b ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hBε
  have hfi : ∫ x, f x ∂lam = b := by rw [hf, integral_indicator_const _ hB]; simp [hb]
  have h1 := integral_moveAvg_sq_le hΨ hw1 hρ hfL
  simp only [hfsq] at h1
  rw [hfi] at h1
  have h2 : (∑ i, w i ^ 2) * b ≤ ∫ x, (∑ i, w i * f (Ψ i x)) ^ 2 ∂lam := by
    have hint : ∀ i, Integrable (fun x => f (Ψ i x)) lam := fun i =>
      (hΨ i).integrable_comp_of_integrable (hfL.integrable one_le_two)
    have e : ∫ x, ∑ i, w i ^ 2 * f (Ψ i x) ∂lam = (∑ i, w i ^ 2) * b := by
      rw [integral_finsetSum _ fun i _ => (hint i).const_mul _, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      congr 1
      have := integral_map (μ := lam) (hΨ i).aemeasurable (f := f)
        (by rw [(hΨ i).map_eq]; exact hfL.1)
      rw [(hΨ i).map_eq] at this
      exact this.symm.trans hfi
    rw [← e]
    refine integral_mono (integrable_finsetSum _ fun i _ => (hint i).const_mul _)
      (memLp_moveAvg hΨ w hfL).integrable_sq fun x => ?_
    calc ∑ i, w i ^ 2 * f (Ψ i x) = ∑ i, (w i * f (Ψ i x)) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [mul_pow, hfsq]
      _ ≤ (∑ i, w i * f (Ψ i x)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => mul_nonneg (hw0 i) (hf0 _)
  have h3 : (∑ i, w i ^ 2) * b ≤ (ρ ^ 2 + b) * b := by
    nlinarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg b)]
  linarith [le_of_mul_le_mul_right h3 hb0]

/-- **The Harnack exponent never reaches `1` on a space with small sets**: for non-negative `w` of
sum `1`, `1/p ≤ ρ²`; so if `0 < a ≤ 1/p` (as when `αᵢ ≥ a` and `∑ᵢ αᵢ = 1`), `ρ² < a^q` forces
`q < 1`. For an *integrable* `h` the tail bound of `harnack_high_tail` then decays no faster than
Markov's. -/
theorem lt_one_of_sq_lt_rpow (hs : HasSmallSets lam)
    (hΨ : ∀ i, MeasurePreserving (Ψ i) lam lam) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hρ : NormGap (markovOp₀ ℝ w hΨ) ρ) {a : ℝ} (ha : 0 < a) (hap : p * a ≤ 1) {q : ℝ}
    (hqa : ρ ^ 2 < a ^ q) : q < 1 := by
  by_contra hq
  rw [not_lt] at hq
  have hp : (0 : ℝ) < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; simp at hw1
    · exact Nat.cast_pos.2 h0
  have h1 : (1 : ℝ) ≤ p * ∑ i, w i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin p => (1 : ℝ)) w
    simp only [one_mul, hw1] at h
    simpa using h
  have h2 := sum_sq_le_sq_of_normGap hs hΨ hw0 hw1 hρ
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Nat.cast_pos.1 hp)
  have ha1 : a ≤ 1 := by nlinarith
  have h3 : a ^ q ≤ a := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ha ha1 hq
  nlinarith

/-! ## Reverse Hölder: the exponent for a lower bound `h ≥ m ∑ᵢ wᵢ h∘Ψᵢ` -/

omit [MeasurableSpace X] [IsProbabilityMeasure lam] in
/-- **Jensen for `z ↦ z^{−s}`, `s ≥ 0`**: `(∑ wᵢzᵢ)^{−s} ≤ ∑ wᵢ zᵢ^{−s}` for `zᵢ > 0`. -/
theorem rpow_neg_sum_le (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {z : Fin p → ℝ}
    (hz : ∀ i, 0 < z i) {s : ℝ} (hs : 0 ≤ s) :
    (∑ i, w i * z i) ^ (-s) ≤ ∑ i, w i * z i ^ (-s) := by
  set S := ∑ i, w i * z i with hS
  have hS0 : 0 < S := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hz i).le) fun h => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw0 i) (hz i).le).1 h.symm
    have h2 : ∀ i ∈ Finset.univ, w i = 0 := fun i hi =>
      (mul_eq_zero.1 (h1 i hi)).resolve_right (hz i).ne'
    rw [Finset.sum_congr rfl h2] at hw1
    simp at hw1
  have ht : ∀ i, S ^ (-s) * (1 + s - s * (z i / S)) ≤ z i ^ (-s) := fun i => by
    have hr : 0 < z i / S := div_pos (hz i) hS0
    have h1 : 1 + s - s * (z i / S) ≤ (z i / S) ^ (-s) := by
      rw [Real.rpow_def_of_pos hr]
      have h2 := Real.add_one_le_exp (Real.log (z i / S) * -s)
      have h3 := Real.log_le_sub_one_of_pos hr
      nlinarith
    calc S ^ (-s) * (1 + s - s * (z i / S)) ≤ S ^ (-s) * (z i / S) ^ (-s) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hS0.le _)
      _ = z i ^ (-s) := by
          rw [← Real.mul_rpow hS0.le hr.le, mul_div_cancel₀ _ hS0.ne']
  calc S ^ (-s) = ∑ i, w i * (S ^ (-s) * (1 + s - s * (z i / S))) := by
        have e : ∀ i, w i * (S ^ (-s) * (1 + s - s * (z i / S))) =
            S ^ (-s) * (1 + s) * w i - S ^ (-s) * s / S * (w i * z i) := fun i => by ring
        simp only [e]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, ← hS]
        field_simp
        ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hw0 i)

/-- `(∫_B f dλ)² ≤ λ(B) ∫ f² dλ`. -/
theorem sq_setIntegral_le {f : X → ℝ} (hf : MemLp f 2 lam) {B : Set X} (hB : MeasurableSet B) :
    (∫ x in B, f x ∂lam) ^ 2 ≤ lam.real B * ∫ x, f x ^ 2 ∂lam := by
  have hg : MemLp (B.indicator fun _ => (1 : ℝ)) 2 lam := (memLp_const 1).indicator hB
  have key : ∀ t : ℝ, 0 ≤ lam.real B * (t * t) + (-2 * ∫ x in B, f x ∂lam) * t +
      ∫ x, f x ^ 2 ∂lam := fun t => by
    have h1 : 0 ≤ ∫ x, (f x - t * B.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂lam :=
      integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (f x - t * B.indicator (fun _ => (1 : ℝ)) x) ^ 2 =
        f x ^ 2 - 2 * t * B.indicator f x + t ^ 2 * B.indicator (fun _ => (1 : ℝ)) x := fun x => by
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx]; ring
      · simp only [Set.indicator_of_notMem hx]; ring
    have i1 : Integrable (B.indicator f) lam := (hf.integrable one_le_two).indicator hB
    have i2 : Integrable (fun x => f x ^ 2 - 2 * t * B.indicator f x) lam :=
      hf.integrable_sq.sub (i1.const_mul _)
    simp only [e] at h1
    rw [integral_add i2 ((hg.integrable one_le_two).const_mul _),
      integral_sub hf.integrable_sq (i1.const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator hB, integral_indicator_const _ hB, smul_eq_mul, mul_one] at h1
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

/-- **The mean under a reverse Hölder inequality**: `f ≥ 0` in `L²` with `∫f² ≤ R (∫f)²`, `f ≤ t`
a.e. off `B`, `R λ(B) < 1`: `∫ f ≤ t/(1 − √(R λ(B)))`. -/
theorem integral_le_of_reverseHolder {f : X → ℝ} (hf : MemLp f 2 lam) (hf0 : ∀ x, 0 ≤ f x)
    {R t : ℝ} (hR0 : 0 ≤ R) (hR : ∫ x, f x ^ 2 ∂lam ≤ R * (∫ x, f x ∂lam) ^ 2) {B : Set X}
    (hB : MeasurableSet B) (ht : 0 ≤ t) (hBt : ∀ᵐ x ∂lam, x ∉ B → f x ≤ t)
    (hRB : R * lam.real B < 1) :
    ∫ x, f x ∂lam ≤ t / (1 - Real.sqrt (R * lam.real B)) := by
  set μ := ∫ x, f x ∂lam with hμ
  have hμ0 : 0 ≤ μ := integral_nonneg hf0
  have hi := hf.integrable one_le_two
  have hs1 : Real.sqrt (R * lam.real B) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hRB
  have h1 : ∫ x in B, f x ∂lam ≤ Real.sqrt (R * lam.real B) * μ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hμ0)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hR0 measureReal_nonneg)]
    calc _ ≤ _ := sq_setIntegral_le hf hB
      _ ≤ lam.real B * (R * μ ^ 2) := mul_le_mul_of_nonneg_left hR measureReal_nonneg
      _ = _ := by ring
  have h2 : ∫ x in Bᶜ, f x ∂lam ≤ t := by
    calc ∫ x in Bᶜ, f x ∂lam ≤ ∫ _ in Bᶜ, t ∂lam :=
          setIntegral_mono_on_ae hi.integrableOn (integrable_const _).integrableOn hB.compl hBt
      _ = lam.real Bᶜ * t := by simp
      _ ≤ t := mul_le_of_le_one_left ht measureReal_le_one
  have h3 := integral_add_compl hB hi
  rw [le_div_iff₀ (by linarith)]
  nlinarith

section Super

variable (hΨ : ∀ i, MeasurePreserving (Ψ i) lam lam) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
  (hρ : NormGap (markovOp₀ ℝ w hΨ) ρ) {h : X → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x)
  (hpos : ∀ᵐ x ∂lam, 0 < h x) {m : ℝ} (hm0 : 0 < m)
  (hh : ∀ᵐ x ∂lam, m * ∑ i, w i * h (Ψ i x) ≤ h x) {q : ℝ} (hq : 0 ≤ q) (hqm : ρ ^ 2 < m ^ q)

include hΨ hw0 hw1 hρ hm h0 hm0 hh in
/-- **Positivity**: `h ≥ 0` with `m ∑ᵢ wᵢ h∘Ψᵢ ≤ h` a.e., `m > 0`, and `ρ < 1`, is a.e. positive
unless it is a.e. zero. -/
theorem super_ae_pos (hρ1 : ρ < 1) (hne : ¬ h =ᵐ[lam] 0) : ∀ᵐ x ∂lam, 0 < h x := by
  have hZ : MeasurableSet {x | h x = 0} := hm (measurableSet_singleton 0)
  rcases measureReal_eq_zero_or_one_of_mapsTo hΨ hw1 hρ hρ1 hZ fun i hi => by
      filter_upwards [hh] with x hx hxA
      have hxA' : h x = 0 := hxA
      rw [hxA'] at hx
      have hn : ∀ j ∈ Finset.univ, 0 ≤ w j * h (Ψ j x) := fun j _ => mul_nonneg (hw0 j) (h0 _)
      have h1 : ∑ j, w j * h (Ψ j x) = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hx hm0) (Finset.sum_nonneg hn)
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hn).1 h1 i
        (Finset.mem_univ i))).resolve_left hi with h4 | h4
  · have h5 : ∀ᵐ x ∂lam, h x ≠ 0 := by rw [ae_iff]; simpa using h4
    exact h5.mono fun x hx => lt_of_le_of_ne (h0 x) (Ne.symm hx)
  · exact absurd h4 hne

include hΨ hw0 hw1 hρ h0 hpos hm0 hh hq hqm in
/-- **Reverse Hölder for `h^{−q/2}`**: `h > 0` a.e. with `m ∑ᵢ wᵢ h∘Ψᵢ ≤ h` a.e., `ρ² < m^q`, and
`h^{−q/2} ∈ L²(λ)`: `∫ h^{−q} ≤ (1 − ρ²)/(m^q − ρ²) (∫ h^{−q/2})²`. -/
theorem reverseHolder_rpow_neg (hL : MemLp (fun x => h x ^ (-(q / 2))) 2 lam) :
    ∫ x, (h x ^ (-(q / 2))) ^ 2 ∂lam ≤
      (1 - ρ ^ 2) / (m ^ q - ρ ^ 2) * (∫ x, h x ^ (-(q / 2)) ∂lam) ^ 2 := by
  have h1 := integral_moveAvg_sq_le hΨ hw1 hρ hL
  have h2 : m ^ q * ∫ x, (h x ^ (-(q / 2))) ^ 2 ∂lam ≤
      ∫ x, (∑ i, w i * h (Ψ i x) ^ (-(q / 2))) ^ 2 ∂lam := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hL.integrable_sq.const_mul _)
      (memLp_moveAvg hΨ w hL).integrable_sq ?_
    have hp' : ∀ i, ∀ᵐ x ∂lam, 0 < h (Ψ i x) := fun i =>
      (hΨ i).quasiMeasurePreserving.ae hpos
    filter_upwards [hh, hpos, ae_all_iff.2 hp'] with x hx hx0 hxi
    have hs : 0 ≤ q / 2 := by linarith
    set S := ∑ i, w i * h (Ψ i x) with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (h0 _)
    have hSpos : 0 < S := by
      refine lt_of_le_of_ne hS0 fun he => ?_
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hw0 i) (hxi i).le).1 he.symm
      rw [Finset.sum_congr rfl fun i hi =>
        (mul_eq_zero.1 (h1 i hi)).resolve_right (hxi i).ne'] at hw1
      simp at hw1
    have j1 : h x ^ (-(q / 2)) ≤ m ^ (-(q / 2)) * S ^ (-(q / 2)) := by
      rw [← Real.mul_rpow hm0.le hS0]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hm0 hSpos) hx (by linarith)
    have j2 := j1.trans (mul_le_mul_of_nonneg_left (rpow_neg_sum_le hw0 hw1 hxi hs)
      (Real.rpow_nonneg hm0.le _))
    have j3 := pow_le_pow_left₀ (Real.rpow_nonneg (h0 x) _) j2 2
    have j4 : m ^ q * (m ^ (-(q / 2))) ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le, ← Real.rpow_add hm0]
      norm_num
    calc m ^ q * (h x ^ (-(q / 2))) ^ 2
        ≤ m ^ q * (m ^ (-(q / 2)) * ∑ i, w i * h (Ψ i x) ^ (-(q / 2))) ^ 2 :=
          mul_le_mul_of_nonneg_left j3 (Real.rpow_nonneg hm0.le _)
      _ = (m ^ q * (m ^ (-(q / 2))) ^ 2) * (∑ i, w i * h (Ψ i x) ^ (-(q / 2))) ^ 2 := by ring
      _ = _ := by rw [j4, one_mul]
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hqm)]
  nlinarith

include hΨ hw0 hw1 hρ hm h0 hpos hm0 hh hq hqm in
/-- **`1/h ∈ L^q(λ)` for `ρ² < m^q`, explicit**: `h > 0` a.e. with `m ∑ᵢ wᵢ h∘Ψᵢ ≤ h` a.e.,
`0 < m ≤ 1`; with `R = (1 − ρ²)/(m^q − ρ²)`, `u > 0` and `R λ{h < u} < 1`,
`∫ h^{−q} dλ ≤ R u^{−q}/(1 − √(R λ{h < u}))²`. -/
theorem super_lintegral_rpow_neg_le (hm1 : m ≤ 1) {u : ℝ} (hu : 0 < u)
    (hRu : (1 - ρ ^ 2) / (m ^ q - ρ ^ 2) * lam.real {x | h x < u} < 1) :
    ∫⁻ x, ENNReal.ofReal (h x ^ (-q)) ∂lam ≤
      ENNReal.ofReal ((1 - ρ ^ 2) / (m ^ q - ρ ^ 2) * (u ^ (-(q / 2)) /
        (1 - Real.sqrt ((1 - ρ ^ 2) / (m ^ q - ρ ^ 2) * lam.real {x | h x < u}))) ^ 2) := by
  set R := (1 - ρ ^ 2) / (m ^ q - ρ ^ 2) with hR
  have hs : 0 ≤ q / 2 := by linarith
  have hR0 : 0 ≤ R := div_nonneg
    (sub_nonneg.2 (hqm.le.trans (Real.rpow_le_one hm0.le hm1 hq))) (sub_pos.2 hqm).le
  have hsq : ∀ z : ℝ, 0 ≤ z → (z ^ (-(q / 2))) ^ 2 = z ^ (-q) := fun z hz => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; congr 1; push_cast; ring
  -- the bound for `h + ε`, uniform in `ε`
  have hε : ∀ ε : ℝ, 0 < ε → ∫⁻ x, ENNReal.ofReal ((h x + ε) ^ (-q)) ∂lam ≤
      ENNReal.ofReal (R * (u ^ (-(q / 2)) / (1 - Real.sqrt (R * lam.real {x | h x < u}))) ^ 2) := by
    intro ε hε
    have k0 : ∀ x, 0 < h x + ε := fun x => add_pos_of_nonneg_of_pos (h0 x) hε
    have kL : MemLp (fun x => (h x + ε) ^ (-(q / 2))) 2 lam := by
      refine MemLp.of_bound ((hm.add_const ε).pow_const _).aestronglyMeasurable
        (ε ^ (-(q / 2))) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (k0 x).le _)]
      exact Real.rpow_le_rpow_of_nonpos hε (by linarith [h0 x]) (by linarith)
    have kh : ∀ᵐ x ∂lam, m * ∑ i, w i * (h (Ψ i x) + ε) ≤ h x + ε := by
      filter_upwards [hh] with x hx
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hw1]
      nlinarith
    have k1 := reverseHolder_rpow_neg (h := fun x => h x + ε) hΨ hw0 hw1 hρ (fun x => (k0 x).le)
      (ae_of_all _ k0) hm0 kh hq hqm kL
    have k2 := integral_le_of_reverseHolder kL (fun x => Real.rpow_nonneg (k0 x).le _) hR0 k1
      (B := {x | h x < u}) (measurableSet_lt hm measurable_const) (t := u ^ (-(q / 2)))
      (Real.rpow_nonneg hu.le _) (ae_of_all _ fun x hx => by
        have hx' : u ≤ h x := not_lt.1 hx
        exact Real.rpow_le_rpow_of_nonpos hu (by linarith) (by linarith)) hRu
    simp only [fun x => hsq _ (k0 x).le] at k1
    have k3 : Integrable (fun x => (h x + ε) ^ (-q)) lam := by
      have := kL.integrable_sq
      simpa only [fun x => hsq _ (k0 x).le] using this
    rw [← ofReal_integral_eq_lintegral_ofReal k3
      (ae_of_all _ fun x => Real.rpow_nonneg (k0 x).le _)]
    refine ENNReal.ofReal_le_ofReal (k1.trans (mul_le_mul_of_nonneg_left ?_ hR0))
    exact pow_le_pow_left₀ (integral_nonneg fun x => Real.rpow_nonneg (k0 x).le _) k2 2
  -- Fatou
  have hlim : ∀ᵐ x ∂lam, Tendsto (fun n : ℕ => ENNReal.ofReal ((h x + 1 / ((n : ℝ) + 1)) ^ (-q)))
      atTop (𝓝 (ENNReal.ofReal (h x ^ (-q)))) := by
    filter_upwards [hpos] with x hx
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun n : ℕ => h x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (h x)) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (h x)
    exact this.rpow_const (Or.inl hx.ne')
  calc ∫⁻ x, ENNReal.ofReal (h x ^ (-q)) ∂lam
      = ∫⁻ x, liminf (fun n : ℕ => ENNReal.ofReal ((h x + 1 / ((n : ℝ) + 1)) ^ (-q))) atTop ∂lam :=
        lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n : ℕ => ∫⁻ x, ENNReal.ofReal ((h x + 1 / ((n : ℝ) + 1)) ^ (-q)) ∂lam) atTop :=
        lintegral_liminf_le fun n => ((hm.add_const _).pow_const _).ennreal_ofReal
    _ ≤ _ := by
        refine (liminf_le_liminf (Eventually.of_forall fun n : ℕ =>
          hε (1 / ((n : ℝ) + 1)) (by positivity))).trans (by simp)

include hΨ hw0 hw1 hρ hm h0 hpos hm0 hh hq hqm in
/-- **`1/h ∈ L^q(λ)` for every `q ≥ 0` with `ρ² < m^q`**, and the reverse Hölder inequality:
`h ≥ 0`, `h > 0` a.e., `m ∑ᵢ wᵢ h∘Ψᵢ ≤ h` a.e., `0 < m ≤ 1`, `w ≥ 0` of sum `1` with a norm
gap `ρ`. -/
theorem super_integrable_rpow_neg (hm1 : m ≤ 1) :
    Integrable (fun x => h x ^ (-q)) lam ∧
      ∫ x, h x ^ (-q) ∂lam ≤
        (1 - ρ ^ 2) / (m ^ q - ρ ^ 2) * (∫ x, h x ^ (-(q / 2)) ∂lam) ^ 2 := by
  have hsq : ∀ x, (h x ^ (-(q / 2))) ^ 2 = h x ^ (-q) := fun x => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (h0 x)]; congr 1; push_cast; ring
  have hi : Integrable (fun x => h x ^ (-q)) lam := by
    have ht := (tendsto_measureReal_lt_inv hm hpos).const_mul ((1 - ρ ^ 2) / (m ^ q - ρ ^ 2))
    rw [mul_zero] at ht
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const (zero_lt_one' ℝ)).exists
    exact integrable_of_lintegral_ofReal_le (hm.pow_const _) (fun x => Real.rpow_nonneg (h0 x) _)
      (super_lintegral_rpow_neg_le hΨ hw0 hw1 hρ hm h0 hpos hm0 hh hq hqm hm1 (by positivity) hn)
  refine ⟨hi, ?_⟩
  have hL : MemLp (fun x => h x ^ (-(q / 2))) 2 lam := by
    rw [memLp_two_iff_integrable_sq (hm.pow_const _).aestronglyMeasurable]
    simpa only [hsq] using hi
  have := reverseHolder_rpow_neg hΨ hw0 hw1 hρ h0 hpos hm0 hh hq hqm hL
  simpa only [hsq] using this

end Super

/-! ## The high tail under an upper bound `h ≤ M ∑ᵢ wᵢ h∘Ψᵢ`, `h ∈ L²` -/

section Sub

variable (hΨ : ∀ i, MeasurePreserving (Ψ i) lam lam) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
  (hρ : NormGap (markovOp₀ ℝ w hΨ) ρ) {h : X → ℝ} (hm : Measurable h) (hL : MemLp h 2 lam) {M : ℝ}
  (hh : ∀ᵐ x ∂lam, h x ≤ M * ∑ i, w i * h (Ψ i x))

omit [MeasurableSpace X] [IsProbabilityMeasure lam] in
/-- The excess `(h − K)₊` of an `L²` function is in `L²`. -/
theorem memLp_excess [MeasurableSpace X] {lam : Measure X} [IsFiniteMeasure lam] {h : X → ℝ}
    (hL : MemLp h 2 lam) (K : ℝ) : MemLp (fun x => max (h x - K) 0) 2 lam :=
  (hL.sub (memLp_const K)).pos_part

include hΨ hw0 hw1 hρ hm hL hh in
/-- One step on the excess `(h − K)₊`: `∫ (h − MK)₊² ≤ M²(ρ² + λ{K < h}) ∫ (h − K)₊²`. -/
theorem excess_step (hM : 0 ≤ M) (K : ℝ) :
    ∫ x, max (h x - M * K) 0 ^ 2 ∂lam ≤
      M ^ 2 * (ρ ^ 2 + lam.real {x | K < h x}) * ∫ x, max (h x - K) 0 ^ 2 ∂lam := by
  set f : X → ℝ := fun x => max (h x - K) 0 with hf
  have hfL : MemLp f 2 lam := memLp_excess hL K
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_right _ _
  have h1 := integral_moveAvg_sq_le hΨ hw1 hρ hfL
  have hB : MeasurableSet {x | K < h x} := measurableSet_lt measurable_const hm
  have h2 : (∫ x, f x ∂lam) ^ 2 ≤ lam.real {x | K < h x} * ∫ x, f x ^ 2 ∂lam := by
    have e : ∫ x in {x | K < h x}, f x ∂lam = ∫ x, f x ∂lam :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have : h x ≤ K := not_lt.1 hx
        exact max_eq_right (by linarith)
    rw [← e]
    exact sq_setIntegral_le hfL hB
  have h3 : ∫ x, max (h x - M * K) 0 ^ 2 ∂lam ≤
      ∫ x, M ^ 2 * (∑ i, w i * f (Ψ i x)) ^ 2 ∂lam := by
    refine integral_mono_ae (memLp_excess hL _).integrable_sq
      ((memLp_moveAvg hΨ w hfL).integrable_sq.const_mul _) ?_
    filter_upwards [hh] with x hx
    rw [← mul_pow]
    have hA : 0 ≤ ∑ i, w i * f (Ψ i x) := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hf0 _)
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (mul_nonneg hM hA)) 2
    have h4 : ∑ i, w i * h (Ψ i x) - K ≤ ∑ i, w i * f (Ψ i x) := by
      have e : ∑ i, w i * h (Ψ i x) - K = ∑ i, w i * (h (Ψ i x) - K) := by
        simp only [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      rw [e]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw0 i)
    nlinarith [mul_le_mul_of_nonneg_left h4 hM]
  rw [integral_const_mul] at h3
  refine h3.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
  nlinarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (∫ x, f x ∂lam))]

include hΨ hw0 hw1 hρ hm hL hh in
/-- **The high tail for `h ≤ M ∑ᵢ wᵢ h∘Ψᵢ`, `h ∈ L²(λ)`, `M > 1`**: for `K > 0` and
`θ = λ{K < h}`, `λ{Mⁿ⁺¹K < h} ≤ (ρ² + θ)ⁿ ∫ (h − K)₊² dλ / ((M − 1)K)²`. The rate per factor `M`
is `ρ² + θ`, against `M^{−2}` for Chebyshev's. -/
theorem sub_high_tail (hM : 1 < M) {K : ℝ} (hK : 0 < K) (n : ℕ) :
    lam.real {x | M ^ n * (M * K) < h x} ≤
      (∫ x, max (h x - K) 0 ^ 2 ∂lam) / ((M - 1) * K) ^ 2 *
        (ρ ^ 2 + lam.real {x | K < h x}) ^ n := by
  have hM0 : 0 < M := by linarith
  set θ := lam.real {x | K < h x} with hθ
  set T := ∫ x, max (h x - K) 0 ^ 2 ∂lam with hT
  have hr : 0 ≤ ρ ^ 2 + θ := add_nonneg (sq_nonneg _) measureReal_nonneg
  have h1 : ∀ n : ℕ, ∫ x, max (h x - M ^ n * K) 0 ^ 2 ∂lam ≤ (M ^ 2 * (ρ ^ 2 + θ)) ^ n * T := by
    intro n
    induction n with
    | zero => simp [hT]
    | succ n ih =>
      have hs := excess_step hΨ hw0 hw1 hρ hm hL hh hM0.le (M ^ n * K)
      rw [← mul_assoc, ← pow_succ'] at hs
      refine hs.trans ?_
      have hle : lam.real {x | M ^ n * K < h x} ≤ θ := by
        refine measureReal_mono fun x (hx : _ < h x) => lt_of_le_of_lt ?_ hx
        exact le_mul_of_one_le_left hK.le (one_le_pow₀ hM.le)
      calc _ ≤ M ^ 2 * (ρ ^ 2 + θ) * ∫ x, max (h x - M ^ n * K) 0 ^ 2 ∂lam := by
            refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => sq_nonneg _)
            gcongr
        _ ≤ M ^ 2 * (ρ ^ 2 + θ) * ((M ^ 2 * (ρ ^ 2 + θ)) ^ n * T) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have hB : MeasurableSet {x | M ^ n * (M * K) < h x} := measurableSet_lt measurable_const hm
  have hMn : 0 < M ^ n := pow_pos hM0 n
  have hc : 0 < M ^ n * ((M - 1) * K) := mul_pos hMn (mul_pos (by linarith) hK)
  have h2 : lam.real {x | M ^ n * (M * K) < h x} * (M ^ n * ((M - 1) * K)) ^ 2 ≤
      ∫ x, max (h x - M ^ n * K) 0 ^ 2 ∂lam := by
    have e : ∫ x, {x | M ^ n * (M * K) < h x}.indicator
        (fun _ => (M ^ n * ((M - 1) * K)) ^ 2) x ∂lam =
        lam.real {x | M ^ n * (M * K) < h x} * (M ^ n * ((M - 1) * K)) ^ 2 := by
      rw [integral_indicator_const _ hB, smul_eq_mul]
    rw [← e]
    refine integral_mono ((integrable_const _).indicator hB) (memLp_excess hL _).integrable_sq
      fun x => ?_
    by_cases hx : x ∈ {x | M ^ n * (M * K) < h x}
    · rw [Set.indicator_of_mem hx]
      have hx' : M ^ n * (M * K) < h x := hx
      refine pow_le_pow_left₀ hc.le (le_trans ?_ (le_max_left _ _)) 2
      nlinarith
    · rw [Set.indicator_of_notMem hx]; exact sq_nonneg _
  have h3 := h2.trans (h1 n)
  have hd : 0 < ((M - 1) * K) ^ 2 := pow_pos (mul_pos (by linarith) hK) 2
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  have hM2 : 0 < (M ^ n) ^ 2 := pow_pos hMn 2
  refine le_of_mul_le_mul_right ?_ hM2
  have e1 : (M ^ 2 * (ρ ^ 2 + θ)) ^ n = (M ^ n) ^ 2 * (ρ ^ 2 + θ) ^ n := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
  rw [e1] at h3
  nlinarith

include hΨ hw0 hw1 hρ hm hL hh in
/-- **`h ∈ L^q(λ)` for `M^q ρ² < 1`**: `h ≥ 0` in `L²(λ)` with `h ≤ M ∑ᵢ wᵢ h∘Ψᵢ` a.e., `M ≥ 1`.
Past `L²` (`q > 2`) as soon as `Mρ < 1`. -/
theorem sub_integrable_rpow (h0 : ∀ x, 0 ≤ h x) (hM : 1 ≤ M) {q : ℝ} (hq : 0 < q)
    (hqM : M ^ q * ρ ^ 2 < 1) : Integrable (fun x => h x ^ q) lam := by
  -- enlarge `M` to `M' > 1`
  obtain ⟨M', hM', hMM', hqM'⟩ : ∃ M', 1 < M' ∧ M ≤ M' ∧ M' ^ q * ρ ^ 2 < 1 := by
    have hcont : Tendsto (fun z : ℝ => z ^ q * ρ ^ 2) (𝓝[>] M) (𝓝 (M ^ q * ρ ^ 2)) :=
      ((Real.continuousAt_rpow_const M q (Or.inr hq.le)).tendsto.mul_const _).mono_left
        nhdsWithin_le_nhds
    obtain ⟨z, hz1, hz2⟩ := ((hcont.eventually_lt_const hqM).and self_mem_nhdsWithin).exists
    have hz2' : M < z := hz2
    exact ⟨z, by linarith, hz2'.le, hz1⟩
  have hh' : ∀ᵐ x ∂lam, h x ≤ M' * ∑ i, w i * h (Ψ i x) := hh.mono fun x hx =>
    hx.trans (mul_le_mul_of_nonneg_right hMM'
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (h0 _)))
  have hM0 : 0 < M' := by linarith
  have hMq : 0 < M' ^ q := Real.rpow_pos_of_pos hM0 q
  have ht := (((tendsto_measureReal_nat_lt (lam := lam) hm).comp
    (tendsto_add_atTop_nat 1)).const_add (ρ ^ 2)).const_mul (M' ^ q)
  rw [add_zero] at ht
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const hqM').exists
  have hK : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  exact integrable_of_lintegral_ofReal_le (hm.pow_const _) (fun x => Real.rpow_nonneg (h0 x) _)
    (lintegral_rpow_le_of_geometric hm h0 hM' (mul_pos hM0 hK)
      (div_nonneg (integral_nonneg fun x => sq_nonneg _) (sq_nonneg _))
      (add_nonneg (sq_nonneg _) measureReal_nonneg) hq hk
      (sub_high_tail hΨ hw0 hw1 hρ hm hL hh' hM' hK))

end Sub

/-! ## Chebyshev, for comparison -/

/-- `‖h − 1‖₂ ≤ η` in the form `∫ (h − 1)² dλ ≤ η²`. -/
theorem integral_sq_sub_one_le {h : X → ℝ} (hL : MemLp h 2 lam) {η : ℝ} (hη : 0 ≤ η)
    (hb : eLpNorm (fun x => h x - 1) 2 lam ≤ ENNReal.ofReal η) :
    ∫ x, (h x - 1) ^ 2 ∂lam ≤ η ^ 2 := by
  have hg : MemLp (fun x => h x - 1) 2 lam := hL.sub (memLp_const 1)
  rw [← norm_toLp_sq_eq_integral hg, Lp.norm_toLp]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hη hb) 2

/-- **Chebyshev's two tails**: `∫ (h − 1)² ≤ η²` gives `λ{h < u} ≤ (η/(1 − u))²` for `u < 1`, and
`λ{v < h} ≤ (η/(v − 1))²` for `v > 1`. At `u = 1/2`: `λ{h < 1/2} ≤ 4η²`. The first does not tend to
`0` with `u`; the second has exponent `2`. -/
theorem chebyshev_tails {h : X → ℝ} (hL : MemLp h 2 lam) {η : ℝ}
    (hb : ∫ x, (h x - 1) ^ 2 ∂lam ≤ η ^ 2) :
    (∀ u < 1, lam.real {x | h x < u} ≤ (η / (1 - u)) ^ 2) ∧
      ∀ v, 1 < v → lam.real {x | v < h x} ≤ (η / (v - 1)) ^ 2 := by
  have hg : Integrable (fun x => (h x - 1) ^ 2) lam := (hL.sub (memLp_const 1)).integrable_sq
  have key : ∀ (A : Set X) (d : ℝ), 0 < d → (∀ x ∈ A, d ^ 2 ≤ (h x - 1) ^ 2) →
      lam.real A ≤ (η / d) ^ 2 := fun A d hd hA => by
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all lam fun x => sq_nonneg (h x - 1)) hg
      (d ^ 2)
    have h2 : lam.real A ≤ lam.real {x | d ^ 2 ≤ (h x - 1) ^ 2} := measureReal_mono hA
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg d]
  refine ⟨fun u hu => key _ (1 - u) (by linarith) fun x (hx : h x < u) => ?_,
    fun v hv => key _ (v - 1) (by linarith) fun x (hx : v < h x) => ?_⟩
  · nlinarith
  · nlinarith

end Gap

/-! ## The invariant density of an EGF policy -/

section Policy

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} {p : ℕ} {Φ : Fin p → X ≃ᵐ X}
  (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {α : Fin p → X → ℝ} (hα0 : ∀ i x, 0 ≤ α i x)
  {h : X → ℝ} (h0 : ∀ x, 0 ≤ h x) (hfix : transferFun Φ α h =ᵐ[lam] h)

include hΦ hα0 h0 hfix in
/-- **Harnack along the moves**: `L_α h = h`, `h ≥ 0`, `αᵢ ≥ a` a.e. give `h(Φᵢx) ≥ a h(x)`. -/
theorem fixed_harnack {a : ℝ} (hα : ∀ i, ∀ᵐ x ∂lam, a ≤ α i x) (i : Fin p) :
    ∀ᵐ x ∂lam, a * h x ≤ h (Φ i x) := by
  filter_upwards [(hΦ i).quasiMeasurePreserving.ae hfix, hα i] with x hx hax
  rw [← hx, transferFun]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j => α j ((Φ j).symm (Φ i x)) * h ((Φ j).symm (Φ i x)))
    (fun j _ => mul_nonneg (hα0 j _) (h0 _)) (Finset.mem_univ i))
  simp only [MeasurableEquiv.symm_apply_apply]
  exact mul_le_mul_of_nonneg_right hax (h0 x)

include hΦ h0 hfix in
/-- `L_α h = h`, `h ≥ 0`, `m wᵢ ≤ αᵢ` a.e. give `m ∑ᵢ wᵢ h∘Φᵢ⁻¹ ≤ h` a.e. -/
theorem fixed_super {m : ℝ} {w : Fin p → ℝ} (hlow : ∀ i, ∀ᵐ x ∂lam, m * w i ≤ α i x) :
    ∀ᵐ x ∂lam, m * ∑ i, w i * h ((Φ i).symm x) ≤ h x := by
  have h1 : ∀ i, ∀ᵐ x ∂lam, m * w i ≤ α i ((Φ i).symm x) := fun i =>
    (MeasurePreserving.symm (Φ i) (hΦ i)).quasiMeasurePreserving.ae (hlow i)
  filter_upwards [hfix, ae_all_iff.2 h1] with x hx hx1
  rw [← hx, transferFun, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hx1 i) (h0 _)

include hΦ h0 hfix in
/-- `L_α h = h`, `h ≥ 0`, `αᵢ ≤ M wᵢ` a.e. give `h ≤ M ∑ᵢ wᵢ h∘Φᵢ⁻¹` a.e. -/
theorem fixed_sub {M : ℝ} {w : Fin p → ℝ} (hup : ∀ i, ∀ᵐ x ∂lam, α i x ≤ M * w i) :
    ∀ᵐ x ∂lam, h x ≤ M * ∑ i, w i * h ((Φ i).symm x) := by
  have h1 : ∀ i, ∀ᵐ x ∂lam, α i ((Φ i).symm x) ≤ M * w i := fun i =>
    (MeasurePreserving.symm (Φ i) (hΦ i)).quasiMeasurePreserving.ae (hup i)
  filter_upwards [hfix, ae_all_iff.2 h1] with x hx hx1
  rw [← hx, transferFun, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hx1 i) (h0 _)

/-- The Radon–Nikodym density of a non-zero finite invariant `μ ≪ λ` is a fixed function of the
transfer, not a.e. zero, and `μ` is `hλ`. -/
theorem IsEGFPolicy.rnDeriv_fixed [SigmaFinite lam] {π : Kernel X X}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    {μ : Measure X} [IsFiniteMeasure μ] (hinv : μ.bind π = μ) (hac : μ ≪ lam) (hne : μ ≠ 0) :
    transferFun Φ α (fun x => (μ.rnDeriv lam x).toReal) =ᵐ[lam]
        (fun x => (μ.rnDeriv lam x).toReal) ∧
      (¬ (fun x => (μ.rnDeriv lam x).toReal) =ᵐ[lam] 0) ∧
      lam.withDensity (fun x => ENNReal.ofReal (μ.rnDeriv lam x).toReal) = μ := by
  have hkm : Measurable fun x => (μ.rnDeriv lam x).toReal :=
    (Measure.measurable_rnDeriv μ lam).ennreal_toReal
  have hwd : lam.withDensity (fun x => ENNReal.ofReal (μ.rnDeriv lam x).toReal) = μ := by
    conv_rhs => rw [← Measure.withDensity_rnDeriv_eq μ lam hac]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ lam] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  refine ⟨(hπ.bind_withDensity_ofReal_eq_self_iff hΦ hkm fun x => ENNReal.toReal_nonneg).1
    (by rw [hwd, hinv]), fun h => hne ?_, hwd⟩
  rw [← hwd, withDensity_eq_zero_iff hkm.ennreal_ofReal.aemeasurable]
  filter_upwards [h] with x hx
  rw [hx]; simp

variable [IsProbabilityMeasure lam] {w : Fin p → ℝ} {ρ : ℝ}

/-- `m wᵢ ≤ αᵢ` a.e. with `∑ wᵢ = 1 = ∑ᵢ αᵢ` forces `m ≤ 1`. -/
theorem lowerMass_le_one (hα1 : ∀ x, ∑ i, α i x = 1) (hw1 : ∑ i, w i = 1) {m : ℝ}
    (hlow : ∀ i, ∀ᵐ x ∂lam, m * w i ≤ α i x) : m ≤ 1 := by
  obtain ⟨x, hx⟩ := (ae_all_iff.2 hlow).exists
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hx i
  rwa [← Finset.mul_sum, hw1, hα1, mul_one] at this

/-- `αᵢ ≤ M wᵢ` a.e. with `∑ wᵢ = 1 = ∑ᵢ αᵢ` forces `1 ≤ M`. -/
theorem one_le_upperMass (hα1 : ∀ x, ∑ i, α i x = 1) (hw1 : ∑ i, w i = 1) {M : ℝ}
    (hup : ∀ i, ∀ᵐ x ∂lam, α i x ≤ M * w i) : 1 ≤ M := by
  obtain ⟨x, hx⟩ := (ae_all_iff.2 hup).exists
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hx i
  rwa [← Finset.mul_sum, hw1, hα1, mul_one] at this

include hΦ hα0 h0 hfix in
/-- **The two tails and the moments of an invariant density, from `αᵢ ≥ a > 0`** (the plan's (1),
(3), (4)): `h ≥ 0` measurable with `L_α h = h` a.e., not a.e. zero, **not assumed integrable**; a
norm gap `ρ < 1` for some constant weights `w` of sum `1`. Then `h > 0` a.e.;
`λ{h < aⁿu} ≤ θ/(1 − θ) ρ²ⁿ` with `θ = λ{h < u} < 1`; `λ{v < aⁿh} ≤ θ'/(1 − θ') ρ²ⁿ` with
`θ' = λ{v < h} < 1`; and `h^{±q}` are integrable for `q > 0`, `ρ² < a^q` (`a < 1`). -/
theorem fixed_two_sided_tails (hw1 : ∑ i, w i = 1) (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ)
    (hρ1 : ρ < 1) (hm : Measurable h) (hne : ¬ h =ᵐ[lam] 0) {a : ℝ} (ha : 0 < a)
    (hα : ∀ i, ∀ᵐ x ∂lam, a ≤ α i x) :
    (∀ᵐ x ∂lam, 0 < h x) ∧
      (∀ u, lam.real {x | h x < u} < 1 → ∀ n : ℕ, lam.real {x | h x < a ^ n * u} ≤
        lam.real {x | h x < u} / (1 - lam.real {x | h x < u}) * (ρ ^ 2) ^ n) ∧
      (∀ v, lam.real {x | v < h x} < 1 → ∀ n : ℕ, lam.real {x | v < a ^ n * h x} ≤
        lam.real {x | v < h x} / (1 - lam.real {x | v < h x}) * (ρ ^ 2) ^ n) ∧
      (a < 1 → ∀ q : ℝ, 0 < q → ρ ^ 2 < a ^ q →
        Integrable (fun x => h x ^ (-q)) lam ∧ Integrable (fun x => h x ^ q) lam) := by
  have hh := fixed_harnack hΦ hα0 h0 hfix hα
  exact ⟨harnack_ae_pos hΦ hw1 hρ hm ha hh hρ1 h0 hne,
    fun u hu n => harnack_low_tail hΦ hw1 hρ hm ha hh hu n,
    fun v hv n => harnack_high_tail hΦ hw1 hρ hm ha hh hv n,
    fun ha1 q hq hqa => (harnack_moments hΦ hw1 hρ hm h0 ha ha1 hh hq hqa hρ1 hne).2⟩

include hΦ h0 hfix in
/-- **The low tail with the mass `m` in place of `a`**: weights `αᵢ ≥ m wᵢ` a.e., `w ≥ 0` of sum
`1` with a norm gap `ρ < 1`, `m > 0`; `h ≥ 0` measurable, `L_α h = h` a.e., not a.e. zero (not
assumed integrable). Then `h > 0` a.e., and for every `q ≥ 0` with `ρ² < m^q`, `1/h ∈ L^q(λ)` with
`∫ h^{−q} ≤ (1 − ρ²)/(m^q − ρ²) (∫ h^{−q/2})²`. With `αᵢ ≥ a` and `w = 1/p`, `m = pa`. -/
theorem fixed_rpow_neg (hα1 : ∀ x, ∑ i, α i x = 1) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ) (hρ1 : ρ < 1) (hm : Measurable h) (hne : ¬ h =ᵐ[lam] 0)
    {m : ℝ} (hm0 : 0 < m) (hlow : ∀ i, ∀ᵐ x ∂lam, m * w i ≤ α i x) :
    (∀ᵐ x ∂lam, 0 < h x) ∧ ∀ q : ℝ, 0 ≤ q → ρ ^ 2 < m ^ q →
      Integrable (fun x => h x ^ (-q)) lam ∧ ∫ x, h x ^ (-q) ∂lam ≤
        (1 - ρ ^ 2) / (m ^ q - ρ ^ 2) * (∫ x, h x ^ (-(q / 2)) ∂lam) ^ 2 := by
  have hh := fixed_super hΦ h0 hfix hlow
  have hρ' := normGap_symm hΦ hρ
  have hΨ := fun i => MeasurePreserving.symm (Φ i) (hΦ i)
  have hpos := super_ae_pos hΨ hw0 hw1 hρ' hm h0 hm0 hh hρ1 hne
  exact ⟨hpos, fun q hq hqm => super_integrable_rpow_neg hΨ hw0 hw1 hρ' hm h0 hpos hm0 hh hq hqm
    (lowerMass_le_one hα1 hw1 hlow)⟩

include hΦ h0 hfix in
/-- **The high tail past `L²`**: weights `αᵢ ≤ M wᵢ` a.e., `w ≥ 0` of sum `1` with a norm gap `ρ`;
`h ≥ 0` measurable **in `L²(λ)`** with `L_α h = h` a.e. Then `h ∈ L^q(λ)` for every `q > 0` with
`M^q ρ² < 1`: past `q = 2` when `Mρ < 1`. -/
theorem fixed_rpow (hα1 : ∀ x, ∑ i, α i x = 1) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ) (hm : Measurable h) (hL : MemLp h 2 lam) {M : ℝ}
    (hup : ∀ i, ∀ᵐ x ∂lam, α i x ≤ M * w i) {q : ℝ} (hq : 0 < q) (hqM : M ^ q * ρ ^ 2 < 1) :
    Integrable (fun x => h x ^ q) lam :=
  sub_integrable_rpow (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) hw0 hw1 (normGap_symm hΦ hρ)
    hm hL (fixed_sub hΦ h0 hfix hup) h0 (one_le_upperMass hα1 hw1 hup) hq hqM

/-- **The kernel form of the low tail**: an EGF policy of `λ`-preserving moves, `αᵢ ≥ m wᵢ` a.e.,
`m > 0`, `w ≥ 0` of sum `1` with a norm gap `ρ < 1`. Every non-zero finite invariant `μ ≪ λ` has a
density `h > 0` a.e. with `1/h ∈ L^q(λ)` for every `q ≥ 0` with `ρ² < m^q`. -/
theorem IsEGFPolicy.invariant_rpow_neg {π : Kernel X X}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ) (hρ1 : ρ < 1)
    {m : ℝ} (hm0 : 0 < m) (hlow : ∀ i, ∀ᵐ x ∂lam, m * w i ≤ α i x) {μ : Measure X}
    [IsFiniteMeasure μ] (hinv : μ.bind π = μ) (hac : μ ≪ lam) (hne : μ ≠ 0) :
    (∀ᵐ x ∂lam, 0 < (μ.rnDeriv lam x).toReal) ∧ ∀ q : ℝ, 0 ≤ q → ρ ^ 2 < m ^ q →
      Integrable (fun x => (μ.rnDeriv lam x).toReal ^ (-q)) lam := by
  obtain ⟨h1, h2, -⟩ := hπ.rnDeriv_fixed hΦ hinv hac hne
  obtain ⟨h3, h4⟩ := fixed_rpow_neg hΦ (fun x => ENNReal.toReal_nonneg) h1 hπ.weight_sum hw0 hw1 hρ
    hρ1 (Measure.measurable_rnDeriv μ lam).ennreal_toReal h2 hm0 hlow
  exact ⟨h3, fun q hq hqm => (h4 q hq hqm).1⟩

/-! ### The near-constant class -/

/-- The norm of an average of contractions with perturbed and renormalized weights. -/
theorem norm_avgOp_perturb_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Fin p → E →L[ℝ] E) (hU : ∀ i, ‖U i‖ ≤ 1) (w e : Fin p → ℝ) {c : ℝ} (hc : 0 < c) :
    ‖avgOp ℝ (fun i => (w i + e i) / c) U‖ ≤ (‖avgOp ℝ w U‖ + ∑ i, |e i|) / c := by
  have h1 : avgOp ℝ (fun i => (w i + e i) / c) U = c⁻¹ • (avgOp ℝ w U + avgOp ℝ e U) := by
    unfold avgOp
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul, smul_smul]
    congr 1
    simp only [RCLike.ofReal_real_eq_id, id]
    rw [div_eq_inv_mul]
  rw [h1, norm_smul, Real.norm_of_nonneg (inv_pos.2 hc).le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add le_rfl (norm_avgOp_le e U hU))) (inv_pos.2 hc).le

/-- The gap of perturbed and renormalized constant weights. -/
theorem normGap_weights_perturb (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ) (e : Fin p → ℝ) {c : ℝ}
    (hc : 0 < c) :
    NormGap (markovOp₀ ℝ (fun i => (w i + e i) / c) hΦ) ((ρ + ∑ i, |e i|) / c) :=
  (norm_avgOp_perturb_le _ (fun i => norm_koopman₀_le (hΦ i)) w e hc).trans
    (div_le_div_of_nonneg_right (add_le_add hρ le_rfl) hc.le)

section NearConst

variable (hα1 : ∀ x, ∑ i, α i x = 1) {δ : Fin p → ℝ} (hw1 : ∑ i, w i = 1)
  (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i) (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ)
  (hlt : ρ + ∑ i, δ i < 1) (hm : Measurable h)

include hΦ hα0 h0 hfix hα1 hw1 hδ hρ hm in
/-- **Near-constant weights, the high tail**: `|αᵢ − wᵢ| ≤ δᵢ` a.e., `δ = ∑ᵢ δᵢ`, `h ≥ 0` in
`L²(λ)` with `L_α h = h` a.e.: `h ∈ L^q(λ)` for `q > 0` with `(1 + δ)^q (ρ + δ)² < (1 + δ)²`. -/
theorem nearConst_fixed_rpow (hL : MemLp h 2 lam) {q : ℝ} (hq : 0 < q)
    (hqδ : (1 + ∑ i, δ i) ^ q * (ρ + ∑ i, δ i) ^ 2 < (1 + ∑ i, δ i) ^ 2) :
    Integrable (fun x => h x ^ q) lam := by
  have hδ0 := nearConst_dev_nonneg hδ
  have hD : 0 ≤ ∑ i, δ i := Finset.sum_nonneg fun i _ => hδ0 i
  have hc : 0 < 1 + ∑ i, δ i := by linarith
  have hg := normGap_weights_perturb hΦ hρ δ hc
  simp only [fun i => abs_of_nonneg (hδ0 i)] at hg
  refine fixed_rpow (w := fun i => (w i + δ i) / (1 + ∑ i, δ i)) hΦ h0 hfix hα1 (fun i => ?_) ?_
    hg hm hL (M := 1 + ∑ i, δ i) (fun i => ?_) hq ?_
  · obtain ⟨x, hx⟩ := (hδ i).exists
    exact div_nonneg (by linarith [(abs_le.1 hx).2, hα0 i x]) hc.le
  · rw [← Finset.sum_div, Finset.sum_add_distrib, hw1, div_self hc.ne']
  · filter_upwards [hδ i] with x hx
    rw [mul_div_cancel₀ _ hc.ne']
    linarith [(abs_le.1 hx).2]
  · rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
    exact hqδ

include hΦ h0 hfix hα1 hw1 hδ hρ hlt hm in
/-- **Near-constant weights, the low tail**: `|αᵢ − wᵢ| ≤ δᵢ ≤ wᵢ`, `ρ + δ < 1`; `h ≥ 0`
measurable, not a.e. zero, `L_α h = h` a.e. (not assumed integrable): `1/h ∈ L^q(λ)` for `q ≥ 0`
with `(ρ + δ)² < (1 − δ)^q (1 − δ)²`, and then `h > 0` a.e. (The condition has a solution
`q > 0` exactly when `ρ + 2δ < 1`.) -/
theorem nearConst_fixed_rpow_neg (hδw : ∀ i, δ i ≤ w i) (hne : ¬ h =ᵐ[lam] 0) {q : ℝ} (hq : 0 ≤ q)
    (hqδ : (ρ + ∑ i, δ i) ^ 2 < (1 - ∑ i, δ i) ^ q * (1 - ∑ i, δ i) ^ 2) :
    (∀ᵐ x ∂lam, 0 < h x) ∧ Integrable (fun x => h x ^ (-q)) lam := by
  have hδ0 := nearConst_dev_nonneg hδ
  have hD : 0 ≤ ∑ i, δ i := Finset.sum_nonneg fun i _ => hδ0 i
  have hρ0 : 0 ≤ ρ := (norm_nonneg (markovOp₀ ℝ w hΦ)).trans hρ
  have hc : 0 < 1 - ∑ i, δ i := by linarith
  have hg := normGap_weights_perturb hΦ hρ (fun i => -δ i) hc
  simp only [abs_neg, fun i => abs_of_nonneg (hδ0 i)] at hg
  have hq1 : (1 - ∑ i, δ i) ^ q ≤ 1 := Real.rpow_le_one hc.le (by linarith) hq
  have hlt' : (ρ + ∑ i, δ i) / (1 - ∑ i, δ i) < 1 := by
    rw [div_lt_one hc]
    refine lt_of_pow_lt_pow_left₀ 2 hc.le (hqδ.trans_le ?_)
    exact mul_le_of_le_one_left (sq_nonneg _) hq1
  obtain ⟨h1, h2⟩ := fixed_rpow_neg (w := fun i => (w i + -δ i) / (1 - ∑ i, δ i)) hΦ h0 hfix hα1
    (fun i => div_nonneg (by linarith [hδw i]) hc.le)
    (by rw [← Finset.sum_div, Finset.sum_add_distrib, hw1, Finset.sum_neg_distrib,
      ← sub_eq_add_neg, div_self hc.ne'])
    hg hlt' hm hne hc (fun i => by
      filter_upwards [hδ i] with x hx
      rw [mul_div_cancel₀ _ hc.ne']
      linarith [(abs_le.1 hx).1])
  refine ⟨h1, (h2 q hq ?_).1⟩
  rw [div_pow, div_lt_iff₀ (by positivity)]
  exact hqδ

end NearConst

/-- **The near-constant class, assembled**: under the hypotheses of
`EGF.IsEGFPolicy.nearConst_invariant` (`∑ᵢ wᵢ = 1`, `|αᵢ − wᵢ| ≤ δᵢ` a.e., gap `ρ`, `ρ + δ < 1`,
`δ = ∑ᵢ δᵢ`), the invariant probability `hλ` has `λ{h < 1/2} ≤ 4η²`, `η = δ/(1 − ρ − δ)`;
`h ∈ L^q(λ)` for every `q > 0` with `(1 + δ)^q (ρ + δ)² < (1 + δ)²`, **and for some `q > 2`**; and,
if moreover `δᵢ ≤ wᵢ`, `1/h ∈ L^q(λ)` for every `q ≥ 0` with `(ρ + δ)² < (1 − δ)^q (1 − δ)²`. -/
theorem IsEGFPolicy.nearConst_moments {π : Kernel X X}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    {δ : Fin p → ℝ} (hw1 : ∑ i, w i = 1) (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i)
    (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ) (hlt : ρ + ∑ i, δ i < 1) :
    ∃ h : X → ℝ, Measurable h ∧ (∀ x, 0 ≤ h x) ∧ MemLp h 2 lam ∧ ∫ x, h x ∂lam = 1 ∧
      (lam.withDensity fun x => ENNReal.ofReal (h x)).bind π
        = lam.withDensity (fun x => ENNReal.ofReal (h x)) ∧
      ∫ x, (h x - 1) ^ 2 ∂lam ≤ ((∑ i, δ i) / (1 - ρ - ∑ i, δ i)) ^ 2 ∧
      lam.real {x | h x < 1 / 2} ≤ 4 * ((∑ i, δ i) / (1 - ρ - ∑ i, δ i)) ^ 2 ∧
      (∀ q : ℝ, 0 < q → (1 + ∑ i, δ i) ^ q * (ρ + ∑ i, δ i) ^ 2 < (1 + ∑ i, δ i) ^ 2 →
        Integrable (fun x => h x ^ q) lam) ∧
      (∃ q : ℝ, 2 < q ∧ Integrable (fun x => h x ^ q) lam) ∧
      ((∀ i, δ i ≤ w i) → ∀ q : ℝ, 0 ≤ q →
        (ρ + ∑ i, δ i) ^ 2 < (1 - ∑ i, δ i) ^ q * (1 - ∑ i, δ i) ^ 2 →
        (∀ᵐ x ∂lam, 0 < h x) ∧ Integrable (fun x => h x ^ (-q)) lam) := by
  obtain ⟨h, hm, h0, hL, h1, hb, -, hinv, -⟩ := hπ.nearConst_invariant hΦ hw1 hδ hρ hlt
  have hfix := (hπ.bind_withDensity_ofReal_eq_self_iff hΦ hm h0).1 hinv
  have hD : 0 ≤ ∑ i, δ i := Finset.sum_nonneg fun i _ => nearConst_dev_nonneg hδ i
  have hρ0 : 0 ≤ ρ := (norm_nonneg (markovOp₀ ℝ w hΦ)).trans hρ
  have hη : 0 ≤ (∑ i, δ i) / (1 - ρ - ∑ i, δ i) := div_nonneg hD (by linarith)
  have hsq := integral_sq_sub_one_le hL hη hb
  have hhigh := fun q (hq : 0 < q) hqδ => nearConst_fixed_rpow (q := q) hΦ hπ.weight_nonneg h0 hfix
    hπ.weight_sum hw1 hδ hρ hm hL hq hqδ
  have hne : ¬ h =ᵐ[lam] 0 := fun h => by rw [integral_congr_ae h] at h1; simp at h1
  refine ⟨h, hm, h0, hL, h1, hinv, hsq, ?_, hhigh, ?_, fun hδw q hq hqδ =>
    nearConst_fixed_rpow_neg hΦ h0 hfix hπ.weight_sum hw1 hδ hρ hlt hm hδw hne hq hqδ⟩
  · refine ((chebyshev_tails hL hsq).1 (1 / 2) (by norm_num)).trans_eq ?_
    ring
  · set D := ∑ i, δ i with hDdef
    have hc : 0 < 1 + D := by linarith
    have hcont : Tendsto (fun q : ℝ => (1 + D) ^ q * (ρ + D) ^ 2) (𝓝[>] 2)
        (𝓝 ((1 + D) ^ (2 : ℝ) * (ρ + D) ^ 2)) :=
      ((Real.continuousAt_const_rpow hc.ne').tendsto.mul_const _).mono_left nhdsWithin_le_nhds
    have h2 : (1 + D) ^ (2 : ℝ) * (ρ + D) ^ 2 < (1 + D) ^ 2 := by
      rw [Real.rpow_two]
      have : (ρ + D) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hc 2]
    obtain ⟨q, hq1, hq2⟩ := ((hcont.eventually_lt_const h2).and self_mem_nhdsWithin).exists
    have hq2' : (2 : ℝ) < q := hq2
    exact ⟨q, hq2', hhigh q (by linarith) hq1⟩

end Policy

/-! ## Instances on `𝕋²` -/

section Torus

variable {d p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ}

/-- The uniform weights have sum `1`. -/
theorem sum_uniform_eq_one (hp : p ≠ 0) : ∑ _ : Fin p, (1 / p : ℝ) = 1 := by
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  simp [this]

/-- **Affine toral families with a uniform norm gap `g`, weights `αᵢ ≥ a > 0` a.e.**: every non-zero
finite invariant `μ ≪ λ` has a density `h > 0` a.e. with `1/h ∈ L^q(λ)` for every `q ≥ 0` with
`(1 − g)² < (pa)^q`; every translation. -/
theorem HasUniformTorusGap.invariant_rpow_neg {hA : ∀ i, IsUnit (A i).det} {g : ℝ} (hg0 : 0 < g)
    (hg : HasUniformTorusGap hA g) (hp : p ≠ 0) {b : Fin p → UnitAddTorus (Fin d)}
    {α : Fin p → UnitAddTorus (Fin d) → ℝ}
    {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) α) {a : ℝ} (ha : 0 < a)
    (hα : ∀ i, ∀ᵐ x, a ≤ α i x) {μ : Measure (UnitAddTorus (Fin d))} [IsFiniteMeasure μ]
    (hinv : μ.bind π = μ) (hac : μ ≪ volume) (hne : μ ≠ 0) :
    (∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal) ∧ ∀ q : ℝ, 0 ≤ q → (1 - g) ^ 2 < (p * a) ^ q →
      Integrable (fun x => (μ.rnDeriv volume x).toReal ^ (-q)) volume := by
  have hπ' : IsEGFPolicy π (fun i => ⇑(torusMoves hA b i)) α := hπ
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)
  refine hπ'.invariant_rpow_neg (measurePreserving_torusAffineMEquiv hA b) (fun _ => by positivity)
    (sum_uniform_eq_one hp) (hg b) (by linarith) (mul_pos hp0 ha) (fun i => ?_) hinv hac hne
  filter_upwards [hα i] with x hx
  rw [mul_one_div, mul_div_cancel_left₀ _ hp0.ne']
  exact hx

/-- The uniform torus gap `1807/94400` of the minimal four moves (`minimalMoves_gaps_sharp`). -/
theorem hasUniformTorusGap_minimalMoves_sharp :
    HasUniformTorusGap isUnit_det_minimalMoves (1807 / 94400) := fun b => by
  have h := (minimalMoves_gaps_sharp b).1
  rwa [show (1 - 1807 / 94400 : ℝ) = 92593 / 94400 by norm_num]

/-- A rational power against a square: `r^k < b^l` gives `r < b^{l/k}`. -/
theorem lt_rpow_of_pow_lt {r b : ℝ} (hb : 0 < b) {k l : ℕ} (hk : k ≠ 0)
    (h : r ^ k < b ^ l) : r < b ^ ((l : ℝ) / k) := by
  refine lt_of_pow_lt_pow_left₀ k (Real.rpow_nonneg hb.le _) ?_
  rwa [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hb.le,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hk), Real.rpow_natCast, Real.rpow_natCast]

/-- `b^l ≤ r^k` gives `b^{l/k} ≤ r`. -/
theorem rpow_le_of_pow_le {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) {k l : ℕ} (hk : k ≠ 0)
    (h : b ^ l ≤ r ^ k) : b ^ ((l : ℝ) / k) ≤ r := by
  refine le_of_pow_le_pow_left₀ hk hr ?_
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hb.le,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hk), Real.rpow_natCast]

/-- **The exponents at `αᵢ ≥ 1/8`, four moves.** Minimal moves, `ρ = 92593/94400`: the condition
`ρ² < (4a)^q = 2^{−q}` holds at `q = 1/18` and fails at `1/17`; the planned `ρ² < a^q = 8^{−q}`
holds at `1/54` and fails at `1/53`. Sanov's shears, `ρ² = 3/4`: `2/5` against `5/12`, and `1/8`
against `1/7`. -/
theorem eighth_exponents :
    ((92593 / 94400 : ℝ) ^ 2 < (4 * (1 / 8)) ^ (1 / 18 : ℝ) ∧
        ((4 * (1 / 8)) ^ (1 / 17 : ℝ) : ℝ) ≤ (92593 / 94400) ^ 2) ∧
      ((92593 / 94400 : ℝ) ^ 2 < (1 / 8) ^ (1 / 54 : ℝ) ∧
        ((1 / 8) ^ (1 / 53 : ℝ) : ℝ) ≤ (92593 / 94400) ^ 2) ∧
      ((3 / 4 : ℝ) < (4 * (1 / 8)) ^ (2 / 5 : ℝ) ∧ ((4 * (1 / 8)) ^ (5 / 12 : ℝ) : ℝ) ≤ 3 / 4) ∧
      ((3 / 4 : ℝ) < (1 / 8) ^ (1 / 8 : ℝ) ∧ ((1 / 8) ^ (1 / 7 : ℝ) : ℝ) ≤ 3 / 4) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using lt_rpow_of_pow_lt (r := (92593 / 94400) ^ 2) (b := 4 * (1 / 8)) (k := 18) (l := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · simpa using rpow_le_of_pow_le (r := (92593 / 94400) ^ 2) (b := 4 * (1 / 8)) (k := 17) (l := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa using lt_rpow_of_pow_lt (r := (92593 / 94400) ^ 2) (b := 1 / 8) (k := 54) (l := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · simpa using rpow_le_of_pow_le (r := (92593 / 94400) ^ 2) (b := 1 / 8) (k := 53) (l := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa using lt_rpow_of_pow_lt (r := 3 / 4) (b := 4 * (1 / 8)) (k := 5) (l := 2)
      (by norm_num) (by norm_num) (by norm_num)
  · simpa using rpow_le_of_pow_le (r := 3 / 4) (b := 4 * (1 / 8)) (k := 12) (l := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa using lt_rpow_of_pow_lt (r := 3 / 4) (b := 1 / 8) (k := 8) (l := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · simpa using rpow_le_of_pow_le (r := 3 / 4) (b := 1 / 8) (k := 7) (l := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The minimal four moves, weights `αᵢ ≥ 1/8` a.e.**, every translation: every non-zero finite
invariant `μ ≪ λ` has a density `h > 0` a.e. with `∫ h^{−1/18} dλ < ∞`. -/
theorem minimalMoves_eighth {b : Fin 4 → UnitAddTorus (Fin 2)}
    {α : Fin 4 → UnitAddTorus (Fin 2) → ℝ}
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) α)
    (hα : ∀ i, ∀ᵐ x, 1 / 8 ≤ α i x) {μ : Measure (UnitAddTorus (Fin 2))} [IsFiniteMeasure μ]
    (hinv : μ.bind π = μ) (hac : μ ≪ volume) (hne : μ ≠ 0) :
    (∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal) ∧
      Integrable (fun x => (μ.rnDeriv volume x).toReal ^ (-(1 / 18 : ℝ))) volume := by
  obtain ⟨h1, h2⟩ := hasUniformTorusGap_minimalMoves_sharp.invariant_rpow_neg (by norm_num)
    (by norm_num) hπ (by norm_num) hα hinv hac hne
  refine ⟨h1, h2 _ (by norm_num) ?_⟩
  rw [show (1 - 1807 / 94400 : ℝ) = 92593 / 94400 by norm_num]
  exact_mod_cast eighth_exponents.1.1

/-- **Sanov's shears (`burgerMoves 2 2`), weights `αᵢ ≥ 1/8` a.e.**, every translation: every
non-zero finite invariant `μ ≪ λ` has a density `h > 0` a.e. with `∫ h^{−2/5} dλ < ∞`. -/
theorem sanov_eighth {b : Fin 4 → UnitAddTorus (Fin 2)} {α : Fin 4 → UnitAddTorus (Fin 2) → ℝ}
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (burgerMoves 2 2 i) (b i)) α)
    (hα : ∀ i, ∀ᵐ x, 1 / 8 ≤ α i x) {μ : Measure (UnitAddTorus (Fin 2))} [IsFiniteMeasure μ]
    (hinv : μ.bind π = μ) (hac : μ ≪ volume) (hne : μ ≠ 0) :
    (∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal) ∧
      Integrable (fun x => (μ.rnDeriv volume x).toReal ^ (-(2 / 5 : ℝ))) volume := by
  obtain ⟨h1, h2⟩ := (hasUniformTorusGap_burgerMoves_sqrt_three
    (m := 2) (m' := 2) (by norm_num)).invariant_rpow_neg burgerGap_mem.2.1
    (by norm_num) hπ (by norm_num) hα hinv hac hne
  refine ⟨h1, h2 _ (by norm_num) ?_⟩
  rw [sub_sub_cancel, div_pow, Real.sq_sqrt (by norm_num)]
  have := eighth_exponents.2.2.1.1
  norm_num at this ⊢
  exact this

/-- **On `𝕋²` the planned high tail is weaker than Markov's inequality**: for the minimal four moves
and any `a > 0` with `4a ≤ 1`, `ρ² < a^q` forces `q < 1`. -/
theorem minimalMoves_harnack_exponent_lt_one {a : ℝ} (ha : 0 < a) (ha4 : 4 * a ≤ 1) {q : ℝ}
    (hq : (92593 / 94400 : ℝ) ^ 2 < a ^ q) : q < 1 := by
  have hg := hasUniformTorusGap_minimalMoves_sharp 0
  rw [show (1 - 1807 / 94400 : ℝ) = 92593 / 94400 by norm_num] at hg
  exact lt_one_of_sq_lt_rpow (hasSmallSets_unitAddTorus 2)
    (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves 0) (fun _ => by positivity)
    (sum_uniform_eq_one (by norm_num)) hg ha (by exact_mod_cast ha4) hq

/-- **The minimal four moves, near-uniform weights `|αᵢ − 1/4| ≤ 1/1600` a.e.** (`δ = 1/400`),
every translation: there is a measurable `h ≥ 0`, `h > 0` a.e., `∫ h dλ = 1`, `hλ` invariant, with
**`h ∈ L^15(λ)` and `1/h ∈ L^15(λ)`**, `‖h − 1‖₂² ≤ (361/2400)²`, and **`λ{h < t} ≤ 52 t⁴`** for
every `t > 0`. Chebyshev's bound `(η/(1 − t))²`, `η = 361/2400`, on `λ{h < t}` does not go below
`(361/2400)² ≈ 0.0226`. -/
theorem minimalMoves_nearUniform_moments {b : Fin 4 → UnitAddTorus (Fin 2)}
    {α : Fin 4 → UnitAddTorus (Fin 2) → ℝ}
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) α)
    (hα : ∀ i, ∀ᵐ x, |α i x - 1 / 4| ≤ 1 / 1600) :
    ∃ h : UnitAddTorus (Fin 2) → ℝ, Measurable h ∧ (∀ x, 0 ≤ h x) ∧ (∀ᵐ x, 0 < h x) ∧
      ∫ x, h x = 1 ∧
      (volume.withDensity fun x => ENNReal.ofReal (h x)).bind π
        = volume.withDensity (fun x => ENNReal.ofReal (h x)) ∧
      ∫ x, (h x - 1) ^ 2 ≤ (361 / 2400) ^ 2 ∧
      Integrable (fun x => h x ^ (15 : ℝ)) volume ∧
      Integrable (fun x => h x ^ (-15 : ℝ)) volume ∧
      ∀ t, 0 < t → volume.real {x | h x < t} ≤ 52 * t ^ 4 := by
  have hπ' : IsEGFPolicy π (fun i => ⇑(torusMoves isUnit_det_minimalMoves b i)) α := hπ
  have hΦ := measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b
  have hg := hasUniformTorusGap_minimalMoves_sharp b
  rw [show (1 - 1807 / 94400 : ℝ) = 92593 / 94400 by norm_num] at hg
  have hw : (fun _ : Fin 4 => (1 / (4 : ℕ) : ℝ)) = fun _ => (1 / 4 : ℝ) := by norm_num
  rw [hw] at hg
  have hw1 : ∑ _ : Fin 4, (1 / 4 : ℝ) = 1 := by norm_num
  have hδ : ∑ _ : Fin 4, (1 / 1600 : ℝ) = 1 / 400 := by norm_num
  obtain ⟨h, hm, h0, hL, h1, hinv, hsq, h12, -⟩ :=
    hπ'.nearConst_moments hΦ (δ := fun _ => 1 / 1600) hw1 hα hg (by rw [hδ]; norm_num)
  rw [hδ] at hsq h12
  have hfix := (hπ'.bind_withDensity_ofReal_eq_self_iff hΦ hm h0).1 hinv
  have hne : ¬ h =ᵐ[volume] 0 := fun h => by rw [integral_congr_ae h] at h1; simp at h1
  have hw0 : ∀ _ : Fin 4, (0 : ℝ) ≤ 1 / 4 := fun _ => by norm_num
  have hlow : ∀ i, ∀ᵐ x, (399 / 400 : ℝ) * (1 / 4) ≤ α i x := fun i => by
    filter_upwards [hα i] with x hx
    linarith [(abs_le.1 hx).1]
  have hup : ∀ i, ∀ᵐ x, α i x ≤ (401 / 400 : ℝ) * (1 / 4) := fun i => by
    filter_upwards [hα i] with x hx
    linarith [(abs_le.1 hx).2]
  obtain ⟨hpos, hneg⟩ := fixed_rpow_neg hΦ h0 hfix hπ'.weight_sum hw0 hw1 hg (by norm_num) hm hne
    (by norm_num) hlow
  have h15 : (92593 / 94400 : ℝ) ^ 2 < (399 / 400) ^ (15 : ℝ) := by
    rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h15' : (401 / 400 : ℝ) ^ (15 : ℝ) * (92593 / 94400) ^ 2 < 1 := by
    rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  refine ⟨h, hm, h0, hpos, h1, hinv, hsq.trans (by norm_num),
    fixed_rpow hΦ h0 hfix hπ'.weight_sum hw0 hw1 hg hm hL hup (by norm_num) h15',
    (hneg 15 (by norm_num) h15).1, fun t ht => ?_⟩
  -- the explicit fourth moment of `1/h`, at the level `u = 1/2`
  have e4 : (399 / 400 : ℝ) ^ (4 : ℝ) = (399 / 400) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h4 : (92593 / 94400 : ℝ) ^ 2 < (399 / 400) ^ (4 : ℝ) := by rw [e4]; norm_num
  set θ := volume.real {x | h x < 1 / 2} with hθ
  have hθ0 : 0 ≤ θ := measureReal_nonneg
  set R : ℝ := (1 - (92593 / 94400) ^ 2) / ((399 / 400) ^ (4 : ℝ) - (92593 / 94400) ^ 2) with hR
  have hR1 : R ≤ 1357 / 1000 := by rw [hR, e4]; norm_num
  have hR0 : 0 ≤ R := by rw [hR, e4]; norm_num
  have hθ1 : θ ≤ 906 / 10000 := h12.trans (by norm_num)
  have hRθ : R * θ ≤ (351 / 1000) ^ 2 := (mul_le_mul hR1 hθ1 hθ0 (by norm_num)).trans (by norm_num)
  have hbd := super_lintegral_rpow_neg_le (fun i => MeasurePreserving.symm _ (hΦ i)) hw0 hw1
    (normGap_symm hΦ hg) hm h0 hpos (by norm_num) (fixed_super hΦ h0 hfix hlow)
    (q := 4) (by norm_num) h4 (by norm_num) (u := 1 / 2) (by norm_num)
    (hRθ.trans_lt (by norm_num))
  rw [← hR, ← hθ] at hbd
  have hs : Real.sqrt (R * θ) ≤ (351 / 1000) := by
    rw [Real.sqrt_le_left (by norm_num)]; exact hRθ
  have hu2 : (1 / 2 : ℝ) ^ (-(4 / 2) : ℝ) = 4 := by
    rw [show (-(4 / 2) : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have h52 : R * ((1 / 2 : ℝ) ^ (-(4 / 2) : ℝ) / (1 - Real.sqrt (R * θ))) ^ 2 ≤ 52 := by
    rw [hu2]
    have k0 : 0 ≤ 1 - Real.sqrt (R * θ) := sub_nonneg.2 (hs.trans (by norm_num))
    have k1 : 4 / (1 - Real.sqrt (R * θ)) ≤ 4 / (649 / 1000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have k2 : (4 / (1 - Real.sqrt (R * θ))) ^ 2 ≤ (4 / (649 / 1000)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by norm_num) k0) k1 2
    exact (mul_le_mul hR1 k2 (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have hint := (hneg 4 (by norm_num) h4).1
  have hI : ∫ x, h x ^ (-4 : ℝ) ≤ 52 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => Real.rpow_nonneg (h0 x) _)] at hbd
    exact ((ENNReal.ofReal_le_ofReal_iff ((mul_nonneg hR0 (sq_nonneg _)))).1 hbd).trans h52
  -- Markov
  have h5 := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all volume fun x => Real.rpow_nonneg (h0 x) (-4 : ℝ)) hint (t ^ (-4 : ℝ))
  have h6 : volume.real {x | h x < t} ≤ volume.real {x | t ^ (-4 : ℝ) ≤ h x ^ (-4 : ℝ)} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hpos] with x hx hxt
    exact Real.rpow_le_rpow_of_nonpos hx (le_of_lt hxt) (by norm_num)
  have h7 : t ^ (-4 : ℝ) = (t ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; rfl
  rw [h7] at h5 h6
  have ht4 : 0 < t ^ 4 := pow_pos ht 4
  have h8 := mul_le_mul_of_nonneg_left (h5.trans hI) ht4.le
  rw [← mul_assoc, mul_inv_cancel₀ ht4.ne', one_mul] at h8
  linarith

/-- **The hypotheses of `minimalMoves_nearUniform_moments` and `minimalMoves_eighth` are met by a
non-constant policy that does not preserve `λ`**, at every translation: continuous weights,
not a.e. equal to constants, with `|αᵢ − 1/4| ≤ 1/1600`, `αᵢ ≥ 1/8` a.e. and `λπ ≠ λ`. The
invariant `μ ≪ λ` of `minimalMoves_eighth` is the `hλ` of `minimalMoves_nearUniform_moments`. -/
theorem exists_nonconstant_densityTails (b : Fin 4 → UnitAddTorus (Fin 2)) :
    ∃ (α : Fin 4 → UnitAddTorus (Fin 2) → ℝ)
      (π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))),
      IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) α ∧ (∀ i, Continuous (α i)) ∧
      IsNonconstantHead α ∧ (∀ i, ∀ᵐ x, |α i x - 1 / 4| ≤ 1 / 1600) ∧
      (∀ i, ∀ᵐ x, 1 / 8 ≤ α i x) ∧ volume.bind π ≠ volume := by
  obtain ⟨α, hm, h0, h1, -, hc, hn, hu, -, -, hF⟩ :=
    exists_nonconstant_nearUniform b (t := 1 / 800) (by norm_num) (by norm_num)
  obtain ⟨hπ, hne⟩ := hF _ ⟨⟨0, MemLp.zero, fun _ => le_rfl⟩, rfl⟩
  have hd : ∀ i, ∀ᵐ x, |α i x - 1 / 4| ≤ 1 / 1600 := fun i => by
    filter_upwards [hu.dev_ae i] with x hx
    push_cast at hx
    refine hx.trans ?_
    fin_cases i <;> norm_num
  exact ⟨α, _, hπ, hc, hn, hd, fun i => (hd i).mono fun x hx => by
    linarith [(abs_le.1 hx).1], hne⟩

end Torus

end

end EGF
