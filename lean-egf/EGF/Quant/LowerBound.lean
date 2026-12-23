import EGF.Quant.Stopping
import EGF.Quant.Alpha
import EGF.Alpha.Conductance
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Lower bounds on the sampling time: `𝔼τ ≥ q²/(2Kλ(B)) + q/2` for `λ`-preserving policies, so the factor `M` is unavoidable; a factor `a/A` for conductance weights; a logarithmic bound for any weights

`theo:sampling_theorem` — `main.tex:179` (`𝔼(τ)` at `main.tex:187`)

Target `T-egf-quant-lower-bound` (DEC-305 (2); SYNTHESIS "What the literature does not settle
(quantitative)", item 2). The mark is not set: see SCOPE.

> If the flow-matching constraint $\Finit + \Foutstar\ForwardPolicyStar = \Fterm + \Foutstar$
> is satisfied then $\Finit(\Statespace)=\Fterm(\Statespace)$ and:
> $\mathbb E(\tau)\leq \frac{\Foutstar(\Statespace)}{\Finit(\Statespace)}+1,\quad
> \underline s_\tau \sim \Fterm.$ (`main.tex:180–188`)

Notation: `μ₀ = F_init/F_init(𝒮) ≤ Kλ`, `q = P(s_τ ∈ B)`, `κ = Kλ(B)`. The flow, its outflow and its
stopping density `F_term` are arbitrary: no flow matching unless said.

## What is proved (no `sorry`)

| planned | here |
|---|---|
| (1) one step | `pushIter_le_pow_smul`, `GenerativeFlow.pathLaw_visit_le`: `P(τ ≥ n + 1, s_{n+1} ∈ B) ≤ KΛⁿλ(B)` if `λπ ≤ Λλ` |
| (2) `λ`-preserving | `GenerativeFlow.sampled_le_tail` (`P(τ > N) ≥ q − Nκ`), **`GenerativeFlow.lintegral_stopTime_ge`**: `λπ ≤ λ` gives `𝔼τ ≥ q²/(2κ) + q/2`, sharper than planned by `q/2`, and an equality for a rotation of `M` points, every `M ≥ 1` (`LowerBoundRotation.lintegral_stopTime_eq`) |
| (2) for any random time | `measure_sampled_le`, `sq_div_le_lintegral`: any process with `P(Xₙ ∈ B) ≤ κ`, any random index, not only stopping times |
| (3) approximate, exact, truncated | `lintegral_stopTime_ge_of_tvDist` (`q` replaced by `ν(B) − ε`, `TV = ½‖·‖`, constant `1`), `outflow_ge_of_isFlowMatching` (a lower bound on `F_out(𝒮)`), `le_of_tvDist_truncatedSample` (`t ≥ (ν(B) − ε)/κ`, for `t ≥ 1`) |
| (4) conductance | **`IsEGFPolicy.lintegral_stopTime_ge_conductance`**: `𝔼τ ≥ (a/A) q²/(2κ) + q/2`, planned with `(a/A)²`; `LowerBoundSteer.conductance`: the factor cannot be replaced by `1` |
| (5) any weights | `GenerativeFlow.lintegral_stopTime_ge_series`, `…_log`, **`IsEGFPolicy.lintegral_stopTime_ge_logb`**; `LowerBoundSteer.steer`: the series bound is attained, and (2) fails without `λπ ≤ λ` |
| "`M` is unavoidable" | **`factor_M_unavoidable`** (any space, any `B`), **`torus_factor_M_unavoidable`**, `torus_step_budget_ge`, `torus_budget_ge`, `torus_budget_not_isLittleO` |
| both sides | `HasQuantRate.budget`, `HasQuantRate.two_sided`, `minimalMoves_two_sided`, `minimalMoves_side_by_side`, `preserving_side_by_side`, `edgeLogits_side_by_side`, `minimalMoves_anyWeights` |

On `𝕋²`, minimal four moves, `F_init = λ`, target `ν₁₀ = 10 · 1_band λ`, `ε = 1/100`:

| weights | `𝔼τ ≥` | `𝔼τ ≤` (graduated) |
|---|---|---|
| uniform | 5.3955 | 6521.005 |
| a non-constant `λ`-preserving head `≥ 1/8` | 5.3955 | 13071.005 |
| a non-constant edge-symmetric head, `A/a = 2` | 2.94525 | 27721.005 |
| any | 2.37 | — |

The upper column at the gap `1807/94400`: `2961.005`, `5941.005`, `12601.005`
(`EGF.uniform_side_by_side_sharp`, `EGF.nonconstant_side_by_side_sharp`); uniform weights,
by another outflow: `2229.51` (`EGF.minimalMoves_worked_clipped`).

## Hypothesis checklist

| paper / roadmap | here |
|---|---|
| `F_init`, `F_term` finite, flow matching (`:180–184`) | ✓ in `outflow_ge_of_isFlowMatching`; elsewhere flow matching is dropped, `F_init ≠ 0` finite kept |
| `λ`-preserving policy | weakened to `λπ ≤ λ`; `λ` any measure, any kernel; ⚠ named (`hinv`), needed (`LowerBoundSteer.steer`) |
| `F_init ≤ Kλ` | ⚠ named (`hK`), on `F_init/F_init(𝒮)` |
| (4) | ⚠ named: `λ` finite, moves `λ`-preserving and closed under inversion, `c` edge-symmetric, `0 < a ≤ cᵢ ≤ A` |
| (5) | ⚠ named: `λπ ≤ Λλ`, `Λ ≥ 2` in the logarithmic form (none on `Λ` in the series), with `p ≥ 2` and `q ≥ 2κ > 0` in `lintegral_stopTime_ge_logb`; `Λ = p` for `p` `λ`-preserving measurable moves, or `sup S_α` (`IsEGFPolicy.bind_le_of_weightPushSum_le`) |

## SCOPE (disclosed)

`theo:sampling_theorem` is not marked: it is certified in `EGF/Sampling.lean`, and nothing here is
printed in the paper. No printed statement is contradicted; no corrections entry. The two sides of
the table are far apart (a factor `≈ 1.2·10³` for uniform weights, `≈ 550` at the sharper gap,
`≈ 413` by the other outflow): the
left one holds for every flow
of the class within `ε` of the target, the right one is for one constructed flow. The least `𝔼τ` over
all outflows is not determined here. For a `λ`-preserving policy of rate `K`, `ε < 1` fixed and
`M → ∞`, the ratio of the two sides at `ν_M` is of order
`K log(√(M − 1)/ε)`, so the upper bound of a rate is `M log M` in `M`, not `M`. That
`log M` is not needed on `𝕋^d` from `F_init = λ`, for a fixed policy with `λπ = λ` and a norm gap of
the transfer on `L²₀(λ)`, and a fixed `ε` (`EGF.worstTime_isTheta`, `EGF/Quant/UniformCost.lean`);
whether the gap or `log(1/ε)` is needed is not settled here: for the minimal four moves at zero
translations and one explicit target of density `M ≥ 9.06`, `log(1/ε)` is needed, and `1/gap` along
one family of weights (`EGF.square_uniform_leastTime`, `EGF.leastTime_shearKernel_two_sided`,
`EGF/Quant/UniformLog.lean`). Nor is it settled whether `a/A` is the best factor in (4). The order `log M` of (5) is attained for the minimal four moves of `𝕋²` at paired
translations, with another constant (`EGF.minimalMoves_three_lengths`,
`EGF/Quant/ExactSteering.lean`), and at every translation, with an error `ε`
(`EGF.minimalMoves_sourceHead_two_sided`, `EGF/Quant/SourceHead.lean`) or exactly
(`EGF.minimalMoves_twoHead_log`, `EGF/Quant/TwoHeads.lean`).
`ν_M` is one bad target: smaller times for other targets `≤ Mλ` are not excluded.
Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-lower-bound` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

noncomputable section

/-! ## (0) Any random time, any process -/

section Abstract

variable {Ω S : Type*} [MeasurableSpace Ω]

/-- **A process that puts mass `≤ Dₙ` on `B` at time `n` needs time**: for any random index `σ`
(no measurability, no stopping-time property, `σ = ∞` allowed) and every `N`,
`P(X_σ ∈ B) ≤ P(σ ≥ N) + ∑_{n<N} Dₙ`. -/
theorem measure_sampled_le (P : Measure Ω) (X : ℕ → Ω → S) (σ : Ω → ℕ∞) {B : Set S}
    {D : ℕ → ℝ≥0∞} (hD : ∀ n, P {ω | X n ω ∈ B} ≤ D n) (N : ℕ) :
    P {ω | X (σ ω).toNat ω ∈ B} ≤ P {ω | (N : ℕ∞) ≤ σ ω} + ∑ n ∈ Finset.range N, D n := by
  have hsub : {ω | X (σ ω).toNat ω ∈ B}
      ⊆ {ω | (N : ℕ∞) ≤ σ ω} ∪ ⋃ n ∈ Finset.range N, {ω | X n ω ∈ B} := by
    intro ω hω
    by_cases h : (N : ℕ∞) ≤ σ ω
    · exact Or.inl h
    · right
      have hlt : σ ω < N := not_le.1 h
      have hne : σ ω ≠ ⊤ := ne_top_of_lt hlt
      refine Set.mem_biUnion (x := (σ ω).toNat) ?_ hω
      rw [← ENat.coe_toNat hne] at hlt
      simpa using hlt
  calc _ ≤ _ := measure_mono hsub
    _ ≤ P {ω | (N : ℕ∞) ≤ σ ω} + P (⋃ n ∈ Finset.range N, {ω | X n ω ∈ B}) := measure_union_le _ _
    _ ≤ _ := by
      gcongr
      exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n _ => hD n)

/-- `𝔼(σ + 1) = ∑_{N≥0} P(σ ≥ N)`. -/
theorem lintegral_add_one_eq_tsum (P : Measure Ω) {σ : Ω → ℕ∞} (hσ : Measurable σ) :
    ∫⁻ ω, ((σ ω + 1 : ℕ∞) : ℝ≥0∞) ∂P = ∑' N : ℕ, P {ω | (N : ℕ∞) ≤ σ ω} := by
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) ≤ σ ω} := fun n =>
    hσ (MeasurableSet.of_discrete (s := Set.Ici (n : ℕ∞)))
  have h1 : ∀ ω, ((σ ω + 1 : ℕ∞) : ℝ≥0∞) = ∑' n : ℕ, {ω | (n : ℕ∞) ≤ σ ω}.indicator 1 ω := by
    intro ω
    rw [ENat.toENNReal_eq_tsum]
    refine tsum_congr fun n => ?_
    simp [Set.indicator, ENat.lt_add_one_iff' (ENat.coe_ne_top n)]
  simp_rw [h1]
  rw [lintegral_tsum fun n => (measurable_one.indicator (hmeas n)).aemeasurable]
  simp_rw [lintegral_indicator_one (hmeas _)]

/-- **The series form**: `∑_{N<n} (P(X_σ ∈ B) − ∑_{j<N} Dⱼ)⁺ ≤ 𝔼(σ + 1)` for every `n`. -/
theorem sum_tsub_le_lintegral (P : Measure Ω) (X : ℕ → Ω → S) {σ : Ω → ℕ∞} (hσ : Measurable σ)
    {B : Set S} {D : ℕ → ℝ≥0∞} (hD : ∀ n, P {ω | X n ω ∈ B} ≤ D n) (n : ℕ) :
    ∑ N ∈ Finset.range n, (P {ω | X (σ ω).toNat ω ∈ B} - ∑ j ∈ Finset.range N, D j)
      ≤ ∫⁻ ω, ((σ ω + 1 : ℕ∞) : ℝ≥0∞) ∂P := by
  rw [lintegral_add_one_eq_tsum P hσ]
  refine le_trans (Finset.sum_le_sum fun N _ => ?_) (ENNReal.sum_le_tsum (Finset.range n))
  exact tsub_le_iff_right.2 (measure_sampled_le P X σ hD N)

/-- `0 + 1 + ⋯ + n = n(n + 1)/2`. -/
theorem sum_range_cast (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℝ) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The bound in real numbers. -/
theorem ofReal_sq_div_add_half {q κ : ℝ} (hq : 0 ≤ q) (hκ : 0 < κ) :
    ENNReal.ofReal q ^ 2 / (2 * ENNReal.ofReal κ) + ENNReal.ofReal q / 2
      = ENNReal.ofReal (q ^ 2 / (2 * κ) + q / 2) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_pow hq, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]

/-- **The arithmetic of the linear case**: `q ≤ u_N + Nκ` for every `N` gives
`q²/(2κ) + q/2 ≤ ∑ u_N` (all of `[0, ∞]`; Mathlib's `x/0 = ∞` for `x ≠ 0`, `0/0 = 0`). -/
theorem sq_div_add_half_le_tsum {q κ : ℝ≥0∞} {u : ℕ → ℝ≥0∞} (h : ∀ N : ℕ, q ≤ u N + N * κ) :
    q ^ 2 / (2 * κ) + q / 2 ≤ ∑' N, u N := by
  have h0 : q ≤ u 0 := by simpa using h 0
  have hu0 : u 0 ≤ ∑' N, u N := ENNReal.le_tsum 0
  rcases eq_or_ne κ ∞ with rfl | hκt
  · rw [ENNReal.mul_top two_ne_zero, ENNReal.div_top, zero_add]
    exact ENNReal.half_le_self.trans (h0.trans hu0)
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [top_le_iff.1 (h0.trans hu0)]; exact le_top
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  rcases eq_or_ne κ 0 with rfl | hκ0
  · have : ∑' N, u N = ∞ := by
      refine top_le_iff.1 ?_
      rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hq0]
      exact ENNReal.tsum_le_tsum fun N => by simpa using h N
    rw [this]; exact le_top
  lift q to ℝ≥0 using hqt
  lift κ to ℝ≥0 using hκt
  have hκ : (0 : ℝ) < κ := by exact_mod_cast pos_iff_ne_zero.2 hκ0
  set n := ⌊(q : ℝ) / κ⌋₊ with hn
  have hn1 : (n : ℝ) * κ ≤ q := (le_div_iff₀ hκ).1 (Nat.floor_le (by positivity))
  have hn2 : (q : ℝ) < (n + 1) * κ := (div_lt_iff₀ hκ).1 (Nat.lt_floor_add_one _)
  have hs : ∑ N ∈ Finset.range (n + 1), ENNReal.ofReal (q - N * κ) ≤ ∑' N, u N := by
    refine le_trans (Finset.sum_le_sum fun N _ => ?_) (ENNReal.sum_le_tsum _)
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
    exact tsub_le_iff_right.2 (h N)
  refine le_trans ?_ hs
  have hterm : ∀ N ∈ Finset.range (n + 1), 0 ≤ (q : ℝ) - N * κ := fun N hN => by
    have : (N : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hN)
    nlinarith
  rw [← ENNReal.ofReal_sum_of_nonneg hterm]
  have hsum : ∑ N ∈ Finset.range (n + 1), ((q : ℝ) - N * κ) = (n + 1) * q - n * (n + 1) / 2 * κ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
    rw [sum_range_cast]; push_cast; ring
  have e := ofReal_sq_div_add_half q.coe_nonneg hκ
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at e
  rw [e, hsum]
  refine ENNReal.ofReal_le_ofReal ?_
  have key : (q : ℝ) ^ 2 / (2 * κ) ≤ (n + 1) * q - n * (n + 1) / 2 * κ - q / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hn1) (sub_nonneg.2 hn2.le)]
  linarith

/-- **The lower bound for any process and any random time**: if `P(Xₙ ∈ B) ≤ κ` for every `n`,
then `𝔼(σ + 1) ≥ q²/(2κ) + q/2`, `q = P(X_σ ∈ B)`. `σ` need not be a stopping time. -/
theorem sq_div_le_lintegral (P : Measure Ω) (X : ℕ → Ω → S) {σ : Ω → ℕ∞} (hσ : Measurable σ)
    {B : Set S} {κ : ℝ≥0∞} (hκ : ∀ n, P {ω | X n ω ∈ B} ≤ κ) :
    P {ω | X (σ ω).toNat ω ∈ B} ^ 2 / (2 * κ) + P {ω | X (σ ω).toNat ω ∈ B} / 2
      ≤ ∫⁻ ω, ((σ ω + 1 : ℕ∞) : ℝ≥0∞) ∂P := by
  rw [lintegral_add_one_eq_tsum P hσ]
  refine sq_div_add_half_le_tsum fun N => ?_
  simpa using measure_sampled_le P X σ hκ N

/-- The bound `q²/(2κ) + q/2` grows with `q` and falls with `κ`. -/
theorem sq_div_add_half_mono {q q' κ κ' : ℝ≥0∞} (hq : q ≤ q') (hκ : κ' ≤ κ) :
    q ^ 2 / (2 * κ) + q / 2 ≤ q' ^ 2 / (2 * κ') + q' / 2 := by
  gcongr

/-- `S_N + 1 ≤ Λᴺ` for `Λ ≥ 2`, `S_N = ∑_{j<N} Λʲ`. -/
theorem geom_add_one_le_pow {Λ : ℝ≥0∞} (hΛ : 2 ≤ Λ) (N : ℕ) :
    ∑ j ∈ Finset.range N, Λ ^ j + 1 ≤ Λ ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_right_comm]
    calc _ ≤ Λ ^ N + Λ ^ N := by gcongr
      _ = 2 * Λ ^ N := (two_mul _).symm
      _ ≤ Λ * Λ ^ N := by gcongr
      _ = _ := (pow_succ' _ _).symm

/-- `∑_{N≤n} S_N ≤ 2Λⁿ` for `Λ ≥ 2`. -/
theorem sum_geom_le {Λ : ℝ≥0∞} (hΛ : 2 ≤ Λ) (n : ℕ) :
    ∑ N ∈ Finset.range (n + 1), ∑ j ∈ Finset.range N, Λ ^ j ≤ 2 * Λ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc _ ≤ 2 * Λ ^ n + Λ ^ (n + 1) :=
          add_le_add ih (le_self_add.trans (geom_add_one_le_pow hΛ _))
      _ ≤ Λ * Λ ^ n + Λ ^ (n + 1) := by gcongr
      _ = _ := by rw [← pow_succ', two_mul]

/-- **The arithmetic of the geometric case**: if `E` bounds the series of the growth `κΛⁿ`,
`Λ ≥ 2`, then `(q/2)(n + 1) ≤ E` when `2κΛⁿ ≤ q`, and `q n ≤ E + q` when `κΛⁿ ≤ q`. -/
theorem log_le_of_series {q κ Λ E : ℝ≥0∞} (hq : q ≠ ∞) (hΛ : 2 ≤ Λ)
    (h : ∀ n, ∑ N ∈ Finset.range n, (q - κ * ∑ j ∈ Finset.range N, Λ ^ j) ≤ E) (n : ℕ) :
    (2 * κ * Λ ^ n ≤ q → q / 2 * (n + 1) ≤ E) ∧ (κ * Λ ^ n ≤ q → q * n ≤ E + q) := by
  have hΛ1 : 1 ≤ Λ := one_le_two.trans hΛ
  constructor
  · intro hn
    refine le_trans ?_ (h (n + 1))
    have : ∀ N ∈ Finset.range (n + 1), q / 2 ≤ q - κ * ∑ j ∈ Finset.range N, Λ ^ j := by
      intro N hN
      have hN' : N ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hN)
      have h1 : κ * ∑ j ∈ Finset.range N, Λ ^ j ≤ q / 2 := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
        calc _ ≤ κ * Λ ^ n * 2 := by
              gcongr
              exact (le_self_add.trans (geom_add_one_le_pow hΛ N)).trans (pow_le_pow_right₀ hΛ1 hN')
          _ = 2 * κ * Λ ^ n := by ring
          _ ≤ q := hn
      calc q / 2 = q - q / 2 := (ENNReal.sub_half hq).symm
        _ ≤ _ := tsub_le_tsub_left h1 _
    calc q / 2 * (n + 1) = ∑ _N ∈ Finset.range (n + 1), q / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]; push_cast; rfl
      _ ≤ _ := Finset.sum_le_sum this
  · intro hn
    have h1 : q * (n + 1) ≤ E + 2 * q := by
      calc q * (n + 1) = ∑ _N ∈ Finset.range (n + 1), q := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]; push_cast; rfl
        _ ≤ ∑ N ∈ Finset.range (n + 1), ((q - κ * ∑ j ∈ Finset.range N, Λ ^ j)
              + κ * ∑ j ∈ Finset.range N, Λ ^ j) := Finset.sum_le_sum fun N _ => le_tsub_add
        _ ≤ E + κ * (2 * Λ ^ n) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            gcongr
            · exact h _
            · exact sum_geom_le hΛ n
        _ = E + 2 * (κ * Λ ^ n) := by ring
        _ ≤ _ := by gcongr
    have h2 : q * n + q ≤ E + q + q := by
      calc q * n + q = q * (n + 1) := by ring
        _ ≤ E + 2 * q := h1
        _ = _ := by ring
    exact (ENNReal.add_le_add_iff_right hq).1 h2

/-- `p^⌊log_p x⌋ ≤ x` for `x ≥ 1`. -/
theorem pow_floor_logb_le {p x : ℝ} (hp : 1 < p) (hx : 1 ≤ x) : p ^ ⌊Real.logb p x⌋₊ ≤ x := by
  have h0 : 0 ≤ Real.logb p x := Real.logb_nonneg hp hx
  calc p ^ ⌊Real.logb p x⌋₊ = p ^ ((⌊Real.logb p x⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ p ^ Real.logb p x := Real.rpow_le_rpow_of_exponent_le hp.le (Nat.floor_le h0)
    _ = x := Real.rpow_logb (by linarith) hp.ne' (by linarith)

end Abstract

/-! ## (1) One step: the mass the unstopped chain can put on `B` -/

variable {S : Type*} [MeasurableSpace S]

/-- **`μ₀πⁿ ≤ KΛⁿλ`** when `μ₀ ≤ Kλ` and `λπ ≤ Λλ`. -/
theorem pushIter_le_pow_smul (π : Kernel S S) {lam μ₀ : Measure S} {K Λ : ℝ≥0∞} (hK : μ₀ ≤ K • lam)
    (hΛ : lam.bind π ≤ Λ • lam) (n : ℕ) : pushIter π n μ₀ ≤ (K * Λ ^ n) • lam := by
  induction n with
  | zero => simpa using hK
  | succ n ih =>
    rw [pushIter_succ]
    calc _ ≤ ((K * Λ ^ n) • lam).bind π := bind_mono π ih
      _ = (K * Λ ^ n) • lam.bind π := Measure.bind_smul _ _ _
      _ ≤ (K * Λ ^ n) • Λ • lam := by gcongr
      _ = _ := by rw [smul_smul, pow_succ, mul_assoc]

/-- A probability is its own normalization. -/
theorem normalize_eq_self (μ : Measure S) [IsProbabilityMeasure μ] : normalize μ = μ := by
  rw [normalize, measure_univ, inv_one, one_smul]

/-- `P(s_τ ∈ B)` read on the paths. -/
theorem map_sampledState_apply (P : Measure (ℕ → S × Bool)) {B : Set S} (hB : MeasurableSet B) :
    P.map sampledState B = P {ω | (ω (stopIndex ω).toNat).1 ∈ B} := by
  rw [Measure.map_apply measurable_sampledState hB]; rfl

/-- The index of the truncated sampler, `min(τ, t) − 1`. -/
theorem map_truncatedSample_apply (P : Measure (ℕ → S × Bool)) (t : ℕ) {B : Set S}
    (hB : MeasurableSet B) : P.map (truncatedSample t) B
      = P {ω | (ω (min (stopIndex ω) ((t - 1 : ℕ) : ℕ∞)).toNat).1 ∈ B} := by
  rw [Measure.map_apply (measurable_truncatedSample t) hB]; rfl

/-- A law within `ε` of the probability `ν` in total variation (`TV = ½‖·‖`) gives `B` at least
`ν(B) − ε`: the constant in front of `ε` is `1`. -/
theorem tsub_le_of_tvDist_le {P : Measure (ℕ → S × Bool)} [IsProbabilityMeasure P]
    {f : (ℕ → S × Bool) → S} (hf : Measurable f) {ν : Measure S} [IsProbabilityMeasure ν]
    {ε : ℝ≥0∞} (h : tvDist (P.map f) ν ≤ ε) (B : Set S) : ν B - ε ≤ P.map f B := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) hf.aemeasurable
  rw [tvDist_comm] at h
  have hu : ν Set.univ = P.map f Set.univ := by rw [measure_univ, measure_univ]
  refine tsub_le_iff_right.2 ((le_add_tvDist hu B).trans ?_)
  gcongr

namespace GenerativeFlow

variable (F : GenerativeFlow S) {Finit : Measure S} (Fterm : Measure S) [IsFiniteMeasure Finit]
  {lam : Measure S} {K Λ κ : ℝ≥0∞} {B : Set S}

/-- `P(s_{n+1} ∈ B) = (μ₀πⁿ)(B)`, whatever the stopping rule. -/
theorem pathLaw_state (hinit : Finit ≠ 0) (hB : MeasurableSet B) (n : ℕ) :
    F.pathLaw Finit Fterm {ω | (ω n).1 ∈ B} = pushIter F.policy n (normalize Finit) B := by
  have hm : Measurable fun ω : ℕ → S × Bool => (ω n).1 :=
    measurable_fst.comp (measurable_pi_apply n)
  rw [← F.pathLaw_map_state Finit Fterm hinit n, Measure.map_apply hm hB]
  rfl

/-- **(1) One step**: `P(τ ≥ n + 1, s_{n+1} ∈ B) ≤ KΛⁿλ(B)` when `F_init/F_init(𝒮) ≤ Kλ` and
`λπ ≤ Λλ`; the bound does not need the event `τ ≥ n + 1`. -/
theorem pathLaw_visit_le (hinit : Finit ≠ 0) (hK : normalize Finit ≤ K • lam)
    (hΛ : lam.bind F.policy ≤ Λ • lam) (hB : MeasurableSet B) (n : ℕ) :
    F.pathLaw Finit Fterm {ω | ((n + 1 : ℕ) : ℕ∞) ≤ stopTime ω ∧ (ω n).1 ∈ B}
        ≤ F.pathLaw Finit Fterm {ω | (ω n).1 ∈ B} ∧
      F.pathLaw Finit Fterm {ω | (ω n).1 ∈ B} ≤ K * Λ ^ n * lam B := by
  refine ⟨measure_mono fun ω h => h.2, ?_⟩
  rw [F.pathLaw_state Fterm hinit hB]
  simpa using pushIter_le_pow_smul F.policy hK hΛ n B

/-! ## (2) `λ`-preserving policies -/

/-- **The tail**: if `(μ₀πⁿ)(B) ≤ κ` for every `n`, then `P(s_τ ∈ B) ≤ P(τ > N) + Nκ`. -/
theorem sampled_le_tail (hinit : Finit ≠ 0) (hB : MeasurableSet B)
    (hκ : ∀ n, pushIter F.policy n (normalize Finit) B ≤ κ) (N : ℕ) :
    (F.pathLaw Finit Fterm).map sampledState B
      ≤ F.pathLaw Finit Fterm {ω | (N : ℕ∞) < stopTime ω} + N * κ := by
  rw [map_sampledState_apply _ hB]
  have h := measure_sampled_le (F.pathLaw Finit Fterm) (fun n ω => (ω n).1) stopIndex
    (D := fun _ => κ) (fun n => (F.pathLaw_state Fterm hinit hB n).trans_le (hκ n)) N
  have e : {ω : ℕ → S × Bool | (N : ℕ∞) < stopTime ω} = {ω | (N : ℕ∞) ≤ stopIndex ω} := by
    ext ω; exact ENat.lt_add_one_iff' (ENat.coe_ne_top N)
  rw [e]; simpa using h

/-- **The lower bound, from a uniform bound on the visits**: `(μ₀πⁿ)(B) ≤ κ` for every `n` gives
`𝔼τ ≥ q²/(2κ) + q/2`, `q = P(s_τ ∈ B)`. -/
theorem lintegral_stopTime_ge_of_visits (hinit : Finit ≠ 0) (hB : MeasurableSet B)
    (hκ : ∀ n, pushIter F.policy n (normalize Finit) B ≤ κ) :
    (F.pathLaw Finit Fterm).map sampledState B ^ 2 / (2 * κ)
        + (F.pathLaw Finit Fterm).map sampledState B / 2
      ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) := by
  rw [map_sampledState_apply _ hB]
  exact sq_div_le_lintegral (F.pathLaw Finit Fterm) (fun n ω => (ω n).1) measurable_stopIndex
    fun n => (F.pathLaw_state Fterm hinit hB n).trans_le (hκ n)

/-- **The same with a step budget `t`**: the sampler stopped at `min(τ, t)` gives `B` at most
`tκ`, for `t ≥ 1`. -/
theorem truncatedSample_le_of_visits (hinit : Finit ≠ 0) (hB : MeasurableSet B)
    (hκ : ∀ n, pushIter F.policy n (normalize Finit) B ≤ κ) {t : ℕ} (ht : 1 ≤ t) :
    (F.pathLaw Finit Fterm).map (truncatedSample t) B ≤ t * κ := by
  rw [map_truncatedSample_apply _ t hB]
  have h := measure_sampled_le (F.pathLaw Finit Fterm) (fun n ω => (ω n).1)
    (fun ω => min (stopIndex ω) ((t - 1 : ℕ) : ℕ∞)) (D := fun _ => κ)
    (fun n => (F.pathLaw_state Fterm hinit hB n).trans_le (hκ n)) t
  have e : {ω : ℕ → S × Bool | (t : ℕ∞) ≤ min (stopIndex ω) ((t - 1 : ℕ) : ℕ∞)} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, le_min_iff, not_and]
    intro _
    rw [Nat.cast_le]; omega
  rw [e, measure_empty, zero_add] at h
  simpa using h

omit [IsFiniteMeasure Finit] in
/-- `(μ₀πⁿ)(B) ≤ Kλ(B)` for a sub-invariant `λ`. -/
theorem visits_le (hK : normalize Finit ≤ K • lam) (hinv : lam.bind F.policy ≤ lam) (n : ℕ) :
    pushIter F.policy n (normalize Finit) B ≤ K * lam B := by
  have h := pushIter_le_pow_smul F.policy (Λ := 1) hK (by simpa using hinv) n B
  simpa using h

omit [IsFiniteMeasure Finit] in
/-- `(μ₀πⁿ)(B) ≤ K r₁r₂ λ(B)` when some sub-invariant `λ̂` has `λ ≤ r₁λ̂` and `λ̂ ≤ r₂λ`. -/
theorem visits_le_of_dominated (hK : normalize Finit ≤ K • lam) {lamHat : Measure S}
    (hinv : lamHat.bind F.policy ≤ lamHat) {r₁ r₂ : ℝ≥0∞} (h₁ : lam ≤ r₁ • lamHat)
    (h₂ : lamHat ≤ r₂ • lam) (n : ℕ) :
    pushIter F.policy n (normalize Finit) B ≤ K * (r₁ * r₂) * lam B := by
  have hK' : normalize Finit ≤ (K * r₁) • lamHat := by
    refine hK.trans ?_
    rw [← smul_smul]; gcongr
  refine (F.visits_le hK' hinv n).trans ?_
  calc K * r₁ * lamHat B ≤ K * r₁ * (r₂ * lam B) := by gcongr; exact h₂ B
    _ = _ := by ring

/-- **(2) The lower bound for `λ`-preserving policies.** If `λπ ≤ λ` (any `λ`, any kernel; equality
is not needed) and `F_init/F_init(𝒮) ≤ Kλ`, then for every measurable `B` and every stopping
density `F_term`, `𝔼τ ≥ q²/(2Kλ(B)) + q/2`, `q = P(s_τ ∈ B)`. -/
theorem lintegral_stopTime_ge (hinit : Finit ≠ 0) (hK : normalize Finit ≤ K • lam)
    (hinv : lam.bind F.policy ≤ lam) (hB : MeasurableSet B) :
    (F.pathLaw Finit Fterm).map sampledState B ^ 2 / (2 * (K * lam B))
        + (F.pathLaw Finit Fterm).map sampledState B / 2
      ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) :=
  F.lintegral_stopTime_ge_of_visits Fterm hinit hB (F.visits_le hK hinv)

/-! ## (3) Approximate and exact targets -/

/-- **(3) An `ε`-approximate target**: if moreover `TV(s_τ, ν) ≤ ε` for a probability `ν`, the bound
holds with `ν(B) − ε` in place of `q` (`TV = ½‖·‖`; `−` is truncated at `0`). -/
theorem lintegral_stopTime_ge_of_tvDist (hinit : Finit ≠ 0) (hB : MeasurableSet B)
    (hκ : ∀ n, pushIter F.policy n (normalize Finit) B ≤ κ) {ν : Measure S} [IsProbabilityMeasure ν]
    {ε : ℝ≥0∞} (hTV : tvDist ((F.pathLaw Finit Fterm).map sampledState) ν ≤ ε) :
    (ν B - ε) ^ 2 / (2 * κ) + (ν B - ε) / 2
      ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) := by
  haveI := F.isProbabilityMeasure_pathLaw Finit Fterm hinit
  exact (sq_div_add_half_mono (tsub_le_of_tvDist_le measurable_sampledState hTV B) le_rfl).trans
    (F.lintegral_stopTime_ge_of_visits Fterm hinit hB hκ)

/-- **(3) A step budget**: if the sampler stopped at `min(τ, t)`, `t ≥ 1`, is within `ε` of `ν`,
then `ν(B) ≤ ε + tκ`, i.e. `t ≥ (ν(B) − ε)/κ`. -/
theorem le_of_tvDist_truncatedSample (hinit : Finit ≠ 0) (hB : MeasurableSet B)
    (hκ : ∀ n, pushIter F.policy n (normalize Finit) B ≤ κ) {ν : Measure S} [IsProbabilityMeasure ν]
    {ε : ℝ≥0∞} {t : ℕ} (ht : 1 ≤ t)
    (hTV : tvDist ((F.pathLaw Finit Fterm).map (truncatedSample t)) ν ≤ ε) :
    ν B ≤ ε + t * κ := by
  haveI := F.isProbabilityMeasure_pathLaw Finit Fterm hinit
  have h := (tsub_le_of_tvDist_le (measurable_truncatedSample t) hTV B).trans
    (F.truncatedSample_le_of_visits Fterm hinit hB hκ ht)
  rw [add_comm]; exact tsub_le_iff_right.1 h

/-- **(3) An exact target: a lower bound on the mass of the outflow.** Under flow matching, with
`F_term ≠ 0`, `q = F_term(B)/F_term(𝒮)`:
`q²/(2κ) + q/2 ≤ 𝔼τ ≤ F_out(𝒮)/F_init(𝒮) + 1`. -/
theorem outflow_ge_of_isFlowMatching [IsFiniteMeasure Fterm] (hterm : Fterm ≠ 0)
    (hFM : F.IsFlowMatching Finit Fterm) (hB : MeasurableSet B)
    (hκ : ∀ n, pushIter F.policy n (normalize Finit) B ≤ κ) :
    normalize Fterm B ^ 2 / (2 * κ) + normalize Fterm B / 2
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)
        ≤ F.outflow Set.univ / Finit Set.univ + 1 := by
  have hZ := F.finit_univ_ne_zero Finit Fterm hterm hFM
  have hinit : Finit ≠ 0 := fun h => hZ (by rw [h]; rfl)
  obtain ⟨-, h2, -, h4⟩ := sampling_theorem F hterm hFM
  refine ⟨?_, h2⟩
  rw [← h4]
  exact F.lintegral_stopTime_ge_of_visits Fterm hinit hB hκ

/-! ## (5) Any growth `λπ ≤ Λλ` -/

/-- **(5) The series form, any `Λ`**: `λπ ≤ Λλ`, `F_init/F_init(𝒮) ≤ Kλ`, `q = P(s_τ ∈ B)`:
`𝔼τ ≥ ∑_{N<n} (q − Kλ(B)(1 + Λ + ⋯ + Λ^{N−1}))⁺` for every `n`. -/
theorem lintegral_stopTime_ge_series (hinit : Finit ≠ 0) (hK : normalize Finit ≤ K • lam)
    (hΛ : lam.bind F.policy ≤ Λ • lam) (hB : MeasurableSet B) (n : ℕ) :
    ∑ N ∈ Finset.range n, ((F.pathLaw Finit Fterm).map sampledState B
        - K * lam B * ∑ j ∈ Finset.range N, Λ ^ j)
      ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) := by
  rw [map_sampledState_apply _ hB]
  have h := sum_tsub_le_lintegral (F.pathLaw Finit Fterm) (fun n ω => (ω n).1) measurable_stopIndex
    (fun n => (F.pathLaw_visit_le Fterm hinit hK hΛ hB n).2) n
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun N _ => ?_)) h
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **(5) The logarithmic bound**, `Λ ≥ 2`: `𝔼τ ≥ (q/2)(n + 1)` as soon as `2Kλ(B)Λⁿ ≤ q`, and
`𝔼τ ≥ q(n − 1)` as soon as `Kλ(B)Λⁿ ≤ q`. -/
theorem lintegral_stopTime_ge_log (hinit : Finit ≠ 0) (hK : normalize Finit ≤ K • lam)
    (hΛ : lam.bind F.policy ≤ Λ • lam) (hΛ2 : 2 ≤ Λ) (hB : MeasurableSet B) (n : ℕ) :
    (2 * (K * lam B) * Λ ^ n ≤ (F.pathLaw Finit Fterm).map sampledState B →
      (F.pathLaw Finit Fterm).map sampledState B / 2 * (n + 1)
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)) ∧
    (K * lam B * Λ ^ n ≤ (F.pathLaw Finit Fterm).map sampledState B →
      (F.pathLaw Finit Fterm).map sampledState B * n
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)
          + (F.pathLaw Finit Fterm).map sampledState B) := by
  haveI := F.isProbabilityMeasure_pathLaw Finit Fterm hinit
  haveI := Measure.isProbabilityMeasure_map (μ := F.pathLaw Finit Fterm)
    measurable_sampledState.aemeasurable
  exact log_le_of_series (measure_ne_top _ _) hΛ2
    (F.lintegral_stopTime_ge_series Fterm hinit hK hΛ hB) n

end GenerativeFlow

/-! ## (4) The conductance class, and the growth of any weights -/

section Classes

variable {p : ℕ} {F : GenerativeFlow S} {Finit : Measure S} [IsFiniteMeasure Finit]
  (Fterm : Measure S) {lam : Measure S} {K : ℝ≥0∞} {B : Set S} {bar : Fin p → Fin p}
  {Φ : Fin p → S ≃ᵐ S} {c : Fin p → S → ℝ}

/-- **The conductance class visits `B` at most `K (S/s) λ(B)`**, `s ≤ ∑ᵢcᵢ ≤ S`: one factor `S/s`,
since `K` and `λ(B)` are compared with `λ̂ = condMeasure λ c` through the same normalization `∫∑c`. -/
theorem IsEGFPolicy.visits_le_conductance [IsFiniteMeasure lam]
    (hπ : IsEGFPolicy F.policy (fun i => ⇑(Φ i)) (condWeights c)) (hc : IsConductanceFamily bar Φ c)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {s₀ s₁ : ℝ} (hs : 0 < s₀)
    (hlow : ∀ x, s₀ ≤ ∑ i, c i x) (hup : ∀ x, ∑ i, c i x ≤ s₁) (hinit : Finit ≠ 0)
    (hK : normalize Finit ≤ K • lam) (n : ℕ) :
    pushIter F.policy n (normalize Finit) B ≤ K * ENNReal.ofReal (s₁ / s₀) * lam B := by
  haveI : NeZero lam := ⟨by
    rintro rfl
    have h := hK Set.univ
    rw [normalize_univ _ hinit] at h
    simp at h⟩
  have hZ := hc.integral_pos (lam := lam) hs hlow hup
  obtain ⟨b1, b2⟩ := condMeasure_bounds_integral (lam := lam) hc hlow hup
  have h := F.visits_le_of_dominated (B := B) hK
    (by rw [hπ.eq_condKernel hc, invariant_condMeasure hc hΦ])
    (le_ofReal_inv_smul (div_pos hs hZ) b1) b2 n
  refine h.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (inv_pos.2 (div_pos hs hZ)).le]
  congr 3
  field_simp

/-- **(4) The lower bound for the conductance class** `αᵢ = cᵢ/∑c`, `c` edge-symmetric with
`0 < a ≤ cᵢ ≤ A`, moves `λ`-preserving and closed under inversion, `λ` finite:
`𝔼τ ≥ (a/A) q²/(2Kλ(B)) + q/2`, `q = P(s_τ ∈ B)`. -/
theorem IsEGFPolicy.lintegral_stopTime_ge_conductance [IsFiniteMeasure lam]
    (hπ : IsEGFPolicy F.policy (fun i => ⇑(Φ i)) (condWeights c)) (hc : IsConductanceFamily bar Φ c)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {a A : ℝ} (ha : 0 < a) (hac : ∀ i x, a ≤ c i x)
    (hcA : ∀ i x, c i x ≤ A) (hinit : Finit ≠ 0) (hK : normalize Finit ≤ K • lam)
    (hB : MeasurableSet B) :
    (∀ n, pushIter F.policy n (normalize Finit) B ≤ K * ENNReal.ofReal (A / a) * lam B) ∧
    (F.pathLaw Finit Fterm).map sampledState B ^ 2 / (2 * (K * ENNReal.ofReal (A / a) * lam B))
        + (F.pathLaw Finit Fterm).map sampledState B / 2
      ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) := by
  obtain ⟨x₀⟩ : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hinit (Measure.eq_zero_of_isEmpty _)
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (hc.pos x₀)
  have hv : ∀ n, pushIter F.policy n (normalize Finit) B ≤ K * ENNReal.ofReal (A / a) * lam B := by
    intro n
    have h := hπ.visits_le_conductance (B := B) hc hΦ (mul_pos hp ha) (s₁ := p * A)
      (fun y => by
        simpa using Finset.card_nsmul_le_sum Finset.univ (fun i => c i y) a fun i _ => hac i y)
      (fun y => by
        simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => c i y) A fun i _ => hcA i y) hinit hK n
    rwa [mul_div_mul_left _ _ hp.ne'] at h
  exact ⟨hv, F.lintegral_stopTime_ge_of_visits Fterm hinit hB hv⟩

/-- **The growth of any weights**: for `λ`-preserving moves, `λπ = S_α λ`,
`S_α = ∑ᵢ αᵢ∘Φᵢ⁻¹ ≤ p`; so `S_α ≤ Λ` a.e. gives `λπ ≤ Λλ`. -/
theorem IsEGFPolicy.bind_le_of_weightPushSum_le {π : Kernel S S} {α : Fin p → S → ℝ}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {L : ℝ}
    (hL : ∀ᵐ x ∂lam, weightPushSum Φ α x ≤ L) : lam.bind π ≤ ENNReal.ofReal L • lam := by
  rw [hπ.bind_eq_withDensity_weightPushSum hΦ, ← withDensity_const]
  refine withDensity_mono ?_
  filter_upwards [hL] with x hx
  exact ENNReal.ofReal_le_ofReal hx

/-- **(5) Any weights on `p ≥ 2` `λ`-preserving moves** (measurable maps): with `κ = Kλ(B)`,
`q = P(s_τ ∈ B)`: the series bound with `Λ = p`, and `𝔼τ ≥ (q/2)(⌊log_p(q/(2κ))⌋ + 1)` when
`q ≥ 2κ > 0`. -/
theorem IsEGFPolicy.lintegral_stopTime_ge_logb {Ψ : Fin p → S → S} {α : Fin p → S → ℝ}
    (hπ : IsEGFPolicy F.policy Ψ α) (hΨ : ∀ i, MeasurePreserving (Ψ i) lam lam) (hp : 2 ≤ p)
    (hinit : Finit ≠ 0) (hK : normalize Finit ≤ K • lam) (hB : MeasurableSet B) {q κ : ℝ}
    (hκ0 : 0 < κ) (hκ : K * lam B = ENNReal.ofReal κ)
    (hq : ENNReal.ofReal q ≤ (F.pathLaw Finit Fterm).map sampledState B) (hqκ : 2 * κ ≤ q) :
    ENNReal.ofReal (q / 2 * (⌊Real.logb p (q / (2 * κ))⌋₊ + 1))
      ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) := by
  have hq0 : 0 < q := by linarith
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  set n := ⌊Real.logb p (q / (2 * κ))⌋₊ with hn
  have hpow : (p : ℝ) ^ n ≤ q / (2 * κ) :=
    pow_floor_logb_le hp1 ((one_le_div (by positivity)).2 hqκ)
  have h1 : 2 * (K * lam B) * (p : ℝ≥0∞) ^ n ≤ (F.pathLaw Finit Fterm).map sampledState B := by
    refine le_trans ?_ hq
    rw [hκ, ← ENNReal.ofReal_natCast p, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity)] at hpow
    linarith
  refine le_trans ?_ ((F.lintegral_stopTime_ge_log Fterm hinit hK (hπ.bind_le_smul hΨ)
    (by exact_mod_cast hp) hB n).1 h1)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) one_pos.le, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  gcongr

end Classes

/-! ## The factor `M` is unavoidable -/

/-- **The factor `M = 1/λ(B)` is unavoidable for `λ`-preserving and conductance policies, and
`log M` for the others; one target for all.** For every `B` with
`0 < λ(B) < ∞` the probability `ν = λ(· | B) ≤ λ(B)⁻¹ λ` is such that **every** flow `F`, every
finite `F_init ≠ 0` with `F_init/F_init(𝒮) ≤ Kλ`, every stopping density `F_term` and every `ε`
with `TV(s_τ, ν) ≤ ε` satisfy, with `M = λ(B)⁻¹`:
* `λπ ≤ λ`: `𝔼τ ≥ (1 − ε)² M/(2K) + (1 − ε)/2`;
* conductance weights, `λ` finite, moves `λ`-preserving and closed under inversion, `c`
  edge-symmetric, `0 < a ≤ cᵢ ≤ A`: `𝔼τ ≥ (a/A)(1 − ε)² M/(2K) + (1 − ε)/2`;
* `λπ ≤ Λλ`, `Λ ≥ 2`: `𝔼τ ≥ ((1 − ε)/2)(n + 1)` for every `n` with `Λⁿ ≤ (1 − ε)M/(2K)`. -/
theorem factor_M_unavoidable {lam : Measure S} {B : Set S} (hB : MeasurableSet B) (h0 : lam B ≠ 0)
    (ht : lam B ≠ ∞) :
    IsProbabilityMeasure (lam[|B]) ∧ lam[|B] ≤ (lam B)⁻¹ • lam ∧ lam[|B] B = 1 ∧
      ∀ (F : GenerativeFlow S) (Finit Fterm : Measure S) [IsFiniteMeasure Finit] (K ε : ℝ≥0∞),
        Finit ≠ 0 → normalize Finit ≤ K • lam →
        tvDist ((F.pathLaw Finit Fterm).map sampledState) (lam[|B]) ≤ ε →
        (lam.bind F.policy ≤ lam →
          (1 - ε) ^ 2 / (2 * (K * lam B)) + (1 - ε) / 2
            ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)) ∧
        (∀ (p : ℕ) (bar : Fin p → Fin p) (Φ : Fin p → S ≃ᵐ S) (c : Fin p → S → ℝ) (a A : ℝ),
          IsFiniteMeasure lam → IsConductanceFamily bar Φ c →
          (∀ i, MeasurePreserving (Φ i) lam lam) → 0 < a → (∀ i x, a ≤ c i x) →
          (∀ i x, c i x ≤ A) → IsEGFPolicy F.policy (fun i => ⇑(Φ i)) (condWeights c) →
          (1 - ε) ^ 2 / (2 * (K * ENNReal.ofReal (A / a) * lam B)) + (1 - ε) / 2
            ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)) ∧
        ∀ Λ : ℝ≥0∞, 2 ≤ Λ → lam.bind F.policy ≤ Λ • lam →
          ∀ n : ℕ, 2 * (K * lam B) * Λ ^ n ≤ 1 - ε →
            (1 - ε) / 2 * (n + 1) ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) := by
  haveI hP : IsProbabilityMeasure (lam[|B]) := cond_isProbabilityMeasure_of_finite h0 ht
  have hν1 : lam[|B] B = 1 := cond_apply_self h0 ht
  refine ⟨hP, ?_, hν1, ?_⟩
  · rw [ProbabilityTheory.cond]
    gcongr
    exact Measure.restrict_le_self
  intro F Finit Fterm _ K ε hinit hK hTV
  haveI := F.isProbabilityMeasure_pathLaw Finit Fterm hinit
  refine ⟨fun hinv => ?_, fun p bar Φ c a A _ hc hΦ ha hac hcA hπ => ?_, fun Λ hΛ2 hΛ n hn => ?_⟩
  · have h := F.lintegral_stopTime_ge_of_tvDist Fterm hinit hB (F.visits_le hK hinv) hTV
    rwa [hν1] at h
  · have h := F.lintegral_stopTime_ge_of_tvDist Fterm hinit hB
      (hπ.lintegral_stopTime_ge_conductance Fterm hc hΦ ha hac hcA hinit hK hB).1 hTV
    rwa [hν1] at h
  · have hq := tsub_le_of_tvDist_le (P := F.pathLaw Finit Fterm) measurable_sampledState hTV B
    rw [hν1] at hq
    refine le_trans ?_ ((F.lintegral_stopTime_ge_log Fterm hinit hK hΛ hΛ2 hB n).1 (hn.trans hq))
    gcongr

/-! ## Finite instances: the three bounds against exact lengths -/

/-- Flow matching on a countable space is checked on points. -/
theorem isFlowMatching_of_singleton [Countable S] [MeasurableSingletonClass S]
    {F : GenerativeFlow S} {Finit Fterm : Measure S}
    (h : ∀ x, Finit {x} + (F.outflow.bind F.policy) {x} = Fterm {x} + F.outflow {x}) :
    F.IsFlowMatching Finit Fterm := by
  change Finit + F.outflow.bind F.policy = Fterm + F.outflow
  refine Measure.ext_of_singleton fun x => ?_
  simpa only [Measure.add_apply] using h x

/-! ### The rotation of `ZMod (n + 1)`: equality in (2) -/

namespace LowerBoundRotation

/-- The uniform probability on `ZMod (n + 1)`. -/
def lam (n : ℕ) : Measure (ZMod (n + 1)) := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.count

theorem lam_singleton (n : ℕ) (x : ZMod (n + 1)) : lam n {x} = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [lam]

instance (n : ℕ) : IsProbabilityMeasure (lam n) := by
  refine ⟨?_⟩
  rw [lam, Measure.smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_fintype_card,
    ZMod.card]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- The policy `π(x) = δ_{x+1}`, the outflow `F_out{x} = x/(n + 1)`, `x ∈ {0, …, n}`. -/
def flow (n : ℕ) : GenerativeFlow (ZMod (n + 1)) where
  policy := Kernel.deterministic (fun x => x + 1) (measurable_of_countable _)
  outflow := (lam n).withDensity fun x => (x.val : ℝ≥0∞)
  isMarkovKernel_policy := inferInstance
  isFiniteMeasure_outflow := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top
      (b := ∫⁻ _, ((n + 1 : ℕ) : ℝ≥0∞) ∂(lam n)) (by simp) (lintegral_mono fun x => ?_))
    exact Nat.cast_le.2 (ZMod.val_lt x).le

theorem outflow_singleton (n : ℕ) (x : ZMod (n + 1)) :
    (flow n).outflow {x} = x.val * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  change (lam n).withDensity _ {x} = _
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton, lam_singleton]

theorem bind_singleton (n : ℕ) (μ : Measure (ZMod (n + 1))) (x : ZMod (n + 1)) :
    (μ.bind (flow n).policy) {x + 1} = μ {x} := by
  change (μ.bind (Kernel.deterministic (fun x : ZMod (n + 1) => x + 1)
    (measurable_of_countable _))) _ = _
  rw [Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _)]
  simp_rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton (x + 1))]
  rw [← lintegral_indicator_one (measurableSet_singleton x)]
  refine lintegral_congr fun y => ?_
  by_cases h : y = x <;> simp [h, Set.indicator]

theorem bind_lam (n : ℕ) : (lam n).bind (flow n).policy = lam n := by
  refine Measure.ext_of_singleton fun x => ?_
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by simp⟩
  rw [bind_singleton, lam_singleton, lam_singleton]

/-- It is flow matching from the uniform `λ` to `δ₀`. -/
theorem isFlowMatching (n : ℕ) : (flow n).IsFlowMatching (lam n) (Measure.dirac 0) := by
  refine isFlowMatching_of_singleton fun x => ?_
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by simp⟩
  rw [bind_singleton, lam_singleton, outflow_singleton, outflow_singleton,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hm : ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp) (by simp)
  have hy := ZMod.val_lt y
  rcases Nat.lt_succ_iff_lt_or_eq.1 hy with h | h
  · have hv : (y + 1).val = y.val + 1 := Fin.val_add_one_of_lt' (i := y) (Nat.succ_lt_succ h)
    have h0 : (0 : ZMod (n + 1)) ∉ ({y + 1} : Set (ZMod (n + 1))) := by
      intro h'
      have h' : (0 : ZMod (n + 1)) = y + 1 := h'
      rw [← h', ZMod.val_zero] at hv; omega
    rw [Set.indicator_of_notMem h0, zero_add, hv]
    push_cast; ring
  · have hv : y + 1 = 0 := by
      have h1 : ((y.val + 1 : ℕ) : ZMod (n + 1)) = 0 := by rw [h]; exact ZMod.natCast_self _
      rwa [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at h1
    rw [hv, Set.indicator_of_mem (Set.mem_singleton _), ZMod.val_zero, h]
    refine Eq.trans ?_ (hm.trans ?_)
    · push_cast; ring
    · simp

theorem outflow_univ (n : ℕ) : (flow n).outflow Set.univ = ENNReal.ofReal (n / 2) := by
  have h1 : (flow n).outflow Set.univ = ∑ x : ZMod (n + 1), (flow n).outflow {x} := by
    rw [sum_measure_singleton]; simp
  simp_rw [h1, outflow_singleton]
  rw [← Finset.sum_mul]
  have h2 : ∑ x : ZMod (n + 1), (x.val : ℝ≥0∞) = ENNReal.ofReal (n * (n + 1) / 2) := by
    have h3 : ∑ x : ZMod (n + 1), (x.val : ℝ) = n * (n + 1) / 2 := by
      have h4 : ∑ x : ZMod (n + 1), (x.val : ℝ) = ∑ i ∈ Finset.range (n + 1), (i : ℝ) :=
        Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (n + 1)
      rw [h4, sum_range_cast]
    rw [← h3, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_natCast _).symm
  rw [h2, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; push_cast; field_simp

/-- **(2) is an equality for the rotation**: from the uniform `λ` on `M = n + 1` points to
`F_term = δ₀`, `K = 1`, `B = {0}`, `λ(B) = 1/M`, `q = 1`, the `λ`-preserving move `x ↦ x + 1` has
`𝔼τ = (M + 1)/2 = q²/(2Kλ(B)) + q/2`, for every `M ≥ 1`. -/
theorem lintegral_stopTime_eq (n : ℕ) :
    (lam n).bind (flow n).policy = lam n ∧
    ((flow n).pathLaw (lam n) (Measure.dirac 0)).map sampledState = Measure.dirac 0 ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂((flow n).pathLaw (lam n) (Measure.dirac 0))
      = 1 ^ 2 / (2 * (1 * lam n {0})) + 1 / 2 ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂((flow n).pathLaw (lam n) (Measure.dirac 0))
      = ENNReal.ofReal (((n + 1 : ℕ) + 1) / 2) := by
  have hterm : (Measure.dirac (0 : ZMod (n + 1))) ≠ 0 := Measure.dirac_ne_zero
  have hK : normalize (lam n) ≤ (1 : ℝ≥0∞) • lam n := by rw [normalize_eq_self, one_smul]
  obtain ⟨h1, h2⟩ := (flow n).outflow_ge_of_isFlowMatching _ hterm (isFlowMatching n)
    (measurableSet_singleton 0) ((flow n).visits_le hK (bind_lam n).le)
  have hq : normalize (Measure.dirac (0 : ZMod (n + 1))) {0} = 1 := by
    rw [normalize_eq_self]; simp
  rw [hq] at h1
  rw [outflow_univ, measure_univ, div_one] at h2
  have e1 : (1 : ℝ≥0∞) ^ 2 / (2 * (1 * lam n {0})) + 1 / 2
      = ENNReal.ofReal (((n + 1 : ℕ) + 1) / 2) := by
    have h := ofReal_sq_div_add_half (q := 1) (κ := ((n + 1 : ℕ) : ℝ)⁻¹) one_pos.le (by positivity)
    rw [ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast] at h
    rw [one_mul, lam_singleton, h]
    congr 1; field_simp
  have e2 : ENNReal.ofReal (n / 2) + 1 = ENNReal.ofReal (((n + 1 : ℕ) + 1) / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) one_pos.le]
    congr 1; push_cast; ring
  rw [e2] at h2
  refine ⟨bind_lam n, ?_, le_antisymm (h2.trans e1.ge) h1, le_antisymm h2 (e1 ▸ h1)⟩
  rw [(sampling_theorem (flow n) hterm (isFlowMatching n)).2.2.2, normalize_eq_self]

end LowerBoundRotation

/-! ### Steering on `ZMod 3`: (5) is attained, and (2) fails without `λπ ≤ λ` -/

namespace LowerBoundSteer

/-- The probability of the move `x ↦ x + 1`: `t` at `1`, `1 − t` at `2`, `1/2` at `0`: from `1` and
`2` the chain goes to `0` with probability `1 − t`. -/
def up (t : ℝ) : ZMod 3 → ℝ := fun x => if x = 1 then t else if x = 2 then 1 - t else 1 / 2

/-- The density `3F_out{x} = 1/(1 − t)` at `1`, `2`, and `0` at `0`. -/
def dens (t : ℝ) : ZMod 3 → ℝ := fun x => if x = 0 then 0 else 1 / (1 - t)

theorem up_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ZMod 3) : 0 ≤ up t x ∧ up t x ≤ 1 := by
  unfold up; split_ifs <;> constructor <;> linarith

theorem dens_nonneg {t : ℝ} (ht1 : t < 1) (x : ZMod 3) : 0 ≤ dens t x := by
  have : 0 < 1 - t := by linarith
  unfold dens; split_ifs <;> positivity

theorem weights_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : Fin 2) (x : ZMod 3) :
    0 ≤ AlphaCycle3.weights (up t) i x := by
  have := up_mem ht0 ht1 x
  fin_cases i
  · exact this.1
  · exact sub_nonneg.2 this.2

/-- The flow: moves `x ± 1`, weights `up t`, outflow `dens t · λ`, `λ` uniform on `ZMod 3`. -/
def flow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : GenerativeFlow (ZMod 3) where
  policy := egfKernel (fun i => ⇑(AlphaCycle3.moves i)) (AlphaCycle3.weights (up t))
    (fun i => (AlphaCycle3.moves i).measurable) fun _ => measurable_of_countable _
  outflow := Cycle3.lam.withDensity fun x => ENNReal.ofReal (dens t x)
  isMarkovKernel_policy := (isEGFPolicy_egfKernel (fun i => ⇑(AlphaCycle3.moves i)) _
    (fun i => (AlphaCycle3.moves i).measurable) (fun _ => measurable_of_countable _)
    (weights_nonneg ht0 ht1) (AlphaCycle3.weights_sum _)).isMarkovKernel
  isFiniteMeasure_outflow :=
    isFiniteMeasure_withDensity_ofReal (Integrable.of_finite (μ := Cycle3.lam)).2

theorem isEGFPolicy {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsEGFPolicy (flow ht0 ht1).policy (fun i => ⇑(AlphaCycle3.moves i))
      (AlphaCycle3.weights (up t)) :=
  isEGFPolicy_egfKernel (fun i => ⇑(AlphaCycle3.moves i)) _
    (fun i => (AlphaCycle3.moves i).measurable) (fun _ => measurable_of_countable _)
    (weights_nonneg ht0 ht1) (AlphaCycle3.weights_sum _)

theorem lam_singleton (x : ZMod 3) : Cycle3.lam {x} = ENNReal.ofReal (1 / 3) := by
  rw [Cycle3.lam_singleton, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

theorem withDensity_singleton (g : ZMod 3 → ℝ≥0∞) (x : ZMod 3) :
    Cycle3.lam.withDensity g {x} = g x * ENNReal.ofReal (1 / 3) := by
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton, lam_singleton]

/-- It is flow matching from the uniform `λ` to `δ₀`. -/
theorem isFlowMatching {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (flow ht0 ht1.le).IsFlowMatching Cycle3.lam (Measure.dirac 0) := by
  have h1t : (1 - t) ≠ 0 := by linarith
  refine isFlowMatching_of_singleton fun x => ?_
  have hb := (isEGFPolicy ht0 ht1.le).bind_withDensity_of_measurePreserving
    AlphaCycle3.measurePreserving_moves (g := fun x => ENNReal.ofReal (dens t x))
    (measurable_of_countable _).aemeasurable
  change Cycle3.lam {x} + ((Cycle3.lam.withDensity fun x => ENNReal.ofReal (dens t x)).bind
    (flow ht0 ht1.le).policy) {x} = _ + (Cycle3.lam.withDensity fun x => ENNReal.ofReal (dens t x)) {x}
  rw [hb, withDensity_singleton, withDensity_singleton, lam_singleton, Fin.sum_univ_two,
    AlphaCycle3.moves_zero_symm, AlphaCycle3.moves_one_symm]
  change _ + (ENNReal.ofReal (up t (x - 1)) * _ + ENNReal.ofReal (1 - up t (x + 1)) * _) * _ = _
  have u := up_mem ht0 ht1.le
  have dn := dens_nonneg ht1
  rw [← ENNReal.ofReal_mul (u _).1, ← ENNReal.ofReal_mul (sub_nonneg.2 (u _).2),
    ← ENNReal.ofReal_add (mul_nonneg (u _).1 (dn _)) (mul_nonneg (sub_nonneg.2 (u _).2) (dn _)),
    ← ENNReal.ofReal_mul (add_nonneg (mul_nonneg (u _).1 (dn _))
      (mul_nonneg (sub_nonneg.2 (u _).2) (dn _))), ← ENNReal.ofReal_mul (dn _),
    ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (add_nonneg (mul_nonneg (u _).1 (dn _))
      (mul_nonneg (sub_nonneg.2 (u _).2) (dn _))) (by norm_num)),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rcases AlphaCycle3.zmod3_cases x with rfl | rfl | rfl
  · rw [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add one_pos.le (mul_nonneg (dn _) (by norm_num))]
    congr 1
    simp (config := {decide := true}) [up, dens]
    field_simp; norm_num
  · rw [Set.indicator_of_notMem (by decide), zero_add]
    congr 1
    simp (config := {decide := true}) [up, dens]
    field_simp; ring
  · rw [Set.indicator_of_notMem (by decide), zero_add]
    congr 1
    simp (config := {decide := true}) [up, dens]
    field_simp; ring

theorem outflow_univ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (flow ht0 ht1.le).outflow Set.univ = ENNReal.ofReal (2 / (3 * (1 - t))) := by
  have h1t : 0 < 1 - t := by linarith
  have h1 : (flow ht0 ht1.le).outflow Set.univ = ∑ x : ZMod 3, (flow ht0 ht1.le).outflow {x} := by
    rw [sum_measure_singleton]; simp
  have h2 : ∀ x, (flow ht0 ht1.le).outflow {x} = ENNReal.ofReal (dens t x * (1 / 3)) := fun x => by
    rw [ENNReal.ofReal_mul (dens_nonneg ht1 x)]; exact withDensity_singleton _ x
  simp_rw [h1, h2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (dens_nonneg ht1 x) (by norm_num),
    AlphaCycle3.sum_zmod3]
  congr 1
  simp (config := {decide := true}) [dens]
  field_simp; norm_num

/-- `s_τ = 0` and `𝔼τ ≤ 1 + 2/(3(1 − t))`. -/
theorem length_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ((flow ht0 ht1.le).pathLaw Cycle3.lam (Measure.dirac 0)).map sampledState = Measure.dirac 0 ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂((flow ht0 ht1.le).pathLaw Cycle3.lam (Measure.dirac 0))
      ≤ ENNReal.ofReal (1 + 2 / (3 * (1 - t))) := by
  have h1t : 0 < 1 - t := by linarith
  obtain ⟨-, h2, -, h4⟩ := sampling_theorem (flow ht0 ht1.le) Measure.dirac_ne_zero
    (isFlowMatching ht0 ht1)
  rw [normalize_eq_self] at h4
  refine ⟨h4, h2.trans (le_of_eq ?_)⟩
  rw [outflow_univ ht0 ht1, measure_univ, div_one, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) one_pos.le, add_comm]

/-- The value of the bound (2) at `K = 1`, `B = {0}`, `q = 1`: it is `2`. -/
theorem preserving_bound_eq_two :
    (1 : ℝ≥0∞) ^ 2 / (2 * (1 * Cycle3.lam {(0 : ZMod 3)})) + 1 / 2 = 2 := by
  have h := ofReal_sq_div_add_half (q := 1) (κ := 1 / 3) one_pos.le (by norm_num)
  rw [ENNReal.ofReal_one] at h
  rw [one_mul, lam_singleton, h]; norm_num

/-- **(5) is an equality and (2) fails for the weights that steer** (`t = 0`: from `1` and `2`,
straight to `0`): two `λ`-preserving moves on `ZMod 3`, `F_init = λ`, `F_term = δ₀`, `K = 1`,
`B = {0}`, `λ(B) = 1/3`, `q = 1`. `𝔼τ = 5/3` is the series of (5) with `Λ = p = 2`, two terms;
and it is less than `2`, the bound (2) of the `λ`-preserving policies. -/
theorem steer :
    IsEGFPolicy (flow le_rfl zero_le_one).policy (fun i => ⇑(AlphaCycle3.moves i))
      (AlphaCycle3.weights (up 0)) ∧
    (∀ i, MeasurePreserving (AlphaCycle3.moves i) Cycle3.lam Cycle3.lam) ∧
    ((flow le_rfl zero_le_one).pathLaw Cycle3.lam (Measure.dirac 0)).map sampledState
      = Measure.dirac 0 ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂((flow le_rfl zero_le_one).pathLaw Cycle3.lam (Measure.dirac 0))
      = ∑ N ∈ Finset.range 2, (1 - 1 * Cycle3.lam {0} * ∑ j ∈ Finset.range N, (2 : ℝ≥0∞) ^ j) ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂((flow le_rfl zero_le_one).pathLaw Cycle3.lam (Measure.dirac 0))
      = ENNReal.ofReal (5 / 3) ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂((flow le_rfl zero_le_one).pathLaw Cycle3.lam (Measure.dirac 0))
      < 1 ^ 2 / (2 * (1 * Cycle3.lam {0})) + 1 / 2 := by
  have hπ := isEGFPolicy le_rfl zero_le_one
  have hm := AlphaCycle3.measurePreserving_moves
  obtain ⟨h1, h2⟩ := length_le le_rfl one_pos
  have hK : normalize Cycle3.lam ≤ (1 : ℝ≥0∞) • Cycle3.lam := by rw [normalize_eq_self, one_smul]
  have h3 := (flow le_rfl zero_le_one).lintegral_stopTime_ge_series (Measure.dirac 0)
    (IsProbabilityMeasure.ne_zero Cycle3.lam) hK (by simpa using hπ.bind_le_smul hm)
    (measurableSet_singleton 0) 2
  have hq : (Measure.dirac (0 : ZMod 3)) {0} = 1 := by simp
  rw [h1, hq] at h3
  have e : ∑ N ∈ Finset.range 2,
      (1 - 1 * Cycle3.lam {(0 : ZMod 3)} * ∑ j ∈ Finset.range N, (2 : ℝ≥0∞) ^ j)
      = ENNReal.ofReal (5 / 3) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, lam_singleton]
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, tsub_zero, Finset.sum_range_one,
      pow_zero, mul_one, one_mul]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have e2 : ENNReal.ofReal (1 + 2 / (3 * (1 - 0))) = ENNReal.ofReal (5 / 3) := by norm_num
  rw [e2] at h2
  have h5 := le_antisymm h2 (e ▸ h3)
  refine ⟨hπ, hm, h1, h5.trans e.symm, h5, ?_⟩
  rw [h5, preserving_bound_eq_two, ← ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- The conductance of the edge `{x, x + 1}` of the triangle: `1` on `{1, 2}`, `4` on the two edges
at `0`. -/
def edge : ZMod 3 → ℝ := fun x => if x = 1 then 1 else 4

/-- `c₀(x) = edge x`, `c₁(x) = edge (x − 1)`. -/
def cond : Fin 2 → ZMod 3 → ℝ := ![edge, fun x => edge (x - 1)]

theorem edge_mem (x : ZMod 3) : 1 ≤ edge x ∧ edge x ≤ 4 := by
  unfold edge; split_ifs <;> norm_num

theorem cond_mem (i : Fin 2) (x : ZMod 3) : 1 ≤ cond i x ∧ cond i x ≤ 4 := by
  fin_cases i
  · exact edge_mem x
  · exact edge_mem (x - 1)

theorem isConductanceFamily :
    IsConductanceFamily ConductanceZMod3.bar AlphaCycle3.moves cond := by
  refine .of_le ConductanceZMod3.bar_involutive ConductanceZMod3.moves_bar
    (fun _ => measurable_of_countable _) one_pos (fun i x => (cond_mem i x).1) fun i x => ?_
  fin_cases i
  · change edge (AlphaCycle3.moves 0 x - 1) = edge x
    rw [AlphaCycle3.moves_zero_apply, add_sub_cancel_right]
  · change edge (AlphaCycle3.moves 1 x) = edge (x - 1)
    rw [AlphaCycle3.moves_one_apply]

theorem condWeights_eq : condWeights cond = AlphaCycle3.weights (up (1 / 5)) := by
  have h : ∀ x, condWeights cond 0 x = up (1 / 5) x := fun x => by
    rw [condWeights, Fin.sum_univ_two]
    change edge x / (edge x + edge (x - 1)) = _
    rcases AlphaCycle3.zmod3_cases x with rfl | rfl | rfl <;>
      simp (config := {decide := true}) [edge, up] <;> norm_num
  funext i x
  fin_cases i
  · exact h x
  · change condWeights cond 1 x = 1 - up (1 / 5) x
    have hs := isConductanceFamily.sum_condWeights x
    rw [Fin.sum_univ_two, h] at hs
    linarith

/-- **The factor of (4) cannot be dropped**: the conductances `4, 1, 4` on the triangle, all in
`[1, 4]`, `F_init = λ`, `F_term = δ₀`, `K = 1`, `B = {0}`, `q = 1`, have
`7/8 = (1/4) · q²/(2Kλ(B)) + q/2 ≤ 𝔼τ ≤ 11/6 < 2 = q²/(2Kλ(B)) + q/2`. -/
theorem conductance :
    IsConductanceFamily ConductanceZMod3.bar AlphaCycle3.moves cond ∧
    (∀ i x, 1 ≤ cond i x ∧ cond i x ≤ 4) ∧
    IsEGFPolicy (flow (t := 1 / 5) (by norm_num) (by norm_num)).policy
      (fun i => ⇑(AlphaCycle3.moves i)) (condWeights cond) ∧
    ((flow (t := 1 / 5) (by norm_num) (by norm_num)).pathLaw Cycle3.lam (Measure.dirac 0)).map
      sampledState = Measure.dirac 0 ∧
    ENNReal.ofReal (7 / 8) ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞)
      ∂((flow (t := 1 / 5) (by norm_num) (by norm_num)).pathLaw Cycle3.lam (Measure.dirac 0)) ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞)
        ∂((flow (t := 1 / 5) (by norm_num) (by norm_num)).pathLaw Cycle3.lam (Measure.dirac 0))
      ≤ ENNReal.ofReal (11 / 6) ∧
    ENNReal.ofReal (11 / 6) < 1 ^ 2 / (2 * (1 * Cycle3.lam {(0 : ZMod 3)})) + 1 / 2 := by
  have hπ := isEGFPolicy (t := 1 / 5) (by norm_num) (by norm_num)
  rw [← condWeights_eq] at hπ
  obtain ⟨h1, h2⟩ := length_le (t := 1 / 5) (by norm_num) (by norm_num)
  have hK : normalize Cycle3.lam ≤ (1 : ℝ≥0∞) • Cycle3.lam := by rw [normalize_eq_self, one_smul]
  have h3 := (hπ.lintegral_stopTime_ge_conductance (Measure.dirac 0) isConductanceFamily
    AlphaCycle3.measurePreserving_moves one_pos (fun i x => (cond_mem i x).1)
    (fun i x => (cond_mem i x).2) (IsProbabilityMeasure.ne_zero Cycle3.lam) hK
    (measurableSet_singleton 0)).2
  have hq : (Measure.dirac (0 : ZMod 3)) {0} = 1 := by simp
  rw [h1, hq, lam_singleton, one_mul, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
    ofReal_sq_div_add_half one_pos.le (by norm_num)] at h3
  refine ⟨isConductanceFamily, cond_mem, hπ, h1, le_trans (le_of_eq (by norm_num)) h3,
    h2.trans (le_of_eq (by norm_num)), ?_⟩
  rw [preserving_bound_eq_two, ← ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

end LowerBoundSteer

/-! ## The torus: the target `λ(· | band)`, both sides -/

section Torus

variable {d : ℕ} [NeZero d]

/-- **The band** `{x ∈ 𝕋^d : |x₀| ≤ 1/(2M)}`, of measure `1/M` for `M ≥ 1`. -/
def torusBand (d : ℕ) [NeZero d] (M : ℝ≥0) : Set (UnitAddTorus (Fin d)) :=
  (fun x => x 0) ⁻¹' Metric.closedBall (0 : UnitAddCircle) (1 / (2 * M))

/-- **The hard target** `ν_M = λ(· | band) = M 1_band λ`. -/
def torusTarget (d : ℕ) [NeZero d] (M : ℝ≥0) : Measure (UnitAddTorus (Fin d)) :=
  volume[|torusBand d M]

theorem measurableSet_torusBand (M : ℝ≥0) : MeasurableSet (torusBand d M) :=
  (measurable_pi_apply 0) Metric.isClosed_closedBall.measurableSet

theorem volume_torusBand {M : ℝ≥0} (hM : 1 ≤ M) :
    (volume : Measure (UnitAddTorus (Fin d))) (torusBand d M) = ENNReal.ofReal (1 / M) := by
  have hmp : MeasurePreserving (fun x : UnitAddTorus (Fin d) => x 0) volume volume :=
    measurePreserving_eval (fun _ : Fin d => (volume : Measure UnitAddCircle)) 0
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [torusBand, hmp.measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
    AddCircle.volume_closedBall]
  congr 1
  rw [show 2 * (1 / (2 * (M : ℝ))) = 1 / M by field_simp]
  exact min_eq_right ((div_le_one (by linarith)).2 hM')

/-- `ν_M` is a probability, `ν_M ≤ Mλ`, `ν_M(band) = 1`. -/
theorem torusTarget_spec {M : ℝ≥0} (hM : 1 ≤ M) :
    IsProbabilityMeasure (torusTarget d M) ∧ torusTarget d M ≤ (M : ℝ≥0∞) • volume ∧
      torusTarget d M (torusBand d M) = 1 := by
  have hM' : (0 : ℝ) < M := lt_of_lt_of_le one_pos (by exact_mod_cast hM)
  have h0 : (volume : Measure (UnitAddTorus (Fin d))) (torusBand d M) ≠ 0 := by
    rw [volume_torusBand hM]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨h1, h2, h3, -⟩ := factor_M_unavoidable (measurableSet_torusBand M) h0 (measure_ne_top _ _)
  refine ⟨h1, h2.trans (le_of_eq ?_), h3⟩
  rw [volume_torusBand hM, one_div, ENNReal.ofReal_inv_of_pos hM', inv_inv,
    ENNReal.ofReal_coe_nnreal]

/-- **The factor `M` is unavoidable on `𝕋^d` for `λ`-preserving and edge-symmetric policies, in
numbers; any weights: `log M`.** For every real `M ≥ 1`, the one target
`ν_M ≤ Mλ`; every flow `F` on `𝕋^d`, run from `F_init = λ` with any stopping density, and every
`ε ∈ [0, 1]` with `TV(s_τ, ν_M) ≤ ε`:
* `λπ ≤ λ`: `𝔼τ ≥ (1 − ε)² M/2 + (1 − ε)/2`;
* edge-symmetric softmax logits in `[−B, B]` on any paired unimodular moves:
  `𝔼τ ≥ e^{−2B}(1 − ε)² M/2 + (1 − ε)/2`;
* any weights on any `p ≥ 2` unimodular affine moves, `(1 − ε)M ≥ 2`:
  `𝔼τ ≥ ((1 − ε)/2)(⌊log_p((1 − ε)M/2)⌋ + 1)`. -/
theorem torus_factor_M_unavoidable {M : ℝ≥0} (hM : 1 ≤ M)
    (F : GenerativeFlow (UnitAddTorus (Fin d))) (Fterm : Measure (UnitAddTorus (Fin d))) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hTV : tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget d M)
      ≤ ENNReal.ofReal ε) :
    (volume.bind F.policy ≤ volume →
      ENNReal.ofReal ((1 - ε) ^ 2 * M / 2 + (1 - ε) / 2)
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)) ∧
    (∀ {p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ} {b : Fin p → UnitAddTorus (Fin d)}
      {bar : Fin p → Fin p} {B : ℝ} {s : Fin p → UnitAddTorus (Fin d) → ℝ},
      (∀ i, IsUnit (A i).det) → TorusEdgeLogits A b bar B s →
      IsEGFPolicy F.policy (fun i => torusAffine (A i) (b i)) (softmaxWeights s) →
      ENNReal.ofReal (Real.exp (-(2 * B)) * (1 - ε) ^ 2 * M / 2 + (1 - ε) / 2)
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)) ∧
    ∀ {p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ} {b : Fin p → UnitAddTorus (Fin d)}
      {α : Fin p → UnitAddTorus (Fin d) → ℝ}, 2 ≤ p → (∀ i, IsUnit (A i).det) →
      IsEGFPolicy F.policy (fun i => torusAffine (A i) (b i)) α → 2 ≤ (1 - ε) * M →
      ENNReal.ofReal ((1 - ε) / 2 * (⌊Real.logb p ((1 - ε) * M / 2)⌋₊ + 1))
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := by
  have hM' : (0 : ℝ) < M := lt_of_lt_of_le one_pos (by exact_mod_cast hM)
  have hBm := measurableSet_torusBand (d := d) M
  have hvol := volume_torusBand (d := d) hM
  obtain ⟨hP, -, hν1⟩ := torusTarget_spec (d := d) hM
  have hinit : (volume : Measure (UnitAddTorus (Fin d))) ≠ 0 := IsProbabilityMeasure.ne_zero _
  have hK : normalize (volume : Measure (UnitAddTorus (Fin d))) ≤ (1 : ℝ≥0∞) • volume := by
    rw [normalize_eq_self, one_smul]
  have hq1 : (1 : ℝ≥0∞) - ENNReal.ofReal ε = ENNReal.ofReal (1 - ε) := by
    rw [ENNReal.ofReal_sub _ hε0, ENNReal.ofReal_one]
  have h1ε : 0 ≤ 1 - ε := by linarith
  haveI := F.isProbabilityMeasure_pathLaw volume Fterm hinit
  refine ⟨fun hinv => ?_, fun {p A b bar B s} hA hs hπ => ?_, fun {p A b α} hp hA hπ hMε => ?_⟩
  · have h := F.lintegral_stopTime_ge_of_tvDist Fterm hinit hBm (F.visits_le hK hinv) hTV
    rw [hν1, hq1, one_mul, hvol, ofReal_sq_div_add_half h1ε (by positivity)] at h
    refine le_trans (le_of_eq ?_) h
    congr 1; field_simp
  · haveI : NeZero p := ⟨by
      rintro rfl
      simpa using hπ.weight_sum 0⟩
    have hsymm := (isPairedTranslation_iff hA hs.pairing b).1 hs.paired
    have hc := isConductanceFamily_exp (Φ := torusMoves hA b) hs.involutive hsymm hs.measurable
      hs.edge_symm
    have hπ' : IsEGFPolicy F.policy (fun i => ⇑(torusMoves hA b i))
        (condWeights fun i x => Real.exp (s i x)) := hπ
    have h := F.lintegral_stopTime_ge_of_tvDist Fterm hinit hBm
      (hπ'.lintegral_stopTime_ge_conductance Fterm hc (measurePreserving_torusAffineMEquiv hA b)
        (Real.exp_pos (-B)) (fun i x => Real.exp_le_exp.2 (abs_le.1 (hs.bound i x)).1)
        (fun i x => Real.exp_le_exp.2 (abs_le.1 (hs.bound i x)).2) hinit hK hBm).1 hTV
    have e : Real.exp B / Real.exp (-B) = Real.exp (2 * B) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hν1, hq1, one_mul, hvol, e, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ofReal_sq_div_add_half h1ε (by positivity)] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [Real.exp_neg]; field_simp
  · have hq := tsub_le_of_tvDist_le (P := F.pathLaw volume Fterm) measurable_sampledState hTV
      (torusBand d M)
    rw [hν1, hq1] at hq
    have hκ : 2 * (1 / (M : ℝ)) ≤ 1 - ε := by
      rw [mul_one_div, div_le_iff₀ hM']; exact hMε
    have h := hπ.lintegral_stopTime_ge_logb Fterm (fun i => measurePreserving_torusAffine (hA i) (b i))
      hp hinit hK hBm (κ := 1 / M) (by positivity) (by rw [one_mul, hvol]) hq hκ
    rwa [show (1 - ε) / (2 * (1 / (M : ℝ))) = (1 - ε) * M / 2 by field_simp] at h

/-- **A step budget grows like `M`**: `λπ ≤ λ`, `F_init = λ`: if the sampler stopped at
`min(τ, t)`, `t ≥ 1`, is within `ε` of `ν_M`, then `t ≥ (1 − ε)M`. -/
theorem torus_step_budget_ge {M : ℝ≥0} (hM : 1 ≤ M) (F : GenerativeFlow (UnitAddTorus (Fin d)))
    (hinv : volume.bind F.policy ≤ volume) (Fterm : Measure (UnitAddTorus (Fin d))) {ε : ℝ}
    (hε0 : 0 ≤ ε) {t : ℕ} (ht : 1 ≤ t)
    (hTV : tvDist ((F.pathLaw volume Fterm).map (truncatedSample t)) (torusTarget d M)
      ≤ ENNReal.ofReal ε) : (1 - ε) * M ≤ t := by
  have hM' : (0 : ℝ) < M := lt_of_lt_of_le one_pos (by exact_mod_cast hM)
  obtain ⟨hP, -, hν1⟩ := torusTarget_spec (d := d) hM
  have hK : normalize (volume : Measure (UnitAddTorus (Fin d))) ≤ (1 : ℝ≥0∞) • volume := by
    rw [normalize_eq_self, one_smul]
  have h := F.le_of_tvDist_truncatedSample Fterm (IsProbabilityMeasure.ne_zero _)
    (measurableSet_torusBand M) (F.visits_le hK hinv) ht hTV
  rw [hν1, one_mul, volume_torusBand hM, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (by positivity), ← ENNReal.ofReal_add hε0 (by positivity), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h' : 1 - ε ≤ t / M := by rw [mul_one_div] at h; linarith
  rwa [le_div_iff₀ hM'] at h'

/-- **Every length budget is at least linear in `M`**: fix a policy `π` with `λπ ≤ λ` and
`ε ∈ [0, 1]`. If `G(M)` is a length budget at `ε` for all probabilities `≤ Mλ` and all `M ≥ 1`
(from `F_init = λ`, `HasQuantSampler`: `F_out(𝒮) ≤ G(M)`, `𝔼τ ≤ G(M) + 1 + ε/2`), then
`G(M) + 1 + ε/2 ≥ (1 − ε)² M/2 + (1 − ε)/2` for every `M ≥ 1`. -/
theorem torus_budget_ge {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
    (hinv : volume.bind π ≤ volume) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {G : ℝ≥0 → ℝ≥0∞}
    (hG : ∀ M : ℝ≥0, 1 ≤ M → ∀ ν : Measure (UnitAddTorus (Fin d)), IsProbabilityMeasure ν →
      ν ≤ (M : ℝ≥0∞) • volume → HasQuantSampler π volume volume ν (ENNReal.ofReal ε) (G M))
    {M : ℝ≥0} (hM : 1 ≤ M) :
    ENNReal.ofReal ((1 - ε) ^ 2 * M / 2 + (1 - ε) / 2) ≤ G M + 1 + ENNReal.ofReal ε / 2 := by
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := d) hM
  obtain ⟨F, rfl, -, -, -, -, h5, h6, -⟩ := hG M hM _ hP hle
  exact ((torus_factor_M_unavoidable hM F _ hε0 hε1 h6).1 hinv).trans h5

/-- **No budget `o(M)`**: under the hypotheses of `torus_budget_ge`, `ε < 1`, a real budget
function `G` is not `o(M)` as `M → ∞`. -/
theorem torus_budget_not_isLittleO {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
    (hinv : volume.bind π ≤ volume) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {G : ℝ → ℝ}
    (hG : ∀ M : ℝ≥0, 1 ≤ M → ∀ ν : Measure (UnitAddTorus (Fin d)), IsProbabilityMeasure ν →
      ν ≤ (M : ℝ≥0∞) • volume →
      HasQuantSampler π volume volume ν (ENNReal.ofReal ε) (ENNReal.ofReal (G M))) :
    ¬ G =o[atTop] fun M : ℝ => M := by
  intro ho
  have hc : 0 < (1 - ε) ^ 2 / 4 := by have : 0 < 1 - ε := by linarith
                                      positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (ho.bound hc)
  set M : ℝ := max (max M₀ 1) (8 / (1 - ε) ^ 2) with hMdef
  have h1 : (1 : ℝ) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h2 : 8 / (1 - ε) ^ 2 ≤ M := le_max_right _ _
  have hb := hM₀ M ((le_max_left _ _).trans (le_max_left _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ M)] at hb
  have hGM := (le_abs_self _).trans hb
  have h := torus_budget_ge (G := fun M => ENNReal.ofReal (G M)) hinv hε0 hε1.le hG
    (M := ⟨M, by linarith⟩) (by exact_mod_cast h1)
  have h3 : ENNReal.ofReal (G M) + 1 + ENNReal.ofReal ε / 2
      ≤ ENNReal.ofReal ((1 - ε) ^ 2 / 4 * M + 1 + ε / 2) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) one_pos.le, ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (y := 2) two_pos, ENNReal.ofReal_ofNat]
    gcongr
  have h4 := h.trans h3
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  change (1 - ε) ^ 2 * M / 2 + (1 - ε) / 2 ≤ _ at h4
  rw [div_le_iff₀ (by have : 0 < 1 - ε := by linarith
                      positivity)] at h2
  nlinarith

omit [NeZero d] in
/-- **The hypothesis of the two budget theorems is met**: a policy with the graduated rate `K` has
the length budget `G(M) = M · K log⁺(√(M − 1)/ε)` for all probabilities `≤ Mλ`, all `M ≥ 1`. -/
theorem HasQuantRate.budget {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))} {K : ℝ}
    (h : HasQuantRate π volume K) (hK : 0 ≤ K) {ε : ℝ} (hε0 : 0 < ε) (M : ℝ≥0)
    (ν : Measure (UnitAddTorus (Fin d))) (hP : IsProbabilityMeasure ν)
    (hle : ν ≤ (M : ℝ≥0∞) • volume) :
    HasQuantSampler π volume volume ν (ENNReal.ofReal ε)
      (ENNReal.ofReal (M * max 0 (K * Real.log (Real.sqrt (M - 1) / ε)))) := by
  obtain ⟨g1, g2⟩ := eLpNorm_densityDiff_self_le volume ν hle
  refine (h volume ν M .rfl hle g1 ε hε0).mono ?_
  set N := (eLpNorm (densityDiff volume volume ν) 2 volume).toReal with hN
  rw [ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  gcongr
  rcases (ENNReal.toReal_nonneg : 0 ≤ N).eq_or_lt with h0 | h0
  · rw [hN, ← h0, zero_div, Real.log_zero, mul_zero]; exact le_max_left _ _
  · refine le_max_of_le_right ?_
    gcongr

/-- **Both sides, for every policy with a rate**: if `λπ = λ` and `π` has the graduated rate `K`
(`HasQuantRate π λ K`: `𝔼τ ≤ M · K log⁺(‖φ‖₂/ε) + 1 + ε/2`), then for every `M ≥ 1`,
`ε ∈ (0, 1]`, the target `ν_M` is reached from `λ` within `ε` by a flow with policy `π` and
`(1 − ε)² M/2 + (1 − ε)/2 ≤ 𝔼τ ≤ M · K log⁺(√(M − 1)/ε) + 1 + ε/2`,
and no flow with policy `π` run from `λ` that is within `ε` of `ν_M`, whatever its outflow and
stopping density, beats the left side. Remark (not a clause): for `ε < 1` fixed and `M → ∞` the ratio
of the two sides is of order `K log(√(M − 1)/ε)`: `log M` is part of it. -/
theorem HasQuantRate.two_sided {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))} {K : ℝ}
    (h : HasQuantRate π volume K) (hK : 0 ≤ K) (hinv : volume.bind π = volume) {M : ℝ≥0}
    (hM : 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ (F : GenerativeFlow (UnitAddTorus (Fin d))) (Fterm : Measure (UnitAddTorus (Fin d))),
      F.policy = π →
      tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget d M) ≤ ENNReal.ofReal ε →
      ENNReal.ofReal ((1 - ε) ^ 2 * M / 2 + (1 - ε) / 2)
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)) ∧
    ∃ (F : GenerativeFlow (UnitAddTorus (Fin d))) (Fterm : Measure (UnitAddTorus (Fin d))),
      F.policy = π ∧
      tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget d M) ≤ ENNReal.ofReal ε ∧
      ENNReal.ofReal ((1 - ε) ^ 2 * M / 2 + (1 - ε) / 2)
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)
        ≤ ENNReal.ofReal (M * max 0 (K * Real.log (Real.sqrt (M - 1) / ε)) + 1 + ε / 2) := by
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := d) hM
  have low : ∀ (F : GenerativeFlow (UnitAddTorus (Fin d))) (Fterm : Measure (UnitAddTorus (Fin d))),
      F.policy = π →
      tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget d M) ≤ ENNReal.ofReal ε →
      ENNReal.ofReal ((1 - ε) ^ 2 * M / 2 + (1 - ε) / 2)
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := fun F Fterm hF hTV =>
    (torus_factor_M_unavoidable hM F Fterm hε0.le hε1 hTV).1 (by rw [hF, hinv])
  refine ⟨low, ?_⟩
  obtain ⟨F, hF, -, -, -, -, h5, h6, -⟩ := h.budget hK hε0 M _ hP hle
  refine ⟨F, _, hF, h6, low F _ hF h6, h5.trans (le_of_eq ?_)⟩
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    one_pos.le, ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (y := 2) two_pos,
    ENNReal.ofReal_ofNat]

end Torus

/-! ## The minimal four moves on `𝕋²` at `M = 10`, `ε = 1/100` -/

section Minimal

/-- **Uniform weights, every translation, every `M ≥ 1`, `ε ∈ (0, 1]`**: `HasQuantRate.two_sided` at
the certified rate `K = 2640/23`. -/
theorem minimalMoves_two_sided (b : Fin 4 → UnitAddTorus (Fin 2)) {M : ℝ≥0} (hM : 1 ≤ M) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
      F.policy = torusUniformKernel minimalMoves b ∧
      tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 M) ≤ ENNReal.ofReal ε ∧
      ENNReal.ofReal ((1 - ε) ^ 2 * M / 2 + (1 - ε) / 2)
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)
        ≤ ENNReal.ofReal (M * max 0 (2640 / 23 * Real.log (Real.sqrt (M - 1) / ε)) + 1 + ε / 2) := by
  have h : HasQuantRate (torusUniformKernel minimalMoves b) volume (2640 / 23) := by
    have h := ablST4_hasQuantRate b
    rwa [ablST4_A] at h
  exact (h.two_sided (by norm_num) (bind_torusUniformKernel isUnit_det_minimalMoves b) hM hε0
    hε1).2

/-- **Side by side on `𝕋²`, uniform weights** (minimal four moves, every translation, `F_init = λ`,
`ν = ν₁₀ ≤ 10λ`, `ε = 1/100`), for the very flow of `minimalMoves_worked`:
`5.3955 ≤ 𝔼τ ≤ 6521.005`; and a step budget `t ≥ 1` within `2/100` of `ν` has `t ≥ 10`, while
`t = 652100` suffices. -/
theorem minimalMoves_side_by_side (b : Fin 4 → UnitAddTorus (Fin 2)) :
    let F := truncatedFlow (torusUniformKernel minimalMoves b) volume 10 651 volume (torusTarget 2 10)
    let P := F.pathLaw volume (virtualTerm F.policy F.outflow volume (torusTarget 2 10))
    tvDist (P.map sampledState) (torusTarget 2 10) ≤ ENNReal.ofReal (1 / 100) ∧
    ENNReal.ofReal (10791 / 2000) ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (6521 + 1 / 200) ∧
    (∀ t : ℕ, 1 ≤ t → tvDist (P.map (truncatedSample t)) (torusTarget 2 10)
      ≤ ENNReal.ofReal (2 / 100) → 10 ≤ t) ∧
    tvDist (P.map (truncatedSample 652100)) (torusTarget 2 10) ≤ ENNReal.ofReal (2 / 100) := by
  intro F P
  have hM : (1 : ℝ≥0) ≤ 10 := by norm_num
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := 2) hM
  have hinv : volume.bind F.policy ≤ volume :=
    (bind_torusUniformKernel isUnit_det_minimalMoves b).le
  obtain ⟨-, -, -, -, h5, h6, h7⟩ := minimalMoves_worked b (torusTarget 2 10) (by simpa using hle)
  refine ⟨h6, le_trans (ENNReal.ofReal_le_ofReal (by norm_num))
    ((torus_factor_M_unavoidable hM F _ (by norm_num) (by norm_num) h6).1 hinv), h5,
    fun t ht hTV => ?_, (h7 652100 le_rfl).2⟩
  have h := torus_step_budget_ge hM F hinv _ (by norm_num) ht hTV
  have h9 : ((9 : ℕ) : ℝ) < t := lt_of_lt_of_le (by norm_num) h
  exact Nat.cast_lt.1 h9

/-- **Class 1, a non-constant head**: `λ`-preserving weights `≥ 1/8`, every choice of the four
translations, same data: `5.3955 ≤ 𝔼τ ≤ 13071.005`. -/
theorem preserving_side_by_side (b : Fin 4 → UnitAddTorus (Fin 2)) :
    ∃ α : Fin 4 → UnitAddTorus (Fin 2) → ℝ, IsNonconstantHead α ∧
      TorusPreservingClass isUnit_det_minimalMoves b (1 / 8) α ∧
      ∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
        IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (b i)) α ∧
        tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 10)
          ≤ ENNReal.ofReal (1 / 100) ∧
        ENNReal.ofReal (10791 / 2000) ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ∧
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)
          ≤ ENNReal.ofReal (13071 + 1 / 200) := by
  have hM : (1 : ℝ≥0) ≤ 10 := by norm_num
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := 2) hM
  obtain ⟨α, hm, h0, h1, -, -, hn, hcl, hF⟩ := exists_nonconstant_preserving_worked b
  let θ : (fixedHeadModel b α hm h0 h1).Θ := ⟨0, MemLp.zero, fun _ => le_rfl⟩
  have hπ := isEGFPolicy_flow (fixedHeadModel b α hm h0 h1) minimalMoves θ
  obtain ⟨F, hFπ, hQ, hE, -⟩ := (hF θ).2 (torusTarget 2 10) (by simpa using hle)
  rw [← hFπ] at hπ
  have hπ' : IsEGFPolicy F.policy (fun i => ⇑(torusMoves isUnit_det_minimalMoves b i)) α := hπ
  have hinv : volume.bind F.policy ≤ volume := le_of_eq (hπ'.invariant_of_isLambdaPreserving
    (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b) hcl.preserving)
  have h6 := hQ.2.2.2.2.2.1
  exact ⟨α, hn, hcl, F, _, hπ, h6, le_trans (ENNReal.ofReal_le_ofReal (by norm_num))
    ((torus_factor_M_unavoidable hM F _ (by norm_num) (by norm_num) h6).1 hinv), hE⟩

/-- **Class 2, a non-constant head**: edge-symmetric logits in `[−(log 2)/2, (log 2)/2]`
(`A/a = 2`), every choice of the two free translations, same data: `2.94525 ≤ 𝔼τ ≤ 27721.005`. -/
theorem edgeLogits_side_by_side (c : Fin 2 → UnitAddTorus (Fin 2)) :
    ∃ s : Fin 4 → UnitAddTorus (Fin 2) → ℝ, IsNonconstantHead (softmaxWeights s) ∧
      TorusEdgeLogits minimalMoves (pairedTranslations c) burgerPairing (Real.log 2 / 2) s ∧
      ∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
        IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (pairedTranslations c i))
          (softmaxWeights s) ∧
        tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 10)
          ≤ ENNReal.ofReal (1 / 100) ∧
        ENNReal.ofReal (11781 / 4000) ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ∧
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)
          ≤ ENNReal.ofReal (27721 + 1 / 200) := by
  have hM : (1 : ℝ≥0) ≤ 10 := by norm_num
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := 2) hM
  obtain ⟨s, hm, h0, h1, -, -, hn, hcl, -, hF⟩ := exists_nonconstant_edgeLogits_worked c
  let θ : (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1).Θ :=
    ⟨0, MemLp.zero, fun _ => le_rfl⟩
  have hπ := isEGFPolicy_flow (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1)
    minimalMoves θ
  obtain ⟨F, hFπ, hQ, hE, -⟩ := (hF θ).2 (torusTarget 2 10) (by simpa using hle)
  rw [← hFπ] at hπ
  have h6 := hQ.2.2.2.2.2.1
  have h := (torus_factor_M_unavoidable hM F _ (by norm_num) (by norm_num) h6).2.1
    isUnit_det_minimalMoves hcl hπ
  have e : Real.exp (-(2 * (Real.log 2 / 2))) = 1 / 2 := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [e] at h
  exact ⟨s, hn, hcl, F, _, hπ, h6, le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) h, hE⟩

/-- **Any weights on the four moves**, same data: `𝔼τ ≥ 2.37` (the series of (5), three terms), and
`𝔼τ ≥ 0.495 (⌊log₄(0.495 M)⌋ + 1)` for `ν_M`, `M ≥ 200/99`. The hypotheses hold for
the flows of `minimalMoves_two_sided`. No matching upper bound is claimed. -/
theorem minimalMoves_anyWeights {b : Fin 4 → UnitAddTorus (Fin 2)}
    {α : Fin 4 → UnitAddTorus (Fin 2) → ℝ} {F : GenerativeFlow (UnitAddTorus (Fin 2))}
    (hπ : IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (b i)) α)
    (Fterm : Measure (UnitAddTorus (Fin 2))) :
    (tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 10)
        ≤ ENNReal.ofReal (1 / 100) →
      ENNReal.ofReal (237 / 100) ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)) ∧
    ∀ M : ℝ≥0, 200 / 99 ≤ (M : ℝ) →
      tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 M)
        ≤ ENNReal.ofReal (1 / 100) →
      ENNReal.ofReal (99 / 200 * (⌊Real.logb 4 (99 / 200 * M)⌋₊ + 1))
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := by
  constructor
  · intro hTV
    have hM : (1 : ℝ≥0) ≤ 10 := by norm_num
    obtain ⟨hP, -, hν1⟩ := torusTarget_spec (d := 2) hM
    have hinit : (volume : Measure (UnitAddTorus (Fin 2))) ≠ 0 := IsProbabilityMeasure.ne_zero _
    have hK : normalize (volume : Measure (UnitAddTorus (Fin 2))) ≤ (1 : ℝ≥0∞) • volume := by
      rw [normalize_eq_self, one_smul]
    haveI := F.isProbabilityMeasure_pathLaw volume Fterm hinit
    have hq := tsub_le_of_tvDist_le (P := F.pathLaw volume Fterm) measurable_sampledState hTV
      (torusBand 2 10)
    rw [hν1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)] at hq
    refine le_trans ?_ (F.lintegral_stopTime_ge_series Fterm hinit hK
      (hπ.bind_le_smul fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i) (b i))
      (measurableSet_torusBand 10) 3)
    have key : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (1 - 1 / 100 - 1 / 10 * x)
        ≤ (F.pathLaw volume Fterm).map sampledState (torusBand 2 10)
          - 1 * volume (torusBand 2 10) * ENNReal.ofReal x := fun x hx => by
      rw [one_mul, volume_torusBand hM, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sub _ (by positivity)]
      exact tsub_le_tsub hq (by norm_num)
    have s0 : ∑ j ∈ Finset.range 0, ((4 : ℕ) : ℝ≥0∞) ^ j = ENNReal.ofReal 0 := by simp
    have s1 : ∑ j ∈ Finset.range 1, ((4 : ℕ) : ℝ≥0∞) ^ j = ENNReal.ofReal 1 := by simp
    have s2 : ∑ j ∈ Finset.range 2, ((4 : ℕ) : ℝ≥0∞) ^ j = ENNReal.ofReal 5 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, s0, s1, s2]
    refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (key 0 le_rfl) (key 1 zero_le_one))
      (key 5 (by norm_num)))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · intro M hM hTV
    have hM1 : (1 : ℝ≥0) ≤ M := by
      have : (1 : ℝ) ≤ M := le_trans (by norm_num) hM
      exact_mod_cast this
    have h := (torus_factor_M_unavoidable hM1 F Fterm (by norm_num) (by norm_num) hTV).2.2
      (p := 4) (by norm_num) isUnit_det_minimalMoves hπ (by linarith)
    refine le_trans (le_of_eq ?_) h
    rw [show (1 - 1 / 100 : ℝ) * M / 2 = 99 / 200 * M by ring]
    norm_num

end Minimal

end

end EGF
