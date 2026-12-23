import EGF.Quant.LowerBound
import EGF.Quant.Exact
import EGF.Quant.SharpConstants

/-!
# The cost of `λ`-preserving weights: a flux lower bound, and an upper bound without `log M`

`𝔼τ ≥ 33.129` for every flow with the uniform weights on the minimal four moves at zero translations
that goes from `λ` to within `1/100` of a centred square of density `10`; `𝔼τ ≤ 2229.51` for one of
them; and, for a fixed `λ`-preserving policy with a gap on `𝕋^d` and a fixed `ε`, the cost of the
worst target of density `≤ M` from `λ` is of order exactly `M`.

`theo:sampling_theorem` — `main.tex:179` (`𝔼(τ)` at `main.tex:187`)

Target `T-egf-quant-uniform-cost` (`papers/egf/programme/roadmap.toml`). The mark is not set: see
SCOPE.

> If the flow-matching constraint $\Finit + \Foutstar\ForwardPolicyStar = \Fterm + \Foutstar$
> is satisfied then $\Finit(\Statespace)=\Fterm(\Statespace)$ and:
> $\mathbb E(\tau)\leq \frac{\Foutstar(\Statespace)}{\Finit(\Statespace)}+1,\quad
> \underline s_\tau \sim \Fterm.$ (`main.tex:180–188`)

Notation: `L₀` the paper's transfer on `L²₀(λ)`, `φ = f_init − f_term`, `G = (I − L₀)⁻¹`; the
**flux** `∫_{Bᶜ} π(x, B) dλ` (`entryFlux`), which is `θλ(B)`, `θ` the mean probability of leaving
`B` in one step, when `λπ = λ` and `λ(B) < ∞`. `TV = ½‖·‖`.

## What is proved (no `sorry`)

| planned | here |
|---|---|
| (1) flux bound, `λπ ≤ λ`, `F_init/F_init(𝒮) ≤ Kλ`, `B` measurable | **`GenerativeFlow.lintegral_stopTime_ge_flux`**: every outflow, every stopping density: `𝔼τ ≥ 1 + (q − κ)²/(2E) + (q − κ)/2`, `q = P(s_τ ∈ B)`, `κ = Kλ(B)`, `E = K ∫_{Bᶜ} π(x, B) dλ`; sharper than planned by `1 + (q − κ)/2`, and never below the graduated `q²/(2κ) + q/2` (same theorem; `visit_bound_le_flux_bound`) |
| (1) for a target `ν`, a probability, `TV ≤ ε`, same hypotheses | `GenerativeFlow.lintegral_stopTime_ge_flux_of_tvDist` (`q` replaced by `ν(B) − ε`); sampler stopped at `min(τ, t)`: `GenerativeFlow.le_of_tvDist_truncatedSample_flux` |
| (1) any process under a probability with `P(X₀ ∈ B) ≤ a`, `P(Xₙ ∉ B, Xₙ₊₁ ∈ B) ≤ E`, any measurable random time | `flux_le_lintegral`, `measure_sampled_le_of_entry` |
| (2) the square, uniform weights `1/4`, zero translations, `F_init = λ` | `entryFlux_torusSquare_le` (flux `≤ 1/(8M)`, `θ ≤ 1/8`), **`square_lintegral_stopTime_ge`**: every flow within `ε` of it has `𝔼τ ≥ 1 + 4M(1 − ε − 1/M)² + (1 − ε − 1/M)/2`, `M ≥ 1` (planned: `M ≥ 4`), `1/M ≤ 1 − ε`; `square_step_budget_ge`: the sampler stopped at `min(τ, t)`, `t ≥ 1`, within `ε` of it has `t ≥ 1 + 8M(1 − ε − 1/M)` |
| (3) upper bound, `λ` a probability, `λπ = λ`, `‖L₀‖ ≤ 1 − g`, `g > 0`, `ε > 0`, one constructed flow | **`hasQuantSampler_clipped_bounded`**: probabilities `F_init, F_term ≤ Mλ`: `𝔼τ ≤ 1 + ε + M(1/g + ⌈log(1/(εg))/(2g)⌉)` and `TV(s_τ, F_term) ≤ ε` (planned: `1 + 2ε`, `TV ≤ 2ε`) |
| (3) same, `F_init = λ` | `hasQuantSampler_clipped_uniform`: `M − 1` for `M`, `log(1/(2εg))` for `log(1/(εg))` |
| (3) same, any probability `F_init ≪ λ`, `F_term ≤ Mλ`, `φ ∈ L²(λ)` | `hasQuantSampler_clipped`: budget `M(1/g + ⌈log(‖φ‖₂²/(2Mgε))/(2g)⌉) + ε/2` |
| (3) same `λ, π, g`; probabilities `F_init, F_term ≪ λ`, `φ ∈ L²(λ)`, `φ ≥ −A` a.e., `‖φ‖₂ ≤ V` | `isQuantSampler_clippedGreenFlow`: every split `T ∈ ℕ`, `s ≥ 0` with `((1 − g)ᵀV/g)² ≤ 2sε`: the explicit outflow `(Gφ + AT + s)⁺ λ`, budget `AT + s + ε/2` |
| (4) side by side: minimal four moves, uniform weights `1/4`, zero translations, `F_init = λ`, target the square | **`square_side_by_side`** (`M = 10`, `ε = 1/100`), `square_two_sided` (every `M ≥ 1`, `1/M ≤ 1 − ε`) |
| (4) the order in `M` | **`worstTime_isTheta`**: on `𝕋^d`, a fixed Markov `π` with `λπ = λ`, `‖L₀‖ ≤ 1 − g`, `g > 0`, a fixed `ε ∈ (0, 1)`, `F_init = λ`: the least `𝔼τ` for the worst probability `≤ Mλ` is `Θ(M)`; in numbers `worstTime_two_sided`; `minimalMoves_worstTime_isTheta` (minimal four moves, uniform weights, every translation) |

Minimal four moves on `𝕋²`, uniform weights `1/4`, `TV(s_τ, F_term) ≤ ε = 1/100`:

| data | `𝔼τ ≥`, every flow with this policy | `𝔼τ ≤`, one constructed flow |
|---|---|---|
| zero translations, `F_init = λ`, target `λ(· \| square)`, `M = 10` | **33.129** (5.3955 by the graduated bound) | **2229.51** |
| every translation, `F_init = λ`, any probability `F_term ≤ 10λ` | — | 2229.51 (`minimalMoves_worked_clipped`; 2961.005 graduated) |
| every translation, any probabilities `F_init, F_term ≤ 10λ` | — | 2656.31 (`minimalMoves_worked_clipped_bounded`) |
| every translation, `F_init = λ`, any probability `F_term ≤ Mλ` | — | `1.01 + 258.25 (M − 1)` (`minimalMoves_linear`) |
| every translation, any probabilities `F_init, F_term ≤ Mλ` | — | `1.01 + 276.25 M` (`minimalMoves_linear`) |

## Hypothesis checklist

| paper / roadmap | here |
|---|---|
| `F_init`, `F_term` finite, flow matching (`:180–184`) | (1), (2): flow matching dropped, `F_init ≠ 0` finite, `F_term` any measure. (3): up to `ε`, for a constructed outflow |
| (1) `λπ ≤ λ`, `F_init ≤ Kλ` normalized | ✓ `λ` any measure; ⚠ named (`hinv`, `hK`) |
| (1) `q ≥ κ`, `E > 0` | ⚠ weakened: not needed (truncated `−`, `x/0 = ∞` for `x ≠ 0`, `0/0 = 0`) |
| (2) zero translations, uniform weights, `F_init = λ` | ⚠ named, needed by the proof: `S^{±1}` must preserve the square |
| (3) `λ` a probability, `λπ = λ`, `‖L₀‖ ≤ 1 − g` | ✓ ⚠ named; `g < 1`, `εg ≤ 1` not needed |
| (3) `F_init`, `F_term` unnormalized (`:180`) | ⚠ strengthened: probabilities, `F_term ≤ Mλ` and `F_init ≤ Mλ`, or `F_init ≪ λ` with `φ ∈ L²(λ)`; in the split form both `≪ λ`, `φ ∈ L²(λ)`, `φ ≥ −A` |
| (4) order in `M` | ⚠ named: `𝕋^d`, `λπ = λ`, `‖L₀‖ ≤ 1 − g`, `g > 0`, `F_init = λ`, `ε ∈ (0, 1)` fixed |

## SCOPE (disclosed)

`theo:sampling_theorem` is not marked: it is certified in `EGF/Sampling.lean`, and nothing here is
printed in the paper. No printed statement is contradicted; no corrections entry.
The two sides quantify over different things: the left one over every flow with the policy that is
within `ε` of the target, the right one over one constructed flow, whose outflow is not claimed to
lie in a model class. They are a factor `≈ 67` apart at `M = 10`, `ε = 1/100`; the least `𝔼τ` of the
square is not determined. (2) concerns zero translations and one target: nothing is claimed for the
square at other translations. Only `θ ≤ 1/8` is proved, not equality. `worstTime` is a supremum over
targets, its lower bound the graduated band target's. The order in `M` is settled on `𝕋^d`, from
`F_init = λ`, for a fixed policy with `λπ = λ` and a norm gap and a fixed `ε`, not for every policy
with a rate (`HasQuantRate`); the dependence on `ε` and on `g` is not settled here (for the square
at zero translations see `EGF.square_uniform_two_sided`, `EGF.leastTime_shearKernel_two_sided`,
`EGF/Quant/UniformLog.lean`): the constant of (3) contains
`log(1/(εg))/(2g)`, so for bounded `M` and `g → 0` it is not better than the graduated rate
`M log(‖φ‖₂/ε)/g`. The splits `(222, 230.5)` and `(240, 255.3)` are chosen near the optimum of the
bound, not of `𝔼τ`. Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-uniform-cost` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

noncomputable section

/-! ## (1) The flux lower bound -/

section Flux

variable {Ω S : Type*} [MeasurableSpace Ω]

/-- **A process enters `B` before it is sampled in `B`**: if `P(X₀ ∈ B) ≤ a` and
`P(Xₙ ∉ B, Xₙ₊₁ ∈ B) ≤ E` for every `n`, then for any random index `σ` (no measurability, no
stopping-time property) and every `N`, `P(X_σ ∈ B) ≤ P(σ ≥ N + 1) + a + N E`. -/
theorem measure_sampled_le_of_entry (P : Measure Ω) (X : ℕ → Ω → S) (σ : Ω → ℕ∞) {B : Set S}
    {a E : ℝ≥0∞} (h0 : P {ω | X 0 ω ∈ B} ≤ a)
    (hE : ∀ n, P {ω | X n ω ∉ B ∧ X (n + 1) ω ∈ B} ≤ E) (N : ℕ) :
    P {ω | X (σ ω).toNat ω ∈ B} ≤ P {ω | ((N + 1 : ℕ) : ℕ∞) ≤ σ ω} + a + N * E := by
  have key : ∀ ω k, X k ω ∈ B → X 0 ω ∈ B ∨ ∃ n < k, X n ω ∉ B ∧ X (n + 1) ω ∈ B := by
    intro ω k
    induction k with
    | zero => exact fun h => Or.inl h
    | succ k ih =>
      intro h
      by_cases hk : X k ω ∈ B
      · rcases ih hk with h' | ⟨n, hn, h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨n, by omega, h'⟩
      · exact Or.inr ⟨k, by omega, hk, h⟩
  have hsub : {ω | X (σ ω).toNat ω ∈ B} ⊆ ({ω | ((N + 1 : ℕ) : ℕ∞) ≤ σ ω} ∪ {ω | X 0 ω ∈ B})
      ∪ ⋃ n ∈ Finset.range N, {ω | X n ω ∉ B ∧ X (n + 1) ω ∈ B} := by
    intro ω hω
    by_cases h : ((N + 1 : ℕ) : ℕ∞) ≤ σ ω
    · exact Or.inl (Or.inl h)
    · have hlt : σ ω < ((N + 1 : ℕ) : ℕ∞) := not_le.1 h
      have hne : σ ω ≠ ⊤ := ne_top_of_lt hlt
      rw [← ENat.coe_toNat hne] at hlt
      have hlt' : (σ ω).toNat < N + 1 := by exact_mod_cast hlt
      rcases key ω _ hω with h' | ⟨n, hn, h'⟩
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Set.mem_biUnion (x := n) (by simp; omega) h')
  calc _ ≤ _ := measure_mono hsub
    _ ≤ (P {ω | ((N + 1 : ℕ) : ℕ∞) ≤ σ ω} + P {ω | X 0 ω ∈ B})
        + P (⋃ n ∈ Finset.range N, {ω | X n ω ∉ B ∧ X (n + 1) ω ∈ B}) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ _ := by
      gcongr
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n _ => hE n).trans ?_)
      simp

/-- **The flux bound for any process and any random time**, under a probability `P`: if
`P(X₀ ∈ B) ≤ a` and `P(Xₙ ∉ B, Xₙ₊₁ ∈ B) ≤ E` for every `n`, then, with `q = P(X_σ ∈ B)`,
`𝔼(σ + 1) ≥ 1 + (q − a)²/(2E) + (q − a)/2` (`q − a` truncated at `0`; `x/0 = ∞` for `x ≠ 0`,
`0/0 = 0`). -/
theorem flux_le_lintegral (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → S) {σ : Ω → ℕ∞}
    (hσ : Measurable σ) {B : Set S} {a E : ℝ≥0∞} (h0 : P {ω | X 0 ω ∈ B} ≤ a)
    (hE : ∀ n, P {ω | X n ω ∉ B ∧ X (n + 1) ω ∈ B} ≤ E) :
    1 + ((P {ω | X (σ ω).toNat ω ∈ B} - a) ^ 2 / (2 * E) + (P {ω | X (σ ω).toNat ω ∈ B} - a) / 2)
      ≤ ∫⁻ ω, ((σ ω + 1 : ℕ∞) : ℝ≥0∞) ∂P := by
  rw [lintegral_add_one_eq_tsum P hσ, tsum_eq_zero_add' ENNReal.summable]
  refine add_le_add (by simp) (sq_div_add_half_le_tsum fun N => ?_)
  rw [tsub_le_iff_right]
  refine (measure_sampled_le_of_entry P X σ h0 hE N).trans (le_of_eq (by ring))

/-- **The flux bound is never below the visit bound** `q²/(2κ) + q/2` of `EGF.sq_div_le_lintegral`:
for `q ≤ 1` and `E ≤ κ`, `q²/(2κ) + q/2 ≤ 1 + (q − κ)²/(2E) + (q − κ)/2`. -/
theorem visit_bound_le_flux_bound {q κ E : ℝ≥0∞} (hq : q ≤ 1) (hE : E ≤ κ) :
    q ^ 2 / (2 * κ) + q / 2 ≤ 1 + ((q - κ) ^ 2 / (2 * E) + (q - κ) / 2) := by
  have hmono : (q - κ) ^ 2 / (2 * κ) ≤ (q - κ) ^ 2 / (2 * E) := by gcongr
  refine le_trans ?_ (add_le_add le_rfl (add_le_add hmono le_rfl))
  have hqt : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  rcases le_or_gt q κ with h | h
  · refine le_trans ?_ (hq.trans le_self_add)
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    have h1 : q ^ 2 / (2 * κ) ≤ q / 2 := by
      rcases eq_or_ne κ ∞ with rfl | hκt
      · simp
      have hκ0 : κ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hq0) h).ne'
      calc q ^ 2 / (2 * κ) ≤ q * κ / (2 * κ) := by rw [sq]; gcongr
        _ = q / 2 := ENNReal.mul_div_mul_right _ _ hκ0 hκt
    calc _ ≤ q / 2 + q / 2 := by gcongr
      _ = q := ENNReal.add_halves q
  · have hκt : κ ≠ ∞ := ne_top_of_lt h
    rcases eq_or_ne κ 0 with rfl | hκ0
    · simp
    lift q to ℝ≥0 using hqt
    lift κ to ℝ≥0 using hκt
    have hκ : (0 : ℝ) < κ := by exact_mod_cast pos_iff_ne_zero.2 hκ0
    have hqκ : (κ : ℝ) ≤ q := by exact_mod_cast h.le
    have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq
    have e1 := ofReal_sq_div_add_half q.coe_nonneg hκ
    have e2 := ofReal_sq_div_add_half (sub_nonneg.2 hqκ) hκ
    rw [ENNReal.ofReal_sub _ κ.coe_nonneg] at e2
    simp only [ENNReal.ofReal_coe_nnreal] at e1 e2
    rw [e1, e2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add one_pos.le
      (add_nonneg (by positivity) (by linarith))]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 + (((q : ℝ) - κ) ^ 2 / (2 * κ) + (q - κ) / 2) - (q ^ 2 / (2 * κ) + q / 2) = 1 - q := by
      field_simp; ring
    linarith

end Flux

section Flow

variable {S : Type*} [MeasurableSpace S]

/-- **The flux into `B`**: `∫_{Bᶜ} π(x, B) dλ`, the `λ`-mass the policy brings into `B` in one step.
It is `θ λ(B)`, `θ` the escape rate of `B`, when `λπ = λ` and `λ(B) < ∞`
(`entryFlux_eq_escape`). -/
def entryFlux (π : Kernel S S) (lam : Measure S) (B : Set S) : ℝ≥0∞ := ∫⁻ x in Bᶜ, π x B ∂lam

/-- `∫_{Bᶜ} π(x, B) dλ + ∫_B π(x, B) dλ = (λπ)(B)`, `B` measurable. -/
theorem entryFlux_add (π : Kernel S S) (lam : Measure S) {B : Set S} (hB : MeasurableSet B) :
    entryFlux π lam B + ∫⁻ x in B, π x B ∂lam = lam.bind π B := by
  rw [entryFlux, Measure.bind_apply hB π.aemeasurable, add_comm]
  exact lintegral_add_compl _ hB

/-- The flux into `B` is at most `λ(B)` when `λπ ≤ λ`, `B` measurable. -/
theorem entryFlux_le {π : Kernel S S} {lam : Measure S} (hinv : lam.bind π ≤ lam) {B : Set S}
    (hB : MeasurableSet B) : entryFlux π lam B ≤ lam B :=
  (le_self_add.trans (entryFlux_add π lam hB).le).trans (hinv B)

/-- **For `λπ = λ` the flux into `B` is the flux out of `B`**, `π` Markov, `B` measurable,
`λ(B) < ∞`: it is `∫_B π(x, Bᶜ) dλ = θ λ(B)`, `θ` the mean probability of leaving `B` in one
step. -/
theorem entryFlux_eq_escape {π : Kernel S S} [IsMarkovKernel π] {lam : Measure S}
    (hinv : lam.bind π = lam) {B : Set S} (hB : MeasurableSet B) (ht : lam B ≠ ∞) :
    entryFlux π lam B = ∫⁻ x in B, π x Bᶜ ∂lam := by
  have h1 := entryFlux_add π lam hB
  have h2 : ∫⁻ x in B, π x Bᶜ ∂lam + ∫⁻ x in B, π x B ∂lam = lam B := by
    rw [← lintegral_add_left (π.measurable_coe hB.compl)]
    calc _ = ∫⁻ _ in B, 1 ∂lam := lintegral_congr fun x => by
          rw [add_comm, measure_add_measure_compl hB, measure_univ]
      _ = lam B := by simp
  have ht' : ∫⁻ x in B, π x B ∂lam ≠ ∞ :=
    ne_top_of_le_ne_top ht (le_add_self.trans h2.le)
  rw [hinv] at h1
  exact (ENNReal.add_left_inj ht').1 (h1.trans h2.symm)

namespace GenerativeFlow

variable (F : GenerativeFlow S) {Finit : Measure S} (Fterm : Measure S) [IsFiniteMeasure Finit]
  {lam : Measure S} {K : ℝ≥0∞} {B : Set S}

/-- **One entry**: `P(s_{n+1} ∉ B, s_{n+2} ∈ B) ≤ K ∫_{Bᶜ} π(x, B) dλ` when `λπ ≤ λ`,
`F_init ≠ 0` is finite with `F_init/F_init(𝒮) ≤ Kλ`, and `B` is measurable. -/
theorem pathLaw_entry_le (hinit : Finit ≠ 0) (hK : normalize Finit ≤ K • lam)
    (hinv : lam.bind F.policy ≤ lam) (hB : MeasurableSet B) (n : ℕ) :
    F.pathLaw Finit Fterm {ω | (ω n).1 ∉ B ∧ (ω (n + 1)).1 ∈ B}
      ≤ K * entryFlux F.policy lam B := by
  have h := F.pathLaw_chain Finit Fterm hinit n hB.compl hB
  refine (le_of_eq h).trans ?_
  rw [F.pathLaw_map_state Finit Fterm hinit n, entryFlux, ← smul_eq_mul, ← lintegral_smul_measure,
    ← Measure.restrict_smul]
  refine lintegral_mono' (Measure.restrict_mono le_rfl ?_) le_rfl
  simpa using pushIter_le_pow_smul F.policy (Λ := 1) hK (by simpa using hinv) n

/-- **(1) The flux lower bound.** `λπ ≤ λ` (any `λ`, any kernel), `F_init ≠ 0` finite with
`F_init/F_init(𝒮) ≤ Kλ`, any outflow, any stopping density `F_term`, `B` measurable: with
`q = P(s_τ ∈ B)`, `κ = Kλ(B)` and `E = K ∫_{Bᶜ} π(x, B) dλ`,
`𝔼τ ≥ 1 + (q − κ)²/(2E) + (q − κ)/2` (`q − κ` truncated at `0`); and this is never below the bound
`q²/(2κ) + q/2` of `EGF.GenerativeFlow.lintegral_stopTime_ge`. -/
theorem lintegral_stopTime_ge_flux (hinit : Finit ≠ 0) (hK : normalize Finit ≤ K • lam)
    (hinv : lam.bind F.policy ≤ lam) (hB : MeasurableSet B) :
    1 + (((F.pathLaw Finit Fterm).map sampledState B - K * lam B) ^ 2
          / (2 * (K * entryFlux F.policy lam B))
        + ((F.pathLaw Finit Fterm).map sampledState B - K * lam B) / 2)
      ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) ∧
    (F.pathLaw Finit Fterm).map sampledState B ^ 2 / (2 * (K * lam B))
        + (F.pathLaw Finit Fterm).map sampledState B / 2
      ≤ 1 + (((F.pathLaw Finit Fterm).map sampledState B - K * lam B) ^ 2
          / (2 * (K * entryFlux F.policy lam B))
        + ((F.pathLaw Finit Fterm).map sampledState B - K * lam B) / 2) := by
  haveI := F.isProbabilityMeasure_pathLaw Finit Fterm hinit
  haveI := Measure.isProbabilityMeasure_map (μ := F.pathLaw Finit Fterm)
    measurable_sampledState.aemeasurable
  refine ⟨?_, visit_bound_le_flux_bound prob_le_one (by gcongr; exact entryFlux_le hinv hB)⟩
  rw [map_sampledState_apply _ hB]
  refine flux_le_lintegral (F.pathLaw Finit Fterm) (fun n ω => (ω n).1) measurable_stopIndex ?_
    (F.pathLaw_entry_le Fterm hinit hK hinv hB)
  rw [F.pathLaw_state Fterm hinit hB 0]
  simpa using hK B

/-- **(1) An `ε`-approximate target**: if moreover `TV(s_τ, ν) ≤ ε` for a probability `ν`, the flux
bound holds with `ν(B) − ε` in place of `q` (`TV = ½‖·‖`; `−` truncated at `0`). -/
theorem lintegral_stopTime_ge_flux_of_tvDist (hinit : Finit ≠ 0) (hK : normalize Finit ≤ K • lam)
    (hinv : lam.bind F.policy ≤ lam) (hB : MeasurableSet B) {ν : Measure S}
    [IsProbabilityMeasure ν] {ε : ℝ≥0∞}
    (hTV : tvDist ((F.pathLaw Finit Fterm).map sampledState) ν ≤ ε) :
    1 + ((ν B - ε - K * lam B) ^ 2 / (2 * (K * entryFlux F.policy lam B))
        + (ν B - ε - K * lam B) / 2)
      ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) := by
  haveI := F.isProbabilityMeasure_pathLaw Finit Fterm hinit
  have h := tsub_le_of_tvDist_le (P := F.pathLaw Finit Fterm) measurable_sampledState hTV B
  refine le_trans ?_ (F.lintegral_stopTime_ge_flux Fterm hinit hK hinv hB).1
  gcongr

/-- **(1) A step budget**: `λπ ≤ λ`, `F_init ≠ 0` finite with `F_init/F_init(𝒮) ≤ Kλ`, `B`
measurable. If the sampler stopped at `min(τ, t)` is within `ε` of the probability `ν`, then
`ν(B) ≤ ε + Kλ(B) + (t − 1)⁺ K ∫_{Bᶜ} π(x, B) dλ`. -/
theorem le_of_tvDist_truncatedSample_flux (hinit : Finit ≠ 0) (hK : normalize Finit ≤ K • lam)
    (hinv : lam.bind F.policy ≤ lam) (hB : MeasurableSet B) {ν : Measure S}
    [IsProbabilityMeasure ν] {ε : ℝ≥0∞} {t : ℕ}
    (hTV : tvDist ((F.pathLaw Finit Fterm).map (truncatedSample t)) ν ≤ ε) :
    ν B ≤ ε + K * lam B + (t - 1 : ℕ) * (K * entryFlux F.policy lam B) := by
  haveI := F.isProbabilityMeasure_pathLaw Finit Fterm hinit
  have h1 := tsub_le_of_tvDist_le (P := F.pathLaw Finit Fterm) (measurable_truncatedSample t) hTV B
  rw [map_truncatedSample_apply _ t hB] at h1
  have h2 := measure_sampled_le_of_entry (F.pathLaw Finit Fterm) (fun n ω => (ω n).1)
    (fun ω => min (stopIndex ω) ((t - 1 : ℕ) : ℕ∞)) (a := K * lam B)
    (by rw [F.pathLaw_state Fterm hinit hB 0]; simpa using hK B)
    (F.pathLaw_entry_le Fterm hinit hK hinv hB) (t - 1)
  have e : {ω : ℕ → S × Bool |
      ((t - 1 + 1 : ℕ) : ℕ∞) ≤ min (stopIndex ω) ((t - 1 : ℕ) : ℕ∞)} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, le_min_iff, not_and]
    intro _
    rw [Nat.cast_le]; omega
  rw [e, measure_empty, zero_add] at h2
  have h3 := tsub_le_iff_right.1 (h1.trans h2)
  exact h3.trans (le_of_eq (by ring))

end GenerativeFlow

end Flow

/-! ## (2) The centred square on `𝕋²`, minimal four moves, zero translations -/

section Square

/-- **The centred square** `{x ∈ 𝕋² : |x₀|, |x₁| ≤ r}`, `4r² = 1/M`, of
measure `1/M` for `M ≥ 1`. -/
def torusSquare (M : ℝ≥0) : Set (UnitAddTorus (Fin 2)) :=
  Set.univ.pi fun _ => Metric.closedBall (0 : UnitAddCircle) (1 / (2 * Real.sqrt M))

/-- **The square target** `λ(· | square) = M 1_square λ`. -/
def squareTarget (M : ℝ≥0) : Measure (UnitAddTorus (Fin 2)) := volume[|torusSquare M]

theorem mem_torusSquare {M : ℝ≥0} {x : UnitAddTorus (Fin 2)} :
    x ∈ torusSquare M ↔ ‖x 0‖ ≤ 1 / (2 * Real.sqrt M) ∧ ‖x 1‖ ≤ 1 / (2 * Real.sqrt M) := by
  simp [torusSquare, Set.mem_pi, Fin.forall_fin_two]

theorem measurableSet_torusSquare (M : ℝ≥0) : MeasurableSet (torusSquare M) :=
  MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet

theorem volume_torusSquare {M : ℝ≥0} (hM : 1 ≤ M) :
    volume (torusSquare M) = ENNReal.ofReal (1 / M) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM'
  have hs2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ M by linarith)
  rw [torusSquare, volume_pi_pi]
  simp only [AddCircle.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show 2 * (1 / (2 * Real.sqrt M)) = 1 / Real.sqrt M by field_simp,
    min_eq_right ((div_le_one (by linarith)).2 hs), ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [div_pow, one_pow, sq, hs2]

/-- The square target is a probability `≤ Mλ` that gives the square mass `1`, `M ≥ 1`. -/
theorem squareTarget_spec {M : ℝ≥0} (hM : 1 ≤ M) :
    IsProbabilityMeasure (squareTarget M) ∧ squareTarget M ≤ (M : ℝ≥0∞) • volume ∧
      squareTarget M (torusSquare M) = 1 := by
  have hM' : (0 : ℝ) < M := lt_of_lt_of_le one_pos (by exact_mod_cast hM)
  have h0 : volume (torusSquare M) ≠ 0 := by
    rw [volume_torusSquare hM]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨h1, h2, h3, -⟩ := factor_M_unavoidable (measurableSet_torusSquare M) h0
    (measure_ne_top _ _)
  refine ⟨h1, h2.trans (le_of_eq ?_), h3⟩
  rw [volume_torusSquare hM, one_div, ENNReal.ofReal_inv_of_pos hM', inv_inv,
    ENNReal.ofReal_coe_nnreal]

/-- **An arc shifted by `y` leaves itself by at most `‖y‖`**: on the circle,
`λ{x : ‖x‖ > r, ‖x + y‖ ≤ r} ≤ ‖y‖`, any `r`. -/
theorem volume_arc_shift_le (r : ℝ) (y : UnitAddCircle) :
    volume {x : UnitAddCircle | ¬ ‖x‖ ≤ r ∧ ‖x + y‖ ≤ r} ≤ ENNReal.ofReal ‖y‖ := by
  have lift : ∀ z : UnitAddCircle, ∃ s : ℝ, (s : UnitAddCircle) = z ∧ |s| = ‖z‖ := by
    intro z
    obtain ⟨s, hs, rfl⟩ := AddCircle.coe_image_Icc_eq (1 : ℝ) (-(1 / 2)) ▸ Set.mem_univ z
    refine ⟨s, rfl, ?_⟩
    refine ((AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 ?_).symm
    rw [abs_one, abs_le]; constructor <;> linarith [hs.1, hs.2]
  obtain ⟨t, rfl, ht⟩ := lift y
  have hle : ∀ s : ℝ, ‖(s : UnitAddCircle)‖ ≤ |s| := fun s => by
    rw [UnitAddCircle.norm_eq]; exact round_le s 0 |>.trans (by simp)
  have hsub : ∃ c : UnitAddCircle, {x : UnitAddCircle | ¬ ‖x‖ ≤ r ∧ ‖x + t‖ ≤ r}
      ⊆ Metric.closedBall c (|t| / 2) := by
    refine ⟨((if 0 ≤ t then -r - t / 2 else r - t / 2 : ℝ) : UnitAddCircle), ?_⟩
    rintro x ⟨h1, h2⟩
    obtain ⟨u, hu, hu'⟩ := lift (x + t)
    have hx : x = ((u - t : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, hu, add_sub_cancel_right]
    rw [← hu'] at h2
    have h3 : r < |u - t| := lt_of_lt_of_le (not_le.1 h1) (by rw [hx]; exact hle _)
    rw [Metric.mem_closedBall, dist_eq_norm, hx, ← AddCircle.coe_sub]
    refine (hle _).trans ?_
    rw [abs_le] at h2
    split_ifs with h0
    · rw [abs_of_nonneg h0, abs_le]
      rcases lt_abs.1 h3 with h | h <;> constructor <;> linarith
    · rw [abs_of_neg (not_le.1 h0), abs_le]
      rcases lt_abs.1 h3 with h | h <;> constructor <;> linarith
  obtain ⟨c, hc⟩ := hsub
  refine (measure_mono hc).trans ?_
  rw [AddCircle.volume_closedBall, ht]
  exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by linarith))

/-- `∫_{‖y‖ ≤ r} ‖y‖ dy ≤ r²` on the circle, `r ≥ 0`. -/
theorem lintegral_norm_closedBall_le {r : ℝ} (hr0 : 0 ≤ r) :
    ∫⁻ y in Metric.closedBall (0 : UnitAddCircle) r, ENNReal.ofReal ‖y‖
      ≤ ENNReal.ofReal (r ^ 2) := by
  rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet,
    ← UnitAddCircle.lintegral_preimage (-(1 / 2))]
  have hI : ∫⁻ s in Set.Ioc (-r) r, ENNReal.ofReal |s| = ENNReal.ofReal (r ^ 2) := by
    have hc : Continuous fun s : ℝ => |s| := continuous_abs
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((hc.integrableOn_Icc (a := -r) (b := r)).mono_set Set.Ioc_subset_Icc_self)
        (ae_of_all _ fun s => abs_nonneg s),
      ← intervalIntegral.integral_of_le (by linarith)]
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have e1 : ∫ s in (-r)..0, |s| = ∫ s in (-r)..0, -s :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le (by linarith)] at hs; exact abs_of_nonpos hs.2
    have e2 : ∫ s in (0 : ℝ)..r, |s| = ∫ s in (0 : ℝ)..r, s :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le hr0] at hs; exact abs_of_nonneg hs.1
    rw [e1, e2, intervalIntegral.integral_neg, integral_id, integral_id]
    ring
  rw [← hI, ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono_ae ?_
  have h0 : ∀ᵐ s : ℝ, s ≠ -r := by simp [ae_iff]
  filter_upwards [h0] with s hsr
  by_cases hs : s ∈ Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1)
  · have hn : ‖(s : UnitAddCircle)‖ = |s| := by
      refine (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 ?_
      rw [abs_one, abs_le]; constructor <;> linarith [hs.1, hs.2]
    rw [Set.indicator_of_mem hs]
    by_cases h : (s : UnitAddCircle) ∈ Metric.closedBall (0 : UnitAddCircle) r
    · rw [Set.indicator_of_mem h, hn]
      rw [mem_closedBall_zero_iff, hn, abs_le] at h
      rw [Set.indicator_of_mem (show s ∈ Set.Ioc (-r) r from
        ⟨lt_of_le_of_ne h.1 (Ne.symm hsr), h.2⟩)]
    · rw [Set.indicator_of_notMem h]; exact zero_le
  · rw [Set.indicator_of_notMem hs]; exact zero_le

/-- The mass one shear brings into the square: for `σ : 𝕋 → 𝕋` measurable with `‖σ y‖ = ‖y‖`,
`λ{x : x ∉ square, (x₀ + σ x₁, x₁) ∈ square} ≤ r² = 1/(4M)`, `M > 0`. -/
theorem volume_shear_entry_le {M : ℝ≥0} (hM : 0 < M) {σ : UnitAddCircle → UnitAddCircle}
    (hσm : Measurable σ) (hσ : ∀ y, ‖σ y‖ = ‖y‖) :
    volume {x : UnitAddTorus (Fin 2) | x ∉ torusSquare M ∧ ![x 0 + σ (x 1), x 1] ∈ torusSquare M}
      ≤ ENNReal.ofReal (1 / (4 * M)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set r : ℝ := 1 / (2 * Real.sqrt M) with hr
  have hr2 : r ^ 2 = 1 / (4 * M) := by
    rw [hr, div_pow, mul_pow, Real.sq_sqrt hM'.le]; norm_num
  set D : Set (UnitAddCircle × UnitAddCircle) :=
    {z | (¬ ‖z.1‖ ≤ r ∧ ‖z.1 + σ z.2‖ ≤ r) ∧ ‖z.2‖ ≤ r} with hD
  have hDm : MeasurableSet D :=
    ((measurableSet_le measurable_fst.norm measurable_const).compl.inter
      (measurableSet_le (measurable_fst.add (hσm.comp measurable_snd)).norm measurable_const)).inter
      (measurableSet_le measurable_snd.norm measurable_const)
  have e : {x : UnitAddTorus (Fin 2) | x ∉ torusSquare M ∧ ![x 0 + σ (x 1), x 1] ∈ torusSquare M}
      = MeasurableEquiv.finTwoArrow ⁻¹' D := by
    ext x
    simp only [Set.mem_setOf_eq, mem_torusSquare, Set.mem_preimage, hD, ← hr,
      MeasurableEquiv.finTwoArrow, Matrix.cons_val_zero, Matrix.cons_val_one]
    change _ ↔ (¬ ‖x 0‖ ≤ r ∧ ‖x 0 + σ (x 1)‖ ≤ r) ∧ ‖x 1‖ ≤ r
    tauto
  rw [e, (volume_preserving_finTwoArrow UnitAddCircle).measure_preimage hDm.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply_symm hDm, ← hr2]
  refine le_trans ?_ (lintegral_norm_closedBall_le (r := r) (by positivity))
  rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  refine lintegral_mono fun y => ?_
  by_cases hy : ‖y‖ ≤ r
  · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 hy), ← hσ y]
    refine (measure_mono fun x hx => ?_).trans (volume_arc_shift_le r (σ y))
    exact hx.1
  · have : (fun x => (x, y)) ⁻¹' D = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hy hx.2
    rw [this, measure_empty]; exact zero_le

/-- The four moves at zero translation, in coordinates: `(−y, x)`, `(y, −x)`, `(x + y, y)`,
`(x − y, y)`. -/
theorem minimalMoves_zero_apply (x : UnitAddTorus (Fin 2)) :
    torusAffine (minimalMoves 0) 0 x = ![-x 1, x 0] ∧
    torusAffine (minimalMoves 1) 0 x = ![x 1, -x 0] ∧
    torusAffine (minimalMoves 2) 0 x = ![x 0 + x 1, x 1] ∧
    torusAffine (minimalMoves 3) 0 x = ![x 0 + -x 1, x 1] := by
  rw [← minimalMovesExplicit_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [minimalMovesExplicit, torusAffine, Fin.sum_univ_two]

/-- **The escape rate of the square is at most `1/8`**: minimal four moves, uniform weights, zero
translations: `S^{±1}` preserve the square and each of `T^{±1}` brings mass at most `1/(4M)`
into it, so `∫_{Bᶜ} π(x, B) dλ ≤ 1/(8M)`, `B = torusSquare M`, `M > 0`
(`λ(B) = 1/M` for `M ≥ 1`). -/
theorem entryFlux_torusSquare_le {M : ℝ≥0} (hM : 0 < M) :
    entryFlux (torusUniformKernel minimalMoves 0) volume (torusSquare M)
      ≤ ENNReal.ofReal (1 / (8 * M)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set B := torusSquare M with hBdef
  have hB : MeasurableSet B := measurableSet_torusSquare M
  have hm : ∀ i, Measurable (torusAffine (minimalMoves i) 0) := fun i => measurable_torusAffine _ _
  have h1 : entryFlux (torusUniformKernel minimalMoves 0) volume B
      = ∑ i : Fin 4, ENNReal.ofReal (1 / 4)
        * volume {x | x ∉ B ∧ torusAffine (minimalMoves i) 0 x ∈ B} := by
    rw [entryFlux]
    have e : ∀ x, torusUniformKernel minimalMoves 0 x B
        = ∑ i : Fin 4, ENNReal.ofReal (1 / 4)
          * (torusAffine (minimalMoves i) 0 ⁻¹' B).indicator 1 x := fun x => by
      rw [(isEGFPolicy_torusUniformKernel (by norm_num) minimalMoves 0).apply_set x hB]
      norm_num
      rfl
    simp_rw [e]
    rw [lintegral_finsetSum _ fun i _ => (measurable_one.indicator (hm i hB)).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (hm i hB)),
      lintegral_indicator_one (hm i hB), Measure.restrict_apply (hm i hB)]
    congr 2; ext x; simp [and_comm]
  have hS0 : {x | x ∉ B ∧ torusAffine (minimalMoves 0) 0 x ∈ B} = ∅ := by
    ext x
    rw [Set.mem_setOf_eq, (minimalMoves_zero_apply x).1, mem_torusSquare, mem_torusSquare]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Set.mem_empty_iff_false]
    tauto
  have hS1 : {x | x ∉ B ∧ torusAffine (minimalMoves 1) 0 x ∈ B} = ∅ := by
    ext x
    rw [Set.mem_setOf_eq, (minimalMoves_zero_apply x).2.1, mem_torusSquare, mem_torusSquare]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Set.mem_empty_iff_false]
    tauto
  have hT2 := volume_shear_entry_le hM (σ := id) measurable_id fun _ => rfl
  have hT3 := volume_shear_entry_le hM (σ := fun y => -y) measurable_neg norm_neg
  have e2 : {x | x ∉ B ∧ torusAffine (minimalMoves 2) 0 x ∈ B}
      = {x | x ∉ B ∧ ![x 0 + id (x 1), x 1] ∈ B} := by
    ext x; rw [Set.mem_setOf_eq, (minimalMoves_zero_apply x).2.2.1]; rfl
  have e3 : {x | x ∉ B ∧ torusAffine (minimalMoves 3) 0 x ∈ B}
      = {x | x ∉ B ∧ ![x 0 + -x 1, x 1] ∈ B} := by
    ext x; rw [Set.mem_setOf_eq, (minimalMoves_zero_apply x).2.2.2]; rfl
  rw [h1, Fin.sum_univ_four, hS0, hS1, e2, e3, measure_empty, mul_zero, zero_add, zero_add]
  calc _ ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / (4 * M))
        + ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / (4 * M)) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; field_simp; norm_num

/-- **(2) The centred square at zero translations costs `4M`, not `M/2`.** Minimal four moves,
uniform weights `1/4`, **zero translations**, `F_init = λ`, target `λ(· | square)` of density
`M ≥ 1` on its square, `ε ≥ 0` with `1/M ≤ 1 − ε`: every flow with this policy, whatever its outflow
and stopping density, with `TV(s_τ, target) ≤ ε` has
`𝔼τ ≥ 1 + 4M(1 − ε − 1/M)² + (1 − ε − 1/M)/2`. -/
theorem square_lintegral_stopTime_ge {M : ℝ≥0} (hM : 1 ≤ M)
    (F : GenerativeFlow (UnitAddTorus (Fin 2))) (hF : F.policy = torusUniformKernel minimalMoves 0)
    (Fterm : Measure (UnitAddTorus (Fin 2))) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 1 / (M : ℝ) ≤ 1 - ε)
    (hTV : tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget M)
      ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (1 + (4 * M * (1 - ε - 1 / M) ^ 2 + (1 - ε - 1 / M) / 2))
      ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := by
  have hM' : (0 : ℝ) < M := lt_of_lt_of_le one_pos (by exact_mod_cast hM)
  obtain ⟨hP, -, hν1⟩ := squareTarget_spec hM
  have hK : normalize (volume : Measure (UnitAddTorus (Fin 2))) ≤ (1 : ℝ≥0∞) • volume := by
    rw [normalize_eq_self, one_smul]
  have h := F.lintegral_stopTime_ge_flux_of_tvDist Fterm (IsProbabilityMeasure.ne_zero _) hK
    (by rw [hF, bind_torusUniformKernel isUnit_det_minimalMoves]) (measurableSet_torusSquare M) hTV
  rw [hν1, one_mul, one_mul, volume_torusSquare hM, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ hε0,
    ← ENNReal.ofReal_sub _ (by positivity), hF] at h
  refine le_trans ?_ h
  have h0 : 0 ≤ 1 - ε - 1 / M := by linarith
  have e := ofReal_sq_div_add_half h0 (κ := 1 / (8 * M)) (by positivity)
  rw [show (1 - ε - 1 / M) ^ 2 / (2 * (1 / (8 * (M : ℝ)))) = 4 * M * (1 - ε - 1 / M) ^ 2 by
    field_simp; ring] at e
  rw [ENNReal.ofReal_add one_pos.le (by positivity), ← e]
  gcongr
  exact entryFlux_torusSquare_le (lt_of_lt_of_le one_pos hM)

/-- **(2) A step budget for the square**, same policy and source, `M ≥ 1`, `ε ≥ 0`: if the sampler
stopped at `min(τ, t)`, `t ≥ 1`, is within `ε` of `λ(· | square)`, then
`t ≥ 1 + 8M(1 − ε − 1/M)` (`(1 − ε)M` in `EGF.torus_step_budget_ge`). -/
theorem square_step_budget_ge {M : ℝ≥0} (hM : 1 ≤ M)
    (F : GenerativeFlow (UnitAddTorus (Fin 2))) (hF : F.policy = torusUniformKernel minimalMoves 0)
    (Fterm : Measure (UnitAddTorus (Fin 2))) {ε : ℝ} (hε0 : 0 ≤ ε) {t : ℕ} (ht : 1 ≤ t)
    (hTV : tvDist ((F.pathLaw volume Fterm).map (truncatedSample t)) (squareTarget M)
      ≤ ENNReal.ofReal ε) : 1 + 8 * M * (1 - ε - 1 / M) ≤ (t : ℝ) := by
  have hM' : (0 : ℝ) < M := lt_of_lt_of_le one_pos (by exact_mod_cast hM)
  obtain ⟨hP, -, hν1⟩ := squareTarget_spec hM
  have hK : normalize (volume : Measure (UnitAddTorus (Fin 2))) ≤ (1 : ℝ≥0∞) • volume := by
    rw [normalize_eq_self, one_smul]
  have h := F.le_of_tvDist_truncatedSample_flux Fterm (IsProbabilityMeasure.ne_zero _) hK
    (by rw [hF, bind_torusUniformKernel isUnit_det_minimalMoves]) (measurableSet_torusSquare M) hTV
  rw [hν1, one_mul, one_mul, volume_torusSquare hM, hF] at h
  have h' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (ε + 1 / M + (t - 1 : ℕ) * (1 / (8 * M))) := by
    refine h.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hε0 (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    gcongr
    exact entryFlux_torusSquare_le (lt_of_lt_of_le one_pos hM)
  rw [ENNReal.one_le_ofReal, Nat.cast_sub ht] at h'
  have h2 : 8 * (M : ℝ) * (1 - ε - 1 / M) ≤ 8 * M * ((t - (1 : ℕ)) * (1 / (8 * M))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : 8 * (M : ℝ) * ((t - (1 : ℕ)) * (1 / (8 * M))) = t - 1 := by field_simp; simp
  linarith

end Square

/-! ## (3) The upper bound without `log M` -/

section Upper

variable {X : Type*} [MeasurableSpace X] {π : Kernel X X} [IsMarkovKernel π] {lam : Measure X}
  [IsProbabilityMeasure lam] (hinv : lam.bind π = lam)

/-- **The transfer keeps lower bounds**: `x ≥ −A` a.e. gives `L₀x ≥ −A` a.e., any real `A`. -/
theorem neg_le_transferOp₀ {A : ℝ} {x : L2Zero ℝ lam} (hx : ∀ᵐ s ∂lam, -A ≤ (x : X → ℝ) s) :
    ∀ᵐ s ∂lam, -A ≤ (transferOp₀ π lam hinv x : X → ℝ) s := by
  have hi : Integrable (x : X → ℝ) lam := Markov.integrable_of_Lp _
  have h0 : lam.withDensity (fun s => ENNReal.ofReal (-((x : X → ℝ) s + A))) = 0 := by
    rw [← withDensity_zero (μ := lam)]
    refine withDensity_congr_ae (hx.mono fun s hs => ?_)
    exact ENNReal.ofReal_of_nonpos (by linarith)
  have h00 : pushIter π 1 (0 : Measure X) = 0 := by simp [pushIter]
  filter_upwards [coeFn_transferOp₀ hinv x, transfer_add_const hinv hi A,
    Measure.rnDeriv_zero lam] with s h1 h2 h4
  have h3 : 0 ≤ transfer π lam 1 (fun s => (x : X → ℝ) s + A) s := by
    unfold transfer
    rw [h0, h00, h4]
    simp
  rw [h1]; linarith

theorem neg_le_transferOp₀_pow {A : ℝ} {x : L2Zero ℝ lam} (hx : ∀ᵐ s ∂lam, -A ≤ (x : X → ℝ) s)
    (n : ℕ) : ∀ᵐ s ∂lam, -A ≤ ((transferOp₀ π lam hinv ^ n) x : X → ℝ) s := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact neg_le_transferOp₀ hinv ih

/-- **The splitting of the Green solution at time `T`**, under a one-sided gap:
`Gφ = ∑_{t<T} L₀ᵗφ + L₀ᵀ(Gφ)`. -/
theorem greenSol_eq_sum_add {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (transferOp₀ π lam hinv) c)
    (φ : L2Zero ℝ lam) (T : ℕ) :
    greenSol hinv φ = ∑ t ∈ Finset.range T, (transferOp₀ π lam hinv ^ t) φ
      + (transferOp₀ π lam hinv ^ T) (greenSol hinv φ) := by
  have h := (greenSol_eq_iff hinv hc hgap φ _).1 rfl
  induction T with
  | zero => simp
  | succ T ih =>
    have h1 : (transferOp₀ π lam hinv ^ T) (greenSol hinv φ)
        = (transferOp₀ π lam hinv ^ T) φ
          + (transferOp₀ π lam hinv ^ (T + 1)) (greenSol hinv φ) := by
      conv_lhs => rw [← sub_add_cancel (greenSol hinv φ) (transferOp₀ π lam hinv (greenSol hinv φ)),
        h, map_add]
      rw [pow_succ]; rfl
    rw [Finset.sum_range_succ, add_assoc, ← h1]
    exact ih

/-- **`Gφ ≥ −AT + L₀ᵀ(Gφ)`** a.e. when `φ ≥ −A` a.e., under a one-sided gap. -/
theorem neg_le_greenSol {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (transferOp₀ π lam hinv) c) {A : ℝ}
    {φ : L2Zero ℝ lam} (hφ : ∀ᵐ s ∂lam, -A ≤ (φ : X → ℝ) s) (T : ℕ) :
    ∀ᵐ s ∂lam, -(A * T) + ((transferOp₀ π lam hinv ^ T) (greenSol hinv φ) : X → ℝ) s
      ≤ (greenSol hinv φ : X → ℝ) s := by
  have hsum : ∀ n : ℕ, ∀ᵐ s ∂lam,
      -(A * n)
        ≤ ((∑ t ∈ Finset.range n, (transferOp₀ π lam hinv ^ t) φ : L2Zero ℝ lam) : X → ℝ) s := by
    intro n
    induction n with
    | zero =>
      filter_upwards [Lp.coeFn_zero ℝ 2 lam] with s hs
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      filter_upwards [ih, neg_le_transferOp₀_pow hinv hφ n, Lp.coeFn_add
        ((∑ t ∈ Finset.range n, (transferOp₀ π lam hinv ^ t) φ : L2Zero ℝ lam) : Lp ℝ 2 lam)
        ((transferOp₀ π lam hinv ^ n) φ : Lp ℝ 2 lam)] with s h1 h2 h3
      rw [Submodule.coe_add, h3, Pi.add_apply, Nat.cast_succ]
      linarith
  have h := greenSol_eq_sum_add hinv hc hgap φ T
  filter_upwards [hsum T, Lp.coeFn_add
    ((∑ t ∈ Finset.range T, (transferOp₀ π lam hinv ^ t) φ : L2Zero ℝ lam) : Lp ℝ 2 lam)
    ((transferOp₀ π lam hinv ^ T) (greenSol hinv φ) : Lp ℝ 2 lam)] with s h1 h2
  rw [← Submodule.coe_add, ← h] at h2
  rw [h2, Pi.add_apply]; linarith

omit [IsProbabilityMeasure lam] in
/-- **The tail of an `L²` function below `−s`**: `∫(−r − s)⁺ dλ ≤ ‖r‖₂²/(4s)`, in the form
`‖r‖₂² ≤ 4sδ`, `s ≥ 0`, gives `≤ δ`. -/
theorem lintegral_neg_sub_le (r : Lp ℝ 2 lam) {s δ : ℝ} (hs : 0 ≤ s)
    (h : ‖r‖ ^ 2 ≤ 4 * s * δ) :
    ∫⁻ x, ENNReal.ofReal (-(r : X → ℝ) x - s) ∂lam ≤ ENNReal.ofReal δ := by
  have hsq : ∫⁻ x, ENNReal.ofReal ((r : X → ℝ) x ^ 2) ∂lam = ENNReal.ofReal (‖r‖ ^ 2) := by
    rw [← eLpNorm_two_sq_eq_lintegral, Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top r)]
  rcases hs.eq_or_lt with rfl | hs
  · have h0 : ‖r‖ = 0 := by
      have : ‖r‖ ^ 2 ≤ 0 := by simpa using h
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    rw [norm_eq_zero] at h0
    have h1 : ∀ᵐ x ∂lam, (r : X → ℝ) x = 0 := by rw [h0]; exact Lp.coeFn_zero ℝ 2 lam
    rw [lintegral_congr_ae (g := fun _ => 0) (h1.mono fun x hx => by simp only [hx]; simp)]
    simp
  · have hpt : ∀ x, ENNReal.ofReal (-(r : X → ℝ) x - s)
        ≤ ENNReal.ofReal (1 / (4 * s)) * ENNReal.ofReal ((r : X → ℝ) x ^ 2) := fun x => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((r : X → ℝ) x + 2 * s)]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; exact h

/-- **The clipped Green flow** `(π, (Gφ + m)⁺ λ)`. -/
def clippedGreenFlow (φ : L2Zero ℝ lam) (m : ℝ) : GenerativeFlow X where
  policy := π
  outflow := lam.withDensity fun x => ENNReal.ofReal ((greenSol hinv φ : X → ℝ) x + m)
  isMarkovKernel_policy := inferInstance
  isFiniteMeasure_outflow := isFiniteMeasure_withDensity_ofReal
    ((Markov.integrable_of_Lp _).add (integrable_const m)).2

/-- **The defect of the clipped Green flow**: a one-sided gap, `F_init, F_term ≪ λ` finite,
`φ = f_init − f_term`, `n = (Gφ + m)⁻`: if `∫n dλ ≤ δ`, `δ ≥ 0`, then both errors have mass at most
`δ`, and `F_out(𝒮) ≤ m + δ`. In the proof, flow matching holds up to `n`:
`F_init + F_out π + nλ = F_term + F_out + (nλ)π`. -/
theorem clippedGreenFlow_spec {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (transferOp₀ π lam hinv) c)
    {Finit Fterm : Measure X} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam)
    (hterm : Fterm ≪ lam) {φ : L2Zero ℝ lam} (hφ : (φ : X → ℝ) =ᵐ[lam] densityDiff lam Finit Fterm)
    (m : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∫⁻ x, ENNReal.ofReal (-((greenSol hinv φ : X → ℝ) x + m)) ∂lam ≤ ENNReal.ofReal δ) :
    initialError π (clippedGreenFlow hinv φ m).outflow Finit Fterm Set.univ ≤ ENNReal.ofReal δ ∧
    terminalError π (clippedGreenFlow hinv φ m).outflow Finit Fterm Set.univ ≤ ENNReal.ofReal δ ∧
    (clippedGreenFlow hinv φ m).outflow Set.univ ≤ ENNReal.ofReal (m + δ) := by
  set g : X → ℝ := (greenSol hinv φ : X → ℝ) with hg
  have hgm : Measurable g := (Lp.stronglyMeasurable _).measurable
  have hgi : Integrable g lam := Markov.integrable_of_Lp _
  have hg0 : ∫ x, g x ∂lam = 0 := mem_L2Zero_iff.1 (greenSol hinv φ).2
  have hhi : Integrable (fun x => g x + m) lam := hgi.add (integrable_const m)
  set Fout := (clippedGreenFlow hinv φ m).outflow with hFout
  have hFout' : Fout = lam.withDensity fun x => ENNReal.ofReal (g x + m) := rfl
  set N := lam.withDensity fun x => ENNReal.ofReal (-(g x + m)) with hN
  haveI : IsFiniteMeasure N := isFiniteMeasure_withDensity_ofReal hhi.neg.2
  have hNu : N Set.univ ≤ ENNReal.ofReal δ := by
    rw [hN, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hδ
  have hacF : Fout ≪ lam := withDensity_absolutelyContinuous _ _
  have hacN : N ≪ lam := withDensity_absolutelyContinuous _ _
  have hπac : ∀ μ : Measure X, μ ≪ lam → μ.bind π ≪ lam := fun μ hμ => by
    have := pushIter_ac_of_bind_ac π (Measure.absolutelyContinuous_of_le hinv.le) hμ 1
    simpa [pushIter] using this
  -- flow matching up to the clipped part
  have hbal : Finit + Fout.bind π + N = Fterm + Fout + N.bind π := by
    have hl : Finit + Fout.bind π + N ≪ lam := (hinit.add_left (hπac _ hacF)).add_left hacN
    have hr : Fterm + Fout + N.bind π ≪ lam := (hterm.add_left hacF).add_left (hπac _ hacN)
    rw [← Measure.withDensity_rnDeriv_eq _ lam hl, ← Measure.withDensity_rnDeriv_eq _ lam hr]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_add (Finit + Fout.bind π) N lam,
      Measure.rnDeriv_add Finit (Fout.bind π) lam,
      Measure.rnDeriv_add (Fterm + Fout) (N.bind π) lam,
      Measure.rnDeriv_add Fterm Fout lam, Measure.rnDeriv_withDensity lam
        (f := fun x => ENNReal.ofReal (g x + m)) (hgm.add_const m).ennreal_ofReal,
      Measure.rnDeriv_withDensity lam (f := fun x => ENNReal.ofReal (-(g x + m)))
        (hgm.add_const m).neg.ennreal_ofReal,
      transfer_add_const hinv hgi m, greenSol_sub_transfer hinv hc hgap φ, hφ,
      Measure.rnDeriv_lt_top Finit lam, Measure.rnDeriv_lt_top Fterm lam,
      Measure.rnDeriv_lt_top (Fout.bind π) lam, Measure.rnDeriv_lt_top (N.bind π) lam]
      with x a1 a2 a3 a4 a5 a6 a7 a8 a9 t1 t2 t3 t4
    rw [a1, a3, Pi.add_apply, Pi.add_apply, a2, a4, Pi.add_apply, Pi.add_apply]
    rw [← hFout'] at a5
    rw [a5, a6]
    have a7' : ((Fout.bind π).rnDeriv lam x).toReal - ((N.bind π).rnDeriv lam x).toReal
        = transfer π lam 1 g x + m := a7
    rw [a9, densityDiff, ← hg] at a8
    refine (ENNReal.toReal_eq_toReal_iff'
      (by simp [t1.ne, t3.ne]) (by simp [t2.ne, t4.ne])).1 ?_
    rw [ENNReal.toReal_add (by simp [t1.ne, t3.ne]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add t1.ne t3.ne, ENNReal.toReal_add (by simp [t2.ne]) t4.ne,
      ENNReal.toReal_add t2.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal',
      ENNReal.toReal_ofReal']
    have h5 : max (g x + m) 0 - max (-(g x + m)) 0 = g x + m := by
      rcases le_total 0 (g x + m) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (Measure.le_iff'.1 (Measure.sub_le_of_le_add ?_) _) hNu
    change Fterm + Fout ≤ N + (Finit + Fout.bind π)
    rw [add_comm N, hbal]; exact Measure.le_add_right le_rfl
  · refine le_trans (Measure.le_iff'.1 (Measure.sub_le_of_le_add (d := N.bind π) ?_) _) ?_
    · change Finit + Fout.bind π ≤ N.bind π + (Fterm + Fout)
      rw [add_comm (N.bind π), ← hbal]; exact Measure.le_add_right le_rfl
    · rw [bind_univ]; exact hNu
  · have hn : ∫ x, max (-(g x + m)) 0 ∂lam ≤ δ := by
      have hmm : Measurable fun x => max (-(g x + m)) 0 :=
        (hgm.add_const m).neg.max measurable_const
      rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => max (-(g x + m)) 0)
        (ae_of_all _ fun x => le_max_right (-(g x + m)) 0) hmm.aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal hδ0 (le_trans (le_of_eq ?_) hδ)
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    have hp : Integrable (fun x => max (-(g x + m)) 0) lam := hhi.neg.pos_part
    rw [hFout', withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x, ENNReal.ofReal (g x + m) ∂lam
        ≤ ∫⁻ x, ENNReal.ofReal ((g x + m) + max (-(g x + m)) 0) ∂lam :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
            linarith [le_max_right (-(g x + m)) 0])
      _ = ENNReal.ofReal (∫ x, ((g x + m) + max (-(g x + m)) 0) ∂lam) :=
          (ofReal_integral_eq_lintegral_ofReal (hhi.add hp) (ae_of_all _ fun x => by
            have := le_max_left (-(g x + m)) 0
            change 0 ≤ g x + m + max (-(g x + m)) 0; linarith)).symm
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add hhi hp, integral_add hgi (integrable_const m), hg0]
        simp only [integral_const, probReal_univ, one_smul, zero_add]
        linarith

/-- **(3) The clipped Green flow as a sampler.** `λ` a probability, `π` Markov, `λπ = λ`, a norm gap
`‖L₀‖ ≤ 1 − g` on `L²₀(λ)`, `g > 0`; probabilities `F_init, F_term ≪ λ` with
`φ = f_init − f_term ∈ L²(λ)`, `φ ≥ −A` a.e., `‖φ‖₂ ≤ V`. For every split `T ∈ ℕ`, `s ≥ 0` with
`((1 − g)ᵀ V/g)² ≤ 2sε`, `ε ≥ 0`, the outflow `(Gφ + AT + s)⁺ λ` is `ε`-flow-matching
(`IsQuantSampler`: `TV(s_τ, F_term) ≤ ε`) at length budget `AT + s + ε/2`, so
`𝔼τ ≤ AT + s + 1 + ε`. -/
theorem isQuantSampler_clippedGreenFlow {g : ℝ} (hg0 : 0 < g)
    (hgap : NormGap (transferOp₀ π lam hinv) (1 - g)) {Finit Fterm : Measure X}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] (hinit : Finit ≪ lam)
    (hterm : Fterm ≪ lam) (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) {A V : ℝ}
    (hA : ∀ᵐ x ∂lam, -A ≤ densityDiff lam Finit Fterm x)
    (hV : (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal ≤ V) (T : ℕ) {s ε : ℝ} (hs : 0 ≤ s)
    (hε : 0 ≤ ε) (hT : ((1 - g) ^ T * V / g) ^ 2 ≤ 2 * s * ε) :
    IsQuantSampler (clippedGreenFlow hinv (densityDiffL2 hinit hterm
        (by rw [measure_univ, measure_univ]) hL2) (A * T + s)) lam Finit Fterm (ENNReal.ofReal ε)
      (ENNReal.ofReal (A * T + s + ε / 2)) := by
  set φ := densityDiffL2 hinit hterm (by rw [measure_univ, measure_univ]) hL2 with hφdef
  have hφ : (φ : X → ℝ) =ᵐ[lam] densityDiff lam Finit Fterm := coeFn_densityDiffL2 _ _ _ _
  have hc1 : 1 - g < 1 := by linarith
  have h1 : OneSidedGap (transferOp₀ π lam hinv) (1 - g) := NormGap.oneSidedGap hgap
  have hc0 : 0 ≤ 1 - g := (norm_nonneg (transferOp₀ π lam hinv)).trans hgap
  have hφV : ‖φ‖ ≤ V := by
    refine le_trans (le_of_eq ?_) hV
    rw [Submodule.coe_norm]; exact Lp.norm_toLp _ hL2
  set r := (transferOp₀ π lam hinv ^ T) (greenSol hinv φ) with hr
  have hrn : ‖(r : Lp ℝ 2 lam)‖ ≤ (1 - g) ^ T * V / g := by
    have h2 := norm_greenSol_le hinv hc1 h1 φ
    rw [sub_sub_cancel] at h2
    have h3 : ‖transferOp₀ π lam hinv ^ T‖ ≤ (1 - g) ^ T :=
      (norm_opPow_le _ T).trans (pow_le_pow_left₀ (norm_nonneg (transferOp₀ π lam hinv)) hgap T)
    calc ‖r‖ ≤ ‖transferOp₀ π lam hinv ^ T‖ * ‖greenSol hinv φ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 - g) ^ T * (V / g) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = _ := by ring
  have hδ : ∫⁻ x, ENNReal.ofReal (-((greenSol hinv φ : X → ℝ) x + (A * T + s))) ∂lam
      ≤ ENNReal.ofReal (ε / 2) := by
    refine le_trans (lintegral_mono_ae ?_)
      (lintegral_neg_sub_le (r : Lp ℝ 2 lam) hs (δ := ε / 2) ?_)
    · filter_upwards [neg_le_greenSol hinv hc1 h1 (A := A) (φ := φ)
        (by filter_upwards [hφ, hA] with x h2 h3; rwa [h2]) T] with x hx
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · refine (pow_le_pow_left₀ (norm_nonneg _) hrn 2).trans (hT.trans (le_of_eq (by ring)))
  obtain ⟨e1, e2, e3⟩ := clippedGreenFlow_spec hinv hc1 h1 hinit hterm hφ (A * T + s)
    (by positivity) hδ
  refine isQuantSampler_of_errors_le _ (withDensity_absolutelyContinuous _ _) e3 ?_
  refine (add_le_add e1 e2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- `1 − f_term ≥ −(M − 1)` a.e. for `F_term ≤ Mλ`. -/
theorem neg_le_densityDiff_self {Fterm : Measure X} {M : ℝ≥0} (hM : Fterm ≤ (M : ℝ≥0∞) • lam) :
    ∀ᵐ x ∂lam, -((M : ℝ) - 1) ≤ densityDiff lam lam Fterm x := by
  filter_upwards [ae_toReal_rnDeriv_le (K := M) hM, Measure.rnDeriv_self lam] with x hx h1
  rw [densityDiff, h1, ENNReal.toReal_one]; linarith

omit [IsProbabilityMeasure lam] in
/-- `𝔼τ ≤ B + 1 + ε/2` in real numbers. -/
theorem IsQuantSampler.lintegral_stopTime_le {F : GenerativeFlow X} {Finit Fterm : Measure X}
    {ε B : ℝ} (h : IsQuantSampler F lam Finit Fterm (ENNReal.ofReal ε) (ENNReal.ofReal B))
    (hε : 0 ≤ ε) (hB : 0 ≤ B) :
    ∫⁻ ω, (stopTime ω : ℝ≥0∞)
        ∂(F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm))
      ≤ ENNReal.ofReal (B + 1 + ε / 2) := by
  refine h.2.2.2.2.1.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hB one_pos.le,
    ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- A probability `≤ Mλ`, `λ` a probability, forces `M ≥ 1`. -/
theorem one_le_of_le_smul {ν : Measure X} [IsProbabilityMeasure ν] {M : ℝ≥0}
    (h : ν ≤ (M : ℝ≥0∞) • lam) : 1 ≤ M := by
  have h1 := h Set.univ
  simpa using h1

omit [IsProbabilityMeasure lam] in
/-- `(1/(2g)) log(1/x) ≤ T` gives `((1 − g)ᵀ)² ≤ x`, `0 < g ≤ 1`, `x > 0`. -/
theorem one_sub_pow_sq_le {g x : ℝ} (hg0 : 0 < g) (hg1 : 0 ≤ 1 - g) (hx : 0 < x) {T : ℕ}
    (h : 1 / (2 * g) * Real.log (1 / x) ≤ T) : ((1 - g) ^ T) ^ 2 ≤ x := by
  have h1 := mul_one_sub_pow_le (a := 1) (ε := x) zero_le_one hg0 hg1 hx (n := T * 2) (by
    push_cast
    calc 1 / g * Real.log (1 / x) = 1 / (2 * g) * Real.log (1 / x) * 2 := by field_simp
      _ ≤ T * 2 := by gcongr)
  rwa [one_mul, pow_mul] at h1

/-- **(3) No `log M`, any source.** `λ` a probability, `π` Markov, `λπ = λ`, `‖L₀‖ ≤ 1 − g` on
`L²₀(λ)`, `g > 0`; probabilities `F_init ≪ λ` with `φ = f_init − f_term ∈ L²(λ)` and `F_term ≤ Mλ`;
`ε > 0`: an outflow is `ε`-flow-matching at length budget
`M(1/g + ⌈log(‖φ‖₂²/(2Mgε))/(2g)⌉) + ε/2`. -/
theorem hasQuantSampler_clipped {g : ℝ} (hg0 : 0 < g)
    (hgap : NormGap (transferOp₀ π lam hinv) (1 - g)) {Finit Fterm : Measure X}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] (hinit : Finit ≪ lam) {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • lam) (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) {ε : ℝ}
    (hε : 0 < ε) :
    HasQuantSampler π lam Finit Fterm (ENNReal.ofReal ε) (ENNReal.ofReal
      (M * (1 / g + ⌈1 / (2 * g) * Real.log
        ((eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal ^ 2 / (2 * M * g * ε))⌉₊)
        + ε / 2)) := by
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le one_pos (by exact_mod_cast one_le_of_le_smul hM)
  have hterm : Fterm ≪ lam := Measure.absolutelyContinuous_of_le_smul hM
  have hg1 : 0 ≤ 1 - g := (norm_nonneg (transferOp₀ π lam hinv)).trans hgap
  set V := (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal with hV
  set T := ⌈1 / (2 * g) * Real.log (V ^ 2 / (2 * M * g * ε))⌉₊ with hT
  have hA : ∀ᵐ x ∂lam, -(M : ℝ) ≤ densityDiff lam Finit Fterm x := by
    filter_upwards [ae_toReal_rnDeriv_le (K := M) hM] with x hx
    have := ENNReal.toReal_nonneg (a := Finit.rnDeriv lam x)
    rw [densityDiff]; linarith
  have hk : V ^ 2 * (1 - g) ^ (T * 2) ≤ 2 * M * g * ε :=
    mul_one_sub_pow_le (sq_nonneg _) hg0 hg1 (by positivity) (by
      push_cast
      calc 1 / g * Real.log (V ^ 2 / (2 * M * g * ε))
          = 1 / (2 * g) * Real.log (V ^ 2 / (2 * M * g * ε)) * 2 := by field_simp
        _ ≤ T * 2 := by gcongr; exact Nat.le_ceil _)
  have h := isQuantSampler_clippedGreenFlow hinv hg0 hgap hinit hterm hL2 hA le_rfl T
    (s := M / g) (by positivity) hε.le (by
      rw [div_pow, mul_pow, ← pow_mul, div_le_iff₀ (by positivity)]
      calc (1 - g) ^ (T * 2) * V ^ 2 = V ^ 2 * (1 - g) ^ (T * 2) := mul_comm _ _
        _ ≤ 2 * M * g * ε := hk
        _ = _ := by field_simp)
  exact ⟨_, rfl, h.mono (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))⟩

/-- `‖f_init − f_term‖₂² ≤ 2M` for two probabilities `≤ Mλ`. -/
theorem eLpNorm_densityDiff_le_sqrt_two {Finit Fterm : Measure X} [IsProbabilityMeasure Finit]
    [IsProbabilityMeasure Fterm] {M : ℝ≥0} (h0 : Finit ≤ (M : ℝ≥0∞) • lam)
    (h1 : Fterm ≤ (M : ℝ≥0∞) • lam) : MemLp (densityDiff lam Finit Fterm) 2 lam ∧
      (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal ≤ Real.sqrt (2 * M) := by
  have hmem := memLp_densityDiff_of_le (lam := lam) (K := M) h0 h1
  refine ⟨hmem, ?_⟩
  have hsq : ∫ s, densityDiff lam Finit Fterm s ^ 2 ∂lam ≤ 2 * M := by
    calc ∫ s, densityDiff lam Finit Fterm s ^ 2 ∂lam
        ≤ ∫ s, (M * (Finit.rnDeriv lam s).toReal + M * (Fterm.rnDeriv lam s).toReal) ∂lam := by
          refine integral_mono_ae hmem.integrable_sq
            ((Measure.integrable_toReal_rnDeriv.const_mul _).add
              (Measure.integrable_toReal_rnDeriv.const_mul _)) ?_
          filter_upwards [ae_toReal_rnDeriv_le (K := M) h0, ae_toReal_rnDeriv_le (K := M) h1]
            with s a b
          have a0 := ENNReal.toReal_nonneg (a := Finit.rnDeriv lam s)
          have b0 := ENNReal.toReal_nonneg (a := Fterm.rnDeriv lam s)
          simp only [densityDiff]
          nlinarith [mul_nonneg a0 b0, mul_nonneg a0 (sub_nonneg.2 a),
            mul_nonneg b0 (sub_nonneg.2 b)]
      _ = 2 * M := by
          rw [integral_add (Measure.integrable_toReal_rnDeriv.const_mul _)
            (Measure.integrable_toReal_rnDeriv.const_mul _), integral_const_mul, integral_const_mul,
            Measure.integral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le_smul h0),
            Measure.integral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le_smul h1)]
          simp; ring
  have hN2 : (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal ^ 2
      = ∫ s, densityDiff lam Finit Fterm s ^ 2 ∂lam := by
    rw [← ENNReal.toReal_pow, eLpNorm_two_sq_eq_lintegral,
      ← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
        (ae_of_all _ fun s => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun s => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (hN2.le.trans hsq)

/-- **(3) No `log M`, the planned form**: same `λ, π, g`; probabilities `F_init, F_term ≤ Mλ`;
`ε > 0`: some outflow has `TV(s_τ, F_term) ≤ ε` (`IsQuantSampler`) and
`𝔼τ ≤ 1 + ε + M(1/g + ⌈log(1/(εg))/(2g)⌉)`. No `εg ≤ 1` is needed (`⌈·⌉ = 0` for a negative
number). -/
theorem hasQuantSampler_clipped_bounded {g : ℝ} (hg0 : 0 < g)
    (hgap : NormGap (transferOp₀ π lam hinv) (1 - g)) {Finit Fterm : Measure X}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] {M : ℝ≥0}
    (hMi : Finit ≤ (M : ℝ≥0∞) • lam) (hM : Fterm ≤ (M : ℝ≥0∞) • lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : GenerativeFlow X, F.policy = π ∧
      IsQuantSampler F lam Finit Fterm (ENNReal.ofReal ε) (ENNReal.ofReal
        (M * (1 / g + ⌈1 / (2 * g) * Real.log (1 / (ε * g))⌉₊) + ε / 2)) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞)
          ∂(F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm))
        ≤ ENNReal.ofReal (1 + ε + M * (1 / g + ⌈1 / (2 * g) * Real.log (1 / (ε * g))⌉₊)) := by
  have hinit : Finit ≪ lam := Measure.absolutelyContinuous_of_le_smul hMi
  have hterm : Fterm ≪ lam := Measure.absolutelyContinuous_of_le_smul hM
  have hg1 : 0 ≤ 1 - g := (norm_nonneg (transferOp₀ π lam hinv)).trans hgap
  obtain ⟨hL2, hV⟩ := eLpNorm_densityDiff_le_sqrt_two hMi hM
  set T := ⌈1 / (2 * g) * Real.log (1 / (ε * g))⌉₊ with hT
  have hA : ∀ᵐ x ∂lam, -(M : ℝ) ≤ densityDiff lam Finit Fterm x := by
    filter_upwards [ae_toReal_rnDeriv_le (K := M) hM] with x hx
    have := ENNReal.toReal_nonneg (a := Finit.rnDeriv lam x)
    rw [densityDiff]; linarith
  have hk : ((1 - g) ^ T) ^ 2 ≤ ε * g :=
    one_sub_pow_sq_le hg0 hg1 (by positivity) (Nat.le_ceil _)
  have h := isQuantSampler_clippedGreenFlow hinv hg0 hgap hinit hterm hL2 hA hV T
    (s := M / g) (by positivity) hε.le (by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
      calc ((1 - g) ^ T) ^ 2 * (2 * M) ≤ ε * g * (2 * M) := by gcongr
        _ = _ := by field_simp)
  have h' := h.mono (B' := ENNReal.ofReal (M * (1 / g + T) + ε / 2))
    (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  exact ⟨_, rfl, h', (h'.lintegral_stopTime_le hε.le (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))⟩

/-- **(3) No `log M`, from `F_init = λ`**: same `λ, π, g`; any probability `F_term ≤ Mλ`; `ε > 0`:
some outflow has `TV(s_τ, F_term) ≤ ε` (`IsQuantSampler`) and
`𝔼τ ≤ 1 + ε + (M − 1)(1/g + ⌈log(1/(2εg))/(2g)⌉)`. -/
theorem hasQuantSampler_clipped_uniform {g : ℝ} (hg0 : 0 < g)
    (hgap : NormGap (transferOp₀ π lam hinv) (1 - g)) {Fterm : Measure X}
    [IsProbabilityMeasure Fterm] {M : ℝ≥0} (hM : Fterm ≤ (M : ℝ≥0∞) • lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : GenerativeFlow X, F.policy = π ∧
      IsQuantSampler F lam lam Fterm (ENNReal.ofReal ε) (ENNReal.ofReal
        ((M - 1) * (1 / g + ⌈1 / (2 * g) * Real.log (1 / (2 * ε * g))⌉₊) + ε / 2)) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞)
          ∂(F.pathLaw lam (virtualTerm F.policy F.outflow lam Fterm))
        ≤ ENNReal.ofReal
          (1 + ε + (M - 1) * (1 / g + ⌈1 / (2 * g) * Real.log (1 / (2 * ε * g))⌉₊)) := by
  have hM1 : 0 ≤ (M : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast one_le_of_le_smul hM)
  have hterm : Fterm ≪ lam := Measure.absolutelyContinuous_of_le_smul hM
  have hg1 : 0 ≤ 1 - g := (norm_nonneg (transferOp₀ π lam hinv)).trans hgap
  obtain ⟨hL2, hV⟩ := eLpNorm_densityDiff_self_le lam Fterm hM
  set T := ⌈1 / (2 * g) * Real.log (1 / (2 * ε * g))⌉₊ with hT
  have hk : ((1 - g) ^ T) ^ 2 ≤ 2 * ε * g :=
    one_sub_pow_sq_le hg0 hg1 (by positivity) (Nat.le_ceil _)
  have h := isQuantSampler_clippedGreenFlow hinv hg0 hgap .rfl hterm hL2
    (neg_le_densityDiff_self hM) hV T (s := (M - 1) / g) (by positivity) hε.le (by
      rw [div_pow, mul_pow, Real.sq_sqrt hM1, div_le_iff₀ (by positivity)]
      calc ((1 - g) ^ T) ^ 2 * ((M : ℝ) - 1) ≤ 2 * ε * g * (M - 1) := by gcongr
        _ = _ := by field_simp)
  have h' := h.mono (B' := ENNReal.ofReal ((M - 1) * (1 / g + T) + ε / 2))
    (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  exact ⟨_, rfl, h', (h'.lintegral_stopTime_le hε.le (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))⟩

end Upper

/-! ## (3) The numbers at the minimal four moves -/

section Numbers

/-- The gap of the uniform kernel at the minimal four moves, every translation:
`‖L₀‖ ≤ 1 − 1807/94400` on `L²₀(λ)` (`EGF.hasUniformTorusGap_minimalMoves_sharp`;
`EGF.minimalMoves_normGap_transferOp₀_sharp` with `1 − 1807/94400` for `92593/94400`). -/
theorem normGap_minimalMoves (b : Fin 4 → UnitAddTorus (Fin 2)) :
    NormGap (transferOp₀ (torusUniformKernel minimalMoves b) volume
      (bind_torusUniformKernel isUnit_det_minimalMoves b)) (1 - 1807 / 94400) :=
  hasUniformTorusGap_minimalMoves_sharp.normGap_transferOp₀ b

set_option exponentiation.threshold 1000 in
/-- `9 c⁴⁴⁴/g² ≤ 2 · 230.5 · 10⁻²` and `20 c⁴⁸⁰/g² ≤ 2 · 255.3 · 10⁻²`, `c = 1 − g`,
`g = 1807/94400`. -/
theorem worked_split :
    ((1 - 1807 / 94400 : ℝ) ^ 222) ^ 2 * 9 / (1807 / 94400) ^ 2 ≤ 2 * (461 / 2) * (1 / 100) ∧
    ((1 - 1807 / 94400 : ℝ) ^ 240) ^ 2 * 20 / (1807 / 94400) ^ 2
      ≤ 2 * (2553 / 10) * (1 / 100) := by
  constructor <;> norm_num

/-- **(3) The worked number from `F_init = λ`**: minimal four moves, uniform weights `1/4`, every
translation, any probability `F_term ≤ 10λ`, `ε = 1/100`: some flow (in the proof, the
clipped Green flow at the split `T = 222`, `s = 230.5`) has `TV(s_τ, F_term) ≤ 1/100` and
**`𝔼τ ≤ 2229.51`** (`2961.005` in `EGF.minimalMoves_worked_sharp`, same data). -/
theorem minimalMoves_worked_clipped (b : Fin 4 → UnitAddTorus (Fin 2))
    (Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Fterm]
    (hM : Fterm ≤ (10 : ℝ≥0∞) • volume) :
    ∃ F : GenerativeFlow (UnitAddTorus (Fin 2)), F.policy = torusUniformKernel minimalMoves b ∧
      IsQuantSampler F volume volume Fterm (ENNReal.ofReal (1 / 100))
        (ENNReal.ofReal (2228 + 101 / 200)) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞)
          ∂(F.pathLaw volume (virtualTerm F.policy F.outflow volume Fterm))
        ≤ ENNReal.ofReal (2229 + 51 / 100) := by
  have hM' : Fterm ≤ ((10 : ℝ≥0) : ℝ≥0∞) • volume := by simpa using hM
  obtain ⟨hL2, hV⟩ := norm_densityDiff_le_three volume Fterm hM
  have h := isQuantSampler_clippedGreenFlow _ (by norm_num) (normGap_minimalMoves b) .rfl
    (Measure.absolutelyContinuous_of_le_smul hM) hL2 (neg_le_densityDiff_self hM') hV 222
    (s := 461 / 2) (ε := 1 / 100) (by norm_num) (by norm_num)
    (le_trans (le_of_eq (by rw [div_pow, mul_pow]; norm_num)) worked_split.1)
  have h' := h.mono (B' := ENNReal.ofReal (2228 + 101 / 200))
    (ENNReal.ofReal_le_ofReal (by norm_num))
  exact ⟨_, rfl, h', (h'.lintegral_stopTime_le (by norm_num) (by norm_num)).trans
    (ENNReal.ofReal_le_ofReal (by norm_num))⟩

/-- **(3) The worked number from any source `≤ 10λ`**: minimal four moves, uniform weights, every
translation, probabilities `F_init, F_term ≤ 10λ`, `ε = 1/100`: some flow (in the proof, the
clipped Green flow at the split `T = 240`, `s = 255.3`) has `TV(s_τ, F_term) ≤ 1/100` and
**`𝔼τ ≤ 2656.31`**. -/
theorem minimalMoves_worked_clipped_bounded (b : Fin 4 → UnitAddTorus (Fin 2))
    (Finit Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Finit]
    [IsProbabilityMeasure Fterm] (hMi : Finit ≤ (10 : ℝ≥0∞) • volume)
    (hM : Fterm ≤ (10 : ℝ≥0∞) • volume) :
    ∃ F : GenerativeFlow (UnitAddTorus (Fin 2)), F.policy = torusUniformKernel minimalMoves b ∧
      IsQuantSampler F volume Finit Fterm (ENNReal.ofReal (1 / 100))
        (ENNReal.ofReal (2655 + 61 / 200)) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞)
          ∂(F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm))
        ≤ ENNReal.ofReal (2656 + 31 / 100) := by
  have hM' : Fterm ≤ ((10 : ℝ≥0) : ℝ≥0∞) • volume := by simpa using hM
  have hMi' : Finit ≤ ((10 : ℝ≥0) : ℝ≥0∞) • volume := by simpa using hMi
  obtain ⟨hL2, hV⟩ := eLpNorm_densityDiff_le_sqrt_two hMi' hM'
  have hA : ∀ᵐ x ∂volume, -(10 : ℝ) ≤ densityDiff volume Finit Fterm x := by
    filter_upwards [ae_toReal_rnDeriv_le (K := 10) hM'] with x hx
    have := ENNReal.toReal_nonneg (a := Finit.rnDeriv volume x)
    have hx' : (Fterm.rnDeriv volume x).toReal ≤ 10 := by simpa using hx
    rw [densityDiff]; linarith
  have h := isQuantSampler_clippedGreenFlow _ (by norm_num) (normGap_minimalMoves b)
    (Measure.absolutelyContinuous_of_le_smul hMi) (Measure.absolutelyContinuous_of_le_smul hM) hL2
    hA hV 240 (s := 2553 / 10) (ε := 1 / 100) (by norm_num) (by norm_num)
    (le_trans (le_of_eq (by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; norm_num)) worked_split.2)
  have h' := h.mono (B' := ENNReal.ofReal (2655 + 61 / 200))
    (ENNReal.ofReal_le_ofReal (by norm_num))
  exact ⟨_, rfl, h', (h'.lintegral_stopTime_le (by norm_num) (by norm_num)).trans
    (ENNReal.ofReal_le_ofReal (by norm_num))⟩

set_option exponentiation.threshold 1000 in
/-- The step counts of the closed forms at `ε = 1/100`, `g = 1807/94400`:
`⌈log(1/(εg))/(2g)⌉ ≤ 224` and `⌈log(1/(2εg))/(2g)⌉ ≤ 206`. -/
theorem ceil_clipped :
    ⌈1 / (2 * (1807 / 94400)) * Real.log (1 / (1 / 100 * (1807 / 94400)))⌉₊ ≤ 224 ∧
    ⌈1 / (2 * (1807 / 94400)) * Real.log (1 / (2 * (1 / 100) * (1807 / 94400)))⌉₊ ≤ 206 := by
  have l2 := Real.log_two_lt_d9
  constructor
  · have h : Real.log ((9440000 / 1807 : ℝ) ^ 25) ≤ Real.log ((2 : ℝ) ^ 309) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    rw [Nat.ceil_le, show (1 / (1 / 100 * (1807 / 94400)) : ℝ) = 9440000 / 1807 by norm_num]
    push_cast at h ⊢
    norm_num at l2 h ⊢; linarith
  · have h : Real.log ((4720000 / 1807 : ℝ) ^ 25) ≤ Real.log ((2 : ℝ) ^ 284) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    rw [Nat.ceil_le, show (1 / (2 * (1 / 100) * (1807 / 94400)) : ℝ) = 4720000 / 1807 by norm_num]
    push_cast at h ⊢
    norm_num at l2 h ⊢; linarith

/-- **(3) Linear in `M`, in numbers**: minimal four moves, uniform weights `1/4`, every translation,
`ε = 1/100`, any probability `F_term ≤ Mλ`. From `F_init = λ` some flow has
`TV(s_τ, F_term) ≤ 1/100` and `𝔼τ ≤ 1.01 + 258.25 (M − 1)`; from any probability `F_init ≤ Mλ`
some flow has the same and `𝔼τ ≤ 1.01 + 276.25 M` (`≤ 2764` at `M = 10`). -/
theorem minimalMoves_linear (b : Fin 4 → UnitAddTorus (Fin 2))
    (Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Fterm] {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • volume) :
    (∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fhat : Measure (UnitAddTorus (Fin 2))),
      F.policy = torusUniformKernel minimalMoves b ∧
      tvDist ((F.pathLaw volume Fhat).map sampledState) Fterm ≤ ENNReal.ofReal (1 / 100) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fhat)
        ≤ ENNReal.ofReal (101 / 100 + 1033 / 4 * (M - 1))) ∧
    ∀ (Finit : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Finit],
      Finit ≤ (M : ℝ≥0∞) • volume →
      ∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fhat : Measure (UnitAddTorus (Fin 2))),
        F.policy = torusUniformKernel minimalMoves b ∧
        tvDist ((F.pathLaw Finit Fhat).map sampledState) Fterm ≤ ENNReal.ofReal (1 / 100) ∧
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fhat)
          ≤ ENNReal.ofReal (101 / 100 + 1105 / 4 * M) := by
  obtain ⟨c1, c2⟩ := ceil_clipped
  have c1' : ((⌈1 / (2 * (1807 / 94400)) * Real.log (1 / (1 / 100 * (1807 / 94400)))⌉₊ : ℕ) : ℝ)
      ≤ 224 := by exact_mod_cast c1
  have c2' : ((⌈1 / (2 * (1807 / 94400))
      * Real.log (1 / (2 * (1 / 100) * (1807 / 94400)))⌉₊ : ℕ) : ℝ) ≤ 206 := by exact_mod_cast c2
  have hM1 : 0 ≤ (M : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast one_le_of_le_smul hM)
  constructor
  · obtain ⟨F, hF, hQ, hE⟩ := hasQuantSampler_clipped_uniform _ (by norm_num)
      (normGap_minimalMoves b) hM (ε := 1 / 100) (by norm_num)
    refine ⟨F, _, hF, hQ.2.2.2.2.2.1, hE.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have := mul_le_mul_of_nonneg_left (add_le_add_right c2' (1 / (1807 / 94400) : ℝ)) hM1
    norm_num at this ⊢; linarith
  · intro Finit _ hMi
    obtain ⟨F, hF, hQ, hE⟩ := hasQuantSampler_clipped_bounded _ (by norm_num)
      (normGap_minimalMoves b) hMi hM (ε := 1 / 100) (by norm_num)
    refine ⟨F, _, hF, hQ.2.2.2.2.2.1, hE.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have := mul_le_mul_of_nonneg_left (add_le_add_right c1' (1 / (1807 / 94400) : ℝ)) M.coe_nonneg
    norm_num at this ⊢; linarith

end Numbers

/-! ## (4) Both sides -/

section TwoSides

/-- **(4) The centred square, both sides, every `M`.** Minimal four moves, uniform weights `1/4`,
**zero translations**, `F_init = λ`, target `λ(· | square)` of density `M ≥ 1` on its square,
`ε > 0`, `1/M ≤ 1 − ε`. Left: every flow with this policy, whatever its outflow and stopping
density, that is within `ε` of the target. Right: one constructed flow, within `ε` of it. -/
theorem square_two_sided {M : ℝ≥0} (hM : 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε)
    (hε : 1 / (M : ℝ) ≤ 1 - ε) :
    (∀ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
      F.policy = torusUniformKernel minimalMoves 0 →
      tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget M) ≤ ENNReal.ofReal ε →
      ENNReal.ofReal (1 + (4 * M * (1 - ε - 1 / M) ^ 2 + (1 - ε - 1 / M) / 2))
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)) ∧
    ∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
      F.policy = torusUniformKernel minimalMoves 0 ∧
      tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget M) ≤ ENNReal.ofReal ε ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)
        ≤ ENNReal.ofReal (1 + ε + (M - 1) * (1 / (1807 / 94400)
          + ⌈1 / (2 * (1807 / 94400)) * Real.log (1 / (2 * ε * (1807 / 94400)))⌉₊)) := by
  refine ⟨fun F Fterm hF hTV => square_lintegral_stopTime_ge hM F hF Fterm hε0.le hε hTV, ?_⟩
  obtain ⟨hP, hle, -⟩ := squareTarget_spec hM
  obtain ⟨F, hF, hQ, hE⟩ := hasQuantSampler_clipped_uniform _ (by norm_num)
    (normGap_minimalMoves 0) hle hε0
  exact ⟨F, _, hF, hQ.2.2.2.2.2.1, hE⟩

/-- **(4) Side by side at `M = 10`, `ε = 1/100`.** Minimal four moves, uniform weights `1/4`,
**zero translations**, `F_init = λ`, target `λ(· | square)` of density `10` on its square.
Every flow with this policy within `1/100` of the target has **`𝔼τ ≥ 33.129`**; one of them has
**`𝔼τ ≤ 2229.51`**; and a step budget `t ≥ 1` within `1/100` has `t ≥ 73`. -/
theorem square_side_by_side :
    (∀ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
      F.policy = torusUniformKernel minimalMoves 0 →
      (tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget 10)
          ≤ ENNReal.ofReal (1 / 100) →
        ENNReal.ofReal (33 + 129 / 1000)
          ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)) ∧
      ∀ t : ℕ, 1 ≤ t → tvDist ((F.pathLaw volume Fterm).map (truncatedSample t)) (squareTarget 10)
        ≤ ENNReal.ofReal (1 / 100) → 73 ≤ t) ∧
    ∃ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
      F.policy = torusUniformKernel minimalMoves 0 ∧
      tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget 10)
        ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (33 + 129 / 1000)
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)
        ≤ ENNReal.ofReal (2229 + 51 / 100) := by
  have hM : (1 : ℝ≥0) ≤ 10 := by norm_num
  have low : ∀ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
      F.policy = torusUniformKernel minimalMoves 0 →
      tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget 10)
        ≤ ENNReal.ofReal (1 / 100) →
      ENNReal.ofReal (33 + 129 / 1000)
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := fun F Fterm hF hTV =>
    le_trans (ENNReal.ofReal_le_ofReal (by norm_num))
      (square_lintegral_stopTime_ge hM F hF Fterm (by norm_num) (by norm_num) hTV)
  refine ⟨fun F Fterm hF => ⟨low F Fterm hF, fun t ht hTV => ?_⟩, ?_⟩
  · have h := square_step_budget_ge hM F hF Fterm (by norm_num) ht hTV
    have h' : ((72 : ℕ) : ℝ) < t := lt_of_lt_of_le (by norm_num) h
    exact Nat.cast_lt.1 h'
  · obtain ⟨hP, hle, -⟩ := squareTarget_spec hM
    obtain ⟨F, hF, hQ, hE⟩ := minimalMoves_worked_clipped 0 (squareTarget 10) (by simpa using hle)
    exact ⟨F, _, hF, hQ.2.2.2.2.2.1, low F _ hF hQ.2.2.2.2.2.1, hE⟩

variable {S : Type*} [MeasurableSpace S]

/-- **The least expected sampling time of a policy** `π` from `F_init = λ` to within `ε` of `ν` in
total variation: the infimum of `𝔼τ` over all outflows and all stopping densities (`∞` if none
comes within `ε`). -/
def leastTime (π : Kernel S S) (lam ν : Measure S) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (F : GenerativeFlow S) (Fterm : Measure S) (_ : F.policy = π)
    (_ : tvDist ((F.pathLaw lam Fterm).map sampledState) ν ≤ ε),
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw lam Fterm)

/-- **The cost of a policy at density `M`**: the supremum of `leastTime` over the probabilities
`ν ≤ Mλ` (`0` if there is none, i.e. for `M < 1` when `λ` is a probability). In `worstTime_isTheta`
it is read in `ℝ`: it is finite for `M ≥ 1` by `worstTime_two_sided`. -/
def worstTime (π : Kernel S S) (lam : Measure S) (ε : ℝ≥0∞) (M : ℝ≥0) : ℝ≥0∞ :=
  ⨆ (ν : Measure S) (_ : IsProbabilityMeasure ν) (_ : ν ≤ (M : ℝ≥0∞) • lam), leastTime π lam ν ε

/-- **(4) The cost of a fixed `λ`-preserving policy with a gap is linear in `M`**, in numbers: on
`𝕋^d`, `λπ = λ`, `‖L₀‖ ≤ 1 − g` on `L²₀(λ)`, `g > 0`, `F_init = λ`, `ε ∈ (0, 1]`, every `M ≥ 1`:
`(1 − ε)² M/2 + (1 − ε)/2 ≤ worstTime ≤ 1 + ε + (M − 1)(1/g + ⌈log(1/(2εg))/(2g)⌉)`. -/
theorem worstTime_two_sided {d : ℕ} [NeZero d]
    {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))} [IsMarkovKernel π]
    (hinv : volume.bind π = volume) {g : ℝ} (hg0 : 0 < g)
    (hgap : NormGap (transferOp₀ π volume hinv) (1 - g)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {M : ℝ≥0} (hM : 1 ≤ M) :
    ENNReal.ofReal ((1 - ε) ^ 2 * M / 2 + (1 - ε) / 2)
        ≤ worstTime π volume (ENNReal.ofReal ε) M ∧
      worstTime π volume (ENNReal.ofReal ε) M ≤ ENNReal.ofReal
        (1 + ε + (M - 1) * (1 / g + ⌈1 / (2 * g) * Real.log (1 / (2 * ε * g))⌉₊)) := by
  constructor
  · obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := d) hM
    refine le_trans ?_ (le_iSup₂_of_le (torusTarget d M) hP (le_iSup_of_le hle le_rfl))
    refine le_iInf fun F => le_iInf fun Fterm => le_iInf fun hF => le_iInf fun hTV => ?_
    exact (torus_factor_M_unavoidable hM F Fterm hε0.le hε1 hTV).1 (by rw [hF, hinv])
  · refine iSup₂_le fun ν hP => iSup_le fun hle => ?_
    obtain ⟨F, hF, hQ, hE⟩ := hasQuantSampler_clipped_uniform hinv hg0 hgap hle hε0
    exact (iInf₂_le_of_le F _ (iInf₂_le_of_le hF hQ.2.2.2.2.2.1 le_rfl)).trans hE

/-- **(4) The order in `M` is exactly `M`: no `log M`.** On `𝕋^d`, for every fixed Markov policy
`π` with `λπ = λ` and `‖L₀‖ ≤ 1 − g` on `L²₀(λ)`, `g > 0`, and every fixed `ε ∈ (0, 1)`, the least
expected sampling time from `F_init = λ` to the worst target `≤ Mλ` is `Θ(M)` as `M → ∞`. For
policies with a norm gap this answers for `M` the question left open in `EGF/Quant/LowerBound.lean`;
the constants depend on `g` and `ε`. -/
theorem worstTime_isTheta {d : ℕ} [NeZero d]
    {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))} [IsMarkovKernel π]
    (hinv : volume.bind π = volume) {g : ℝ} (hg0 : 0 < g)
    (hgap : NormGap (transferOp₀ π volume hinv) (1 - g)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (fun M : ℝ≥0 => (worstTime π volume (ENNReal.ofReal ε) M).toReal)
      =Θ[atTop] fun M : ℝ≥0 => (M : ℝ) := by
  set C : ℝ := 1 / g + ⌈1 / (2 * g) * Real.log (1 / (2 * ε * g))⌉₊ with hC
  have hC0 : 0 ≤ C := by positivity
  have h1ε : 0 < 1 - ε := by linarith
  constructor
  · refine Asymptotics.IsBigO.of_bound (1 + ε + C) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with M hM
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg M.coe_nonneg]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((worstTime_two_sided hinv hg0 hgap hε0 hε1.le hM).2.trans (ENNReal.ofReal_le_ofReal ?_))
    nlinarith
  · refine Asymptotics.IsBigO.of_bound (2 / (1 - ε) ^ 2) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with M hM
    obtain ⟨h1, h2⟩ := worstTime_two_sided hinv hg0 hgap hε0 hε1.le hM
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg M.coe_nonneg]
    have h3 := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2) h1
    rw [ENNReal.toReal_ofReal (by positivity)] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith

/-- **(4) at the minimal four moves**, uniform weights, every translation, `ε ∈ (0, 1)`. -/
theorem minimalMoves_worstTime_isTheta (b : Fin 4 → UnitAddTorus (Fin 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (fun M : ℝ≥0 => (worstTime (torusUniformKernel minimalMoves b) volume (ENNReal.ofReal ε)
      M).toReal) =Θ[atTop] fun M : ℝ≥0 => (M : ℝ) :=
  worstTime_isTheta _ (by norm_num) (normGap_minimalMoves b) hε0 hε1

end TwoSides

end

end EGF
