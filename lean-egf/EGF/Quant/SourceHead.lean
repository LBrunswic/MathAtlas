import EGF.BackwardPolicy
import EGF.Alpha.Conductance
import EGF.Quant.SharpConstants
import EGF.Quant.UniformCost
import EGF.Quant.ExactSteering

/-!
# One scalar head and a constant backward policy: a reversible forward policy, and every target from `λ` in `O(log M)` steps, at tied or untied inverses

`theo:backward_policy` — `main.tex:733` (statement `main.tex:733–739`, setting `main.tex:731–732`,
proof `main.tex:740–766`)

Target `T-egf-quant-source-head`. The label is not marked: see SCOPE.

> Let $(\ForwardPolicyStar,\Foutstar)$ as above, the induced Generative Flow on $\Statespace$ has
> a backward star policy given by
> $\BackwardPolicy^*(s) = \sum_{i=1}^p\backwardalpha^i(s) \delta_{\Phi_i^{-1}(s)}$,
> $\backwardalpha^i(s) = \frac{(\forwardalpha^if^*_\rightarrow)\circ \Phi_i^{-1}(s)|J_s {\Phi_i^{-1}}| }{ \finstar(s)}$,
> $\finstar = \sum_j (\forwardalpha^jf^*_\rightarrow)\circ \Phi_j^{-1}(s) |J_s {\Phi_j^{-1}}|$.
> (`main.tex:733–739`)

The formula is read backwards: fix the backward weights to constants `wᵢ` and take one function
`V = f_in`; which forward policy, and which targets?

**Hypotheses, by letter.** (S) `λ` a measure; `Φ₁, …, Φ_p` measurable bijections with measurable
inverse, preserving `λ` (so `|J| = 1`); constants `wᵢ ≥ 0`, `∑ wᵢ = 1`. (V) `V : 𝒮 → ℝ`
measurable, `≥ 0`, `λ`-integrable (`IsSourceHead`). (N) `λ` a probability and `‖P‖ ≤ 1 − g` on
`L²₀(λ)`, `g > 0`, where `P u = ∑ᵢ wᵢ u∘Φᵢ` (`headAvg`). (I) closed under inversion: an involution
`bar` of the indices with `Φ_{bar i} = Φᵢ⁻¹`, `w_{bar i} = wᵢ`; **used in (2) only**.

## What is proved (no `sorry`)

| | |
|---|---|
| `sourceFlow` | (S), (V): policy `αᵢ = wᵢ V∘Φᵢ/PV` (`wᵢ` where `PV = 0`), outflow `(PV)λ` |
| `inflowDensity_source`, `backwardWeight_source`, `isBackwardPolicy_sourceFlow` | (1) (S), (V): the printed `f_in` is `V`, the printed `βⁱ` is `wᵢ` where `V > 0`, and `∑ᵢ wᵢ δ_{Φᵢ⁻¹}` is a backward policy |
| `eq_sourceFlow_of_isBackwardPolicy` | (1) conversely, a flow with `F_in = Vλ` and that backward policy has the same `F_out`, and the same policy `F_out`-a.e. on each measurable set |
| `isFlowMatching_sourceFlow_iff` | (1) (S), (V), `λ` finite, `F_init, F_term ≪ λ` finite: flow matching iff `V − PV = f_term − f_init` a.e. |
| `sourceWeights_uniform_eq_softmax` | uniform `w`, `V > 0`: `α(x)` is the softmax of `log V(Φᵢ x)` |
| `sourceFlow_reversible`, `normGap_sourceHead` | (2) (S), (I), `V > 0`: reversible for `λ̂ ∝ V · PV · λ`, which has content if `V · PV` is `λ`-integrable (`V` bounded and `λ` finite suffice; otherwise `λ̂ = 0` in the Lean); if `0 < m ≤ V ≤ m'`, `λ ≠ 0` finite, `‖P‖ ≤ r`: transfer of norm `≤ 1 − (m/m')²(1 − r)` on `L²₀(λ̂)`; `sourceFlow_universalPolicy`: uniform `w`, `r < 1`, `λ` a probability: mixing, universal, ergodic |
| **`isQuantSampler_sourceFlow`** | (3) **principal.** (S), (N), `F_init = λ`, target density `0 ≤ f ≤ M`, `V = a + ∑_{t<T} Pᵗf`, `a ≥ 0`, `(1 − g)ᵀ√(M − 1) ≤ ε`: outflow mass exactly `a + T`, total defect `≤ ε`, `TV(s_τ, F_term) ≤ ε`, `𝔼τ ≤ 1 + ε/2 + a + T` |
| `sourceHead_steering` | (3) any probability `ν ≤ Mλ`, `T = ⌈log(√(M − 1)/ε)/g⌉`, `a ≤ V ≤ a + TM` |
| `sourceHeadFamily_eps_universal_from`, `sourceHeadFamily_subset_softmaxL2Family` | (5) `V` bounded, bounded below by a positive constant: every `ν ≤ Mλ` within any `ε > 0` **from `F_init = λ`**; for `wᵢ > 0` a subfamily of the softmax family |
| `torus_sourceHead`, **`minimalMoves_sourceHead`** | (4) `𝕋^d` at any translation with a gap; `𝕋²`, minimal four moves, **every** translation: `T = ⌈(94400/1807) log(√(M − 1)/ε)⌉` |
| `minimalMoves_sourceHead_continuous` | the same with `V`, `PV`, `αᵢ` continuous and `αᵢ ≥ a/(4(a + TM))`, when the density `f` is continuous |
| `minimalMoves_sourceHead_numbers`, `sourceHead_thousand` | `ε = 1/100`: `𝔼τ ≤ 297.01` at `M = 10`, `≤ 418.01` at `M = 1000`; lower bounds beside |
| `minimalMoves_sourceHead_two_sided` | target `torusTarget 2 M`: also `𝔼τ ≥ ((1 − ε)/2)(⌊log₄((1 − ε)M/2)⌋ + 1)` for the family |
| `minimalMoves_sourceHead_reversible`, `sourceHead_instance` | (2) at paired translations; all hypotheses of the principal theorem at one concrete `f`, `M`, `T` |

## Against the other constructions

`𝕋²`, minimal four moves, `F_init = λ`, `ν ≤ Mλ`, `ε = 1/100`; upper bounds on `𝔼τ` of one flow:

| | `M = 10` | `M = 1000` | inverses |
|---|---|---|---|
| uniform forward weights (`EGF.minimalMoves_worked_clipped`, `EGF.minimalMoves_linear`) | `2229.51` | `257993` | any `b` |
| this file | `297.01` | `418.01` | any `b` |
| potential flow (`EGF.minimalMoves_exact_steering_numbers`), exact, no `ε` | `16.34` | `111.7` | paired `b` |
| two scalar functions (`EGF.minimalMoves_twoHead_numbers`), exact | `147.5` | `269.3` | any `b` |

At `M = 1000` the separation is proved: every `λ`-preserving policy needs `𝔼τ ≥ 490.5` on
`torusTarget 2 1000`, and uniform forward weights at zero translations need `𝔼τ ≥ 3913.97` on the
centred square. At `M = 10` it is not: the known lower bound for the square is `33.129`
(`EGF.square_side_by_side`). At paired translations the potential flow is exact, with a smaller
proved bound, and it too is given by one scalar function. The differences: here the forward policy
needs no inverse move, so four independent translations are covered; the backward policy is fixed;
for `a > 0` the weights are bounded below, and they are continuous when `f` is. The policy itself is
known (SCOPE, prior work).

## Hypothesis checklist

| printed, or roadmap | here |
|---|---|
| `𝒮` a manifold, `Φᵢ` diffeomorphisms | ⚠ weakened: measurable space, measurable bijections |
| `λ ≪` Lebesgue | ⚠ strengthened: the moves preserve `λ` |
| forward weights `αⁱ(s)` given, `βⁱ` computed | ⚠ changed: `β = w` constant and `f_in = V` given, `α` computed |
| roadmap: moves closed under inversion, `w_{bar i} = wᵢ > 0` | ⚠ weakened: `wᵢ ≥ 0`, no inversion, except in (2) |
| (none) | ⚠ added in (3), (5): the norm gap (N), `F_init = λ`, `F_term ≤ Mλ`; (N) is discharged for the minimal four moves at every translation |

## SCOPE (disclosed)

Not marked: the printed theorem is certified in `EGF/BackwardPolicy.lean`; this file studies its
special case of constant `β`. No printed statement is contradicted; no corrections entry. `V`
depends on the target, through its density `f` and `T` averages of it; nothing says that training
finds it. Only `F_init = λ` is treated in (3)–(5). Any source of bounded density, with
`IsUniversalFamilyEps`, is in `EGF/Quant/SourceHeadGeneral.lean`
(`EGF.sourceHeadFamily_isUniversalFamilyEps`), at a length with a factor `M₀`, the bound on the
source density; on `𝕋^d`, from some sources to within a fixed total defect `ε < 1` of `λ`, the
outflow mass is of order `M₀` at least
(`EGF.torus_sourceFlow_outflow_ge`). The flows of (3) have an error `ε`: exactness is not claimed,
`isFlowMatching_sourceFlow_iff` says when it holds, and for the minimal four moves the family is
not exactly universal, at any translation
(`EGF.minimalSourceHeads_eps_universal_not_exact`). With two
scalar functions exactness holds between any two bounded densities, if some power of `P` contracts
`L²₀(λ)` (`EGF.isUniversalFamily_twoHeadFamily`, `EGF/Quant/TwoHeads.lean`).
The gap of (2) is tiny for concentrated targets
(for `V` as in (3), `m/m' ≥ a/(a + TM)` is all that is proved) and is **not** what (3) uses. The
lower bounds hold for the stated policies and targets only; the least `𝔼τ` is not determined, and
the two logarithmic constants of `minimalMoves_sourceHead_two_sided` differ. `S²` is not treated: no
unconditional gap is in the library.

**Prior work** (`references/egf-spectral-gap/SYNTHESIS.md`, Q12 (c) and Q13). *Policy: known.* The
flows with a frozen backward policy that preserves a finite measure and with a free inflow, on a
standard Borel space, are those of brunswic2026universality (preprint, v1, Theorems 8 and 20): any
two `Lᵖ` densities of equal mass, `1 ≤ p < ∞`, are joined up to an arbitrarily small residual if the
mixing sum on `Lᵖ` is finite, by the truncated Neumann series. Here the backward policy is
`∑ᵢ wᵢ δ_{Φᵢ⁻¹}`; under (N) the sum on `L²` is at most `1/g`. For `a = 0` the edge flow of (3) is
that of `T` steps by the `Φᵢ⁻¹` from the target, read backwards; only the visits agree, that
reversal depending on the time. For diffusions stopped at an exponential time the reversal is
itself an h-transform, by the Green potential of the target (christensen2026beyond, §3.4). For
Rubik's cube and two other puzzles, takano2023self learns the last move of a random scramble from
the state alone, and uses it for search. On finite graphs a positive backward policy determines the
forward policy and the flows (morozov2025revisiting, Lemma 3.4, Prop. 3.8), so (1) is detailed
balance with a frozen backward policy. (2): under (I), `wᵢ V(x) V(Φᵢ x)` is symmetric, as for the
walk of a weighted graph. *Length:* `T` is the usual bound on the `L²` mixing time from a density
`≤ M`, for a norm gap (montenegro2006mathematical, §2.3, finite chains). Not found in the literature
round of 2026-12-23: the bound of (3) for a stopped policy, and the gap transfer of (2) in this
form. "Not found" is not a claim of novelty.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-source-head` (`papers/egf/programme/roadmap.toml`). Nothing from GFNBounds.
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

noncomputable section

/-! ## (1) The class: a constant backward policy and a scalar `f_in = V` -/

section Defs

variable {X : Type*} {p : ℕ}

/-- `(PV)(x) = ∑ᵢ wᵢ V(Φᵢ x)`, the average of `V` over the destinations, everywhere defined. -/
def headAvg (w : Fin p → ℝ) (Φ : Fin p → X → X) (V : X → ℝ) (x : X) : ℝ := ∑ i, w i * V (Φ i x)

/-- **The edge flow of a source head** `V`: `Jᵢ(x) = wᵢ V(Φᵢ x)`. -/
def sourceEdge (w : Fin p → ℝ) (Φ : Fin p → X → X) (V : X → ℝ) (i : Fin p) (x : X) : ℝ :=
  w i * V (Φ i x)

/-- **The forward weights of a source head** `V ≥ 0`: `αᵢ(x) = wᵢ V(Φᵢ x)/(PV)(x)`
(`sourceWeights_eq`), and `wᵢ` where `(PV)(x) = 0`. -/
def sourceWeights (w : Fin p → ℝ) (Φ : Fin p → X → X) (V : X → ℝ) : Fin p → X → ℝ :=
  edgeWeights w (sourceEdge w Φ V)

variable {w : Fin p → ℝ} {Φ : Fin p → X → X} {V : X → ℝ}

theorem headAvg_nonneg (hw0 : ∀ i, 0 ≤ w i) (hV : ∀ x, 0 ≤ V x) (x : X) : 0 ≤ headAvg w Φ V x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hV _)

/-- `P` keeps lower bounds. -/
theorem le_headAvg (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {m : ℝ} (hV : ∀ x, m ≤ V x) (x : X) :
    m ≤ headAvg w Φ V x := by
  calc m = ∑ i, w i * m := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hV _) (hw0 i)

/-- `P` keeps upper bounds. -/
theorem headAvg_le (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {m : ℝ} (hV : ∀ x, V x ≤ m) (x : X) :
    headAvg w Φ V x ≤ m := by
  calc _ ≤ ∑ i, w i * m :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hV _) (hw0 i)
    _ = m := by rw [← Finset.sum_mul, hw1, one_mul]

theorem headAvg_pos (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hV : ∀ x, 0 < V x) (x : X) :
    0 < headAvg w Φ V x := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, w i ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hw1
    exact zero_ne_one hw1
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw0 j) (hV _).le)
    ⟨i, Finset.mem_univ i, mul_pos (lt_of_le_of_ne (hw0 i) (Ne.symm hi)) (hV _)⟩

/-- For `V > 0`: `αᵢ(x) = wᵢ V(Φᵢ x)/∑ⱼ wⱼ V(Φⱼ x)`. -/
theorem sourceWeights_eq (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hV : ∀ x, 0 < V x) (i : Fin p)
    (x : X) : sourceWeights w Φ V i x = w i * V (Φ i x) / headAvg w Φ V x :=
  if_pos (headAvg_pos hw0 hw1 hV x)

/-- **For uniform weights the policy is the softmax of the scores `log V(Φᵢ x)` of the
destinations**, `V > 0`: one scalar function, read at the `p` points `Φᵢ x`. -/
theorem sourceWeights_uniform_eq_softmax [NeZero p] (hV : ∀ x, 0 < V x) :
    sourceWeights (fun _ : Fin p => 1 / (p : ℝ)) Φ V
      = softmaxWeights fun i x => Real.log (V (Φ i x)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  funext i x
  rw [sourceWeights_eq burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight hV, headAvg,
    ← Finset.mul_sum, mul_div_mul_left _ _ (by positivity), softmaxWeights]
  simp only [Real.exp_log (hV _)]

/-- For any positive weights, the softmax of `log wᵢ + log V(Φᵢ x)`. -/
theorem sourceWeights_eq_softmax (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hV : ∀ x, 0 < V x) :
    sourceWeights w Φ V = softmaxWeights fun i x => Real.log (w i * V (Φ i x)) := by
  funext i x
  rw [sourceWeights_eq (fun i => (hw i).le) hw1 hV, headAvg, softmaxWeights]
  simp only [Real.exp_log (mul_pos (hw _) (hV _))]

/-- **The weights are bounded below**: `0 < m ≤ V ≤ m'` gives `αᵢ ≥ wᵢ m/m'`. -/
theorem le_sourceWeights (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {m m' : ℝ} (hm : 0 < m)
    (h : ∀ x, m ≤ V x) (h' : ∀ x, V x ≤ m') (i : Fin p) (x : X) :
    w i * (m / m') ≤ sourceWeights w Φ V i x := by
  have hV : ∀ x, 0 < V x := fun x => hm.trans_le (h x)
  rw [sourceWeights_eq hw0 hw1 hV, ← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg (hw0 i) (hV _).le) (mul_le_mul_of_nonneg_left (h _) (hw0 i))
    (headAvg_pos hw0 hw1 hV x) (headAvg_le hw0 hw1 h' x)

section Continuous

variable [TopologicalSpace X]

theorem continuous_headAvg (hΦ : ∀ i, Continuous (Φ i)) (hV : Continuous V) :
    Continuous (headAvg w Φ V) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (hV.comp (hΦ i))

/-- The weights are continuous when `V > 0` and the moves are. -/
theorem continuous_sourceWeights (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hΦ : ∀ i, Continuous (Φ i)) (hV : Continuous V) (hV0 : ∀ x, 0 < V x) (i : Fin p) :
    Continuous (sourceWeights w Φ V i) := by
  have e : sourceWeights w Φ V i = fun x => w i * V (Φ i x) / headAvg w Φ V x :=
    funext (sourceWeights_eq hw0 hw1 hV0 i)
  rw [e]
  exact (continuous_const.mul (hV.comp (hΦ i))).div (continuous_headAvg hΦ hV)
    fun x => (headAvg_pos hw0 hw1 hV0 x).ne'

end Continuous

end Defs

section Flow

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- **An admissible source head**: `V : X → ℝ` measurable, non-negative, `λ`-integrable. -/
structure IsSourceHead (lam : Measure X) (V : X → ℝ) : Prop where
  measurable : Measurable V
  nonneg : ∀ x, 0 ≤ V x
  integrable : Integrable V lam

variable {lam : Measure X} {w : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X} {V : X → ℝ}

theorem measurable_headAvg (hV : Measurable V) : Measurable (headAvg w (fun i => ⇑(Φ i)) V) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul (hV.comp (Φ i).measurable)

theorem IsSourceHead.of_bounds [IsFiniteMeasure lam] (hV : Measurable V) {m : ℝ}
    (h0 : ∀ x, 0 ≤ V x) (h : ∀ x, V x ≤ m) : IsSourceHead lam V :=
  ⟨hV, h0, Integrable.of_bound hV.aestronglyMeasurable m
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h x)⟩

theorem isEdgeFlow_sourceEdge (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hV : IsSourceHead lam V) : IsEdgeFlow lam (sourceEdge w (fun i => ⇑(Φ i)) V) where
  measurable i := measurable_const.mul (hV.measurable.comp (Φ i).measurable)
  nonneg i _ := mul_nonneg (hw0 i) (hV.nonneg _)
  integrable i := ((hΦ i).integrable_comp_of_integrable hV.integrable).const_mul (w i)

/-- `∫ PV dλ = ∫ V dλ`. -/
theorem integral_headAvg (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw1 : ∑ i, w i = 1)
    (hV : Integrable V lam) : ∫ x, headAvg w (fun i => ⇑(Φ i)) V x ∂lam = ∫ x, V x ∂lam := by
  have hi : ∀ i, Integrable (fun x => V (Φ i x)) lam := fun i =>
    (hΦ i).integrable_comp_of_integrable hV
  simp only [headAvg]
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul (w i)]
  simp only [integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ => by
    rw [(hΦ i).integral_comp (Φ i).measurableEmbedding V], ← Finset.sum_mul, hw1, one_mul]

variable (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
  (hV : IsSourceHead lam V)

/-- **The flow of a source head** `V`: policy `∑ᵢ αᵢ δ_{Φᵢ}`, `αᵢ = wᵢ V∘Φᵢ/PV`, star outflow
`(PV) λ`. -/
def sourceFlow : GenerativeFlow X := edgeFlow Φ hw0 hw1 (isEdgeFlow_sourceEdge hΦ hw0 hV)

theorem sourceFlow_outflow : (sourceFlow hΦ hw0 hw1 hV).outflow
    = lam.withDensity fun x => ENNReal.ofReal (headAvg w (fun i => ⇑(Φ i)) V x) := rfl

theorem isEGFPolicy_sourceFlow : IsEGFPolicy (sourceFlow hΦ hw0 hw1 hV).policy (fun i => ⇑(Φ i))
    (sourceWeights w (fun i => ⇑(Φ i)) V) :=
  isEGFPolicy_edgeFlow hw0 hw1 (isEdgeFlow_sourceEdge hΦ hw0 hV)

/-- The outflow mass is `∫ V dλ`. -/
theorem sourceFlow_outflow_univ :
    (sourceFlow hΦ hw0 hw1 hV).outflow Set.univ = ENNReal.ofReal (∫ x, V x ∂lam) := by
  rw [← integral_headAvg hΦ hw1 hV.integrable]
  exact edgeFlow_outflow_univ hw0 hw1 (isEdgeFlow_sourceEdge hΦ hw0 hV)

/-- `αᵢ(x) (PV)(x) = wᵢ V(Φᵢ x)`, everywhere. -/
theorem sourceWeights_mul_headAvg (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hw0 : ∀ i, 0 ≤ w i) (hV : IsSourceHead lam V) (i : Fin p) (x : X) :
    sourceWeights w (fun i => ⇑(Φ i)) V i x * headAvg w (fun i => ⇑(Φ i)) V x = w i * V (Φ i x) :=
  (isEdgeFlow_sourceEdge hΦ hw0 hV).edgeWeights_mul_sum i x

/-- The printed term `(αⁱ f_out)∘Φᵢ⁻¹` (`main.tex:736`) is `wᵢ V`. -/
theorem inflowTerm_source (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hV : IsSourceHead lam V) (i : Fin p) (s : X) :
    inflowTerm Φ (sourceWeights w (fun i => ⇑(Φ i)) V)
      (fun x => ENNReal.ofReal (headAvg w (fun i => ⇑(Φ i)) V x)) (fun _ _ => 1) i s
      = ENNReal.ofReal (w i) * ENNReal.ofReal (V s) := by
  rw [inflowTerm, mul_one, ← ENNReal.ofReal_mul
    ((isEGFPolicy_sourceFlow hΦ hw0 hw1 hV).weight_nonneg i _),
    sourceWeights_mul_headAvg hΦ hw0 hV, MeasurableEquiv.apply_symm_apply,
    ENNReal.ofReal_mul (hw0 i)]

/-- **(1) The printed star-inflow density** (`main.tex:737`) **is `V`**, everywhere. -/
theorem inflowDensity_source (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hV : IsSourceHead lam V) (s : X) :
    inflowDensity Φ (sourceWeights w (fun i => ⇑(Φ i)) V)
      (fun x => ENNReal.ofReal (headAvg w (fun i => ⇑(Φ i)) V x)) (fun _ _ => 1) s
      = ENNReal.ofReal (V s) := by
  rw [inflowDensity, Finset.sum_congr rfl fun i _ => inflowTerm_source hΦ hw0 hw1 hV i s,
    ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hw0 i, hw1, ENNReal.ofReal_one,
    one_mul]

/-- **(1) The printed backward weights** (`main.tex:736`) **are the constants `wᵢ`**, wherever
`V > 0`. -/
theorem backwardWeight_source (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hV : IsSourceHead lam V) (i : Fin p) {s : X} (hs : 0 < V s) :
    backwardWeight Φ (sourceWeights w (fun i => ⇑(Φ i)) V)
      (fun x => ENNReal.ofReal (headAvg w (fun i => ⇑(Φ i)) V x)) (fun _ _ => 1) i s = w i := by
  rw [backwardWeight, inflowTerm_source hΦ hw0 hw1 hV, inflowDensity_source hΦ hw0 hw1 hV,
    mul_div_assoc, ENNReal.div_self (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top, mul_one,
    ENNReal.toReal_ofReal (hw0 i)]

/-- **(1) `F_out π = V λ`**. -/
theorem inflow_sourceFlow :
    inflow (sourceFlow hΦ hw0 hw1 hV).policy (sourceFlow hΦ hw0 hw1 hV).outflow
      = lam.withDensity fun x => ENNReal.ofReal (V x) := by
  rw [(backward_policy_measurePreserving lam _ Φ hΦ (isEGFPolicy_sourceFlow hΦ hw0 hw1 hV)
    (measurable_headAvg hV.measurable).ennreal_ofReal rfl).1]
  congr 1
  funext s
  exact inflowDensity_source hΦ hw0 hw1 hV s

/-- **The constant backward policy** `B(y) = ∑ᵢ wᵢ δ_{Φᵢ⁻¹ y}`. -/
def constBackward (w : Fin p → ℝ) (Φ : Fin p → X ≃ᵐ X) : Kernel X X :=
  egfKernel (fun i => ⇑(Φ i).symm) (fun i _ => w i) (fun i => (Φ i).symm.measurable)
    fun _ => measurable_const

/-- **(1) The backward star policy is `∑ᵢ wᵢ δ_{Φᵢ⁻¹}`, with constant weights**
(`theo:backward_policy` at `|J| = 1`). -/
theorem isBackwardPolicy_sourceFlow : IsBackwardPolicy (sourceFlow hΦ hw0 hw1 hV).policy
    (sourceFlow hΦ hw0 hw1 hV).outflow (constBackward w Φ) := by
  intro A Y hA hY
  rw [inflow_sourceFlow, sourceFlow_outflow, setLIntegral_egf_eq lam Φ (fun _ _ => 1)
    (fun _ => measurable_const) (fun i => by rw [(hΦ i).map_eq]; exact withDensity_one.symm)
    (isEGFPolicy_sourceFlow hΦ hw0 hw1 hV) (measurable_headAvg hV.measurable).ennreal_ofReal hA hY,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hV.measurable.ennreal_ofReal
      ((constBackward w Φ).measurable_coe hA) hY]
  have hm : ∀ i, Measurable fun s : X =>
      A.indicator (1 : X → ℝ≥0∞) ((Φ i).symm s) * (ENNReal.ofReal (w i) * ENNReal.ofReal (V s)) :=
    fun i => ((measurable_const.indicator hA).comp (Φ i).symm.measurable).mul
      (measurable_const.mul hV.measurable.ennreal_ofReal)
  simp only [inflowTerm_source hΦ hw0 hw1 hV]
  rw [← lintegral_finsetSum _ fun i _ => hm i]
  refine lintegral_congr fun s => ?_
  rw [Pi.mul_apply, constBackward, egfKernel_apply_set _ _ _ hA, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **(1) Conversely, `V` and `w` determine the flow**: a generative flow of star inflow `Vλ` whose
backward policy is `∑ᵢ wᵢ δ_{Φᵢ⁻¹}` has the outflow of `sourceFlow`, and its policy up to
`F_out`-null sets, on each measurable set. This is the reversed parameterization (`f_in` trained,
backward weights frozen). -/
theorem eq_sourceFlow_of_isBackwardPolicy {F : GenerativeFlow X}
    (hin : inflow F.policy F.outflow = lam.withDensity fun x => ENNReal.ofReal (V x))
    (hB : IsBackwardPolicy F.policy F.outflow (constBackward w Φ)) :
    F.outflow = (sourceFlow hΦ hw0 hw1 hV).outflow ∧ ∀ Y, MeasurableSet Y →
      (fun x => F.policy x Y) =ᵐ[F.outflow] fun x => (sourceFlow hΦ hw0 hw1 hV).policy x Y := by
  have hB' := isBackwardPolicy_sourceFlow hΦ hw0 hw1 hV
  have key : ∀ A Y, MeasurableSet A → MeasurableSet Y → ∫⁻ x in A, F.policy x Y ∂F.outflow
      = ∫⁻ x in A, (sourceFlow hΦ hw0 hw1 hV).policy x Y ∂(sourceFlow hΦ hw0 hw1 hV).outflow :=
    fun A Y hA hY => by rw [← hB A Y hA hY, ← hB' A Y hA hY, hin, inflow_sourceFlow]
  have hout : F.outflow = (sourceFlow hΦ hw0 hw1 hV).outflow := by
    ext A hA
    simpa using key A Set.univ hA MeasurableSet.univ
  refine ⟨hout, fun Y hY => ?_⟩
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (F.policy.measurable_coe hY)
    ((sourceFlow hΦ hw0 hw1 hV).policy.measurable_coe hY) fun A hA _ => ?_
  rw [key A Y hA hY, hout]

/-- **(1) Flow matching is linear in `V`**: `F_init + F_out π = F_term + F_out` iff
`V − PV = f_term − f_init` a.e., for finite `F_init, F_term ≪ λ`. -/
theorem isFlowMatching_sourceFlow_iff [IsFiniteMeasure lam] {Finit Fterm : Measure X}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam) :
    (sourceFlow hΦ hw0 hw1 hV).IsFlowMatching Finit Fterm ↔
      ∀ᵐ x ∂lam, V x - headAvg w (fun i => ⇑(Φ i)) V x
        = (Fterm.rnDeriv lam x).toReal - (Finit.rnDeriv lam x).toReal := by
  have e : edgeDiv Φ (sourceEdge w (fun i => ⇑(Φ i)) V)
      = fun x => headAvg w (fun i => ⇑(Φ i)) V x - V x := by
    funext x
    simp only [edgeDiv, sourceEdge, MeasurableEquiv.apply_symm_apply]
    rw [← Finset.sum_mul, hw1, one_mul, headAvg]
  refine (isFlowMatching_edgeFlow_iff hw0 hw1 (isEdgeFlow_sourceEdge hΦ hw0 hV) hΦ hinit
    hterm).trans ?_
  rw [e]
  constructor <;> intro h <;> filter_upwards [h] with x hx
  · rw [densityDiff] at hx; linarith
  · rw [densityDiff]; linarith

end Flow

/-! ## (2) Reversibility and a gap -/

section Reversible

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- **The conductances of a source head**: `cᵢ(x) = wᵢ V(x) V(Φᵢ x)`. -/
def sourceCond (w : Fin p → ℝ) (Φ : Fin p → X → X) (V : X → ℝ) (i : Fin p) (x : X) : ℝ :=
  w i * (V x * V (Φ i x))

omit [MeasurableSpace X] in
theorem sum_sourceCond (w : Fin p → ℝ) (Φ : Fin p → X → X) (V : X → ℝ) (x : X) :
    ∑ i, sourceCond w Φ V i x = V x * headAvg w Φ V x := by
  rw [headAvg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [sourceCond]; ring

variable {lam : Measure X} {w : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X} {V : X → ℝ} {bar : Fin p → Fin p}

/-- **(2) The conductances are edge-symmetric** when the moves are closed under inversion,
`Φ_{bar i} = Φᵢ⁻¹`, `w_{bar i} = wᵢ`, and `V > 0`. -/
theorem isConductanceFamily_source (hbar : Function.Involutive bar)
    (hsymm : ∀ i x, Φ (bar i) x = (Φ i).symm x) (hwbar : ∀ i, w (bar i) = w i)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hVm : Measurable V) (hV : ∀ x, 0 < V x) :
    IsConductanceFamily bar Φ (sourceCond w (fun i => ⇑(Φ i)) V) where
  involutive := hbar
  symm_apply := hsymm
  measurable i := measurable_const.mul (hVm.mul (hVm.comp (Φ i).measurable))
  nonneg i x := mul_nonneg (hw0 i) (mul_nonneg (hV _).le (hV _).le)
  sum_pos x := by
    rw [sum_sourceCond]; exact mul_pos (hV x) (headAvg_pos hw0 hw1 hV x)
  edge_symm i x := by
    simp only [sourceCond]
    rw [hwbar, hsymm, MeasurableEquiv.symm_apply_apply, mul_comm (V (Φ i x))]

omit [MeasurableSpace X] in
theorem condWeights_source {Φ : Fin p → X → X} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hV : ∀ x, 0 < V x) : condWeights (sourceCond w Φ V) = sourceWeights w Φ V := by
  funext i x
  rw [condWeights, sum_sourceCond, sourceWeights_eq hw0 hw1 hV, sourceCond,
    show w i * (V x * V (Φ i x)) = V x * (w i * V (Φ i x)) by ring,
    mul_div_mul_left _ _ (hV x).ne']

variable (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
  (hV : IsSourceHead lam V)

/-- **(2) The policy of a source head is reversible**, for `λ̂ = V · PV · λ/∫ V · PV dλ`
(`condMeasure`): it is the policy of the conductances `wᵢ V(x) V(Φᵢ x)`. If `V · PV` is not
`λ`-integrable, the integral is `0` by convention, `λ̂ = 0`, and the last two claims are empty. -/
theorem sourceFlow_reversible (hbar : Function.Involutive bar)
    (hsymm : ∀ i x, Φ (bar i) x = (Φ i).symm x) (hwbar : ∀ i, w (bar i) = w i)
    (hV0 : ∀ x, 0 < V x) :
    (sourceFlow hΦ hw0 hw1 hV).policy
        = condKernel (isConductanceFamily_source hbar hsymm hwbar hw0 hw1 hV.measurable hV0) ∧
      (∀ x, condDensity lam (sourceCond w (fun i => ⇑(Φ i)) V) x
        = V x * headAvg w (fun i => ⇑(Φ i)) V x
          / ∫ y, V y * headAvg w (fun i => ⇑(Φ i)) V y ∂lam) ∧
      Kernel.IsReversible (sourceFlow hΦ hw0 hw1 hV).policy
        (condMeasure lam (sourceCond w (fun i => ⇑(Φ i)) V)) ∧
      (condMeasure lam (sourceCond w (fun i => ⇑(Φ i)) V)).bind (sourceFlow hΦ hw0 hw1 hV).policy
        = condMeasure lam (sourceCond w (fun i => ⇑(Φ i)) V) := by
  have hc := isConductanceFamily_source hbar hsymm hwbar hw0 hw1 hV.measurable hV0
  have e : (sourceFlow hΦ hw0 hw1 hV).policy = condKernel hc :=
    IsEGFPolicy.eq_condKernel hc (by
      rw [condWeights_source hw0 hw1 hV0]; exact isEGFPolicy_sourceFlow hΦ hw0 hw1 hV)
  refine ⟨e, fun x => ?_, ?_, ?_⟩
  · simp only [condDensity, sum_sourceCond]
  · rw [e]; exact isReversible_condKernel hc hΦ
  · rw [e]; exact invariant_condMeasure hc hΦ

/-- **(2) The gap**: `0 < m ≤ V ≤ m'` and `‖P‖ ≤ r` on `L²₀(λ)` give a transfer of norm
`≤ 1 − (m/m')²(1 − r)` on `L²₀(λ̂)`. -/
theorem normGap_sourceHead [IsFiniteMeasure lam] [NeZero lam] (hbar : Function.Involutive bar)
    (hsymm : ∀ i x, Φ (bar i) x = (Φ i).symm x) (hwbar : ∀ i, w (bar i) = w i)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hVm : Measurable V) {m m' : ℝ} (hm : 0 < m)
    (h : ∀ x, m ≤ V x) (h' : ∀ x, V x ≤ m') {r : ℝ} (hr : NormGap (markovOp₀ ℝ w hΦ) r) :
    let hc := isConductanceFamily_source hbar hsymm hwbar hw0 hw1 hVm fun x => hm.trans_le (h x)
    NormGap (transferOp₀ (condKernel hc) (condMeasure lam (sourceCond w (fun i => ⇑(Φ i)) V))
      (invariant_condMeasure hc hΦ)) (1 - (m / m') ^ 2 * (1 - r)) := by
  intro hc
  have hV : ∀ x, 0 < V x := fun x => hm.trans_le (h x)
  have hg := normGap_condKernel_of_weights (a := m ^ 2) (A := m' ^ 2) hc hΦ hw0 hw1 (by positivity)
    (fun i x => ?_) (fun x => ?_) hr
  · rwa [← div_pow] at hg
  · rw [sourceCond, mul_comm (m ^ 2), sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h x) (h _) hm.le (hV x).le) (hw0 i)
  · rw [sum_sourceCond, sq]
    exact mul_le_mul (h' x) (headAvg_le hw0 hw1 h' x) (headAvg_pos hw0 hw1 hV x).le
      ((hV x).le.trans (h' x))

/-- **(2) Uniform weights**: moreover the policy is summably `L²`-mixing, universal for `λ` (every
pair of probabilities `≪ λ`, within any `ε > 0`, by some bounded outflow density:
`IsUniversalPolicy`) and ergodic. -/
theorem sourceFlow_universalPolicy [IsProbabilityMeasure lam] [NeZero p]
    (hbar : Function.Involutive bar) (hsymm : ∀ i x, Φ (bar i) x = (Φ i).symm x) {m m' : ℝ}
    (hm : 0 < m) (h : ∀ x, m ≤ V x) (h' : ∀ x, V x ≤ m') {r : ℝ} (hr1 : r < 1)
    (hr : NormGap (markovOp₀ ℝ (fun _ : Fin p => (1 / p : ℝ)) hΦ) r) :
    let F := sourceFlow hΦ burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight hV
    IsSummablyL2Mixing F.policy lam ∧ IsUniversalPolicy lam F.policy ∧
      IsKernelErgodic F.policy lam := by
  intro F
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hV0 : ∀ x, 0 < V x := fun x => hm.trans_le (h x)
  have hc := isConductanceFamily_source (w := fun _ : Fin p => 1 / (p : ℝ)) hbar hsymm
    (fun _ => rfl) burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight hV.measurable hV0
  obtain ⟨-, -, -, -, -, -, -, -, -, a1, a2, a3⟩ := mixing_universal_condKernel (lam := lam)
    (a := 1 / p * m ^ 2) (A := 1 / p * m' ^ 2) hc hΦ (by positivity)
    (fun i x => mul_le_mul_of_nonneg_left (by
      rw [sq]; exact mul_le_mul (h x) (h _) hm.le (hV0 x).le) (by positivity))
    (fun i x => mul_le_mul_of_nonneg_left (by
      rw [sq]; exact mul_le_mul (h' x) (h' _) (hV0 _).le ((hV0 x).le.trans (h' x)))
      (by positivity)) hr1 hr
  rw [← (sourceFlow_reversible hΦ burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight hV
    hbar hsymm (fun _ => rfl) hV0).1] at a1 a2 a3
  exact ⟨a1, a2, a3⟩

end Reversible

/-! ## (3) From `F_init = λ` to every target -/

section Series

variable {X : Type*} {p : ℕ}

/-- `u_t = Pᵗ f`. -/
def headIter (w : Fin p → ℝ) (Φ : Fin p → X → X) (f : X → ℝ) (t : ℕ) : X → ℝ := (headAvg w Φ)^[t] f

/-- **The source head of a target density `f`**: `V = a + ∑_{t<T} Pᵗ f`. -/
def seriesHead (w : Fin p → ℝ) (Φ : Fin p → X → X) (f : X → ℝ) (a : ℝ) (T : ℕ) (x : X) : ℝ :=
  a + ∑ t ∈ Finset.range T, headIter w Φ f t x

variable {w : Fin p → ℝ} {Φ : Fin p → X → X} {f : X → ℝ}

theorem headIter_succ (t : ℕ) : headIter w Φ f (t + 1) = headAvg w Φ (headIter w Φ f t) :=
  Function.iterate_succ_apply' _ _ _

theorem headIter_mem (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {M : ℝ} (h0 : ∀ x, 0 ≤ f x)
    (hM : ∀ x, f x ≤ M) (t : ℕ) (x : X) : 0 ≤ headIter w Φ f t x ∧ headIter w Φ f t x ≤ M := by
  induction t generalizing x with
  | zero => exact ⟨h0 x, hM x⟩
  | succ t ih =>
    rw [headIter_succ]
    exact ⟨le_headAvg hw0 hw1 (fun y => (ih y).1) x, headAvg_le hw0 hw1 (fun y => (ih y).2) x⟩

/-- `a ≤ V ≤ a + TM`, everywhere. -/
theorem seriesHead_mem (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {M : ℝ} (h0 : ∀ x, 0 ≤ f x)
    (hM : ∀ x, f x ≤ M) (a : ℝ) (T : ℕ) (x : X) :
    a ≤ seriesHead w Φ f a T x ∧ seriesHead w Φ f a T x ≤ a + T * M := by
  have h := headIter_mem (Φ := Φ) hw0 hw1 h0 hM
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => (h t x).1),
    add_le_add_right ((Finset.sum_le_sum fun t _ => (h t x).2).trans (le_of_eq ?_)) a⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The Poisson equation up to `Pᵀf`**: `f + PV = V + Pᵀ f`, everywhere. -/
theorem add_headAvg_seriesHead (hw1 : ∑ i, w i = 1) (a : ℝ) (T : ℕ) (x : X) :
    f x + headAvg w Φ (seriesHead w Φ f a T) x = seriesHead w Φ f a T x + headIter w Φ f T x := by
  have e : headAvg w Φ (seriesHead w Φ f a T) x
      = a + ∑ t ∈ Finset.range T, headIter w Φ f (t + 1) x := by
    simp only [headAvg, seriesHead, mul_add, Finset.sum_add_distrib, headIter_succ]
    rw [← Finset.sum_mul, hw1, one_mul, Finset.sum_comm' (t' := Finset.univ)
      (s' := fun _ => Finset.range T) (by simp)]
    simp only [Finset.mul_sum]
  have h1 := Finset.sum_range_succ (fun t => headIter w Φ f t x) T
  have h2 := Finset.sum_range_succ' (fun t => headIter w Φ f t x) T
  have h3 : headIter w Φ f 0 x = f x := rfl
  rw [e, seriesHead]
  linarith

theorem continuous_seriesHead [TopologicalSpace X] (hΦ : ∀ i, Continuous (Φ i)) (hf : Continuous f)
    (a : ℝ) (T : ℕ) : Continuous (seriesHead w Φ f a T) := by
  have h : ∀ t, Continuous (headIter w Φ f t) := fun t => by
    induction t with
    | zero => exact hf
    | succ t ih => rw [headIter_succ]; exact continuous_headAvg hΦ ih
  exact continuous_const.add (continuous_finsetSum _ fun t _ => h t)

end Series

section Universal

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {lam : Measure X} [IsProbabilityMeasure lam]
  {w : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
  {f : X → ℝ}

omit [IsProbabilityMeasure lam] in
theorem measurable_headIter (hf : Measurable f) (t : ℕ) :
    Measurable (headIter w (fun i => ⇑(Φ i)) f t) := by
  induction t with
  | zero => exact hf
  | succ t ih => rw [headIter_succ]; exact measurable_headAvg ih

omit [IsProbabilityMeasure lam] in
theorem measurable_seriesHead (hf : Measurable f) (a : ℝ) (T : ℕ) :
    Measurable (seriesHead w (fun i => ⇑(Φ i)) f a T) :=
  measurable_const.add (Finset.measurable_sum _ fun t _ => measurable_headIter hf t)

/-- `V = a + ∑_{t<T} Pᵗf` is an admissible source head for `a ≥ 0` and `0 ≤ f ≤ M`. -/
theorem isSourceHead_seriesHead (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hf : Measurable f)
    {M : ℝ} (h0 : ∀ x, 0 ≤ f x) (hM : ∀ x, f x ≤ M) {a : ℝ} (ha : 0 ≤ a) (T : ℕ) :
    IsSourceHead lam (seriesHead w (fun i => ⇑(Φ i)) f a T) :=
  .of_bounds (measurable_seriesHead hf a T)
    (fun x => ha.trans (seriesHead_mem hw0 hw1 h0 hM a T x).1)
    fun x => (seriesHead_mem hw0 hw1 h0 hM a T x).2

include hΦ in
/-- `∫ V dλ = a + T` when `∫ f dλ = 1`. -/
theorem integral_seriesHead (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hf : Measurable f)
    {M : ℝ} (h0 : ∀ x, 0 ≤ f x) (hM : ∀ x, f x ≤ M) (hf1 : ∫ x, f x ∂lam = 1) (a : ℝ) (T : ℕ) :
    ∫ x, seriesHead w (fun i => ⇑(Φ i)) f a T x ∂lam = a + T := by
  have hi : ∀ t, Integrable (headIter w (fun i => ⇑(Φ i)) f t) lam := fun t =>
    (IsSourceHead.of_bounds (measurable_headIter hf t)
      (fun x => (headIter_mem hw0 hw1 h0 hM t x).1)
      fun x => (headIter_mem hw0 hw1 h0 hM t x).2).integrable
  have h1 : ∀ t, ∫ x, headIter w (fun i => ⇑(Φ i)) f t x ∂lam = 1 := fun t => by
    induction t with
    | zero => exact hf1
    | succ t ih => rw [headIter_succ, integral_headAvg hΦ hw1 (hi t), ih]
  simp only [seriesHead]
  rw [integral_add (integrable_const a) (integrable_finsetSum _ fun t _ => hi t),
    integral_finsetSum _ fun t _ => hi t]
  simp [h1]

omit [IsProbabilityMeasure lam] in
/-- `fλ` is a probability `≤ Mλ` for a probability density `0 ≤ f ≤ M`. -/
theorem withDensity_spec [IsFiniteMeasure lam] (hf : Measurable f) {M : ℝ≥0} (h0 : ∀ x, 0 ≤ f x)
    (hM : ∀ x, f x ≤ M) (hf1 : ∫ x, f x ∂lam = 1) :
    IsProbabilityMeasure (lam.withDensity fun x => ENNReal.ofReal (f x)) ∧
      (lam.withDensity fun x => ENNReal.ofReal (f x)) ≤ (M : ℝ≥0∞) • lam := by
  have hfi : Integrable f lam := (IsSourceHead.of_bounds hf h0 hM).integrable
  refine ⟨⟨?_⟩, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ h0), hf1, ENNReal.ofReal_one]
  · rw [← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x => ?_)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hM x)

/-- **`‖1 − Pᵀf‖₁ ≤ rᵀ √(M − 1)`** under the norm gap `‖P‖ ≤ r` on `L²₀(λ)`, for a probability
density `f ≤ M`. -/
theorem lintegral_abs_headIter_sub_one_le (hw1 : ∑ i, w i = 1) (hf : Measurable f) {M : ℝ≥0}
    (h0 : ∀ x, 0 ≤ f x) (hM : ∀ x, f x ≤ M) (hf1 : ∫ x, f x ∂lam = 1) {r : ℝ}
    (hr : NormGap (markovOp₀ ℝ w hΦ) r) (T : ℕ) :
    ∫⁻ x, ENNReal.ofReal |headIter w (fun i => ⇑(Φ i)) f T x - 1| ∂lam
      ≤ ENNReal.ofReal (r ^ T * Real.sqrt (M - 1)) := by
  have hr0 : 0 ≤ r := (norm_nonneg (markovOp₀ ℝ w hΦ)).trans hr
  obtain ⟨hP, hle⟩ := withDensity_spec (lam := lam) hf h0 hM hf1
  obtain ⟨φ, a1, -, a3⟩ := exists_centredDensity hle
  have hφ : (φ : X → ℝ) =ᵐ[lam] fun x => f x - 1 := by
    filter_upwards [a1, Measure.rnDeriv_withDensity lam hf.ennreal_ofReal] with x h1 h2
    rw [h1, h2, ENNReal.toReal_ofReal (h0 x)]
  have key : ∀ t : ℕ, ((markovOp₀ ℝ w hΦ ^ t) φ : X → ℝ)
      =ᵐ[lam] fun x => headIter w (fun i => ⇑(Φ i)) f t x - 1 := fun t => by
    induction t with
    | zero => simpa [headIter] using hφ
    | succ t ih =>
      have h1 : ∀ᵐ x ∂lam, ∀ i, ((markovOp₀ ℝ w hΦ ^ t) φ : X → ℝ) (Φ i x)
          = headIter w (fun i => ⇑(Φ i)) f t (Φ i x) - 1 :=
        ae_all_iff.2 fun i => (hΦ i).quasiMeasurePreserving.ae ih
      rw [pow_succ', mul_apply_eq_comp]
      filter_upwards [h1, coeFn_markovOp₀_real hΦ ((markovOp₀ ℝ w hΦ ^ t) φ)] with x h2 h3
      rw [h3, headIter_succ, headAvg]
      simp only [h2, mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
  set g : L2Zero ℝ lam := (markovOp₀ ℝ w hΦ ^ T) φ with hg
  calc _ = eLpNorm (g : X → ℝ) 1 lam := by
        rw [eLpNorm_one_eq_lintegral_enorm]
        refine lintegral_congr_ae ?_
        filter_upwards [key T] with x hx
        rw [hx, Real.enorm_eq_ofReal_abs]
    _ ≤ eLpNorm (g : X → ℝ) 2 lam :=
        eLpNorm_le_eLpNorm_of_exponent_le one_le_two (Lp.aestronglyMeasurable _)
    _ = ENNReal.ofReal ‖g‖ := by
        rw [Submodule.coe_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ((norm_markovOp₀_pow_apply_le hΦ hr T φ).trans ?_)
        gcongr

/-- **(3) Every target from `F_init = λ`, a scalar head and a constant backward policy.** `λ` a
probability, `Φᵢ` invertible `λ`-preserving moves, constant weights `wᵢ ≥ 0` of sum `1`, and
`‖P‖ ≤ r` on `L²₀(λ)`, `P u = ∑ᵢ wᵢ u∘Φᵢ` (**no closure under inversion, no symmetry**). For a
measurable `f`, `0 ≤ f ≤ M`, `∫ f dλ = 1`, `a ≥ 0`, `T` with `rᵀ √(M − 1) ≤ ε`, and
`V = a + ∑_{t<T} Pᵗf`, the flow of the source head `V`, run from `λ`, has total defect `≤ ε` to
`F_term = fλ` and outflow mass exactly `a + T`; `IsQuantSampler`: `τ < ∞` a.s.,
`𝔼τ ≤ a + T + 1 + ε/2`, `TV(s_τ, F_term) ≤ ε`, and the cost of stopping at any `t`. -/
theorem isQuantSampler_sourceFlow (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {r : ℝ}
    (hr : NormGap (markovOp₀ ℝ w hΦ) r) (hf : Measurable f) {M : ℝ≥0} (h0 : ∀ x, 0 ≤ f x)
    (hM : ∀ x, f x ≤ M) (hf1 : ∫ x, f x ∂lam = 1) {a : ℝ} (ha : 0 ≤ a) {T : ℕ} {ε : ℝ}
    (hT : r ^ T * Real.sqrt (M - 1) ≤ ε) :
    let F := sourceFlow hΦ hw0 hw1 (isSourceHead_seriesHead (lam := lam) (Φ := Φ) hw0 hw1 hf h0 hM
      ha T)
    F.outflow Set.univ = ENNReal.ofReal (a + T) ∧
      IsQuantSampler F lam lam (lam.withDensity fun x => ENNReal.ofReal (f x)) (ENNReal.ofReal ε)
        (ENNReal.ofReal (a + T)) := by
  intro F
  obtain ⟨hP, -⟩ := withDensity_spec (lam := lam) hf h0 hM hf1
  set V := seriesHead w (fun i => ⇑(Φ i)) f a T with hVdef
  have hV : IsSourceHead lam V := isSourceHead_seriesHead hw0 hw1 hf h0 hM ha T
  have hout : F.outflow Set.univ = ENNReal.ofReal (a + T) := by
    rw [← integral_seriesHead hΦ hw0 hw1 hf h0 hM hf1 a T]
    exact sourceFlow_outflow_univ hΦ hw0 hw1 hV
  refine ⟨hout, isQuantSampler_of_errors_le F (withDensity_absolutelyContinuous _ _) hout.le ?_⟩
  have hu := measurable_headIter (w := w) (Φ := Φ) hf T
  have hu0 := fun x => (headIter_mem (Φ := fun i => ⇑(Φ i)) hw0 hw1 h0 hM T x).1
  have hF1 : inflow F.policy F.outflow = lam.withDensity fun x => ENNReal.ofReal (V x) :=
    inflow_sourceFlow hΦ hw0 hw1 hV
  haveI : IsFiniteMeasure (lam.withDensity fun x =>
      ENNReal.ofReal (headIter w (fun i => ⇑(Φ i)) f T x)) :=
    isFiniteMeasure_withDensity_ofReal (IsSourceHead.of_bounds (lam := lam) hu hu0
      fun x => (headIter_mem hw0 hw1 h0 hM T x).2).integrable.2
  haveI : IsFiniteMeasure (lam.withDensity fun x => ENNReal.ofReal (V x)) :=
    isFiniteMeasure_withDensity_ofReal hV.integrable.2
  have hF2 : (lam.withDensity fun x => ENNReal.ofReal (f x)) + F.outflow
      = (lam.withDensity fun x => ENNReal.ofReal (headIter w (fun i => ⇑(Φ i)) f T x))
        + lam.withDensity fun x => ENNReal.ofReal (V x) := by
    change _ + lam.withDensity (fun x => ENNReal.ofReal (headAvg w (fun i => ⇑(Φ i)) V x)) = _
    rw [← withDensity_add_left hf.ennreal_ofReal, ← withDensity_add_left hu.ennreal_ofReal]
    congr 1
    funext x
    rw [Pi.add_apply, Pi.add_apply, ← ENNReal.ofReal_add (h0 x)
      (headAvg_nonneg hw0 hV.nonneg x), ← ENNReal.ofReal_add (hu0 x) (hV.nonneg x),
      add_headAvg_seriesHead hw1 a T x, add_comm]
  rw [errors_eq_tvMass, hF1, hF2]
  refine (tvMass_add_right_le _ _ _).trans ?_
  have h1 : tvMass (lam.withDensity fun _ => (1 : ℝ≥0∞))
      (lam.withDensity fun x => ENNReal.ofReal (headIter w (fun i => ⇑(Φ i)) f T x))
      ≤ ∫⁻ x, ENNReal.ofReal |headIter w (fun i => ⇑(Φ i)) f T x - 1| ∂lam := by
    refine (tvMass_withDensity_le lam measurable_const hu.ennreal_ofReal).trans
      (lintegral_mono fun x => ?_)
    simp only
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (hu0 x), ← ENNReal.ofReal_sub _ one_pos.le]
    rcases le_total (headIter w (fun i => ⇑(Φ i)) f T x) 1 with h | h
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonpos (sub_nonpos.2 h),
        neg_sub]
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_of_nonneg (sub_nonneg.2 h)]
  rw [show (fun _ : X => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] at h1
  exact h1.trans ((lintegral_abs_headIter_sub_one_le hΦ hw1 hf h0 hM hf1 hr T).trans
    (ENNReal.ofReal_le_ofReal hT))

/-- A probability `ν ≤ Mλ` has a density with values in `[0, M]`, everywhere. -/
theorem exists_bounded_density {ν : Measure X} [IsProbabilityMeasure ν] {M : ℝ≥0}
    (hν : ν ≤ (M : ℝ≥0∞) • lam) : ∃ f : X → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ M) ∧
      ∫ x, f x ∂lam = 1 ∧ ν = lam.withDensity fun x => ENNReal.ofReal (f x) := by
  have hm := Measure.measurable_rnDeriv ν lam
  have hac : ν ≪ lam := Measure.absolutelyContinuous_of_le_smul hν
  have hfm : Measurable fun x => min (ν.rnDeriv lam x).toReal M :=
    hm.ennreal_toReal.min measurable_const
  have h0 : ∀ x, 0 ≤ min (ν.rnDeriv lam x).toReal (M : ℝ) := fun x =>
    le_min ENNReal.toReal_nonneg M.coe_nonneg
  have e : ν = lam.withDensity fun x => ENNReal.ofReal (min (ν.rnDeriv lam x).toReal M) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν lam hac]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_toReal_rnDeriv_le (K := M) hν, Measure.rnDeriv_lt_top ν lam] with x h1 h2
    rw [min_eq_left h1, ENNReal.ofReal_toReal h2.ne]
  refine ⟨_, hfm, h0, fun x => min_le_right _ _, ?_, e⟩
  have h1 : ν Set.univ = 1 := measure_univ
  rw [e, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hfm.aestronglyMeasurable, h1,
    ENNReal.toReal_one]

/-- **(3) Any probability `ν ≤ Mλ`**, any number of steps `T` with `rᵀ √(M − 1) ≤ ε`: setting of
`isQuantSampler_sourceFlow`, for some measurable `V` with `a ≤ V ≤ a + TM`. -/
theorem sourceHead_steps (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {r : ℝ}
    (hr : NormGap (markovOp₀ ℝ w hΦ) r) {ν : Measure X} [IsProbabilityMeasure ν] {M : ℝ≥0}
    (hν : ν ≤ (M : ℝ≥0∞) • lam) {ε : ℝ} (hε : 0 ≤ ε) {a : ℝ} (ha : 0 ≤ a) {T : ℕ}
    (hT : r ^ T * Real.sqrt (M - 1) ≤ ε) :
    ∃ (V : X → ℝ) (hV : IsSourceHead lam V), (∀ x, a ≤ V x ∧ V x ≤ a + T * M) ∧
      let F := sourceFlow hΦ hw0 hw1 hV
      F.outflow Set.univ = ENNReal.ofReal (a + T) ∧
      IsQuantSampler F lam lam ν (ENNReal.ofReal ε) (ENNReal.ofReal (a + T)) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw lam (virtualTerm F.policy F.outflow lam ν))
        ≤ ENNReal.ofReal (1 + ε / 2 + a + T) := by
  obtain ⟨f, hf, h0, hM, hf1, rfl⟩ := exists_bounded_density hν
  obtain ⟨h1, h2⟩ := isQuantSampler_sourceFlow hΦ hw0 hw1 hr hf h0 hM hf1 ha hT
  refine ⟨_, isSourceHead_seriesHead hw0 hw1 hf h0 hM ha T, seriesHead_mem hw0 hw1 h0 hM a T, h1,
    h2, (h2.lintegral_stopTime_le hε (by positivity)).trans (le_of_eq ?_)⟩
  congr 1
  ring

/-- **(3) The logarithmic length, one scalar function.** `λ` a probability, `Φᵢ` invertible
`λ`-preserving moves, constant weights `wᵢ ≥ 0` of sum `1`, `‖P‖ ≤ 1 − g` on `L²₀(λ)`, `g > 0`. For
every probability `ν ≤ Mλ`, `ε > 0`, `a ≥ 0`, with `T = ⌈log(√(M − 1)/ε)/g⌉` (`0` if negative), some
measurable `V` with `a ≤ V ≤ a + TM` has a source-head flow (backward policy `∑ᵢ wᵢ δ_{Φᵢ⁻¹}`,
`isBackwardPolicy_sourceFlow`) which, run from `λ`, has total defect `≤ ε` to `ν`,
`TV(s_τ, ν) ≤ ε` and `𝔼τ ≤ 1 + ε/2 + a + T`. -/
theorem sourceHead_steering (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {g : ℝ} (hg : 0 < g)
    (hgap : NormGap (markovOp₀ ℝ w hΦ) (1 - g)) {ν : Measure X} [IsProbabilityMeasure ν] {M : ℝ≥0}
    (hν : ν ≤ (M : ℝ≥0∞) • lam) {ε : ℝ} (hε : 0 < ε) {a : ℝ} (ha : 0 ≤ a) :
    let T := ⌈1 / g * Real.log (Real.sqrt (M - 1) / ε)⌉₊
    ∃ (V : X → ℝ) (hV : IsSourceHead lam V), (∀ x, a ≤ V x ∧ V x ≤ a + T * M) ∧
      let F := sourceFlow hΦ hw0 hw1 hV
      F.outflow Set.univ = ENNReal.ofReal (a + T) ∧
      IsQuantSampler F lam lam ν (ENNReal.ofReal ε) (ENNReal.ofReal (a + T)) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw lam (virtualTerm F.policy F.outflow lam ν))
        ≤ ENNReal.ofReal (1 + ε / 2 + a + T) := by
  intro T
  refine sourceHead_steps hΦ hw0 hw1 hgap hν hε.le ha ?_
  rw [mul_comm]
  exact mul_one_sub_pow_le (Real.sqrt_nonneg _) hg ((norm_nonneg (markovOp₀ ℝ w hΦ)).trans hgap) hε
    (Nat.le_ceil _)

/-! ## (5) The family -/

omit [IsProbabilityMeasure lam] in
/-- **The source-head family** of the moves `Φ` and the constant weights `w`: the flows of policy
`∑ᵢ αᵢ δ_{Φᵢ}`, `αᵢ = wᵢ V∘Φᵢ/PV`, and star outflow `(PV)λ`, for `V` measurable with
`0 < m ≤ V ≤ m'`. -/
def sourceHeadFamily (lam : Measure X) (w : Fin p → ℝ) (Φ : Fin p → X ≃ᵐ X) :
    Set (GenerativeFlow X) :=
  {F | ∃ (V : X → ℝ) (m m' : ℝ), Measurable V ∧ 0 < m ∧ (∀ x, m ≤ V x ∧ V x ≤ m') ∧
    IsEGFPolicy F.policy (fun i => ⇑(Φ i)) (sourceWeights w (fun i => ⇑(Φ i)) V) ∧
    F.outflow = lam.withDensity fun x => ENNReal.ofReal (headAvg w (fun i => ⇑(Φ i)) V x)}

omit [IsProbabilityMeasure lam] in
theorem sourceFlow_mem_family (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {V : X → ℝ}
    (hV : IsSourceHead lam V) {m m' : ℝ} (hm : 0 < m) (h : ∀ x, m ≤ V x ∧ V x ≤ m') :
    sourceFlow hΦ hw0 hw1 hV ∈ sourceHeadFamily lam w Φ :=
  ⟨V, m, m', hV.measurable, hm, h, isEGFPolicy_sourceFlow hΦ hw0 hw1 hV, rfl⟩

omit [IsProbabilityMeasure lam] in
/-- Every flow of the family is `sourceFlow` of an admissible head. -/
theorem eq_sourceFlow_of_mem [IsFiniteMeasure lam] (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {F : GenerativeFlow X} (hF : F ∈ sourceHeadFamily lam w Φ) :
    ∃ (V : X → ℝ) (hV : IsSourceHead lam V), F = sourceFlow hΦ hw0 hw1 hV := by
  obtain ⟨V, m, m', hVm, hm, h, hπ, hout⟩ := hF
  have hV : IsSourceHead lam V :=
    .of_bounds hVm (fun x => hm.le.trans (h x).1) fun x => (h x).2
  refine ⟨V, hV, ?_⟩
  have h1 : F.policy = (sourceFlow hΦ hw0 hw1 hV).policy := by
    ext1 x
    rw [hπ.apply_eq, (isEGFPolicy_sourceFlow hΦ hw0 hw1 hV).apply_eq]
  have h2 : F.outflow = (sourceFlow hΦ hw0 hw1 hV).outflow := hout
  revert h1 h2
  generalize sourceFlow hΦ hw0 hw1 hV = G
  intro h1 h2
  cases F; cases G
  simp only at h1 h2
  subst h1 h2
  rfl

include hΦ in
omit [IsProbabilityMeasure lam] in
/-- **Every flow of the family has the constant backward policy** `∑ᵢ wᵢ δ_{Φᵢ⁻¹}`. -/
theorem isBackwardPolicy_of_mem_family [IsFiniteMeasure lam] (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {F : GenerativeFlow X} (hF : F ∈ sourceHeadFamily lam w Φ) :
    IsBackwardPolicy F.policy F.outflow (constBackward w Φ) := by
  obtain ⟨V, hV, rfl⟩ := eq_sourceFlow_of_mem hΦ hw0 hw1 hF
  exact isBackwardPolicy_sourceFlow hΦ hw0 hw1 hV

omit [IsProbabilityMeasure lam] in
/-- **The family lies in the softmax family of the same moves** (`softmaxL2Family`), `wᵢ > 0`. -/
theorem sourceHeadFamily_subset_softmaxL2Family [IsFiniteMeasure lam] (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) : sourceHeadFamily lam w Φ ⊆ softmaxL2Family lam Φ := by
  rintro F ⟨V, m, m', hVm, hm, h, hπ, hout⟩
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have hV0 : ∀ x, 0 < V x := fun x => hm.trans_le (h x).1
  have hP0 := headAvg_nonneg (Φ := fun i => ⇑(Φ i)) hw0 fun x => (hV0 x).le
  refine ⟨fun i x => Real.log (w i * V (Φ i x)), headAvg w (fun i => ⇑(Φ i)) V,
    fun i => Real.measurable_log.comp (measurable_const.mul (hVm.comp (Φ i).measurable)), ?_, ?_,
    hP0, hout⟩
  · rw [sourceWeights_eq_softmax hw hw1 hV0] at hπ
    exact hπ
  · refine MemLp.of_bound (measurable_headAvg hVm).aestronglyMeasurable m' (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hP0 x)]
    exact headAvg_le hw0 hw1 (fun y => (h y).2) x

include hΦ in
/-- **(5) `ε`-universal from the source `λ`**: under a norm gap `‖P‖ ≤ r < 1` on `L²₀(λ)`, for every
probability `ν ≤ Mλ` and `ε > 0` the family contains a flow of total defect `< ε` from
`F_init = λ` to `F_term = ν`. Only this source; every `F_init` of bounded density
(`IsUniversalFamilyEps`) is `EGF.sourceHeadFamily_isUniversalFamilyEps`,
`EGF/Quant/SourceHeadGeneral.lean`. -/
theorem sourceHeadFamily_eps_universal_from (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {r : ℝ}
    (hr1 : r < 1) (hr : NormGap (markovOp₀ ℝ w hΦ) r) {ν : Measure X} [IsProbabilityMeasure ν]
    {M : ℝ≥0} (hν : ν ≤ (M : ℝ≥0∞) • lam) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F ∈ sourceHeadFamily lam w Φ, initialError F.policy F.outflow lam ν Set.univ
      + terminalError F.policy F.outflow lam ν Set.univ < ε := by
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hδ0' : (0 : ℝ) < δ := by exact_mod_cast hδ0
  obtain ⟨V, hV, hb, -, hQ, -⟩ := sourceHead_steering hΦ hw0 hw1 (g := 1 - r) (by linarith)
    (by rwa [sub_sub_cancel]) hν hδ0' one_pos.le
  refine ⟨_, sourceFlow_mem_family hΦ hw0 hw1 hV one_pos hb, hQ.2.2.1.trans_lt ?_⟩
  rwa [ENNReal.ofReal_coe_nnreal]

end Universal

/-! ## (4) The torus, and the minimal four moves in numbers -/

section Torus

variable {d p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ}

/-- **On `𝕋^d`, at every translation `b`** (the inverses need not be tied, nor belong to the
family): affine moves `x ↦ Aᵢx + bᵢ`, `det Aᵢ = ±1`, uniform backward weights `1/p`, a norm gap
`‖P_b‖ ≤ 1 − g` at `b`; any probability `ν ≤ Mλ`, `ε, a > 0`, `T = ⌈log(√(M − 1)/ε)/g⌉`. -/
theorem torus_sourceHead [NeZero p] (hA : ∀ i, IsUnit (A i).det) (b : Fin p → UnitAddTorus (Fin d))
    {g : ℝ} (hg : 0 < g) (hgap : NormGap (markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ))
      (measurePreserving_torusAffineMEquiv hA b)) (1 - g))
    {ν : Measure (UnitAddTorus (Fin d))} [IsProbabilityMeasure ν] {M : ℝ≥0}
    (hν : ν ≤ (M : ℝ≥0∞) • volume) {ε : ℝ} (hε : 0 < ε) {a : ℝ} (ha : 0 < a) :
    let T := ⌈1 / g * Real.log (Real.sqrt (M - 1) / ε)⌉₊
    ∃ F ∈ sourceHeadFamily volume (fun _ : Fin p => 1 / (p : ℝ)) (torusMoves hA b),
      IsBackwardPolicy F.policy F.outflow
        (constBackward (fun _ : Fin p => 1 / (p : ℝ)) (torusMoves hA b)) ∧
      IsQuantSampler F volume volume ν (ENNReal.ofReal ε) (ENNReal.ofReal (a + T)) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume (virtualTerm F.policy F.outflow volume ν))
        ≤ ENNReal.ofReal (1 + ε / 2 + a + T) := by
  intro T
  obtain ⟨V, hV, hb, -, hQ, hE⟩ := sourceHead_steering
    (measurePreserving_torusAffineMEquiv hA b) burgerTorus_uniformWeight_nonneg
    burgerTorus_sum_uniformWeight hg hgap hν hε ha.le
  exact ⟨_, sourceFlow_mem_family _ _ _ hV ha hb, isBackwardPolicy_sourceFlow _ _ _ hV, hQ, hE⟩

/-- The source-head family of affine toral moves with uniform weights lies in the affine toroidal
family of the softmax model at the same translations (`main.tex:288`, measurable form). -/
theorem torus_sourceHeadFamily_subset [NeZero p] (hA : ∀ i, IsUnit (A i).det)
    (b : Fin p → UnitAddTorus (Fin d)) :
    sourceHeadFamily volume (fun _ : Fin p => 1 / (p : ℝ)) (torusMoves hA b)
      ⊆ affineToroidalFamily A (softmaxToroidalModel b) := by
  rw [← softmaxL2Family_torusMoves hA b]
  exact sourceHeadFamily_subset_softmaxL2Family
    (fun _ => one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))))
    burgerTorus_sum_uniformWeight

end Torus

section Minimal

/-- The source-head family of the minimal four moves at the translation `b`, uniform backward
weights `1/4`. -/
abbrev minimalSourceHeads (b : Fin 4 → UnitAddTorus (Fin 2)) :
    Set (GenerativeFlow (UnitAddTorus (Fin 2))) :=
  sourceHeadFamily volume (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ))
    (torusMoves isUnit_det_minimalMoves b)

/-- **(4) Minimal four moves of `𝕋²`, every translation `b`** (four independent ones allowed),
uniform source, uniform backward policy, any probability `ν ≤ Mλ`, `ε, a > 0`:
`TV(s_τ, ν) ≤ ε` with `𝔼τ ≤ 1 + ε/2 + a + ⌈(94400/1807) log(√(M − 1)/ε)⌉`; and every flow of the
family is an EGF (`IsEGFErgodic`) of the softmax toroidal family. -/
theorem minimalMoves_sourceHead (b : Fin 4 → UnitAddTorus (Fin 2)) :
    (∀ (ν : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure ν] (M : ℝ≥0),
      ν ≤ (M : ℝ≥0∞) • volume → ∀ ε a : ℝ, 0 < ε → 0 < a →
      let T := ⌈94400 / 1807 * Real.log (Real.sqrt (M - 1) / ε)⌉₊
      ∃ F ∈ minimalSourceHeads b,
        IsQuantSampler F volume volume ν (ENNReal.ofReal ε) (ENNReal.ofReal (a + T)) ∧
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume (virtualTerm F.policy F.outflow volume ν))
          ≤ ENNReal.ofReal (1 + ε / 2 + a + T)) ∧
    ∀ F ∈ minimalSourceHeads b,
      IsBackwardPolicy F.policy F.outflow (constBackward (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ))
        (torusMoves isUnit_det_minimalMoves b)) ∧
      F ∈ affineToroidalFamily minimalMoves (softmaxToroidalModel b) ∧
      ∃ α, IsEGFErgodic volume F
        (fun i => torusAffineME (minimalMoves i) (b i) (isUnit_det_minimalMoves i)) α := by
  refine ⟨fun ν _ M hν ε a hε ha => ?_, fun F hF => ?_⟩
  · obtain ⟨F, hF, -, hQ, hE⟩ := torus_sourceHead isUnit_det_minimalMoves b
      (g := 1807 / 94400) (by norm_num)
      (by rw [show (1 - 1807 / 94400 : ℝ) = 92593 / 94400 by norm_num]
          exact minimalMoves_normGap_real b) hν hε ha
    rw [show (1 / (1807 / 94400) : ℝ) = 94400 / 1807 by norm_num] at hQ hE
    exact ⟨F, hF, hQ, hE⟩
  · obtain ⟨-, -, h3, -, -⟩ := minimalMoves_eps_universal_not_exact b
    obtain ⟨G, hG⟩ := affineToroidalFamily_nonempty minimalMoves (l2ToroidalModel (by norm_num) b)
    have hF' := torus_sourceHeadFamily_subset isUnit_det_minimalMoves b hF
    refine ⟨isBackwardPolicy_of_mem_family (measurePreserving_torusAffineMEquiv _ b)
      burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight hF, hF', ?_⟩
    obtain ⟨θ, rfl⟩ := hF'
    exact ⟨_, isEGFPolicy_flow (softmaxToroidalModel b) minimalMoves θ,
      fun i => nonsingular_torusAffineME _ _ _, (h3 G hG).2.ergodic⟩

set_option exponentiation.threshold 1000 in
/-- `3 c²⁹⁶ ≤ 1/100` and `√999 c⁴¹⁷ ≤ 1/100`, `c = 92593/94400`. -/
theorem sourceHead_counts :
    (92593 / 94400 : ℝ) ^ 296 * Real.sqrt (((10 : ℝ≥0) : ℝ) - 1) ≤ 1 / 100 ∧
    (92593 / 94400 : ℝ) ^ 417 * Real.sqrt (((1000 : ℝ≥0) : ℝ) - 1) ≤ 1 / 100 := by
  have h1 : Real.sqrt (((10 : ℝ≥0) : ℝ) - 1) ≤ 3 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 : Real.sqrt (((1000 : ℝ≥0) : ℝ) - 1) ≤ 31.607 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  constructor
  · exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by norm_num)
  · exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by norm_num)

/-- **(4) In numbers**, minimal four moves, every translation, `ε = 1/100`: `𝔼τ ≤ 297.01` for
`ν ≤ 10λ` and `𝔼τ ≤ 418.01` for `ν ≤ 1000λ`. -/
theorem minimalMoves_sourceHead_numbers (b : Fin 4 → UnitAddTorus (Fin 2))
    {ν : Measure (UnitAddTorus (Fin 2))} [IsProbabilityMeasure ν] :
    (ν ≤ ((10 : ℝ≥0) : ℝ≥0∞) • volume → ∃ F ∈ minimalSourceHeads b,
      tvDist ((F.pathLaw volume (virtualTerm F.policy F.outflow volume ν)).map sampledState) ν
        ≤ ENNReal.ofReal (1 / 100) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume (virtualTerm F.policy F.outflow volume ν))
        ≤ ENNReal.ofReal 297.01) ∧
    (ν ≤ ((1000 : ℝ≥0) : ℝ≥0∞) • volume → ∃ F ∈ minimalSourceHeads b,
      tvDist ((F.pathLaw volume (virtualTerm F.policy F.outflow volume ν)).map sampledState) ν
        ≤ ENNReal.ofReal (1 / 100) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume (virtualTerm F.policy F.outflow volume ν))
        ≤ ENNReal.ofReal 418.01) := by
  constructor <;> intro hν
  · obtain ⟨V, hV, hb, -, hQ, hE⟩ := sourceHead_steps
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)
      burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight (minimalMoves_normGap_real b)
      hν (by norm_num) (a := 1 / 1000) (by norm_num) sourceHead_counts.1
    exact ⟨_, sourceFlow_mem_family _ _ _ hV (by norm_num) hb, hQ.2.2.2.2.2.1,
      hE.trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩
  · obtain ⟨V, hV, hb, -, hQ, hE⟩ := sourceHead_steps
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)
      burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight (minimalMoves_normGap_real b)
      hν (by norm_num) (a := 1 / 1000) (by norm_num) sourceHead_counts.2
    exact ⟨_, sourceFlow_mem_family _ _ _ hV (by norm_num) hb, hQ.2.2.2.2.2.1,
      hE.trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩

/-- **(4) At `M = 1000`, `ε = 1/100`, `F_init = λ`: a uniform backward policy against
`λ`-preserving and uniform forward ones.**
* Target `torusTarget 2 1000`, minimal four moves at every translation: some source-head flow has
  `𝔼τ ≤ 418.01`; every flow with a `λ`-preserving policy (any moves; constant forward weights
  included) has `𝔼τ ≥ 490.5`.
* The centred square of density `1000`, **zero translations**: some source-head flow has
  `𝔼τ ≤ 418.01`; every flow with uniform forward weights on the same moves has `𝔼τ ≥ 3913.97`. -/
theorem sourceHead_thousand :
    ((∀ b : Fin 4 → UnitAddTorus (Fin 2), ∃ F ∈ minimalSourceHeads b, ∃ Fterm,
        tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 1000)
          ≤ ENNReal.ofReal (1 / 100) ∧
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ≤ ENNReal.ofReal 418.01) ∧
      ∀ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
        volume.bind F.policy ≤ volume →
        tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 1000)
          ≤ ENNReal.ofReal (1 / 100) →
        ENNReal.ofReal 490.5 ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)) ∧
    (∃ F ∈ minimalSourceHeads 0, ∃ Fterm,
        tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget 1000)
          ≤ ENNReal.ofReal (1 / 100) ∧
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ≤ ENNReal.ofReal 418.01) ∧
      ∀ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
        F.policy = torusUniformKernel minimalMoves 0 →
        tvDist ((F.pathLaw volume Fterm).map sampledState) (squareTarget 1000)
          ≤ ENNReal.ofReal (1 / 100) →
        ENNReal.ofReal 3913.97 ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := by
  have hM : (1 : ℝ≥0) ≤ 1000 := by norm_num
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := 2) hM
  obtain ⟨hP', hle', -⟩ := squareTarget_spec hM
  refine ⟨⟨fun b => ?_, fun F Fterm hinv hTV => ?_⟩, ?_, fun F Fterm hF hTV => ?_⟩
  · obtain ⟨F, hF, h1, h2⟩ := (minimalMoves_sourceHead_numbers b).2 hle
    exact ⟨F, hF, _, h1, h2⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((torus_factor_M_unavoidable hM F Fterm
      (by norm_num) (by norm_num) hTV).1 hinv)
    push_cast
    norm_num
  · obtain ⟨F, hF, h1, h2⟩ := (minimalMoves_sourceHead_numbers 0).2 hle'
    exact ⟨F, hF, _, h1, h2⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (square_lintegral_stopTime_ge hM F hF Fterm (by norm_num) (by norm_num) hTV)
    push_cast
    norm_num

/-- **The order `log M` is the right one for this family**, minimal four moves, every translation
`b`, source `λ`, target `ν_M = torusTarget 2 M`, `M ≥ 1`, `0 < ε ≤ 1`, `(1 − ε)M ≥ 2`: some
source-head flow is within `ε` with `𝔼τ ≤ 2 + ε/2 + ⌈(94400/1807) log(√(M − 1)/ε)⌉`; every flow
of the family (whatever its stopping density) within `ε` has
`𝔼τ ≥ ((1 − ε)/2)(⌊log₄((1 − ε)M/2)⌋ + 1)`, a bound for any weights on these moves
(`EGF.torus_factor_M_unavoidable`). The constants differ. -/
theorem minimalMoves_sourceHead_two_sided (b : Fin 4 → UnitAddTorus (Fin 2)) {M : ℝ≥0}
    (hM : 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMε : 2 ≤ (1 - ε) * M) :
    (∃ F ∈ minimalSourceHeads b, ∃ Fterm,
      tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 M) ≤ ENNReal.ofReal ε ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) ≤ ENNReal.ofReal
        (2 + ε / 2 + ⌈94400 / 1807 * Real.log (Real.sqrt (M - 1) / ε)⌉₊)) ∧
    ∀ F ∈ minimalSourceHeads b, ∀ Fterm : Measure (UnitAddTorus (Fin 2)),
      tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 M) ≤ ENNReal.ofReal ε →
      ENNReal.ofReal ((1 - ε) / 2 * (⌊Real.logb (4 : ℕ) ((1 - ε) * M / 2)⌋₊ + 1))
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := by
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := 2) hM
  constructor
  · obtain ⟨F, hF, hQ, hE⟩ := (minimalMoves_sourceHead b).1 _ M hle ε 1 hε0 one_pos
    exact ⟨F, hF, _, hQ.2.2.2.2.2.1, hE.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  · rintro F ⟨V, m, m', -, -, -, hπ, -⟩ Fterm hTV
    exact (torus_factor_M_unavoidable hM F Fterm hε0.le hε1 hTV).2.2 (by norm_num)
      isUnit_det_minimalMoves hπ hMε

/-- **(3) Continuous heads for continuous targets**, minimal four moves, every translation: for a
continuous probability density `0 ≤ f ≤ M` on `𝕋²`, `ε, a > 0`, the head `V` of the flow of
`minimalMoves_sourceHead` may be taken continuous, and then so are the outflow density `PV` and the
weights `αᵢ`, with `αᵢ ≥ a/(4(a + TM))`. -/
theorem minimalMoves_sourceHead_continuous (b : Fin 4 → UnitAddTorus (Fin 2))
    {f : UnitAddTorus (Fin 2) → ℝ} (hf : Continuous f) {M : ℝ≥0} (h0 : ∀ x, 0 ≤ f x)
    (hM : ∀ x, f x ≤ M) (hf1 : ∫ x, f x = 1) {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    let T := ⌈94400 / 1807 * Real.log (Real.sqrt (M - 1) / ε)⌉₊
    let Φ : Fin 4 → UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2) :=
      fun i => torusAffine (minimalMoves i) (b i)
    let u : Fin 4 → ℝ := fun _ => 1 / ((4 : ℕ) : ℝ)
    let ν : Measure (UnitAddTorus (Fin 2)) := volume.withDensity fun x => ENNReal.ofReal (f x)
    ∃ V : UnitAddTorus (Fin 2) → ℝ, Continuous V ∧ (∀ x, a ≤ V x ∧ V x ≤ a + T * M) ∧
      Continuous (headAvg u Φ V) ∧ (∀ i, Continuous (sourceWeights u Φ V i)) ∧
      (∀ i x, a / (4 * (a + T * M)) ≤ sourceWeights u Φ V i x) ∧
      ∃ F ∈ minimalSourceHeads b, IsEGFPolicy F.policy Φ (sourceWeights u Φ V) ∧
        F.outflow = volume.withDensity (fun x => ENNReal.ofReal (headAvg u Φ V x)) ∧
        IsQuantSampler F volume volume ν (ENNReal.ofReal ε) (ENNReal.ofReal (a + T)) := by
  intro T Φ u ν
  have hΦ : ∀ i, Continuous (Φ i) := fun i => continuous_torusAffine _ _
  have hu0 : ∀ i, 0 ≤ u i := burgerTorus_uniformWeight_nonneg
  have hu1 : ∑ i, u i = 1 := burgerTorus_sum_uniformWeight
  have hT : (92593 / 94400 : ℝ) ^ T * Real.sqrt (M - 1) ≤ ε := by
    have h := mul_one_sub_pow_le (g := 1807 / 94400) (n := T) (Real.sqrt_nonneg ((M : ℝ) - 1))
      (by norm_num) (by norm_num) hε
      (by rw [show (1 / (1807 / 94400) : ℝ) = 94400 / 1807 by norm_num]; exact Nat.le_ceil _)
    rwa [mul_comm, show (1 - 1807 / 94400 : ℝ) = 92593 / 94400 by norm_num] at h
  have hb := seriesHead_mem (Φ := Φ) hu0 hu1 h0 hM a T
  have hV0 : ∀ x, 0 < seriesHead u Φ f a T x := fun x => ha.trans_le (hb x).1
  have hc := continuous_seriesHead (w := u) hΦ hf a T
  have hP := measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b
  have hV : IsSourceHead volume (seriesHead u Φ f a T) :=
    isSourceHead_seriesHead (Φ := torusMoves isUnit_det_minimalMoves b) hu0 hu1 hf.measurable h0 hM
      ha.le T
  refine ⟨_, hc, hb, continuous_headAvg hΦ hc, continuous_sourceWeights hu0 hu1 hΦ hc hV0,
    fun i x => ?_, sourceFlow hP hu0 hu1 hV, sourceFlow_mem_family hP hu0 hu1 hV ha hb,
    isEGFPolicy_sourceFlow hP hu0 hu1 hV, rfl,
    (isQuantSampler_sourceFlow hP hu0 hu1 (minimalMoves_normGap_real b) hf.measurable h0 hM hf1
      ha.le hT).2⟩
  refine le_trans (le_of_eq ?_) (le_sourceWeights hu0 hu1 ha (fun x => (hb x).1)
    (fun x => (hb x).2) i x)
  simp only [u]
  rw [div_mul_div_comm, one_mul]
  norm_num

/-- **(2) at the minimal four moves, paired translations**: for `0 < m ≤ V ≤ m'` measurable, the
source-head policy is reversible for `λ̂ ∝ V · PV · λ`, summably `L²`-mixing, universal for `λ`
and ergodic, with a transfer of norm `≤ 1 − (m/m')² · 1807/94400` on `L²₀(λ̂)`. -/
theorem minimalMoves_sourceHead_reversible {b : Fin 4 → UnitAddTorus (Fin 2)}
    (hb : IsPairedTranslation minimalMoves burgerPairing b) {V : UnitAddTorus (Fin 2) → ℝ}
    (hVm : Measurable V) {m m' : ℝ} (hm : 0 < m) (h : ∀ x, m ≤ V x) (h' : ∀ x, V x ≤ m') :
    let c := sourceCond (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ))
      (fun i => ⇑(torusMoves isUnit_det_minimalMoves b i)) V
    ∃ hc : IsConductanceFamily burgerPairing (torusMoves isUnit_det_minimalMoves b) c,
      IsEGFPolicy (condKernel hc) (fun i => torusAffine (minimalMoves i) (b i))
        (sourceWeights (fun _ => 1 / ((4 : ℕ) : ℝ))
          (fun i => torusAffine (minimalMoves i) (b i)) V) ∧
      Kernel.IsReversible (condKernel hc) (condMeasure volume c) ∧
      NormGap (transferOp₀ (condKernel hc) (condMeasure volume c) (invariant_condMeasure hc
        (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)))
        (1 - (m / m') ^ 2 * (1807 / 94400)) ∧
      IsSummablyL2Mixing (condKernel hc) volume ∧ IsUniversalPolicy volume (condKernel hc) ∧
      IsKernelErgodic (condKernel hc) volume := by
  intro c
  have hP := measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b
  have hbar : Function.Involutive burgerPairing := fun i => by fin_cases i <;> rfl
  have hsymm := (isPairedTranslation_iff isUnit_det_minimalMoves minimalMoves_pairing b).1 hb
  have hV0 : ∀ x, 0 < V x := fun x => hm.trans_le (h x)
  have hV : IsSourceHead volume V := .of_bounds hVm (fun x => (hV0 x).le) h'
  have hg := minimalMoves_normGap_real b
  obtain ⟨e, -, h2, -⟩ := sourceFlow_reversible hP burgerTorus_uniformWeight_nonneg
    burgerTorus_sum_uniformWeight hV hbar hsymm (fun _ => rfl) hV0
  obtain ⟨u1, u2, u3⟩ := sourceFlow_universalPolicy hP hV hbar hsymm hm h h' (by norm_num) hg
  have h1 := isEGFPolicy_sourceFlow hP burgerTorus_uniformWeight_nonneg
    burgerTorus_sum_uniformWeight hV
  have h3 := normGap_sourceHead hP hbar hsymm (fun _ => rfl) burgerTorus_uniformWeight_nonneg
    burgerTorus_sum_uniformWeight hVm hm h h' hg
  rw [e] at h1 h2 u1 u2 u3
  rw [show (1 - 92593 / 94400 : ℝ) = 1807 / 94400 by norm_num] at h3
  exact ⟨_, h1, h2, h3, u1, u2, u3⟩

/-- **A concrete instance of every hypothesis of `isQuantSampler_sourceFlow`**: `𝕋²`, the minimal
four moves at any translation `b` (e.g. `0`), weights `1/4`, `r = 92593/94400`, `f` the density
`10 · 1_square` of the centred square of area `1/10`, `M = 10`, `a = 1/1000`, `T = 296`,
`ε = 1/100`; and `fλ = squareTarget 10`. -/
theorem sourceHead_instance (b : Fin 4 → UnitAddTorus (Fin 2)) :
    let f : UnitAddTorus (Fin 2) → ℝ := (torusSquare 10).indicator fun _ => 10
    (∀ i, MeasurePreserving (torusMoves isUnit_det_minimalMoves b i) volume volume) ∧
    (∀ i : Fin 4, (0 : ℝ) ≤ (fun _ => 1 / ((4 : ℕ) : ℝ)) i) ∧
    ∑ i : Fin 4, (fun _ => 1 / ((4 : ℕ) : ℝ)) i = 1 ∧
    NormGap (markovOp₀ ℝ (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ))
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)) (92593 / 94400) ∧
    Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ (10 : ℝ≥0)) ∧ ∫ x, f x = 1 ∧
    (0 : ℝ) ≤ 1 / 1000 ∧
    (92593 / 94400 : ℝ) ^ 296 * Real.sqrt (((10 : ℝ≥0) : ℝ) - 1) ≤ 1 / 100 ∧
    volume.withDensity (fun x => ENNReal.ofReal (f x)) = squareTarget 10 := by
  intro f
  have hs := measurableSet_torusSquare 10
  have hv := volume_torusSquare (M := 10) (by norm_num)
  refine ⟨measurePreserving_torusAffineMEquiv _ b, burgerTorus_uniformWeight_nonneg,
    burgerTorus_sum_uniformWeight, minimalMoves_normGap_real b, measurable_const.indicator hs,
    fun x => Set.indicator_nonneg (fun _ _ => by norm_num) x, fun x => ?_, ?_, by norm_num,
    sourceHead_counts.1, ?_⟩
  · exact (Set.indicator_le_self' (fun _ _ => by norm_num) x).trans (by norm_num)
  · rw [integral_indicator hs, setIntegral_const, measureReal_def, hv]
    norm_num
  · have e : (fun x => ENNReal.ofReal (f x)) = (torusSquare 10).indicator fun _ => 10 := by
      funext x
      by_cases hx : x ∈ torusSquare 10 <;> simp [f, hx]
    rw [e, withDensity_indicator hs, withDensity_const, squareTarget, ProbabilityTheory.cond, hv]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

end Minimal

end

end EGF
