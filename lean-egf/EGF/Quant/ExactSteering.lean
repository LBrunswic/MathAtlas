import EGF.Quant.Exact
import EGF.Quant.LowerBound
import EGF.Quant.LInfty
import EGF.SpectralGap.FourMovesSharp
import EGF.SpectralGap.TorusDim
import EGF.SpectralGap.RefuteTorus
import EGF.Quant.Families
import EGF.Alpha.Torus
import EGF.Alpha.Liouville
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Exact steering: under a gap, state-dependent weights give exact flows of finite length

`def:universal_family` — `main.tex:249` (statement `main.tex:249–252`; v2 at `dd23fb9`, l.277–283)

Target `T-egf-quant-exact-steering`. The label is not marked: see SCOPE.

> On a state space $(\Statespace,\lambda)$, a family of generative flow family is universal if for
> any two distributions $\mu,\nu\ll \lambda$ with bounded density there is a flow
> $(\foutstar,\ForwardPolicyStar)$ in the family that is flow matching for $\Finit=\nu$ and
> $\Fterm=\mu$. (`main.tex:250–251`)

**Hypotheses, by letter.** (S) `λ` a probability; `Φ₁, …, Φ_p` measurable bijections with measurable
inverse, preserving `λ`; constants `wᵢ ≥ 0`, `∑ wᵢ = 1`; the family symmetric: a permutation `σ` of
the indices with `Φ_{σ i} = Φᵢ⁻¹`, `w_{σ i} = wᵢ` (`σ i = i` allowed). (G) `⟪Pf, f⟫ ≤ c‖f‖²` on
`L²₀(λ)`, `c < 1`, where `P f = ∑ᵢ wᵢ f∘Φᵢ`; one-sided. (N) `‖P‖ ≤ r < 1` on `L²₀(λ)`.
Notation: `φ = f_init − f_term`, densities for `λ`.

**The flow.** `u − Pu = φ`; `Jᵢ = wᵢ (u − u∘Φᵢ)⁺`; policy `αᵢ = Jᵢ/∑ⱼJⱼ` (`wᵢ` where the sum
is `0`), outflow `(∑ⱼJⱼ) λ`. The symmetry in (S) lets one reindex the inflow by `σ`, whence
`div J = ∑ᵢ wᵢ(u − u∘Φᵢ) = φ`; it also makes `P` its own transfer, so that `u` is the Green solution
of `EGF/Quant/Exact.lean` (`steerPotential_eq_greenSol`).

## What is proved (no `sorry`)

| | |
|---|---|
| `IsEGFPolicy.isFlowMatching_iff_edgeDiv`, `isFlowMatching_edgeFlow_iff` | (1) `λ` finite, `λ`-preserving invertible moves, `F_init, F_term ≪ λ` finite, an EGF policy `α`, `F_out = f_out λ`: flow matching iff `∑Jᵢ − ∑Jᵢ∘Φᵢ⁻¹ = φ` a.e., `Jᵢ = αᵢ f_out` |
| `edgeDiv_potentialEdge`, `integral_potentialEdge` | (2) symmetric moves and weights: `div J = u − Pu` everywhere, any `u`, if `∑wᵢ = 1`; `∫∑Jᵢ = ½∑wᵢ∫|u − u∘Φᵢ|` (`gradMass`), if moreover the moves preserve `λ` and the `u − u∘Φᵢ` are integrable |
| `lintegral_stopTime_eq_of_descent`, `lintegral_stopTime_potentialFlow` | (3) a flow-matching EGF flow (`F_init`, `F_term ≠ 0` finite) whose moves of positive weight strictly decrease some measurable `u`, `F_out`-a.e., has `𝔼τ = 1 + F_out(𝒮)/F_init(𝒮)`; no ergodicity; so does every flow-matching potential flow |
| **`exact_steering`** | (S), (G), `F_init, F_term ≪ λ` finite of equal mass, `φ ∈ L²(λ)`: exactly flow matching, `F_out(𝒮) ≤ ‖φ‖₂/√(2(1 − c))`; if `F_term ≠ 0`, exact sampling and the equality for `𝔼τ` |
| **`exact_steering_of_bounded`** | (S), (N), probabilities `F_init ≤ M₀λ`, `F_term ≤ M₁λ`: one flow with `𝔼τ ≤ 1 + k + l + (rᵏ√(M₀−1) + rˡ√(M₁−1))/√(2(1−r))` for all `k, l`; `O(log M)` for fixed `r` |
| `exists_softmax_exact`, `softmax_steering_of_bounded` | by the softmax of measurable logits, `F_out ≥ ηλ`, for any `η > 0`. First: (S), (G), `φ ∈ L²(λ)`, `F_init, F_term` finite of any equal mass: exactly flow matching, `F_out(𝒮)` exactly `η` more than in `exact_steering` (sampling and `𝔼τ` not stated). Second: (S), (N), probabilities of bounded density: exactly flow matching, exact sampling, the bound of `exact_steering_of_bounded` on `𝔼τ` plus `η` |
| **`isUniversalFamily_softmaxL2Family`** | (S), (G): softmax of measurable logits, `f_out ≥ 0` in `L²(λ)`: universal **as printed** |
| `torus_isUniversalFamily`, `torus_exact_steering` | `𝕋^d`, moves `Aᵢx + bᵢ`, `det Aᵢ = ±1`, `A_{σ i}Aᵢ = 1`, `b` paired, the gap that of the uniform weights. First: (G), softmax universal as printed. Second: (N), source `λ`, a probability `ν ≤ Mλ`: exact flow, exact sampling, `𝔼τ ≤ 1 + k + rᵏ√(M−1)/√(2g)` for all `k`, and `≤ 3 + max(0, log((M−1)/(2g))/(2g))`, `g = 1 − r` |
| **`minimalMoves_softmax_exact_uniform_not`** | `𝕋²`, minimal four moves, every paired `b`: uniform weights `ε`-universal and not universal as printed; softmax weights universal as printed |
| `minimalMoves_free_softmax_isUniversalFamily` | the same moves, free translations, softmax of measurable logits, `f_out ∈ L²`: universal as printed |
| **`minimalMoves_exact_steering`**, `minimalMoves_exact_steering_numbers` | same moves, paired `b`, source `λ`, a probability `ν ≤ Mλ`: `𝔼τ ≤ 1 + √(47200(M−1)/1807)`, `≤ 3 + max(0, (47200/1807) log(47200(M−1)/1807))`; `≤ 16.34` at `M = 10`, `≤ 111.7` at `M = 1000` |
| `minimalMoves_three_lengths`, `minimalMoves_thousand` | same moves, source `λ`, target `ν_M = torusTarget 2 M`, `M ≥ 1`: beside the lower bounds of `EGF/Quant/LowerBound.lean` for `λ`-preserving policies (order `M`) and any weights (order `log M`) |
| `unitShears_exact_steering`, `coverMoves_exact_steering` | the unit shears of `𝕋²`; the minimal moves on covering pairs of `𝕋^d`, `d ≥ 2`; paired translations, uniform weights in (N): softmax universal as printed, and a bound on `𝔼τ` from `λ` (`11.25` for the shears, `ν ≤ 10λ`) |
| `sphere_isUniversalFamily_of_gap`, `r6_isUniversalFamily_of_bourgainGamburd` | `S^{n−1}`, uniform probability, rotations closed under inversion by a permutation, their one-sided gap a **hypothesis**: softmax universal as printed; `S²`, the six `±π/4` rotations, **conditional** on the named Prop `BourgainGamburdTheorem1` |
| `IsEGFPolicy.integral_sub_le_outflow` | weak duality, any flow-matching EGF flow, `F_init, F_term` finite: `∫ψ dF_init − ∫ψ dF_term ≤ a F_out(𝒮)` if `ψ` is bounded, measurable and `ψ − ψ∘Φᵢ ≤ a` |
| **`translations_exists_source_without_exact_flow`**, `translations_not_isUniversalFamily`, `torus_translation_eps_universal_not_exact` | no gap: for any finite set of translations of `𝕋^d`, `d ≥ 1`, and `δ > 0`, a continuous `f_init`, `|f_init − 1| ≤ δ`, with no exact flow to `λ`, whatever the measurable weights and finite outflow |

## Hypothesis checklist

| printed, or roadmap | here |
|---|---|
| printed: "any two distributions" | read as probabilities (C-19, DEC-141); "universal as printed" means with this reading and exact flow matching |
| printed: "a family" | ⚠ strengthened: softmax of measurable logits, `f_out ∈ L²(λ)`, on fixed moves with (S) and (G) |
| `bar` an involution | ⚠ weakened: any permutation `σ` |
| probabilities, `F_init = λ` | ⚠ weakened in `exact_steering`: finite, equal mass, `φ ∈ L²(λ)` |
| (4) `wᵢ > 0` where `αᵢ > 0` | ⚠ weakened: `wᵢ ≥ 0`, circulation `η/p` |
| (6) `𝕋¹`, `T^{±1}` irrational | ⚠ generalized: any finite set of translations of `𝕋^d`; explicit Fourier series, no closed graph |
| (7) `k` steps, then the potential flow | ⚠ strengthened conclusion: the potential flow alone satisfies the bound |

## SCOPE (disclosed)

Not marked: the form of record is `ε`-universality (C-18), true and untouched. No graduated
statement is contradicted: `minimalMoves_eps_universal_not_exact` and `EGF/Quant/ExactGeneric.lean`
refute the printed form for **constant** weights. Here the weights depend on the state and on the
pair `(f_init, f_term)`; they are measurable, not shown continuous, and in the potential flow they
vanish on some edges. The softmax logits are bounded below, not shown bounded above. No claim that
training finds them. **Exactness here uses all measurable heads.** Finitely many real
parameters (all of `ℝⁿ`, or a σ-compact set) are not enough:
on `𝕋^d`, `d ≥ 1`, with moves `x ↦ Aᵢx + bᵢ`, `det Aᵢ = ±1`, if the edge
flows `αᵢ f_out` are continuous from the parameters to `L¹(λ)` with its norm, and the translations
(fixed or trainable) are continuous too, then for every `δ > 0` some continuous source density
within `δ` of `1` is joined exactly to `λ` by no flow of the family, nor of a countable union of
such families (`EGF.exists_continuous_source_missed`, `EGF/Quant/FiniteParameters.lean`); so none is
universal as printed.
The `ε`-form is stable: edge flows `Kᵢ` in place of `Jᵢ` give errors `≤ 2 ∑ᵢ ‖Jᵢ −
Kᵢ‖₁`. Four independent translations (inverses not tied) are not covered by this flow: the inverse
moves are used. They are covered by two others, between any two bounded densities: exactly, by two
scalar functions (`EGF.minimalMoves_twoHead`, `EGF/Quant/TwoHeads.lean`), and with an error `ε`, by
one (`EGF.minimalMoves_sourceHead_pair`, `EGF/Quant/SourceHeadGeneral.lean`; from `F_init = λ`,
`EGF.minimalMoves_sourceHead`, `EGF/Quant/SourceHead.lean`).
The equality for `𝔼τ` is proved for the potential flow, only `≤` for the softmax one. Without
a gap, "for all bounded densities" fails for translations; some pairs still have exact flows
(marks2017borel). Not claimed: the least `𝔼τ`; that a gap is necessary.

**Prior work** (`references/egf-spectral-gap/SYNTHESIS.md`, Q12). The policy is the *electric walk*
of finite graphs (kelner2010electric), used for generation by kolesov2026electric (Def. 3.1, Cor.
3.3); shaul2025flow has the formula in continuous time. Flows on measure spaces: lovasz2021flows
(Thm 4.11, 4.17); by hand, not proved here, on a standard Borel space and under a one-sided gap,
Thm 4.11 gives exact flows between any two bounded densities, also without inverse moves, with an
outflow mass linear in the bounds and no formula (SYNTHESIS.md, Q13).
Least length as a transport cost, finite graphs: maksimov2026your (Thm 3.2),
morozov2026learning. The failure for `T^{±1}`, `T` ergodic, is read off a statement on coboundaries:
adams2017joint (Remark 9.8). Cutting the Neumann series, as in the logarithmic bound:
schild2018localization (Ex. 1.2). Mean length as total flow: morozov2025revisiting (Prop. 3.12),
schild2018localization (§1). A circulation added to make all weights positive:
campbell2024generative (Prop. 3.3). Not found in the literature round of 2026-12-23: the bound `1 +
‖φ‖₂/√(2g)` (an elementary combination of known steps), its form on measure-preserving families,
exact universality on `𝕋²` with constants.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-exact-steering` (`papers/egf/programme/roadmap.toml`). Nothing from GFNBounds.
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

noncomputable section

/-! ## (1) Edge flows give EGF flows -/

section Edge

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- **The divergence of an edge flow** `J`: `Jᵢ(x)` is carried from `x` to `Φᵢ x`, so
`div J(x) = ∑ᵢ Jᵢ(x) − ∑ᵢ Jᵢ(Φᵢ⁻¹ x)`, outflow minus inflow. -/
def edgeDiv (Φ : Fin p → X ≃ᵐ X) (J : Fin p → X → ℝ) (x : X) : ℝ :=
  ∑ i, J i x - ∑ i, J i ((Φ i).symm x)

/-- **The weights of an edge flow**: `αᵢ = Jᵢ/∑ⱼJⱼ` where `∑ⱼJⱼ > 0`, the constant `wᵢ`
elsewhere. -/
def edgeWeights (w : Fin p → ℝ) (J : Fin p → X → ℝ) (i : Fin p) (x : X) : ℝ :=
  if 0 < ∑ j, J j x then J i x / ∑ j, J j x else w i

/-- An edge flow: measurable, non-negative, `λ`-integrable. -/
structure IsEdgeFlow (lam : Measure X) (J : Fin p → X → ℝ) : Prop where
  measurable : ∀ i, Measurable (J i)
  nonneg : ∀ i x, 0 ≤ J i x
  integrable : ∀ i, Integrable (J i) lam

variable {lam : Measure X} {J : Fin p → X → ℝ} {w : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X}

theorem IsEdgeFlow.measurable_sum (hJ : IsEdgeFlow lam J) : Measurable fun x => ∑ i, J i x :=
  Finset.measurable_sum _ fun i _ => hJ.measurable i

theorem IsEdgeFlow.sum_nonneg (hJ : IsEdgeFlow lam J) (x : X) : 0 ≤ ∑ i, J i x :=
  Finset.sum_nonneg fun i _ => hJ.nonneg i x

theorem IsEdgeFlow.integrable_sum (hJ : IsEdgeFlow lam J) :
    Integrable (fun x => ∑ i, J i x) lam :=
  integrable_finsetSum _ fun i _ => hJ.integrable i

/-- `αᵢ ∑ⱼJⱼ = Jᵢ`, everywhere: where the sum vanishes, so does each `Jᵢ`. -/
theorem IsEdgeFlow.edgeWeights_mul_sum (hJ : IsEdgeFlow lam J) (i : Fin p) (x : X) :
    edgeWeights w J i x * ∑ j, J j x = J i x := by
  unfold edgeWeights
  split_ifs with h
  · exact div_mul_cancel₀ _ h.ne'
  · have h0 : ∑ j, J j x = 0 := le_antisymm (not_lt.1 h) (hJ.sum_nonneg x)
    rw [h0, mul_zero, (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hJ.nonneg j x).1 h0 i
      (Finset.mem_univ i)]

theorem IsEdgeFlow.measurable_edgeWeights (hJ : IsEdgeFlow lam J) (w : Fin p → ℝ) (i : Fin p) :
    Measurable (edgeWeights w J i) :=
  Measurable.ite (measurableSet_lt measurable_const hJ.measurable_sum)
    ((hJ.measurable i).div hJ.measurable_sum) measurable_const

theorem IsEdgeFlow.edgeWeights_nonneg (hJ : IsEdgeFlow lam J) (hw0 : ∀ i, 0 ≤ w i) (i : Fin p)
    (x : X) : 0 ≤ edgeWeights w J i x := by
  unfold edgeWeights
  split_ifs with h
  · exact div_nonneg (hJ.nonneg i x) h.le
  · exact hw0 i

omit [MeasurableSpace X] in
theorem sum_edgeWeights (hw1 : ∑ i, w i = 1) (J : Fin p → X → ℝ) (x : X) :
    ∑ i, edgeWeights w J i x = 1 := by
  unfold edgeWeights
  split_ifs with h
  · rw [← Finset.sum_div, div_self h.ne']
  · exact hw1

/-- **The flow of an edge flow** `J`: policy `∑ᵢ αᵢ δ_{Φᵢ}` with `αᵢ = Jᵢ/∑ⱼJⱼ` (`edgeWeights`),
star outflow `(∑ⱼJⱼ) λ`. -/
def edgeFlow (Φ : Fin p → X ≃ᵐ X) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hJ : IsEdgeFlow lam J) : GenerativeFlow X where
  policy := egfKernel (fun i => ⇑(Φ i)) (edgeWeights w J) (fun i => (Φ i).measurable)
    (hJ.measurable_edgeWeights w)
  outflow := lam.withDensity fun x => ENNReal.ofReal (∑ i, J i x)
  isMarkovKernel_policy := (isEGFPolicy_egfKernel _ _ _ _ (hJ.edgeWeights_nonneg hw0)
    (sum_edgeWeights hw1 J)).isMarkovKernel
  isFiniteMeasure_outflow := isFiniteMeasure_withDensity_ofReal hJ.integrable_sum.2

/-- **The policy of an edge flow is an EGF policy** (measurable weights in the simplex). -/
theorem isEGFPolicy_edgeFlow (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hJ : IsEdgeFlow lam J) :
    IsEGFPolicy (edgeFlow Φ hw0 hw1 hJ).policy (fun i => ⇑(Φ i)) (edgeWeights w J) :=
  isEGFPolicy_egfKernel _ _ (fun i => (Φ i).measurable) (hJ.measurable_edgeWeights w)
    (hJ.edgeWeights_nonneg hw0) (sum_edgeWeights hw1 J)

/-- The outflow of an edge flow has mass `∫ ∑ᵢ Jᵢ dλ`. -/
theorem edgeFlow_outflow_univ (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hJ : IsEdgeFlow lam J) :
    (edgeFlow Φ hw0 hw1 hJ).outflow Set.univ = ENNReal.ofReal (∫ x, ∑ i, J i x ∂lam) := by
  change (lam.withDensity fun x => ENNReal.ofReal (∑ i, J i x)) Set.univ = _
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hJ.integrable_sum (ae_of_all _ hJ.sum_nonneg)]

/-- **Flow matching is a divergence equation on the edges.** `λ` finite, `λ`-preserving invertible
moves, any EGF policy `α`, any outflow `f λ`, `f ≥ 0`: with `Jᵢ = αᵢ f`,
`F_init + F_out π = F_term + F_out` iff `div J = f_init − f_term` a.e. -/
theorem IsEGFPolicy.isFlowMatching_iff_edgeDiv [IsFiniteMeasure lam] {F : GenerativeFlow X}
    {α : Fin p → X → ℝ} (hπ : IsEGFPolicy F.policy (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {f : X → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hout : F.outflow = lam.withDensity fun x => ENNReal.ofReal (f x))
    {Finit Fterm : Measure X} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam)
    (hterm : Fterm ≪ lam) :
    F.IsFlowMatching Finit Fterm ↔
      edgeDiv Φ (fun i x => α i x * f x) =ᵐ[lam] densityDiff lam Finit Fterm := by
  set G : X → ℝ := fun x => ∑ i, α i ((Φ i).symm x) * f ((Φ i).symm x) with hG
  have hGm : Measurable G := Finset.measurable_sum _ fun i _ =>
    ((hπ.measurable_weight i).comp (Φ i).symm.measurable).mul (hf.comp (Φ i).symm.measurable)
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hπ.weight_nonneg i _) (hf0 _)
  have hin : inflow F.policy F.outflow = lam.withDensity fun x => ENNReal.ofReal (G x) := by
    rw [inflow_eq_withDensity_measurePreserving lam F Φ hΦ hπ hf.ennreal_ofReal hout]
    congr 1
    funext x
    simp only [hG]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hπ.weight_nonneg i _) (hf0 _)]
    exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (hπ.weight_nonneg i _)).symm
  have hI := Measure.measurable_rnDeriv Finit lam
  have hT := Measure.measurable_rnDeriv Fterm lam
  have e1 : Finit + inflow F.policy F.outflow
      = lam.withDensity (Finit.rnDeriv lam + fun x => ENNReal.ofReal (G x)) := by
    rw [withDensity_add_left hI, Measure.withDensity_rnDeriv_eq _ _ hinit, hin]
  have e2 : Fterm + F.outflow
      = lam.withDensity (Fterm.rnDeriv lam + fun x => ENNReal.ofReal (f x)) := by
    rw [withDensity_add_left hT, Measure.withDensity_rnDeriv_eq _ _ hterm, hout]
  have hfin : ∫⁻ x, (Finit.rnDeriv lam + fun x => ENNReal.ofReal (G x)) x ∂lam ≠ ∞ := by
    have h := measure_ne_top (Finit + inflow F.policy F.outflow) Set.univ
    rwa [e1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  change Finit + inflow F.policy F.outflow = Fterm + F.outflow ↔ _
  have hiff := withDensity_eq_iff
    (f := Finit.rnDeriv lam + fun x => ENNReal.ofReal (G x))
    (g := Fterm.rnDeriv lam + fun x => ENNReal.ofReal (f x))
    (hI.add hGm.ennreal_ofReal).aemeasurable (hT.add hf.ennreal_ofReal).aemeasurable hfin
  rw [e1, e2, hiff]
  have key : ∀ᵐ x ∂lam, ((Finit.rnDeriv lam + fun x => ENNReal.ofReal (G x)) x
      = (Fterm.rnDeriv lam + fun x => ENNReal.ofReal (f x)) x ↔
      edgeDiv Φ (fun i x => α i x * f x) x = densityDiff lam Finit Fterm x) := by
    filter_upwards [Measure.rnDeriv_lt_top Finit lam, Measure.rnDeriv_lt_top Fterm lam]
      with x h1 h2
    have e : edgeDiv Φ (fun i x => α i x * f x) x = f x - G x := by
      simp only [edgeDiv, hG]
      rw [← Finset.sum_mul, hπ.weight_sum, one_mul]
    rw [e, densityDiff, Pi.add_apply, Pi.add_apply,
      ← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨h1.ne, ENNReal.ofReal_ne_top⟩)
        (ENNReal.add_ne_top.2 ⟨h2.ne, ENNReal.ofReal_ne_top⟩),
      ENNReal.toReal_add h1.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_add h2.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (hG0 x), ENNReal.toReal_ofReal (hf0 x)]
    constructor <;> intro h <;> linarith
  constructor
  · intro h; filter_upwards [h, key] with x h1 h2 using h2.1 h1
  · intro h; filter_upwards [h, key] with x h1 h2 using h2.2 h1

/-- **(1) The flow of an edge flow `J` is flow matching iff `div J = f_init − f_term` a.e.** -/
theorem isFlowMatching_edgeFlow_iff [IsFiniteMeasure lam] (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hJ : IsEdgeFlow lam J) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    {Finit Fterm : Measure X} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam)
    (hterm : Fterm ≪ lam) :
    (edgeFlow Φ hw0 hw1 hJ).IsFlowMatching Finit Fterm ↔
      edgeDiv Φ J =ᵐ[lam] densityDiff lam Finit Fterm := by
  rw [(isEGFPolicy_edgeFlow hw0 hw1 hJ).isFlowMatching_iff_edgeDiv hΦ hJ.measurable_sum
    hJ.sum_nonneg rfl hinit hterm]
  simp only [hJ.edgeWeights_mul_sum]

end Edge

/-! ## (2) The potential flow -/

section Potential

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- **The potential flow of `u`**: `Jᵢ(x) = wᵢ (u(x) − u(Φᵢ x))⁺`. -/
def potentialEdge (w : Fin p → ℝ) (Φ : Fin p → X ≃ᵐ X) (u : X → ℝ) (i : Fin p) (x : X) : ℝ :=
  w i * max (u x - u (Φ i x)) 0

/-- **The gradient mass** `½ ∑ᵢ wᵢ ∫ |u − u∘Φᵢ| dλ`. -/
def gradMass (lam : Measure X) (w : Fin p → ℝ) (Φ : Fin p → X ≃ᵐ X) (u : X → ℝ) : ℝ :=
  (1 / 2) * ∑ i, w i * ∫ x, |u x - u (Φ i x)| ∂lam

variable {lam : Measure X} {w : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X} {u v : X → ℝ}

/-- For `u` integrable and `λ`-preserving moves, the differences `u − u∘Φᵢ` are integrable. -/
theorem integrable_sub_comp (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hu : Integrable u lam)
    (i : Fin p) : Integrable (fun x => u x - u (Φ i x)) lam :=
  hu.sub ((hΦ i).integrable_comp_of_integrable hu)

theorem isEdgeFlow_potentialEdge (hw0 : ∀ i, 0 ≤ w i) (hu : Measurable u)
    (hui : ∀ i, Integrable (fun x => u x - u (Φ i x)) lam) :
    IsEdgeFlow lam (potentialEdge w Φ u) where
  measurable i := measurable_const.mul
    ((hu.sub (hu.comp (Φ i).measurable)).max measurable_const)
  nonneg i _ := mul_nonneg (hw0 i) (le_max_right _ _)
  integrable i := ((hui i).pos_part).const_mul (w i)

/-- **The divergence of the potential flow is `u − Pu`**, everywhere, `Pu = ∑ᵢ wᵢ u∘Φᵢ`, for weights
of sum `1`. Here (and in `integral_potentialEdge`) enters the symmetry of the family: a permutation
`σ` of the indices with `Φ_{σ i} = Φᵢ⁻¹` and `w_{σ i} = wᵢ` (`σ i = i` allowed), by which the inflow
`∑ᵢ wᵢ (u∘Φᵢ⁻¹ − u)⁺` is `∑ᵢ wᵢ (u∘Φᵢ − u)⁺`; then `a⁺ − (−a)⁺ = a`. -/
theorem edgeDiv_potentialEdge (σ : Equiv.Perm (Fin p)) (hσ : ∀ i x, Φ (σ i) x = (Φ i).symm x)
    (hwσ : ∀ i, w (σ i) = w i) (hw1 : ∑ i, w i = 1) (u : X → ℝ) (x : X) :
    edgeDiv Φ (potentialEdge w Φ u) x = u x - ∑ i, w i * u (Φ i x) := by
  have h1 : ∑ i, potentialEdge w Φ u i ((Φ i).symm x)
      = ∑ i, w i * max (u (Φ i x) - u x) 0 := by
    rw [← Equiv.sum_comp σ fun i => w i * max (u (Φ i x) - u x) 0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [potentialEdge, hwσ, hσ, MeasurableEquiv.apply_symm_apply]
  have h2 : u x = ∑ i, w i * u x := by rw [← Finset.sum_mul, hw1, one_mul]
  rw [edgeDiv, h1, ← Finset.sum_sub_distrib]
  conv_rhs => rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [potentialEdge, ← mul_sub, ← mul_sub]
  congr 1
  rcases le_total (u x) (u (Φ i x)) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- **The mass of the potential flow is the gradient mass**: `∫ ∑ᵢ Jᵢ = ½ ∑ᵢ wᵢ ∫ |u − u∘Φᵢ|`,
the total inflow being the total outflow. -/
theorem integral_potentialEdge (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (σ : Equiv.Perm (Fin p))
    (hσ : ∀ i x, Φ (σ i) x = (Φ i).symm x) (hwσ : ∀ i, w (σ i) = w i)
    (hui : ∀ i, Integrable (fun x => u x - u (Φ i x)) lam) :
    ∫ x, ∑ i, potentialEdge w Φ u i x ∂lam = gradMass lam w Φ u := by
  have hp : ∀ i, Integrable (fun x => max (u x - u (Φ i x)) 0) lam := fun i => (hui i).pos_part
  have hn : ∀ i, Integrable (fun x => max (-(u x - u (Φ i x))) 0) lam := fun i => (hui i).neg_part
  have e1 : ∫ x, ∑ i, potentialEdge w Φ u i x ∂lam
      = ∑ i, w i * ∫ x, max (u x - u (Φ i x)) 0 ∂lam := by
    simp only [potentialEdge]
    rw [integral_finsetSum _ fun i _ => (hp i).const_mul (w i)]
    simp only [integral_const_mul]
  have e2 : ∑ i, w i * ∫ x, max (u x - u (Φ i x)) 0 ∂lam
      = ∑ i, w i * ∫ x, max (-(u x - u (Φ i x))) 0 ∂lam := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwσ, ← (hΦ i).integral_comp (Φ i).measurableEmbedding]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hσ, MeasurableEquiv.symm_apply_apply, neg_sub]
  have e3 : ∑ i, w i * ∫ x, |u x - u (Φ i x)| ∂lam
      = ∑ i, w i * ∫ x, max (u x - u (Φ i x)) 0 ∂lam
        + ∑ i, w i * ∫ x, max (-(u x - u (Φ i x))) 0 ∂lam := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← integral_add (hp i) (hn i)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rcases le_total 0 (u x - u (Φ i x)) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
  rw [e1, gradMass, e3, ← e2]
  ring

/-! ### The gradient mass -/

theorem gradMass_nonneg (hw0 : ∀ i, 0 ≤ w i) (u : X → ℝ) : 0 ≤ gradMass lam w Φ u :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw0 i) (integral_nonneg fun _ => abs_nonneg _))

theorem gradMass_congr_ae (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (h : u =ᵐ[lam] v) :
    gradMass lam w Φ u = gradMass lam w Φ v := by
  unfold gradMass
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h, (hΦ i).quasiMeasurePreserving.ae_eq_comp h] with x h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2]

/-- The gradient mass is subadditive. -/
theorem gradMass_add_le (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hu : Integrable u lam) (hv : Integrable v lam) :
    gradMass lam w Φ (fun x => u x + v x) ≤ gradMass lam w Φ u + gradMass lam w Φ v := by
  unfold gradMass
  rw [← mul_add, ← Finset.sum_add_distrib]
  gcongr with i _
  rw [← mul_add, ← integral_add (integrable_sub_comp hΦ hu i).abs (integrable_sub_comp hΦ hv i).abs]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ fun x => ?_) (hw0 i)
  · exact (integrable_sub_comp hΦ (hu.add hv) i).abs
  · exact (integrable_sub_comp hΦ hu i).abs.add (integrable_sub_comp hΦ hv i).abs
  · simp only
    calc _ = |(u x - u (Φ i x)) + (v x - v (Φ i x))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _

theorem gradMass_neg (u : X → ℝ) : gradMass lam w Φ (fun x => -u x) = gradMass lam w Φ u := by
  unfold gradMass
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← abs_neg]
  congr 1
  ring

/-- **The gradient mass is at most `‖u + a‖₁`**, for every constant `a`: each edge is paid at its
two ends. -/
theorem gradMass_le_integral_abs (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) [IsFiniteMeasure lam] (hu : Integrable u lam) (a : ℝ) :
    gradMass lam w Φ u ≤ ∫ x, |u x + a| ∂lam := by
  have hua : Integrable (fun x => u x + a) lam := hu.add (integrable_const a)
  have h : ∀ i, ∫ x, |u x - u (Φ i x)| ∂lam ≤ 2 * ∫ x, |u x + a| ∂lam := fun i => by
    have hc : ∫ x, |u (Φ i x) + a| ∂lam = ∫ x, |u x + a| ∂lam :=
      (hΦ i).integral_comp (Φ i).measurableEmbedding fun x => |u x + a|
    have hci : Integrable (fun x => u (Φ i x) + a) lam :=
      ((hΦ i).integrable_comp_of_integrable hu).add (integrable_const a)
    calc ∫ x, |u x - u (Φ i x)| ∂lam ≤ ∫ x, (|u x + a| + |u (Φ i x) + a|) ∂lam := by
          refine integral_mono (integrable_sub_comp hΦ hu i).abs (hua.abs.add hci.abs) fun x => ?_
          simp only
          calc _ = |(u x + a) - (u (Φ i x) + a)| := by congr 1; ring
            _ ≤ _ := abs_sub _ _
      _ = _ := by rw [integral_add hua.abs hci.abs, hc]; ring
  calc gradMass lam w Φ u ≤ (1 / 2) * ∑ i, w i * (2 * ∫ x, |u x + a| ∂lam) := by
        unfold gradMass
        gcongr with i _
        · exact hw0 i
        · exact h i
    _ = _ := by rw [← Finset.sum_mul, hw1]; ring

/-- If `u ≥ −a` a.e. and `∫ u = 0`, `λ` a probability, the gradient mass is at most `a`. -/
theorem gradMass_le_of_ge (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) [IsProbabilityMeasure lam] (hu : Integrable u lam) {a : ℝ}
    (ha : ∀ᵐ x ∂lam, -a ≤ u x) (hu0 : ∫ x, u x ∂lam = 0) : gradMass lam w Φ u ≤ a := by
  refine (gradMass_le_integral_abs hΦ hw0 hw1 hu a).trans (le_of_eq ?_)
  rw [integral_congr_ae (g := fun x => u x + a) (ha.mono fun x hx => abs_of_nonneg (by linarith)),
    integral_add hu (integrable_const a), hu0]
  simp

/-- **Cauchy–Schwarz**: the gradient mass is at most `√(E/2)`, `E = ½∫∑ᵢwᵢ(u∘Φᵢ − u)²` the
Dirichlet form, `λ` a probability. -/
theorem gradMass_sq_le (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hw1 : ∑ i, w i = 1) (hw0 : ∀ i, 0 ≤ w i) [IsProbabilityMeasure lam] (hu : MemLp u 2 lam) :
    2 * gradMass lam w Φ u ^ 2 ≤ dirForm (fun i => ⇑(Φ i)) (fun i _ => w i) lam u := by
  have hdm : ∀ i, MemLp (fun x => |u x - u (Φ i x)|) 2 lam := fun i =>
    (hu.sub (hu.comp_measurePreserving (hΦ i))).abs
  have hd1 : ∀ i, Integrable (fun x => |u x - u (Φ i x)|) lam := fun i =>
    (hdm i).integrable one_le_two
  have hd2 : ∀ i, Integrable (fun x => |u x - u (Φ i x)| ^ 2) lam := fun i => (hdm i).integrable_sq
  set m : ℝ := ∑ i, w i * ∫ x, |u x - u (Φ i x)| ∂lam with hm
  have h0 : ∀ i, 0 ≤ ∫ x, |u x - u (Φ i x)| ^ 2 ∂lam
      - 2 * m * ∫ x, |u x - u (Φ i x)| ∂lam + m ^ 2 := fun i => by
    have e : ∫ x, (|u x - u (Φ i x)| - m) ^ 2 ∂lam = ∫ x, |u x - u (Φ i x)| ^ 2 ∂lam
        - 2 * m * ∫ x, |u x - u (Φ i x)| ∂lam + m ^ 2 := by
      have e1 : ∀ x, (|u x - u (Φ i x)| - m) ^ 2
          = |u x - u (Φ i x)| ^ 2 - 2 * m * |u x - u (Φ i x)| + m ^ 2 := fun x => by ring
      simp only [e1]
      have i1 : Integrable (fun x => 2 * m * |u x - u (Φ i x)|) lam := (hd1 i).const_mul _
      have i2 : Integrable (fun x => |u x - u (Φ i x)| ^ 2 - 2 * m * |u x - u (Φ i x)|) lam :=
        (hd2 i).sub i1
      rw [integral_add i2 (integrable_const _), integral_sub (hd2 i) i1, integral_const_mul]
      simp
    rw [← e]
    exact integral_nonneg fun _ => sq_nonneg _
  have h1 : 0 ≤ ∑ i, w i * (∫ x, |u x - u (Φ i x)| ^ 2 ∂lam
      - 2 * m * ∫ x, |u x - u (Φ i x)| ∂lam + m ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (h0 i)
  have e2 : ∑ i, w i * (∫ x, |u x - u (Φ i x)| ^ 2 ∂lam
      - 2 * m * ∫ x, |u x - u (Φ i x)| ∂lam + m ^ 2)
      = ∑ i, w i * ∫ x, |u x - u (Φ i x)| ^ 2 ∂lam - 2 * m * m + m ^ 2 := by
    have : ∀ i, w i * (∫ x, |u x - u (Φ i x)| ^ 2 ∂lam
        - 2 * m * ∫ x, |u x - u (Φ i x)| ∂lam + m ^ 2)
        = w i * ∫ x, |u x - u (Φ i x)| ^ 2 ∂lam
          - 2 * m * (w i * ∫ x, |u x - u (Φ i x)| ∂lam) + w i * m ^ 2 := fun i => by ring
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hm, ← Finset.sum_mul,
      hw1, one_mul]
  have e3 : dirForm (fun i => ⇑(Φ i)) (fun i _ => w i) lam u
      = (1 / 2) * ∑ i, w i * ∫ x, |u x - u (Φ i x)| ^ 2 ∂lam := by
    unfold dirForm
    congr 1
    have e4 : ∀ x, ∑ i, w i * (u (Φ i x) - u x) ^ 2 = ∑ i, w i * |u x - u (Φ i x)| ^ 2 :=
      fun x => Finset.sum_congr rfl fun i _ => by rw [sq_abs]; ring
    simp only [e4]
    rw [integral_finsetSum _ fun i _ => (hd2 i).const_mul (w i)]
    simp only [integral_const_mul]
  rw [e2] at h1
  rw [e3, gradMass, ← hm]
  nlinarith

end Potential

/-! ## (3) The length of the sampler, exactly -/

section Length

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- **A sampler that descends never wastes flow.** `F` a flow with an EGF policy (measurable moves,
no measure preserved), flow matching from `F_init` to `F_term ≠ 0`, finite; `u` measurable such
that `F_out`-a.e. every move of positive weight strictly decreases `u`. Then
`𝔼τ = F_out(𝒮)/F_init(𝒮) + 1`: equality in `theo:sampling_theorem`, with no ergodicity and no
invariant measure. The untraversed part `D` is `π`-invariant and carried by `{f_out > 0}`;
`arctan ∘ u` would decrease strictly in mean under `D`. -/
theorem lintegral_stopTime_eq_of_descent (F : GenerativeFlow X) {Ψ : Fin p → X → X}
    {α : Fin p → X → ℝ} (hπ : IsEGFPolicy F.policy Ψ α) {u : X → ℝ} (hu : Measurable u)
    (hdesc : ∀ᵐ x ∂F.outflow, ∀ i, 0 < α i x → u (Ψ i x) < u x) {Finit Fterm : Measure X}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hterm : Fterm ≠ 0)
    (hFM : F.IsFlowMatching Finit Fterm) :
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)
      = F.outflow Set.univ / Finit Set.univ + 1 := by
  haveI := F.isFiniteMeasure_untraversed Finit Fterm hterm hFM
  have hid := (sampling_theorem_exact F hterm hFM).2
  set D := F.untraversed Finit Fterm with hD
  -- `D` is carried by the outflow
  have hstop := F.ae_stop_untraversed Finit Fterm hterm hFM
  have hZ := F.finit_univ_ne_zero Finit Fterm hterm hFM
  have hms : MeasurableSet {x | F.stop Fterm x = 0} :=
    F.measurable_stop Fterm (measurableSet_singleton 0)
  have hT0 : Fterm {x | F.stop Fterm x = 0} = 0 := by
    have e := congrArg (fun m : Measure X => m {x | F.stop Fterm x = 0}) (F.withDensity_stop Fterm)
    rw [← e, withDensity_apply _ hms]
    exact (setLIntegral_congr_fun hms fun x hx => hx).trans (by simp)
  have hDle : D ≤ (Finit Set.univ)⁻¹ • F.stopBase Fterm := Measure.sub_le
  have hDac : D ≪ F.outflow := by
    intro A hA
    have h1 : D A ≤ D (A ∩ {x | F.stop Fterm x = 0}) + D {x | ¬ F.stop Fterm x = 0} :=
      (measure_mono fun x hx => by
        by_cases h : F.stop Fterm x = 0
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr h).trans (measure_union_le _ _)
    have h2 : D {x | ¬ F.stop Fterm x = 0} = 0 := ae_iff.1 hstop
    have h3 : D (A ∩ {x | F.stop Fterm x = 0}) = 0 := by
      refine le_antisymm ((Measure.le_iff'.1 hDle _).trans (le_of_eq ?_)) zero_le
      rw [Measure.smul_apply, GenerativeFlow.stopBase, Measure.add_apply,
        measure_mono_null Set.inter_subset_right hT0, measure_mono_null Set.inter_subset_left hA]
      simp
    exact le_antisymm (h1.trans (by rw [h2, h3, add_zero])) zero_le
  -- `arctan ∘ u` decreases strictly under one step
  set h : X → ℝ := fun x => Real.arctan (u x) with hh
  have hhm : Measurable h := Real.continuous_arctan.measurable.comp hu
  have hhb : ∀ x, |h x| ≤ Real.pi := fun x => by
    have h1 := Real.neg_pi_div_two_lt_arctan (u x)
    have h2 := Real.arctan_lt_pi_div_two (u x)
    have h3 := Real.pi_pos
    rw [abs_le]; constructor <;> simp only [hh] <;> linarith
  have hhi : Integrable h D := Integrable.of_bound hhm.aestronglyMeasurable Real.pi
    (ae_of_all _ hhb)
  have hbind : D.bind F.policy = D := F.bind_untraversed Finit Fterm hterm hFM
  obtain ⟨k1, k2⟩ := integrable_kernelIntegral_and_integral_bind F.policy (μ := D) (f := h)
    (by rwa [hbind])
  rw [hbind] at k2
  have hlt : ∀ᵐ x ∂D, kernelIntegral F.policy h x < h x := by
    filter_upwards [hDac.ae_le hdesc] with x hx
    have e : kernelIntegral F.policy h x = ∑ i, α i x * h (Ψ i x) :=
      hπ.integral_eq_sum_of_measurable hhm x
    have e' : h x = ∑ i, α i x * h x := by rw [← Finset.sum_mul, hπ.weight_sum, one_mul]
    rw [e, e']
    have hex : ∃ i, 0 < α i x := by
      by_contra hcon
      push Not at hcon
      have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hcon i
      rw [hπ.weight_sum] at this
      linarith
    obtain ⟨i, hi⟩ := hex
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases (hπ.weight_nonneg j x).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (Real.arctan_strictMono (hx j h0)).le h0.le
    · exact mul_lt_mul_of_pos_left (Real.arctan_strictMono (hx i hi)) hi
  have hz : ∫ x, (h x - kernelIntegral F.policy h x) ∂D = 0 := by
    rw [integral_sub hhi k1, k2, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (hlt.mono fun x hx => (sub_pos.2 hx).le)
    (hhi.sub k1)).1 hz
  have hD0 : D = 0 := by
    have : ∀ᵐ x ∂D, False := by
      filter_upwards [hae, hlt] with x h1 h2
      have h1' : h x - kernelIntegral F.policy h x = 0 := h1
      linarith
    rwa [ae_iff, not_false_eq_true, Set.setOf_true, Measure.measure_univ_eq_zero] at this
  rwa [hD0, Measure.coe_zero, Pi.zero_apply, add_zero] at hid

variable {lam : Measure X} {w : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X} {u : X → ℝ}

/-- **The potential flow descends its potential**: a move of positive weight at a point where the
outflow is positive strictly decreases `u`; so, if it is flow matching from `F_init` to
`F_term ≠ 0`, finite, its sampler has length exactly `𝔼τ = F_out(𝒮)/F_init(𝒮) + 1`, for every
measurable `u` whose edges `wᵢ(u − u∘Φᵢ)⁺` are integrable. -/
theorem lintegral_stopTime_potentialFlow (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hu : Measurable u) (hJ : IsEdgeFlow lam (potentialEdge w Φ u)) {Finit Fterm : Measure X}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hterm : Fterm ≠ 0)
    (hFM : (edgeFlow Φ hw0 hw1 hJ).IsFlowMatching Finit Fterm) :
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂((edgeFlow Φ hw0 hw1 hJ).pathLaw Finit Fterm)
      = (edgeFlow Φ hw0 hw1 hJ).outflow Set.univ / Finit Set.univ + 1 := by
  refine lintegral_stopTime_eq_of_descent _ (isEGFPolicy_edgeFlow hw0 hw1 hJ) hu ?_ hterm hFM
  change ∀ᵐ x ∂(lam.withDensity fun x => ENNReal.ofReal (∑ i, potentialEdge w Φ u i x)), _
  rw [ae_withDensity_iff hJ.measurable_sum.ennreal_ofReal]
  refine ae_of_all _ fun x hx i hi => ?_
  have hpos : 0 < ∑ j, potentialEdge w Φ u j x := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hx)
  have h1 : 0 < potentialEdge w Φ u i x := by
    rw [← hJ.edgeWeights_mul_sum (w := w) i x]
    exact mul_pos hi hpos
  by_contra hcon
  rw [potentialEdge, max_eq_right (by linarith), mul_zero] at h1
  exact lt_irrefl _ h1

end Length

/-! ## (4) Under a one-sided gap: the potential `(I − P)⁻¹(f_init − f_term)` -/

section Gap

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {lam : Measure X} [IsProbabilityMeasure lam]
  {w : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)

variable (w) in
/-- **The potential** `u = (I − P)⁻¹ φ ∈ L²₀(λ)`, `P f = ∑ᵢ wᵢ f∘Φᵢ` the Markov operator of the
constant weights (`0` if `I − P` is not invertible, which a one-sided gap excludes). For a
symmetric family it is the Green solution of `EGF/Quant/Exact.lean`
(`steerPotential_eq_greenSol`). -/
def steerPotential (φ : L2Zero ℝ lam) : L2Zero ℝ lam := Ring.inverse (1 - markovOp₀ ℝ w hΦ) φ

/-- **`u` is the unique solution of `u − Pu = φ` in `L²₀`**, under a one-sided gap. -/
theorem steerPotential_eq_iff {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (markovOp₀ ℝ w hΦ) c)
    (φ g : L2Zero ℝ lam) : steerPotential w hΦ φ = g ↔ g - markovOp₀ ℝ w hΦ g = φ := by
  obtain ⟨R, h1, h2, -⟩ := hgap.exists_inverse_one_sub hc
  have hu : IsUnit (1 - markovOp₀ ℝ w hΦ) := isUnit_iff_exists.2 ⟨R, h1, h2⟩
  constructor
  · rintro rfl
    exact congrArg (fun T : L2Zero ℝ lam →L[ℝ] L2Zero ℝ lam => T φ) (Ring.mul_inverse_cancel _ hu)
  · rintro rfl
    exact congrArg (fun T : L2Zero ℝ lam →L[ℝ] L2Zero ℝ lam => T g) (Ring.inverse_mul_cancel _ hu)

/-- **For a symmetric family the transfer is the Markov operator**, `P* = P`. -/
theorem transferOp₀_eq_markovOp₀_of_symm (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (σ : Equiv.Perm (Fin p)) (hσ : ∀ i x, Φ (σ i) x = (Φ i).symm x) (hwσ : ∀ i, w (σ i) = w i) :
    haveI := isMarkovKernel_egfKernelConst hΦ hw0 hw1
    transferOp₀ (egfKernelConst w hΦ) lam (bind_egfKernelConst hΦ hw0 hw1)
      = markovOp₀ ℝ w hΦ := by
  haveI := isMarkovKernel_egfKernelConst hΦ hw0 hw1
  rw [transferOp₀_egfKernelConst hΦ hw0 hw1]
  exact (isSelfAdjoint_markovOp₀ (𝕜 := ℝ) w Φ hΦ σ hσ hwσ).adjoint_eq

/-- **The potential is the Green solution `Gφ` of `EGF/Quant/Exact.lean`** for the kernel with
constant weights. There the outflow is `Gφ + a`, which exists iff `Gφ` is bounded below; here it is
`∑ᵢ wᵢ (Gφ − Gφ∘Φᵢ)⁺`, which always exists. -/
theorem steerPotential_eq_greenSol (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (σ : Equiv.Perm (Fin p)) (hσ : ∀ i x, Φ (σ i) x = (Φ i).symm x) (hwσ : ∀ i, w (σ i) = w i)
    (φ : L2Zero ℝ lam) :
    haveI := isMarkovKernel_egfKernelConst hΦ hw0 hw1
    steerPotential w hΦ φ = greenSol (bind_egfKernelConst hΦ hw0 hw1) φ := by
  haveI := isMarkovKernel_egfKernelConst hΦ hw0 hw1
  rw [greenSol, transferOp₀_eq_markovOp₀_of_symm hΦ hw0 hw1 σ hσ hwσ, steerPotential]

/-- `(Pf)(x) = ∑ᵢ wᵢ f(Φᵢ x)` a.e. on `L²₀`. -/
theorem coeFn_markovOp₀_real (f : L2Zero ℝ lam) :
    (markovOp₀ ℝ w hΦ f : X → ℝ) =ᵐ[lam] fun x => ∑ i, w i * (f : X → ℝ) (Φ i x) := by
  rw [coe_markovOp₀_apply]
  filter_upwards [coeFn_markovOp w hΦ (f : Lp ℝ 2 lam)] with x hx
  rw [hx]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- The Poisson equation, pointwise: `u − ∑ᵢ wᵢ u∘Φᵢ = φ` a.e. -/
theorem steerPotential_sub {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (markovOp₀ ℝ w hΦ) c)
    (φ : L2Zero ℝ lam) : ∀ᵐ x ∂lam, (steerPotential w hΦ φ : X → ℝ) x
      - ∑ i, w i * (steerPotential w hΦ φ : X → ℝ) (Φ i x) = (φ : X → ℝ) x := by
  have h := (steerPotential_eq_iff hΦ hc hgap φ _).1 rfl
  set g := steerPotential w hΦ φ with hg
  have h' : ((g : Lp ℝ 2 lam) - (markovOp₀ ℝ w hΦ g : Lp ℝ 2 lam)) = (φ : Lp ℝ 2 lam) :=
    congrArg Subtype.val h
  filter_upwards [Lp.coeFn_sub (g : Lp ℝ 2 lam) (markovOp₀ ℝ w hΦ g : Lp ℝ 2 lam),
    coeFn_markovOp₀_real hΦ g] with x h1 h2
  rw [← h', h1, Pi.sub_apply, h2]

/-- **(3) The length bound**: `½ ∑ᵢ wᵢ ∫ |u − u∘Φᵢ| ≤ ‖φ‖₂/√(2(1 − c))`, `u = (I − P)⁻¹φ`, under
the one-sided gap `⟪Pf, f⟫ ≤ c‖f‖²` on `L²₀`, `c < 1`. Cauchy–Schwarz, then
`E(u) = ⟪φ, u⟫ ≤ ‖φ‖₂²/(1 − c)`. No symmetry is used here. -/
theorem gradMass_steerPotential_le (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {c : ℝ} (hc : c < 1)
    (hgap : OneSidedGap (markovOp₀ ℝ w hΦ) c) (φ : L2Zero ℝ lam) :
    gradMass lam w Φ (steerPotential w hΦ φ : X → ℝ) ≤ ‖φ‖ / Real.sqrt (2 * (1 - c)) := by
  have h := (steerPotential_eq_iff hΦ hc hgap φ _).1 rfl
  set g := steerPotential w hΦ φ with hg
  have h1 := gradMass_sq_le (u := (g : X → ℝ)) hΦ hw1 hw0 (Lp.memLp (g : Lp ℝ 2 lam))
  rw [← norm_sq_sub_inner_markovOp₀ hΦ hw0 hw1 g] at h1
  have h2 : (⟪markovOp₀ ℝ w hΦ g, g⟫_ℝ : ℝ) ≤ c * ‖g‖ ^ 2 := by simpa using hgap g
  have h3 : ‖g‖ ^ 2 - ⟪markovOp₀ ℝ w hΦ g, g⟫_ℝ = ⟪φ, g⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_left, h]
  have h4 : ⟪φ, g⟫_ℝ ≤ ‖φ‖ * ‖g‖ := real_inner_le_norm φ g
  have hg1 : 0 < 1 - c := by linarith
  set E := ‖g‖ ^ 2 - ⟪markovOp₀ ℝ w hΦ g, g⟫_ℝ with hE
  have h5 : (1 - c) * ‖g‖ ^ 2 ≤ E := by rw [hE]; linarith
  have h6 : (1 - c) * E ≤ ‖φ‖ ^ 2 := by
    have hn := norm_nonneg g
    have hm := norm_nonneg φ
    have h7 : (1 - c) * ‖g‖ ≤ ‖φ‖ := by
      rcases hn.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]; exact hm
      · have : (1 - c) * ‖g‖ * ‖g‖ ≤ ‖φ‖ * ‖g‖ := by nlinarith
        exact le_of_mul_le_mul_right this h0
    have h8 : E ≤ ‖φ‖ * ‖g‖ := by rw [h3]; exact h4
    calc (1 - c) * E ≤ (1 - c) * (‖φ‖ * ‖g‖) := by gcongr
      _ = ‖φ‖ * ((1 - c) * ‖g‖) := by ring
      _ ≤ ‖φ‖ * ‖φ‖ := by gcongr
      _ = _ := by ring
  have hs : 0 < Real.sqrt (2 * (1 - c)) := Real.sqrt_pos.2 (by linarith)
  rw [le_div_iff₀ hs]
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg φ) |>.2
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith

/-! ### The logarithmic bound -/

/-- `P` keeps lower bounds: `f ≥ −a` a.e. gives `Pf ≥ −a` a.e. -/
theorem markovOp₀_ge (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {f : L2Zero ℝ lam} {a : ℝ}
    (h : ∀ᵐ x ∂lam, -a ≤ (f : X → ℝ) x) :
    ∀ᵐ x ∂lam, -a ≤ (markovOp₀ ℝ w hΦ f : X → ℝ) x := by
  have h1 : ∀ᵐ x ∂lam, ∀ i, -a ≤ (f : X → ℝ) (Φ i x) :=
    ae_all_iff.2 fun i => (hΦ i).quasiMeasurePreserving.ae h
  filter_upwards [h1, coeFn_markovOp₀_real hΦ f] with x h2 h3
  rw [h3]
  calc -a = ∑ i, w i * -a := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (hw0 i)

/-- The partial sums `s = ∑_{t<k} Pᵗφ` of the potential: `s − Ps = φ − Pᵏφ`, and `s ≥ −k` when
`φ ≥ −1`. -/
theorem exists_partialPotential (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {φ : L2Zero ℝ lam}
    (h : ∀ᵐ x ∂lam, -1 ≤ (φ : X → ℝ) x) (k : ℕ) :
    ∃ s : L2Zero ℝ lam, s - markovOp₀ ℝ w hΦ s = φ - (markovOp₀ ℝ w hΦ ^ k) φ ∧
      ∀ᵐ x ∂lam, -(k : ℝ) ≤ (s : X → ℝ) x := by
  induction k with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 lam] with x hx
    rw [Submodule.coe_zero, hx]; simp
  | succ k ih =>
    obtain ⟨s, h1, h2⟩ := ih
    refine ⟨φ + markovOp₀ ℝ w hΦ s, ?_, ?_⟩
    · have h3 : markovOp₀ ℝ w hΦ s - markovOp₀ ℝ w hΦ (markovOp₀ ℝ w hΦ s)
          = markovOp₀ ℝ w hΦ φ - (markovOp₀ ℝ w hΦ ^ (k + 1)) φ := by
        rw [← map_sub, h1, map_sub, pow_succ', mul_apply_eq_comp]
      rw [map_add]
      calc _ = φ - markovOp₀ ℝ w hΦ φ
            + (markovOp₀ ℝ w hΦ s - markovOp₀ ℝ w hΦ (markovOp₀ ℝ w hΦ s)) := by abel
        _ = _ := by rw [h3]; abel
    · filter_upwards [h, markovOp₀_ge hΦ hw0 hw1 h2,
        Lp.coeFn_add (φ : Lp ℝ 2 lam) (markovOp₀ ℝ w hΦ s : Lp ℝ 2 lam)] with x h3 h4 h5
      rw [Submodule.coe_add, h5, Pi.add_apply]
      push_cast
      linarith

/-- **The logarithmic length bound, for the same potential.** For `φ₀, φ₁ ≥ −1` in `L²₀` (in the
application `f_init − 1` and `f_term − 1`) and all `k, l`, the gradient mass of
`u = (I − P)⁻¹(φ₀ − φ₁)` is at most `k + l + ‖Pᵏφ₀ − Pˡφ₁‖₂/√(2(1 − c))`. One-sided gap only. -/
theorem gradMass_steerPotential_sub_le (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {c : ℝ}
    (hc : c < 1) (hgap : OneSidedGap (markovOp₀ ℝ w hΦ) c) {φ₀ φ₁ : L2Zero ℝ lam}
    (h₀ : ∀ᵐ x ∂lam, -1 ≤ (φ₀ : X → ℝ) x) (h₁ : ∀ᵐ x ∂lam, -1 ≤ (φ₁ : X → ℝ) x) (k l : ℕ) :
    gradMass lam w Φ (steerPotential w hΦ (φ₀ - φ₁) : X → ℝ) ≤ k + l +
      ‖(markovOp₀ ℝ w hΦ ^ k) φ₀ - (markovOp₀ ℝ w hΦ ^ l) φ₁‖ / Real.sqrt (2 * (1 - c)) := by
  obtain ⟨s, a1, a2⟩ := exists_partialPotential hΦ hw0 hw1 h₀ k
  obtain ⟨t, b1, b2⟩ := exists_partialPotential hΦ hw0 hw1 h₁ l
  set ψ := (markovOp₀ ℝ w hΦ ^ k) φ₀ - (markovOp₀ ℝ w hΦ ^ l) φ₁ with hψ
  set r := steerPotential w hΦ ψ with hr
  have hr1 : r - markovOp₀ ℝ w hΦ r = ψ := (steerPotential_eq_iff hΦ hc hgap ψ _).1 rfl
  have e : steerPotential w hΦ (φ₀ - φ₁) = s + (-t + r) := by
    rw [steerPotential_eq_iff hΦ hc hgap, map_add, map_add, map_neg]
    calc _ = (s - markovOp₀ ℝ w hΦ s) - (t - markovOp₀ ℝ w hΦ t)
          + (r - markovOp₀ ℝ w hΦ r) := by abel
      _ = _ := by rw [a1, b1, hr1, hψ]; abel
  have hi : ∀ f : L2Zero ℝ lam, Integrable (f : X → ℝ) lam := fun f => Markov.integrable_of_Lp _
  have hae : (steerPotential w hΦ (φ₀ - φ₁) : X → ℝ)
      =ᵐ[lam] fun x => (s : X → ℝ) x + (-(t : X → ℝ) x + (r : X → ℝ) x) := by
    rw [e]
    filter_upwards [Lp.coeFn_add (s : Lp ℝ 2 lam) ((-t + r : L2Zero ℝ lam) : Lp ℝ 2 lam),
      Lp.coeFn_add ((-t : L2Zero ℝ lam) : Lp ℝ 2 lam) (r : Lp ℝ 2 lam),
      Lp.coeFn_neg (t : Lp ℝ 2 lam)] with x h1 h2 h3
    rw [Submodule.coe_add, h1, Pi.add_apply, Submodule.coe_add, h2, Pi.add_apply,
      Submodule.coe_neg, h3, Pi.neg_apply]
  rw [gradMass_congr_ae hΦ hae]
  have c1 := gradMass_le_of_ge hΦ hw0 hw1 (hi s) a2 (mem_L2Zero_iff.1 s.2)
  have c2 := gradMass_le_of_ge hΦ hw0 hw1 (hi t) b2 (mem_L2Zero_iff.1 t.2)
  have c3 := gradMass_steerPotential_le hΦ hw0 hw1 hc hgap ψ
  have d1 := gradMass_add_le (w := w) (u := (s : X → ℝ))
    (v := fun x => -(t : X → ℝ) x + (r : X → ℝ) x) hΦ hw0 (hi s) ((hi t).neg.add (hi r))
  have d2 := gradMass_add_le (w := w) (u := fun x => -(t : X → ℝ) x) (v := (r : X → ℝ)) hΦ hw0
    (hi t).neg (hi r)
  have d3 := gradMass_neg (lam := lam) (w := w) (Φ := Φ) (t : X → ℝ)
  linarith

/-! ## (5) The exact flow -/

theorem isEdgeFlow_steer (hw0 : ∀ i, 0 ≤ w i) (φ : L2Zero ℝ lam) :
    IsEdgeFlow lam (potentialEdge w Φ (steerPotential w hΦ φ : X → ℝ)) :=
  isEdgeFlow_potentialEdge hw0 (Lp.stronglyMeasurable _).measurable
    (integrable_sub_comp hΦ (Markov.integrable_of_Lp _))

/-- **The steering flow of `φ`**: `Jᵢ = wᵢ (u − u∘Φᵢ)⁺`, `u = (I − P)⁻¹φ`; policy `αᵢ = Jᵢ/∑ⱼJⱼ`
(the constant weights where `∑ⱼJⱼ = 0`), star outflow `(∑ⱼJⱼ) λ`. -/
def steeringFlow (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (φ : L2Zero ℝ lam) :
    GenerativeFlow X :=
  edgeFlow Φ hw0 hw1 (isEdgeFlow_steer hΦ hw0 φ)

/-- The divergence of the steering edges is `φ` a.e. -/
theorem edgeDiv_steer (hw1 : ∑ i, w i = 1) (σ : Equiv.Perm (Fin p))
    (hσ : ∀ i x, Φ (σ i) x = (Φ i).symm x) (hwσ : ∀ i, w (σ i) = w i) {c : ℝ} (hc : c < 1)
    (hgap : OneSidedGap (markovOp₀ ℝ w hΦ) c) (φ : L2Zero ℝ lam) :
    edgeDiv Φ (potentialEdge w Φ (steerPotential w hΦ φ : X → ℝ)) =ᵐ[lam] (φ : X → ℝ) := by
  filter_upwards [steerPotential_sub hΦ hc hgap φ] with x hx
  rw [edgeDiv_potentialEdge σ hσ hwσ hw1, hx]

/-- `‖φ‖ = ‖f_init − f_term‖₂` for the class of `φ = f_init − f_term`. -/
theorem norm_densityDiffL2 {Finit Fterm : Measure X} [IsFiniteMeasure Finit]
    [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    (hmass : Finit Set.univ = Fterm Set.univ) (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) :
    ‖densityDiffL2 hinit hterm hmass hL2‖
      = (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal := by
  rw [Submodule.coe_norm]
  exact Lp.norm_toLp _ hL2

/-- **Exact steering.** `λ` a probability; `Φ₁, …, Φ_p` invertible measurable `λ`-preserving moves,
constant weights `wᵢ ≥ 0` of sum `1`, the family symmetric (a permutation `σ` of the indices with
`Φ_{σ i} = Φᵢ⁻¹`, `w_{σ i} = wᵢ`); `P f = ∑ᵢ wᵢ f∘Φᵢ` with the one-sided gap `⟪Pf, f⟫ ≤ c‖f‖²` on
`L²₀(λ)`, `c < 1`. For finite `F_init, F_term ≪ λ` of equal mass with `f_init − f_term ∈ L²(λ)`,
the steering flow of `φ = f_init − f_term`:
* is **exactly flow matching**, `F_init + F_out π = F_term + F_out`, with an EGF policy (measurable
  weights in the simplex, depending on the state and on `φ`) and `F_out ≪ λ`;
* has `F_out(𝒮) = ½ ∑ᵢ wᵢ ∫ |u − u∘Φᵢ| dλ ≤ ‖f_init − f_term‖₂ / √(2(1 − c))`;
* if `F_term ≠ 0`, samples `F_term/F_term(𝒮)` exactly, `τ < ∞` a.s., in exactly
  `𝔼τ = 1 + F_out(𝒮)/F_init(𝒮)` steps on average. -/
theorem exact_steering (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (σ : Equiv.Perm (Fin p))
    (hσ : ∀ i x, Φ (σ i) x = (Φ i).symm x) (hwσ : ∀ i, w (σ i) = w i) {c : ℝ} (hc : c < 1)
    (hgap : OneSidedGap (markovOp₀ ℝ w hΦ) c) {Finit Fterm : Measure X} [IsFiniteMeasure Finit]
    [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    (hmass : Finit Set.univ = Fterm Set.univ) (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) :
    let φ := densityDiffL2 hinit hterm hmass hL2
    let F := steeringFlow hΦ hw0 hw1 φ
    IsEGFPolicy F.policy (fun i => ⇑(Φ i))
      (edgeWeights w (potentialEdge w Φ (steerPotential w hΦ φ : X → ℝ))) ∧
    F.outflow ≪ lam ∧ F.IsFlowMatching Finit Fterm ∧
    F.outflow Set.univ = ENNReal.ofReal (gradMass lam w Φ (steerPotential w hΦ φ : X → ℝ)) ∧
    gradMass lam w Φ (steerPotential w hΦ φ : X → ℝ)
      ≤ (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal / Real.sqrt (2 * (1 - c)) ∧
    (Fterm ≠ 0 →
      F.pathLaw Finit Fterm {ω | stopTime ω = ⊤} = 0 ∧
      (F.pathLaw Finit Fterm).map sampledState = normalize Fterm ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)
        = F.outflow Set.univ / Finit Set.univ + 1) := by
  intro φ F
  have hJ := isEdgeFlow_steer (Φ := Φ) hΦ hw0 φ
  have hum : Measurable (steerPotential w hΦ φ : X → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hFM : F.IsFlowMatching Finit Fterm := by
    refine (isFlowMatching_edgeFlow_iff hw0 hw1 hJ hΦ hinit hterm).2 ?_
    exact (edgeDiv_steer hΦ hw1 σ hσ hwσ hc hgap φ).trans
      (coeFn_densityDiffL2 hinit hterm hmass hL2)
  refine ⟨isEGFPolicy_edgeFlow hw0 hw1 hJ, withDensity_absolutelyContinuous _ _, hFM, ?_, ?_,
    fun hne => ?_⟩
  · refine (edgeFlow_outflow_univ hw0 hw1 hJ).trans ?_
    rw [integral_potentialEdge hΦ σ hσ hwσ (integrable_sub_comp hΦ (Markov.integrable_of_Lp _))]
  · rw [← norm_densityDiffL2 hinit hterm hmass hL2]
    exact gradMass_steerPotential_le hΦ hw0 hw1 hc hgap φ
  · obtain ⟨-, -, h3, h4⟩ := sampling_theorem F hne hFM
    exact ⟨h3, h4, lintegral_stopTime_potentialFlow hw0 hw1 hum hJ hne hFM⟩

/-! ### Bounded densities: `√M`, and `log M` -/

/-- The centred density `dμ/dλ − 1 ∈ L²₀` of a probability `μ ≤ Mλ`: `≥ −1`, of norm
`≤ √(M − 1)`. -/
theorem exists_centredDensity {μ : Measure X} [IsProbabilityMeasure μ] {M : ℝ≥0}
    (hμ : μ ≤ (M : ℝ≥0∞) • lam) :
    ∃ φ : L2Zero ℝ lam, (φ : X → ℝ) =ᵐ[lam] (fun x => (μ.rnDeriv lam x).toReal - 1) ∧
      (∀ᵐ x ∂lam, -1 ≤ (φ : X → ℝ) x) ∧ ‖φ‖ ≤ Real.sqrt (M - 1) := by
  have hac : μ ≪ lam := Measure.absolutelyContinuous_of_le_smul hμ
  have hmass : lam Set.univ = μ Set.univ := by rw [measure_univ, measure_univ]
  obtain ⟨h1, h2⟩ := eLpNorm_densityDiff_self_le lam μ hμ
  have h3 : ((-densityDiffL2 .rfl hac hmass h1 : L2Zero ℝ lam) : X → ℝ)
      =ᵐ[lam] fun x => (μ.rnDeriv lam x).toReal - 1 := by
    filter_upwards [Lp.coeFn_neg (densityDiffL2 .rfl hac hmass h1 : Lp ℝ 2 lam),
      coeFn_densityDiffL2 .rfl hac hmass h1, Measure.rnDeriv_self lam] with x e1 e2 e3
    rw [Submodule.coe_neg, e1, Pi.neg_apply, e2, densityDiff, e3]
    simp
  refine ⟨_, h3, h3.mono fun x hx => ?_, ?_⟩
  · rw [hx]; linarith [ENNReal.toReal_nonneg (a := μ.rnDeriv lam x)]
  · rw [norm_neg, norm_densityDiffL2]; exact h2

/-- `‖Pᵏφ‖ ≤ rᵏ‖φ‖` under the norm gap `‖P‖ ≤ r` on `L²₀`. -/
theorem norm_markovOp₀_pow_apply_le {r : ℝ} (hr : NormGap (markovOp₀ ℝ w hΦ) r) (k : ℕ)
    (φ : L2Zero ℝ lam) : ‖(markovOp₀ ℝ w hΦ ^ k) φ‖ ≤ r ^ k * ‖φ‖ := by
  have hr' : ‖markovOp₀ ℝ w hΦ‖ ≤ r := hr
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    calc _ ≤ ‖markovOp₀ ℝ w hΦ‖ * ‖(markovOp₀ ℝ w hΦ ^ k) φ‖ :=
          (markovOp₀ ℝ w hΦ).le_opNorm _
      _ ≤ r * (r ^ k * ‖φ‖) := mul_le_mul hr' ih (norm_nonneg _)
          ((norm_nonneg (markovOp₀ ℝ w hΦ)).trans hr')
      _ = _ := by ring

/-- **The outflow mass of the steering flow between probabilities of bounded density.**
`F_init ≤ M₀λ`, `F_term ≤ M₁λ`, norm gap `‖P‖ ≤ r < 1` on `L²₀(λ)`: for all `k, l`,
`½ ∑ᵢ wᵢ ∫ |u − u∘Φᵢ| ≤ k + l + (rᵏ√(M₀ − 1) + rˡ√(M₁ − 1))/√(2(1 − r))`. The potential `u` does
not depend on `k, l`. -/
theorem gradMass_steer_le_of_bounded (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {r : ℝ}
    (hr1 : r < 1) (hr : NormGap (markovOp₀ ℝ w hΦ) r) {Finit Fterm : Measure X}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] {M₀ M₁ : ℝ≥0}
    (h₀ : Finit ≤ (M₀ : ℝ≥0∞) • lam) (h₁ : Fterm ≤ (M₁ : ℝ≥0∞) • lam) {φ : L2Zero ℝ lam}
    (hφ : (φ : X → ℝ) =ᵐ[lam] densityDiff lam Finit Fterm) (k l : ℕ) :
    gradMass lam w Φ (steerPotential w hΦ φ : X → ℝ) ≤ k + l +
      (r ^ k * Real.sqrt (M₀ - 1) + r ^ l * Real.sqrt (M₁ - 1)) / Real.sqrt (2 * (1 - r)) := by
  obtain ⟨φ₀, a1, a2, a3⟩ := exists_centredDensity h₀
  obtain ⟨φ₁, b1, b2, b3⟩ := exists_centredDensity h₁
  have hr0 : 0 ≤ r := (norm_nonneg (markovOp₀ ℝ w hΦ)).trans hr
  have e : φ = φ₀ - φ₁ := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hφ, a1, b1, Lp.coeFn_sub (φ₀ : Lp ℝ 2 lam) (φ₁ : Lp ℝ 2 lam)] with x h1 h2 h3 h4
    rw [h1, Submodule.coe_sub, h4, Pi.sub_apply, h2, h3, densityDiff]
    ring
  rw [e]
  refine (gradMass_steerPotential_sub_le hΦ hw0 hw1 hr1 hr.oneSidedGap a2 b2 k l).trans ?_
  gcongr
  calc _ ≤ ‖(markovOp₀ ℝ w hΦ ^ k) φ₀‖ + ‖(markovOp₀ ℝ w hΦ ^ l) φ₁‖ := norm_sub_le _ _
    _ ≤ r ^ k * ‖φ₀‖ + r ^ l * ‖φ₁‖ := add_le_add (norm_markovOp₀_pow_apply_le hΦ hr k φ₀)
        (norm_markovOp₀_pow_apply_le hΦ hr l φ₁)
    _ ≤ _ := by gcongr

/-- The best `k` is logarithmic: `k + rᵏA ≤ 2 + max(0, log A/(1 − r))` for some `k`, `0 ≤ r < 1`,
`A ≥ 0`. -/
theorem exists_nat_add_pow_mul_le {r A : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hA : 0 ≤ A) :
    ∃ k : ℕ, k + r ^ k * A ≤ 2 + max 0 (Real.log A / (1 - r)) := by
  have hg : 0 < 1 - r := by linarith
  set m := max 0 (Real.log A / (1 - r)) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  refine ⟨⌈m⌉₊, ?_⟩
  have h1 : (⌈m⌉₊ : ℝ) ≤ m + 1 := (Nat.ceil_lt_add_one hm0).le
  have h2 : m ≤ ⌈m⌉₊ := Nat.le_ceil m
  have h3 : r ^ ⌈m⌉₊ * A ≤ 1 := by
    rcases hA.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact zero_le_one
    have h4 : r ^ ⌈m⌉₊ ≤ Real.exp (-Real.log A) := by
      calc r ^ ⌈m⌉₊ ≤ Real.exp (-(1 - r)) ^ ⌈m⌉₊ := by
            gcongr
            have := Real.add_one_le_exp (-(1 - r))
            linarith
        _ = Real.exp (⌈m⌉₊ * -(1 - r)) := (Real.exp_nat_mul _ _).symm
        _ ≤ _ := by
            rw [Real.exp_le_exp]
            have h5 : Real.log A / (1 - r) ≤ ⌈m⌉₊ := (le_max_right _ _).trans h2
            rw [div_le_iff₀ hg] at h5
            linarith
    calc _ ≤ Real.exp (-Real.log A) * A := by gcongr
      _ = 1 := by rw [Real.exp_neg, Real.exp_log h0, inv_mul_cancel₀ h0.ne']
  linarith

/-! ### Positive weights, and exact universality -/

omit [IsProbabilityMeasure lam] in
/-- **The softmax family of the moves, `L²` outflows**: the generative flows whose policy is
`∑ᵢ αᵢ δ_{Φᵢ}`, `α` the softmax of `p` **measurable** logits, and whose star outflow is `f λ`,
`f ≥ 0` in `L²(λ)`. This is the measurable form of the family of `main.tex:288` at fixed moves. -/
def softmaxL2Family (lam : Measure X) (Φ : Fin p → X ≃ᵐ X) : Set (GenerativeFlow X) :=
  {F | ∃ (s : Fin p → X → ℝ) (f : X → ℝ), (∀ i, Measurable (s i)) ∧
    IsEGFPolicy F.policy (fun i => ⇑(Φ i)) (softmaxWeights s) ∧ MemLp f 2 lam ∧ (∀ x, 0 ≤ f x) ∧
    F.outflow = lam.withDensity fun x => ENNReal.ofReal (f x)}

/-- **Exact steering by a softmax head.** Under the hypotheses of `exact_steering`, for every
`η > 0` some flow of the softmax family with outflow density `≥ η` is exactly flow matching, with
outflow mass exactly `η` more: `Jᵢ + η/p`, the added constant being a circulation. -/
theorem exists_softmax_exact (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (σ : Equiv.Perm (Fin p))
    (hσ : ∀ i x, Φ (σ i) x = (Φ i).symm x) (hwσ : ∀ i, w (σ i) = w i) {c : ℝ} (hc : c < 1)
    (hgap : OneSidedGap (markovOp₀ ℝ w hΦ) c) {Finit Fterm : Measure X} [IsFiniteMeasure Finit]
    [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam) {φ : L2Zero ℝ lam}
    (hφ : (φ : X → ℝ) =ᵐ[lam] densityDiff lam Finit Fterm) {η : ℝ} (hη : 0 < η) :
    ∃ F ∈ softmaxL2Family lam Φ, ENNReal.ofReal η • lam ≤ F.outflow ∧
      F.IsFlowMatching Finit Fterm ∧ F.outflow Set.univ
        = ENNReal.ofReal (gradMass lam w Φ (steerPotential w hΦ φ : X → ℝ) + η) := by
  haveI : NeZero p := ⟨by rintro rfl; simp at hw1⟩
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  set u : X → ℝ := (steerPotential w hΦ φ : X → ℝ) with hu
  have hJ := isEdgeFlow_steer (Φ := Φ) hΦ hw0 φ
  rw [← hu] at hJ
  set K : Fin p → X → ℝ := fun i x => potentialEdge w Φ u i x + η / p with hK
  have hK0 : ∀ i x, 0 < K i x := fun i x => add_pos_of_nonneg_of_pos (hJ.nonneg i x) (by positivity)
  have hKe : IsEdgeFlow lam K := ⟨fun i => (hJ.measurable i).add_const _, fun i x => (hK0 i x).le,
    fun i => (hJ.integrable i).add (integrable_const _)⟩
  have hsum : ∀ x, ∑ i, K i x = ∑ i, potentialEdge w Φ u i x + η := fun x => by
    simp only [hK]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hp.ne']
  have hdiv : edgeDiv Φ K = edgeDiv Φ (potentialEdge w Φ u) := by
    funext x
    simp only [edgeDiv, hK, Finset.sum_add_distrib]
    ring
  have hweights : edgeWeights w K = softmaxWeights fun i x => Real.log (K i x) := by
    funext i x
    have hpos : 0 < ∑ j, K j x := Finset.sum_pos (fun j _ => hK0 j x) Finset.univ_nonempty
    rw [edgeWeights, if_pos hpos, softmaxWeights, Real.exp_log (hK0 i x)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (Real.exp_log (hK0 j x)).symm
  have hu2 : MemLp u 2 lam := Lp.memLp _
  have hJ2 : MemLp (fun x => ∑ i, potentialEdge w Φ u i x) 2 lam := by
    refine memLp_finsetSum _ fun i _ => MemLp.const_mul ?_ (w i)
    exact (hu2.sub (hu2.comp_measurePreserving (hΦ i))).pos_part
  refine ⟨edgeFlow Φ hw0 hw1 hKe, ⟨fun i x => Real.log (K i x), fun x => ∑ i, K i x, fun i =>
    Real.measurable_log.comp (hKe.measurable i), ?_, ?_, hKe.sum_nonneg, rfl⟩, ?_, ?_, ?_⟩
  · rw [← hweights]; exact isEGFPolicy_edgeFlow hw0 hw1 hKe
  · simp only [hsum]; exact hJ2.add (memLp_const η)
  · rw [← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
    rw [hsum]; linarith [hJ.sum_nonneg x]
  · refine (isFlowMatching_edgeFlow_iff hw0 hw1 hKe hΦ hinit hterm).2 ?_
    rw [hdiv]
    exact (edgeDiv_steer hΦ hw1 σ hσ hwσ hc hgap φ).trans hφ
  · rw [edgeFlow_outflow_univ hw0 hw1 hKe]
    simp only [hsum]
    rw [integral_add hJ.integrable_sum (integrable_const _), integral_potentialEdge hΦ σ hσ hwσ
      (integrable_sub_comp hΦ (Markov.integrable_of_Lp _))]
    simp [hu]

/-- **Exact universality, Definition 3.2 as printed** (`main.tex:249–252`): for invertible
`λ`-preserving moves, `λ` a probability, and constant weights `wᵢ ≥ 0` of sum `1`, the family
symmetric, with a one-sided gap on `L²₀(λ)`, the softmax family of these moves is universal: for
any two probabilities `≪ λ` with bounded density it contains a flow that is **exactly** flow
matching. The logits are measurable, not claimed continuous, and depend on the pair. -/
theorem isUniversalFamily_softmaxL2Family (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (σ : Equiv.Perm (Fin p)) (hσ : ∀ i x, Φ (σ i) x = (Φ i).symm x) (hwσ : ∀ i, w (σ i) = w i)
    (hgap : HasOneSidedGap (markovOp₀ ℝ w hΦ)) : IsUniversalFamily lam (softmaxL2Family lam Φ) := by
  obtain ⟨c, hc, hgap⟩ := hgap
  intro μ ν hμ hν hμl hνl ⟨C, hC⟩ ⟨C', hC'⟩
  have hb : ∀ {m : Measure X} {K : ℝ≥0}, (∀ᵐ s ∂lam, m.rnDeriv lam s ≤ K) →
      MemLp (fun x => (m.rnDeriv lam x).toReal) 2 lam := fun {m K} h => by
    refine MemLp.of_bound (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable K ?_
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hx
  have hL2 : MemLp (densityDiff lam ν μ) 2 lam := (hb hC').sub (hb hC)
  have hmass : ν Set.univ = μ Set.univ := by rw [measure_univ, measure_univ]
  obtain ⟨F, hF, -, hFM, -⟩ := exists_softmax_exact hΦ hw0 hw1 σ hσ hwσ hc hgap hνl hμl
    (coeFn_densityDiffL2 hνl hμl hmass hL2) one_pos
  exact ⟨F, hF, hFM⟩

omit [IsProbabilityMeasure lam] in
/-- `IsUniversalFamily` is monotone in the family. -/
theorem IsUniversalFamily.mono {𝓕 𝓖 : Set (GenerativeFlow X)} (h : IsUniversalFamily lam 𝓕)
    (hs : 𝓕 ⊆ 𝓖) : IsUniversalFamily lam 𝓖 := fun μ ν h1 h2 h3 h4 h5 h6 =>
  let ⟨F, hF, hFM⟩ := h μ ν h1 h2 h3 h4 h5 h6
  ⟨F, hs hF, hFM⟩

/-- **Exact steering between probabilities of bounded density.** Under the hypotheses of
`exact_steering`, with a norm gap `‖P‖ ≤ r < 1` on `L²₀(λ)`, for probabilities `F_init ≤ M₀λ`,
`F_term ≤ M₁λ`: one flow with an EGF policy and `F_out ≪ λ` is exactly flow matching, samples
`F_term` exactly in `𝔼τ = 1 + F_out(𝒮)` steps on average, and for **all** `k, l`
`𝔼τ ≤ 1 + k + l + (rᵏ√(M₀ − 1) + rˡ√(M₁ − 1))/√(2(1 − r))`. -/
theorem exact_steering_of_bounded (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (σ : Equiv.Perm (Fin p)) (hσ : ∀ i x, Φ (σ i) x = (Φ i).symm x) (hwσ : ∀ i, w (σ i) = w i)
    {r : ℝ} (hr1 : r < 1) (hr : NormGap (markovOp₀ ℝ w hΦ) r) {Finit Fterm : Measure X}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] {M₀ M₁ : ℝ≥0}
    (h₀ : Finit ≤ (M₀ : ℝ≥0∞) • lam) (h₁ : Fterm ≤ (M₁ : ℝ≥0∞) • lam) :
    ∃ F : GenerativeFlow X, (∃ α, IsEGFPolicy F.policy (fun i => ⇑(Φ i)) α) ∧ F.outflow ≪ lam ∧
      F.IsFlowMatching Finit Fterm ∧ F.pathLaw Finit Fterm {ω | stopTime ω = ⊤} = 0 ∧
      (F.pathLaw Finit Fterm).map sampledState = Fterm ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) = F.outflow Set.univ + 1 ∧
      ∀ k l : ℕ, ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) ≤
        ENNReal.ofReal (1 + k + l +
          (r ^ k * Real.sqrt (M₀ - 1) + r ^ l * Real.sqrt (M₁ - 1)) / Real.sqrt (2 * (1 - r))) := by
  have hinit : Finit ≪ lam := Measure.absolutelyContinuous_of_le_smul h₀
  have hterm : Fterm ≪ lam := Measure.absolutelyContinuous_of_le_smul h₁
  have hmass : Finit Set.univ = Fterm Set.univ := by rw [measure_univ, measure_univ]
  have hb : ∀ {m : Measure X} {K : ℝ≥0}, m ≤ (K : ℝ≥0∞) • lam →
      m ≤ (max M₀ M₁ : ℝ≥0) • lam ∨ ¬ K ≤ max M₀ M₁ := fun {m K} h => by
    by_cases hK : K ≤ max M₀ M₁
    · refine Or.inl (h.trans ?_)
      rw [ENNReal.smul_def]
      gcongr
    · exact Or.inr hK
  have hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam :=
    memLp_densityDiff_of_le ((hb h₀).resolve_right (not_not.2 (le_max_left _ _)))
      ((hb h₁).resolve_right (not_not.2 (le_max_right _ _)))
  obtain ⟨a1, a2, a3, a4, -, a6⟩ := exact_steering hΦ hw0 hw1 σ hσ hwσ hr1 hr.oneSidedGap hinit
    hterm hmass hL2
  obtain ⟨b1, b2, b3⟩ := a6 (IsProbabilityMeasure.ne_zero _)
  rw [normalize_eq_self] at b2
  rw [measure_univ (μ := Finit), div_one] at b3
  refine ⟨_, ⟨_, a1⟩, a2, a3, b1, b2, b3, fun k l => ?_⟩
  have hm := gradMass_steer_le_of_bounded hΦ hw0 hw1 hr1 hr h₀ h₁
    (coeFn_densityDiffL2 hinit hterm hmass hL2) k l
  rw [b3, a4, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (gradMass_nonneg hw0 _) zero_le_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The same by a **softmax head** of measurable logits, `F_out ∈ L²(λ)` with density `≥ η > 0`, at
the cost of `η` in `𝔼τ` (an upper bound here, not an equality). -/
theorem softmax_steering_of_bounded (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (σ : Equiv.Perm (Fin p)) (hσ : ∀ i x, Φ (σ i) x = (Φ i).symm x) (hwσ : ∀ i, w (σ i) = w i)
    {r : ℝ} (hr1 : r < 1) (hr : NormGap (markovOp₀ ℝ w hΦ) r) {Finit Fterm : Measure X}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] {M₀ M₁ : ℝ≥0}
    (h₀ : Finit ≤ (M₀ : ℝ≥0∞) • lam) (h₁ : Fterm ≤ (M₁ : ℝ≥0∞) • lam) {η : ℝ} (hη : 0 < η) :
    ∃ F ∈ softmaxL2Family lam Φ, ENNReal.ofReal η • lam ≤ F.outflow ∧
      F.IsFlowMatching Finit Fterm ∧ F.pathLaw Finit Fterm {ω | stopTime ω = ⊤} = 0 ∧
      (F.pathLaw Finit Fterm).map sampledState = Fterm ∧
      ∀ k l : ℕ, ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) ≤
        ENNReal.ofReal (1 + η + k + l +
          (r ^ k * Real.sqrt (M₀ - 1) + r ^ l * Real.sqrt (M₁ - 1)) / Real.sqrt (2 * (1 - r))) := by
  have hinit : Finit ≪ lam := Measure.absolutelyContinuous_of_le_smul h₀
  have hterm : Fterm ≪ lam := Measure.absolutelyContinuous_of_le_smul h₁
  obtain ⟨φ₀, a1, -, -⟩ := exists_centredDensity h₀
  obtain ⟨φ₁, b1, -, -⟩ := exists_centredDensity h₁
  have hφ : ((φ₀ - φ₁ : L2Zero ℝ lam) : X → ℝ) =ᵐ[lam] densityDiff lam Finit Fterm := by
    filter_upwards [a1, b1, Lp.coeFn_sub (φ₀ : Lp ℝ 2 lam) (φ₁ : Lp ℝ 2 lam)] with x h2 h3 h4
    rw [Submodule.coe_sub, h4, Pi.sub_apply, h2, h3, densityDiff]
    ring
  obtain ⟨F, hF, h1, h2, h3⟩ := exists_softmax_exact hΦ hw0 hw1 σ hσ hwσ hr1 hr.oneSidedGap hinit
    hterm hφ hη
  obtain ⟨-, c1, c2, c3⟩ := sampling_theorem F (IsProbabilityMeasure.ne_zero Fterm) h2
  rw [normalize_eq_self] at c3
  rw [measure_univ (μ := Finit), div_one] at c1
  refine ⟨F, hF, h1, h2, c2, c3, fun k l => c1.trans ?_⟩
  have hm := gradMass_steer_le_of_bounded hΦ hw0 hw1 hr1 hr h₀ h₁ hφ k l
  rw [h3, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add
    (add_nonneg (gradMass_nonneg hw0 _) hη.le) zero_le_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `√(M − 1)/√(2g)` in closed form: the least over `k` of `1 + k + rᵏ√(M − 1)/√(2g)`, `g = 1 − r`,
is at most `3 + max(0, log((M − 1)/(2g))/(2g))`. -/
theorem exists_nat_steer_le {r M : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hM : 1 ≤ M) :
    ∃ k : ℕ, 1 + k + r ^ k * Real.sqrt (M - 1) / Real.sqrt (2 * (1 - r))
      ≤ 3 + max 0 (Real.log ((M - 1) / (2 * (1 - r))) / (2 * (1 - r))) := by
  have hg : 0 < 1 - r := by linarith
  have e : Real.sqrt (M - 1) / Real.sqrt (2 * (1 - r)) = Real.sqrt ((M - 1) / (2 * (1 - r))) :=
    (Real.sqrt_div (by linarith) _).symm
  obtain ⟨k, hk⟩ := exists_nat_add_pow_mul_le hr0 hr1
    (Real.sqrt_nonneg ((M - 1) / (2 * (1 - r))))
  refine ⟨k, ?_⟩
  rw [Real.log_sqrt (div_nonneg (by linarith) (by linarith)), div_div] at hk
  rw [mul_div_assoc, e]
  linarith

end Gap

/-! ## (6) Tori -/

section Torus

variable {d p : ℕ}

/-- **The softmax toroidal model at translations `b`**: all measurable logits and all `f_out ≥ 0`
in `L²(λ)`. It contains `EGF.l2ToroidalModel` (`affineToroidalFamily_l2_subset_softmax`). -/
def softmaxToroidalModel [NeZero p] (b : Fin p → UnitAddTorus (Fin d)) :
    AffineToroidalModel d p where
  Θ := {s : Fin p → UnitAddTorus (Fin d) → ℝ // ∀ i, Measurable (s i)} ×
    {f : UnitAddTorus (Fin d) → ℝ // MemLp f 2 volume ∧ ∀ x, 0 ≤ f x}
  nonempty := ⟨(⟨fun _ _ => 0, fun _ => measurable_const⟩, ⟨0, MemLp.zero, fun _ => le_rfl⟩)⟩
  b _ := b
  α θ := softmaxWeights θ.1.1
  f θ := θ.2.1
  measurable_α θ := measurable_softmaxWeights θ.1.2
  α_pos θ := softmaxWeights_pos θ.1.1
  α_sum θ := sum_softmaxWeights θ.1.1
  lintegral_f_ne_top θ := Markov.lintegral_ofReal_ne_top (θ.2.2.1.integrable one_le_two)

/-- **The softmax toroidal model with free translations** (`main.tex:288`, without the continuity):
the parameters are the translations, `p` measurable logits and `f_out ≥ 0` in `L²(λ)`. -/
def softmaxToroidalModelFree (d p : ℕ) [NeZero p] : AffineToroidalModel d p where
  Θ := (Fin p → UnitAddTorus (Fin d)) × (softmaxToroidalModel (d := d) (p := p) 0).Θ
  nonempty := ⟨(0, (softmaxToroidalModel 0).nonempty.some)⟩
  b θ := θ.1
  α θ := (softmaxToroidalModel (d := d) (p := p) 0).α θ.2
  f θ := (softmaxToroidalModel (d := d) (p := p) 0).f θ.2
  measurable_α θ := (softmaxToroidalModel 0).measurable_α θ.2
  α_pos θ := (softmaxToroidalModel 0).α_pos θ.2
  α_sum θ := (softmaxToroidalModel 0).α_sum θ.2
  lintegral_f_ne_top θ := (softmaxToroidalModel 0).lintegral_f_ne_top θ.2

variable {A : Fin p → Matrix (Fin d) (Fin d) ℤ}

theorem affineToroidalFamily_softmax_subset_free [NeZero p]
    (A : Fin p → Matrix (Fin d) (Fin d) ℤ) (b : Fin p → UnitAddTorus (Fin d)) :
    affineToroidalFamily A (softmaxToroidalModel b)
      ⊆ affineToroidalFamily A (softmaxToroidalModelFree d p) := by
  rintro F ⟨θ, rfl⟩
  exact ⟨(b, θ), rfl⟩

/-- The affine toroidal family of the softmax model is the softmax family of its moves. -/
theorem softmaxL2Family_torusMoves [NeZero p] (hA : ∀ i, IsUnit (A i).det)
    (b : Fin p → UnitAddTorus (Fin d)) :
    softmaxL2Family volume (torusMoves hA b) = affineToroidalFamily A (softmaxToroidalModel b) := by
  ext F
  constructor
  · rintro ⟨s, f, hs, hπ, hf, hf0, hout⟩
    refine ⟨(⟨s, hs⟩, ⟨f, hf, hf0⟩), ?_⟩
    have h1 : ((softmaxToroidalModel b).flow A (⟨s, hs⟩, ⟨f, hf, hf0⟩)).policy = F.policy := by
      ext1 x
      rw [(isEGFPolicy_flow (softmaxToroidalModel b) A (⟨s, hs⟩, ⟨f, hf, hf0⟩)).apply_eq,
        hπ.apply_eq]
      rfl
    have h2 : ((softmaxToroidalModel b).flow A (⟨s, hs⟩, ⟨f, hf, hf0⟩)).outflow = F.outflow :=
      hout.symm
    revert h1 h2
    generalize (softmaxToroidalModel b).flow A (⟨s, hs⟩, ⟨f, hf, hf0⟩) = G
    intro h1 h2
    cases F; cases G
    simp only at h1 h2
    subst h1 h2
    rfl
  · rintro ⟨θ, rfl⟩
    exact ⟨θ.1.1, θ.2.1, θ.1.2, isEGFPolicy_flow (softmaxToroidalModel b) A θ, θ.2.2.1, θ.2.2.2,
      rfl⟩

/-- The softmax model at `b` contains the `L²` model at `b` (uniform weights: zero logits). -/
theorem affineToroidalFamily_l2_subset_softmax [NeZero p] (hp : 0 < p)
    (hA : ∀ i, IsUnit (A i).det) (b : Fin p → UnitAddTorus (Fin d)) :
    affineToroidalFamily A (l2ToroidalModel hp b)
      ⊆ affineToroidalFamily A (softmaxToroidalModel b) := by
  rw [← softmaxL2Family_torusMoves hA b]
  rintro F ⟨θ, rfl⟩
  have e : softmaxWeights (fun (_ : Fin p) (_ : UnitAddTorus (Fin d)) => (0 : ℝ))
      = (l2ToroidalModel hp b).α θ := by
    funext i x
    simp [softmaxWeights, l2ToroidalModel]
  refine ⟨fun _ _ => 0, θ.1, fun _ => measurable_const, ?_, θ.2.1, θ.2.2, rfl⟩
  rw [e]
  exact isEGFPolicy_flow (l2ToroidalModel hp b) A θ

/-- **Exact universality on `𝕋^d`**, Definition 3.2 as printed: affine moves with `det Aᵢ = ±1`,
closed under inversion by a permutation `σ` (`A_{σ i}Aᵢ = 1`), at paired translations `b`, with a
one-sided gap of the uniform policy at `b`. -/
theorem torus_isUniversalFamily [NeZero p] (hA : ∀ i, IsUnit (A i).det) (σ : Equiv.Perm (Fin p))
    (hpair : ∀ i, A (σ i) * A i = 1) {b : Fin p → UnitAddTorus (Fin d)}
    (hb : IsPairedTranslation A σ b)
    (hgap : HasOneSidedGap (markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ))
      (measurePreserving_torusAffineMEquiv hA b))) :
    IsUniversalFamily volume (affineToroidalFamily A (softmaxToroidalModel b)) := by
  rw [← softmaxL2Family_torusMoves hA b]
  exact isUniversalFamily_softmaxL2Family (measurePreserving_torusAffineMEquiv hA b)
    burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight σ
    ((isPairedTranslation_iff hA hpair b).1 hb) (fun _ => rfl) hgap

/-- **From the uniform source on `𝕋^d`**: under the hypotheses of `torus_isUniversalFamily` with the
norm gap `‖P_b‖ ≤ r < 1` at `b`, for every probability `ν ≤ Mλ` one flow with an EGF policy on the
moves is exactly flow matching from `λ` to `ν`, samples `ν` exactly, in `𝔼τ = 1 + F_out(𝕋^d)`
steps, with `𝔼τ ≤ 1 + k + rᵏ√(M − 1)/√(2g)` for all `k`, `g = 1 − r`, and
`𝔼τ ≤ 3 + max(0, log((M − 1)/(2g))/(2g))`. -/
theorem torus_exact_steering [NeZero p] (hA : ∀ i, IsUnit (A i).det) (σ : Equiv.Perm (Fin p))
    (hpair : ∀ i, A (σ i) * A i = 1) {b : Fin p → UnitAddTorus (Fin d)}
    (hb : IsPairedTranslation A σ b) {r : ℝ} (hr1 : r < 1)
    (hr : NormGap (markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ))
      (measurePreserving_torusAffineMEquiv hA b)) r)
    {ν : Measure (UnitAddTorus (Fin d))} [IsProbabilityMeasure ν] {M : ℝ≥0}
    (hν : ν ≤ (M : ℝ≥0∞) • volume) :
    ∃ F : GenerativeFlow (UnitAddTorus (Fin d)),
      (∃ α, IsEGFPolicy F.policy (fun i => torusAffine (A i) (b i)) α) ∧ F.outflow ≪ volume ∧
      F.IsFlowMatching volume ν ∧ F.pathLaw volume ν {ω | stopTime ω = ⊤} = 0 ∧
      (F.pathLaw volume ν).map sampledState = ν ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume ν) = F.outflow Set.univ + 1 ∧
      (∀ k : ℕ, ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume ν) ≤
        ENNReal.ofReal (1 + k + r ^ k * Real.sqrt (M - 1) / Real.sqrt (2 * (1 - r)))) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume ν) ≤
        ENNReal.ofReal (3 + max 0 (Real.log ((M - 1) / (2 * (1 - r))) / (2 * (1 - r)))) := by
  have h0 : (volume : Measure (UnitAddTorus (Fin d))) ≤ ((1 : ℝ≥0) : ℝ≥0∞) • volume := by simp
  obtain ⟨F, a1, a2, a3, a4, a5, a6, a7⟩ := exact_steering_of_bounded
    (measurePreserving_torusAffineMEquiv hA b) burgerTorus_uniformWeight_nonneg
    burgerTorus_sum_uniformWeight σ ((isPairedTranslation_iff hA hpair b).1 hb) (fun _ => rfl)
    hr1 hr h0 hν
  have h7 : ∀ k : ℕ, ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume ν) ≤
      ENNReal.ofReal (1 + k + r ^ k * Real.sqrt (M - 1) / Real.sqrt (2 * (1 - r))) := fun k => by
    have h := a7 0 k
    simpa using h
  refine ⟨F, a1, a2, a3, a4, a5, a6, h7, ?_⟩
  have hM : (1 : ℝ) ≤ M := by
    have h := Measure.le_iff'.1 hν Set.univ
    rw [Measure.smul_apply, measure_univ, measure_univ, smul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hr0 : 0 ≤ r := (norm_nonneg (markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ))
    (measurePreserving_torusAffineMEquiv hA b))).trans hr
  obtain ⟨k, hk⟩ := exists_nat_steer_le hr0 hr1 hM
  exact (h7 k).trans (ENNReal.ofReal_le_ofReal hk)

end Torus

/-! ### The minimal four moves of `𝕋²` -/

section Minimal

theorem minimalMoves_normGap_real (b : Fin 4 → UnitAddTorus (Fin 2)) :
    NormGap (markovOp₀ ℝ (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ))
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)) (92593 / 94400) :=
  (minimalMoves_gaps_sharp b).1

/-- **All measurable state-dependent weights make the printed Definition 3.2 true; uniform weights do
not.**
`𝕋²`, EGF's minimal four moves `x ↦ Sx + b₀, S⁻¹x + b₁, Tx + b₂, T⁻¹x + b₃` at every paired
translation `b` (`b₀, b₂` free, `b₁, b₃` determined: `EGF.pairedTranslations`). With `f_out ≥ 0` in
`L²(λ)`:
* uniform weights: the family is `ε`-universal and **not** universal as printed;
* softmax of measurable logits, same moves: the family **is** universal as printed (exact flow
  matching for all probabilities of bounded density), and each of its flows is an EGF
  (`EGF.IsEGFErgodic`). -/
theorem minimalMoves_softmax_exact_uniform_not (b : Fin 4 → UnitAddTorus (Fin 2))
    (hb : IsPairedTranslation minimalMoves burgerPairing b) :
    (IsUniversalFamilyEps volume
        (affineToroidalFamily minimalMoves (l2ToroidalModel (by norm_num) b)) ∧
      ¬ IsUniversalFamily volume
        (affineToroidalFamily minimalMoves (l2ToroidalModel (by norm_num) b))) ∧
    IsUniversalFamily volume (affineToroidalFamily minimalMoves (softmaxToroidalModel b)) ∧
    ∀ F ∈ affineToroidalFamily minimalMoves (softmaxToroidalModel b),
      ∃ α, IsEGFErgodic volume F
        (fun i => torusAffineME (minimalMoves i) (b i) (isUnit_det_minimalMoves i)) α := by
  obtain ⟨h1, -, h3, -, h5⟩ := minimalMoves_eps_universal_not_exact b
  refine ⟨⟨h1, h5⟩, torus_isUniversalFamily isUnit_det_minimalMoves burgerPairing
    minimalMoves_pairing hb ⟨_, by norm_num, (minimalMoves_normGap_real b).oneSidedGap⟩, ?_⟩
  rintro F ⟨θ, rfl⟩
  obtain ⟨G, hG⟩ := affineToroidalFamily_nonempty minimalMoves (l2ToroidalModel (by norm_num) b)
  exact ⟨_, isEGFPolicy_flow (softmaxToroidalModel b) minimalMoves θ,
    fun i => nonsingular_torusAffineME _ _ _, (h3 G hG).2.ergodic⟩

/-- **The measurable form of the paper's affine toroidal family** (`main.tex:288`: free
translations, a softmax head, a scalar head) for the minimal four moves is universal in the sense
of Definition 3.2 as printed. "Measurable form": all measurable logits and all `f_out ≥ 0` in
`L²(λ)`, none claimed continuous. No family with finitely many real parameters (all of `ℝⁿ`, or
a σ-compact set), translations and edge flows `αᵢ f_out` continuous in them (in the norm of
`L¹(λ)`), is universal in that sense
(`EGF.not_isUniversalFamily_of_finiteParameters`, `EGF/Quant/FiniteParameters.lean`). -/
theorem minimalMoves_free_softmax_isUniversalFamily :
    IsUniversalFamily volume (affineToroidalFamily minimalMoves (softmaxToroidalModelFree 2 4)) :=
  (minimalMoves_softmax_exact_uniform_not 0 fun i => by
    rw [Pi.zero_apply, Pi.zero_apply, map_zero, neg_zero]).2.1.mono
    (affineToroidalFamily_softmax_subset_free minimalMoves 0)

/-- **The length on `𝕋²`**, minimal four moves, every paired translation, uniform source, any
probability `ν ≤ Mλ`: one flow, exactly flow matching, samples `ν` exactly in
`𝔼τ = 1 + F_out(𝕋²)` steps, with
`𝔼τ ≤ 1 + k + (92593/94400)ᵏ √(47200(M − 1)/1807)` for all `k` (`k = 0`:
`1 + √(47200(M − 1)/1807)`) and
`𝔼τ ≤ 3 + max(0, (47200/1807) log(47200(M − 1)/1807))`. The last form is below the `k = 0` one only
from `M ≈ 3446` on (at `M = 1000`: `268.7` against `162.6`, and `111.7` at `k = 59`). -/
theorem minimalMoves_exact_steering {b : Fin 4 → UnitAddTorus (Fin 2)}
    (hb : IsPairedTranslation minimalMoves burgerPairing b)
    {ν : Measure (UnitAddTorus (Fin 2))} [IsProbabilityMeasure ν] {M : ℝ≥0}
    (hν : ν ≤ (M : ℝ≥0∞) • volume) :
    ∃ F : GenerativeFlow (UnitAddTorus (Fin 2)),
      (∃ α, IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (b i)) α) ∧
      F.outflow ≪ volume ∧ F.IsFlowMatching volume ν ∧
      (F.pathLaw volume ν).map sampledState = ν ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume ν) = F.outflow Set.univ + 1 ∧
      (∀ k : ℕ, ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume ν) ≤ ENNReal.ofReal
        (1 + k + (92593 / 94400) ^ k * Real.sqrt (47200 / 1807 * (M - 1)))) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume ν) ≤ ENNReal.ofReal
        (3 + max 0 (47200 / 1807 * Real.log (47200 / 1807 * (M - 1)))) := by
  obtain ⟨F, a1, a2, a3, -, a5, a6, a7, a8⟩ := torus_exact_steering isUnit_det_minimalMoves
    burgerPairing minimalMoves_pairing hb (by norm_num) (minimalMoves_normGap_real b) hν
  have e : ((M : ℝ) - 1) / (2 * (1 - 92593 / 94400)) = 47200 / 1807 * (M - 1) := by
    rw [show (2 * (1 - 92593 / 94400) : ℝ) = 1807 / 47200 by norm_num]; field_simp
  refine ⟨F, a1, a2, a3, a5, a6, fun k => (a7 k).trans (le_of_eq ?_), a8.trans (le_of_eq ?_)⟩
  · rw [mul_div_assoc, ← Real.sqrt_div' _ (by norm_num), e]
  · rw [e, show (2 * (1 - 92593 / 94400) : ℝ) = 1807 / 47200 by norm_num]
    congr 3
    field_simp

/-- **In numbers**: `𝔼τ ≤ 16.34` for `ν ≤ 10λ`, `≤ 111.7` for `ν ≤ 1000λ`, with no error. -/
theorem minimalMoves_exact_steering_numbers {b : Fin 4 → UnitAddTorus (Fin 2)}
    (hb : IsPairedTranslation minimalMoves burgerPairing b)
    {ν : Measure (UnitAddTorus (Fin 2))} [IsProbabilityMeasure ν] :
    (ν ≤ ((10 : ℝ≥0) : ℝ≥0∞) • volume → ∃ F : GenerativeFlow (UnitAddTorus (Fin 2)),
      (∃ α, IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (b i)) α) ∧
      F.outflow ≪ volume ∧ F.IsFlowMatching volume ν ∧ (F.pathLaw volume ν).map sampledState = ν ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume ν) ≤ ENNReal.ofReal 16.34) ∧
    (ν ≤ ((1000 : ℝ≥0) : ℝ≥0∞) • volume → ∃ F : GenerativeFlow (UnitAddTorus (Fin 2)),
      (∃ α, IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (b i)) α) ∧
      F.outflow ≪ volume ∧ F.IsFlowMatching volume ν ∧ (F.pathLaw volume ν).map sampledState = ν ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume ν) ≤ ENNReal.ofReal 111.7) := by
  constructor <;> intro hν <;>
    obtain ⟨F, a1, a2, a3, a5, -, a7, -⟩ := minimalMoves_exact_steering hb hν
  · refine ⟨F, a1, a2, a3, a5, (a7 0).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h : Real.sqrt (47200 / 1807 * (((10 : ℝ≥0) : ℝ) - 1)) ≤ 15.34 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    push_cast at h ⊢
    rw [pow_zero]
    linarith
  · refine ⟨F, a1, a2, a3, a5, (a7 59).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h : Real.sqrt (47200 / 1807 * (((1000 : ℝ≥0) : ℝ) - 1)) ≤ 161.55 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h2 : (92593 / 94400 : ℝ) ^ 59 ≤ 0.32 := by norm_num
    have h3 : (92593 / 94400 : ℝ) ^ 59 * Real.sqrt (47200 / 1807 * (((1000 : ℝ≥0) : ℝ) - 1))
        ≤ 0.32 * 161.55 := mul_le_mul h2 h (Real.sqrt_nonneg _) (by norm_num)
    push_cast at h3 ⊢
    linarith

/-- **Three regimes at one target**, `ν_M = M 1_B λ` (`torusTarget 2 M`), source `λ`, minimal four
moves, `M ≥ 1`:
* at every paired translation `b`, one flow with state-dependent weights samples `ν_M` **exactly**
  with `𝔼τ ≤ 3 + max(0, (47200/1807) log(47200(M − 1)/1807))`;
* a flow with any `λ`-preserving policy (constant weights included, any moves), any stopping
  density, `TV(s_τ, ν_M) ≤ ε ≤ 1`, has `𝔼τ ≥ (1 − ε)²M/2 + (1 − ε)/2`;
* a flow with **any** weights on these moves at any translations `b'`, `TV(s_τ, ν_M) ≤ ε ≤ 1`,
  `(1 − ε)M ≥ 2`, has `𝔼τ ≥ ((1 − ε)/2)(⌊log₄((1 − ε)M/2)⌋ + 1)`.
So for these moves the order `log M` is attained, exactly, by state-dependent weights, and the order
`M` is needed by `λ`-preserving ones. The constants of the two logarithmic sides differ. -/
theorem minimalMoves_three_lengths {b : Fin 4 → UnitAddTorus (Fin 2)}
    (hb : IsPairedTranslation minimalMoves burgerPairing b) {M : ℝ≥0} (hM : 1 ≤ M) :
    (∃ F : GenerativeFlow (UnitAddTorus (Fin 2)),
      (∃ α, IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (b i)) α) ∧
      F.IsFlowMatching volume (torusTarget 2 M) ∧
      (F.pathLaw volume (torusTarget 2 M)).map sampledState = torusTarget 2 M ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume (torusTarget 2 M)) ≤ ENNReal.ofReal
        (3 + max 0 (47200 / 1807 * Real.log (47200 / 1807 * (M - 1))))) ∧
    ∀ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))) (ε : ℝ),
      0 ≤ ε → ε ≤ 1 →
      tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 M) ≤ ENNReal.ofReal ε →
      (volume.bind F.policy ≤ volume → ENNReal.ofReal ((1 - ε) ^ 2 * M / 2 + (1 - ε) / 2)
        ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm)) ∧
      ∀ (b' : Fin 4 → UnitAddTorus (Fin 2)) (α : Fin 4 → UnitAddTorus (Fin 2) → ℝ),
        IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (b' i)) α → 2 ≤ (1 - ε) * M →
        ENNReal.ofReal ((1 - ε) / 2 * (⌊Real.logb (4 : ℕ) ((1 - ε) * M / 2)⌋₊ + 1))
          ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := by
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := 2) hM
  refine ⟨?_, fun F Fterm ε h0 h1 hTV => ?_⟩
  · obtain ⟨F, a1, -, a3, a5, -, -, a8⟩ := minimalMoves_exact_steering hb hle
    exact ⟨F, a1, a3, a5, a8⟩
  · obtain ⟨c1, -, c3⟩ := torus_factor_M_unavoidable hM F Fterm h0 h1 hTV
    exact ⟨c1, fun b' α hα h2 => c3 (by norm_num) isUnit_det_minimalMoves hα h2⟩

/-- **At `M = 1000`**, source `λ`, minimal four moves, every paired translation: exact sampling of
`ν₁₀₀₀` with `𝔼τ ≤ 111.7` by state-dependent weights; within `TV ≤ 1/100` of it, any flow with a
`λ`-preserving policy (constant weights included), run from `λ`, needs `𝔼τ ≥ 490.5`. -/
theorem minimalMoves_thousand {b : Fin 4 → UnitAddTorus (Fin 2)}
    (hb : IsPairedTranslation minimalMoves burgerPairing b) :
    (∃ F : GenerativeFlow (UnitAddTorus (Fin 2)),
      (∃ α, IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (b i)) α) ∧
      F.IsFlowMatching volume (torusTarget 2 1000) ∧
      (F.pathLaw volume (torusTarget 2 1000)).map sampledState = torusTarget 2 1000 ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume (torusTarget 2 1000))
        ≤ ENNReal.ofReal 111.7) ∧
    ∀ (F : GenerativeFlow (UnitAddTorus (Fin 2))) (Fterm : Measure (UnitAddTorus (Fin 2))),
      volume.bind F.policy ≤ volume →
      tvDist ((F.pathLaw volume Fterm).map sampledState) (torusTarget 2 1000)
        ≤ ENNReal.ofReal (1 / 100) →
      ENNReal.ofReal 490.5 ≤ ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume Fterm) := by
  have hM : (1 : ℝ≥0) ≤ 1000 := by norm_num
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := 2) hM
  refine ⟨?_, fun F Fterm hinv hTV => ?_⟩
  · obtain ⟨F, a1, -, a3, a5, a6⟩ := (minimalMoves_exact_steering_numbers hb).2 hle
    exact ⟨F, a1, a3, a5, a6⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((torus_factor_M_unavoidable hM F Fterm
      (by norm_num) (by norm_num) hTV).1 hinv)
    push_cast
    norm_num

end Minimal

/-! ### The unit shears, and every dimension `d ≥ 2` -/

section MoreTori

variable {d p : ℕ}

/-- The real norm gap from the complex one, for affine moves of `𝕋^d`, uniform weights. -/
theorem torus_normGap_real_of_complex {A : Fin p → Matrix (Fin d) (Fin d) ℤ}
    (hA : ∀ i, IsUnit (A i).det) (b : Fin p → UnitAddTorus (Fin d)) {c : ℝ}
    (h : NormGap (markovOp₀ ℂ (fun _ : Fin p => 1 / (p : ℝ))
      (fun i => measurePreserving_torusAffine (hA i) (b i))) c) :
    NormGap (markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ))
      (measurePreserving_torusAffineMEquiv hA b)) c := by
  have e := norm_markovOp₀_pow_complex (fun _ : Fin p => 1 / (p : ℝ))
    (fun i => measurePreserving_torusAffine (hA i) (b i)) 1
  rw [pow_one, pow_one] at e
  exact e.symm.trans_le h

/-- The pairing of `r` copies of a paired family. -/
def blockPairing (r : ℕ) (σ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (r * p)) :=
  (finProdFinEquiv.symm.trans ((Equiv.refl (Fin r)).prodCongr σ)).trans finProdFinEquiv

/-- The covering moves pair with their inverses when the planar ones do. -/
theorem coverMoves_pairing (hd : 2 ≤ d) {A : Fin p → Matrix (Fin 2) (Fin 2) ℤ}
    {σ : Equiv.Perm (Fin p)} (hpair : ∀ i, A (σ i) * A i = 1) (s : Fin ((d + 1) / 2 * p)) :
    coverMoves hd A (blockPairing _ σ s) * coverMoves hd A s = 1 := by
  simp only [coverMoves, uniformBlockMoves, blockMoves, blockPairing, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  change embedBlock (coverBlock hd (finProdFinEquiv.symm s).1) (A (σ (finProdFinEquiv.symm s).2)) *
    embedBlock (coverBlock hd (finProdFinEquiv.symm s).1) (A (finProdFinEquiv.symm s).2) = 1
  rw [embedBlock_mul, hpair, embedBlock_one]

/-- **The unit shears of `𝕋²`** `{T^{±1}, U^{±1}}`, every paired translation, gap `(3 − 2√2)/4`:
exact universality by softmax weights, and from `λ` to any probability `ν ≤ 10λ` an exact flow with
`𝔼τ ≤ 11.25`. -/
theorem unitShears_exact_steering {b : Fin 4 → UnitAddTorus (Fin 2)}
    (hb : IsPairedTranslation (burgerMoves 1 1) burgerPairing b) :
    IsUniversalFamily volume (affineToroidalFamily (burgerMoves 1 1) (softmaxToroidalModel b)) ∧
    ∀ (ν : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure ν],
      ν ≤ ((10 : ℝ≥0) : ℝ≥0∞) • volume → ∃ F : GenerativeFlow (UnitAddTorus (Fin 2)),
      (∃ α, IsEGFPolicy F.policy (fun i => torusAffine (burgerMoves 1 1 i) (b i)) α) ∧
      F.outflow ≪ volume ∧ F.IsFlowMatching volume ν ∧ (F.pathLaw volume ν).map sampledState = ν ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume ν) ≤ ENNReal.ofReal 11.25 := by
  obtain ⟨hs1, hs2⟩ := sqrt_two_bounds_four
  have hg : NormGap (markovOp₀ ℝ (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ))
      (measurePreserving_torusAffineMEquiv (isUnit_det_burgerMoves 1 1) b))
      ((1 + 2 * Real.sqrt 2) / 4) := (unitShears_gaps_sharp b).1
  have hr1 : (1 + 2 * Real.sqrt 2) / 4 < 1 := by linarith
  refine ⟨torus_isUniversalFamily (isUnit_det_burgerMoves 1 1) burgerPairing
    (burgerMoves_pairing 1 1) hb ⟨_, hr1, hg.oneSidedGap⟩, fun ν _ hν => ?_⟩
  obtain ⟨F, a1, a2, a3, -, a5, -, a7, -⟩ := torus_exact_steering (isUnit_det_burgerMoves 1 1)
    burgerPairing (burgerMoves_pairing 1 1) hb hr1 hg hν
  refine ⟨F, a1, a2, a3, a5, (a7 0).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hpos : 0 < 2 * (1 - (1 + 2 * Real.sqrt 2) / 4) := by linarith
  rw [pow_zero, one_mul, ← Real.sqrt_div' _ hpos.le]
  have h : Real.sqrt ((((10 : ℝ≥0) : ℝ) - 1) / (2 * (1 - (1 + 2 * Real.sqrt 2) / 4))) ≤ 10.25 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hpos]
    push_cast
    nlinarith
  push_cast at h ⊢
  linarith

/-- **Every dimension `d ≥ 2`**: the minimal four moves on the covering pairs of coordinates
(`coverMoves`), every paired translation, gap `(1807/94400)/⌈d/2⌉`: exact universality by softmax
weights, and from `λ` to any probability `ν ≤ Mλ` an exact flow with
`𝔼τ ≤ 1 + √((47200/1807) ⌈d/2⌉ (M − 1))`. -/
theorem coverMoves_exact_steering (hd : 2 ≤ d)
    {b : Fin ((d + 1) / 2 * 4) → UnitAddTorus (Fin d)}
    (hb : IsPairedTranslation (coverMoves hd minimalMoves) (blockPairing _ burgerPairing) b) :
    haveI : NeZero ((d + 1) / 2 * 4) := ⟨by omega⟩
    IsUniversalFamily volume
      (affineToroidalFamily (coverMoves hd minimalMoves) (softmaxToroidalModel b)) ∧
    ∀ (ν : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure ν] (M : ℝ≥0),
      ν ≤ (M : ℝ≥0∞) • volume → ∃ F : GenerativeFlow (UnitAddTorus (Fin d)),
      (∃ α, IsEGFPolicy F.policy (fun s => torusAffine (coverMoves hd minimalMoves s) (b s)) α) ∧
      F.outflow ≪ volume ∧ F.IsFlowMatching volume ν ∧ (F.pathLaw volume ν).map sampledState = ν ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume ν) ≤ ENNReal.ofReal
        (1 + Real.sqrt (47200 / 1807 * ((d + 1) / 2 : ℕ) * (M - 1))) := by
  haveI : NeZero ((d + 1) / 2 * 4) := ⟨by omega⟩
  have hc : (0 : ℝ) < ((d + 1) / 2 : ℕ) := by exact_mod_cast (by omega : 0 < (d + 1) / 2)
  have hg := torus_normGap_real_of_complex (isUnit_det_coverMoves hd isUnit_det_minimalMoves) b
    ((coverMoves_minimalMoves_normGap hd).1 b)
  have hr1 : 1 - 1807 / 94400 / (((d + 1) / 2 : ℕ) : ℝ) < 1 := by
    have : 0 < 1807 / 94400 / (((d + 1) / 2 : ℕ) : ℝ) := by positivity
    linarith
  have hpair := coverMoves_pairing hd minimalMoves_pairing
  refine ⟨torus_isUniversalFamily _ _ hpair hb ⟨_, hr1, hg.oneSidedGap⟩, fun ν _ M hν => ?_⟩
  obtain ⟨F, a1, a2, a3, -, a5, -, a7, -⟩ := torus_exact_steering _ _ hpair hb hr1 hg hν
  refine ⟨F, a1, a2, a3, a5, (a7 0).trans (le_of_eq ?_)⟩
  rw [pow_zero, one_mul, sub_sub_cancel, ← Real.sqrt_div' _ (by positivity)]
  congr 3
  · simp
  · field_simp
    ring

end MoreTori

/-! ## (7) The sphere, conditionally on Bourgain–Gamburd's Theorem 1 -/

section Sphere

/-- **The sphere `S^{n−1}`, conditionally**: rotations closed under inversion by a permutation
`σ`, with Bourgain–Gamburd's one-sided gap for the uniform policy as a **hypothesis**. Then the
softmax family of these rotations is universal as printed, for the uniform probability. -/
theorem sphere_isUniversalFamily_of_gap {n p : ℕ} [NeZero n] [NeZero p] (Φ : Fin p → SO n)
    (σ : Equiv.Perm (Fin p)) (hσ : ∀ i, Φ (σ i) = (Φ i)⁻¹)
    (hgap : HasBGSpectralGap (sphereUniformKernel Φ) (sphereVolume n)) :
    IsUniversalFamily (sphereProb n) (softmaxL2Family (sphereProb n) fun i => rotMEquiv (Φ i)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have he : ∀ i, MeasurePreserving (rotMEquiv (Φ i)) (sphereProb n) (sphereProb n) := fun i =>
    (measurePreserving_rotSphere (Φ i)).smul_measure _
  have h := hgap.smul_measure (c := (sphereVolume n Set.univ)⁻¹)
    (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    (ENNReal.inv_ne_top.2 (sphereVolume_univ_ne_zero hn))
  refine isUniversalFamily_softmaxL2Family he burgerTorus_uniformWeight_nonneg
    burgerTorus_sum_uniformWeight σ (fun i x => ?_) (fun _ => rfl)
    ((hasBGSpectralGap_iff he burgerTorus_uniformWeight_nonneg).1 h)
  change rotSphere (Φ (σ i)) x = rotSphere (Φ i)⁻¹ x
  rw [hσ]

/-- The pairing of the six `π/4` rotations. -/
def r6Pairing : Equiv.Perm (Fin 6) where
  toFun := ![1, 0, 3, 2, 5, 4]
  invFun := ![1, 0, 3, 2, 5, 4]
  left_inv := by decide
  right_inv := by decide

theorem r6_pairing (i : Fin 6) : r6 (r6Pairing i) = (r6 i)⁻¹ := by
  fin_cases i <;> simp [r6, r6Pairing, rotX_neg, rotY_neg', rotZ_neg]

/-- **`S²`, the six `±π/4` rotations of the experiments, CONDITIONAL on Bourgain–Gamburd's
Theorem 1** (`EGF.BourgainGamburdTheorem1`, a named `Prop`, a hypothesis here, not proved in this
library): their softmax family is universal as printed. No number. -/
theorem r6_isUniversalFamily_of_bourgainGamburd (hBG : BourgainGamburdTheorem1) :
    IsUniversalFamily (sphereProb 3)
      (softmaxL2Family (sphereProb 3) fun i => rotMEquiv (r6 i)) := by
  refine sphere_isUniversalFamily_of_gap r6 r6Pairing r6_pairing
    ((hasBGSpectralGap_sphereUniformKernel_iff r6).2 ?_)
  obtain ⟨c, hc, h⟩ := hasNormGap_sphere_three hBG r6 r6_algebraic r6_dense r6_inv
  exact ⟨c, hc, NormGap.oneSidedGap h⟩

end Sphere

/-! ## (8) Duality, and the failure without a gap -/

section Duality

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- **Weak duality**: a test function that loses at most `a` along every move bounds every exact
outflow from below, whatever the weights: `∫ ψ dF_init − ∫ ψ dF_term ≤ a F_out(X)`. `ψ` measurable
and bounded, the moves only measurable, no reference measure, `F_out` finite. -/
theorem IsEGFPolicy.integral_sub_le_outflow {F : GenerativeFlow X} {Ψ : Fin p → X → X}
    {α : Fin p → X → ℝ} (hπ : IsEGFPolicy F.policy Ψ α) {Finit Fterm : Measure X}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hFM : F.IsFlowMatching Finit Fterm)
    {ψ : X → ℝ} (hψ : Measurable ψ) {C : ℝ} (hC : ∀ x, |ψ x| ≤ C) {a : ℝ}
    (ha : ∀ i x, ψ x - ψ (Ψ i x) ≤ a) :
    ∫ x, ψ x ∂Finit - ∫ x, ψ x ∂Fterm ≤ a * F.outflow.real Set.univ := by
  have hi : ∀ (μ : Measure X) [IsFiniteMeasure μ], Integrable ψ μ := fun μ _ =>
    Integrable.of_bound hψ.aestronglyMeasurable C (ae_of_all _ hC)
  obtain ⟨k1, k2⟩ := integrable_kernelIntegral_and_integral_bind F.policy
    (hi (F.outflow.bind F.policy))
  have e : Finit + F.outflow.bind F.policy = Fterm + F.outflow := hFM
  have e1 := congrArg (fun m : Measure X => ∫ x, ψ x ∂m) e
  rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _), k2] at e1
  have h1 : ∫ x, (ψ x - kernelIntegral F.policy ψ x) ∂F.outflow ≤ ∫ _, a ∂F.outflow := by
    refine integral_mono ((hi _).sub k1) (integrable_const a) fun x => ?_
    have e2 : kernelIntegral F.policy ψ x = ∑ i, α i x * ψ (Ψ i x) :=
      hπ.integral_eq_sum_of_measurable hψ x
    have e3 : ψ x = ∑ i, α i x * ψ x := by rw [← Finset.sum_mul, hπ.weight_sum, one_mul]
    have e4 : a = ∑ i, α i x * a := by rw [← Finset.sum_mul, hπ.weight_sum, one_mul]
    simp only
    rw [e2]
    conv_lhs => rw [e3]
    rw [← Finset.sum_sub_distrib]
    conv_rhs => rw [e4]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (ha i x) (hπ.weight_nonneg i x)
  rw [integral_sub (hi _) k1, integral_const, smul_eq_mul] at h1
  linarith

end Duality

section NoGap

variable {d p : ℕ}

/-- The cosine wave `cos(2πm x₀)` on `𝕋^d`. -/
def cosWave [NeZero d] (m : ℕ) (x : UnitAddTorus (Fin d)) : ℝ :=
  (UnitAddTorus.mFourier (Pi.single (0 : Fin d) (m : ℤ)) x).re

theorem continuous_cosWave [NeZero d] (m : ℕ) : Continuous (cosWave (d := d) m) :=
  Complex.continuous_re.comp (UnitAddTorus.mFourier _).continuous

theorem abs_cosWave_le_one [NeZero d] (m : ℕ) (x : UnitAddTorus (Fin d)) : |cosWave m x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_mFourier_apply _ x).le

/-- `|cos(2πm(x + c)₀) − cos(2πm x₀)| ≤ |e_m(c) − 1|`. -/
theorem abs_cosWave_sub_le [NeZero d] (m : ℕ) (x c : UnitAddTorus (Fin d)) :
    |cosWave m x - cosWave m (x + c)|
      ≤ ‖UnitAddTorus.mFourier (Pi.single (0 : Fin d) (m : ℤ)) c - 1‖ := by
  set k : Fin d → ℤ := Pi.single (0 : Fin d) (m : ℤ) with hk
  have h := mFourier_comp_torusAffine (1 : Matrix (Fin d) (Fin d) ℤ) c k x
  rw [Matrix.transpose_one, Matrix.one_mulVec, torusAffine_eq] at h
  simp only [torusLin_one] at h
  have e : cosWave m x - cosWave m (x + c)
      = (UnitAddTorus.mFourier k x * (1 - UnitAddTorus.mFourier k c)).re := by
    simp only [cosWave, ← hk]
    rw [h, ← Complex.sub_re]
    congr 1
    ring
  rw [e]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mFourier_apply, one_mul, norm_sub_rev]

/-- Orthogonality: `∫ cos(2πm x₀) cos(2πn x₀) dx = ½ 1_{m = n}` for `m, n ≥ 1`. -/
theorem integral_cosWave_mul [NeZero d] {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ x : UnitAddTorus (Fin d), cosWave m x * cosWave n x = if m = n then 1 / 2 else 0 := by
  set e : ℤ → Fin d → ℤ := fun j => Pi.single (0 : Fin d) j with he
  have hadd : ∀ i j x, UnitAddTorus.mFourier (e (i + j)) x
      = UnitAddTorus.mFourier (e i) x * UnitAddTorus.mFourier (e j) x := fun i j x => by
    simp only [he]; rw [Pi.single_add, UnitAddTorus.mFourier_add]
  have hneg : ∀ j x, UnitAddTorus.mFourier (e (-j)) x
      = (starRingEnd ℂ) (UnitAddTorus.mFourier (e j) x) := fun j x => by
    simp only [he]; rw [Pi.single_neg, UnitAddTorus.mFourier_neg]
  have h1 : ∀ x : UnitAddTorus (Fin d), cosWave m x * cosWave n x
      = (1 / 2) * ((UnitAddTorus.mFourier (e (m + n)) x).re
        + (UnitAddTorus.mFourier (e (m + -n)) x).re) := fun x => by
    rw [hadd, hadd, hneg]
    simp only [cosWave, he, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hint : ∀ j, Integrable (fun x : UnitAddTorus (Fin d) => UnitAddTorus.mFourier (e j) x)
      volume := fun j => Integrable.of_bound
    (UnitAddTorus.mFourier (e j)).continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => (norm_mFourier_apply _ x).le)
  have hre : ∀ j, Integrable (fun x : UnitAddTorus (Fin d) => (UnitAddTorus.mFourier (e j) x).re)
      volume := fun j => (hint j).re
  have hz : ∀ j : ℤ, ∫ x : UnitAddTorus (Fin d), (UnitAddTorus.mFourier (e j) x).re
      = if j = 0 then 1 else 0 := fun j => by
    have h2 := integral_re (hint j)
    simp only [RCLike.re_to_complex] at h2
    rw [h2, integral_mFourier_volume]
    have : e j = 0 ↔ j = 0 := by simp [he]
    by_cases hj : j = 0
    · rw [if_pos (this.2 hj), if_pos hj]; rfl
    · rw [if_neg fun h => hj (this.1 h), if_neg hj]; rfl
  simp only [h1]
  rw [integral_const_mul, integral_add (hre _) (hre _)]
  have h3 : ((m : ℤ) + n = 0) ↔ False := by constructor <;> intro h <;> first | omega | exact h.elim
  have h4 : ((m : ℤ) + -n = 0) ↔ m = n := by omega
  have e3 := hz (m + n)
  have e4 := hz (m + -n)
  simp only [h3, h4, if_false] at e3 e4
  rw [e3, e4]
  split_ifs <;> norm_num

theorem integral_cosWave [NeZero d] {m : ℕ} (hm : 0 < m) :
    ∫ x : UnitAddTorus (Fin d), cosWave m x = 0 := by
  have h2 := integral_re (𝕜 := ℂ) (μ := (volume : Measure (UnitAddTorus (Fin d))))
    (f := fun x => UnitAddTorus.mFourier (Pi.single (0 : Fin d) (m : ℤ)) x)
    (Integrable.of_bound (UnitAddTorus.mFourier _).continuous.aestronglyMeasurable 1
      (ae_of_all _ fun x => (norm_mFourier_apply _ x).le))
  simp only [RCLike.re_to_complex] at h2
  unfold cosWave
  rw [h2, integral_mFourier_volume, if_neg, Complex.zero_re]
  simp [hm.ne']

/-- **Simultaneous approximation**: for finitely many translations of `𝕋^d` and `ε > 0`, arbitrarily
large frequencies `m` with `|e_m(bᵢ) − 1| < ε` for all `i` (recurrence of `m ↦ m·b` in the compact
group). -/
theorem exists_frequency_near_one [NeZero d] (b : Fin p → UnitAddTorus (Fin d)) {ε : ℝ}
    (hε : 0 < ε) (N : ℕ) : ∃ m, N ≤ m ∧
      ∀ i, ‖UnitAddTorus.mFourier (Pi.single (0 : Fin d) (m : ℤ)) (b i) - 1‖ < ε := by
  set k : Fin d → ℤ := Pi.single (0 : Fin d) 1 with hk
  have hcl := mapClusterPt_zero_atTop_nsmul b
  have hU : {y : Fin p → UnitAddTorus (Fin d) | ∀ i, ‖UnitAddTorus.mFourier k (y i) - 1‖ < ε}
      ∈ 𝓝 (0 : Fin p → UnitAddTorus (Fin d)) := by
    have hopen : IsOpen {y : Fin p → UnitAddTorus (Fin d) |
        ∀ i, ‖UnitAddTorus.mFourier k (y i) - 1‖ < ε} := by
      simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt
        ((((UnitAddTorus.mFourier k).continuous.comp (continuous_apply i)).sub
          continuous_const).norm) continuous_const
    refine hopen.mem_nhds fun i => ?_
    have h0 : UnitAddTorus.mFourier k (0 : UnitAddTorus (Fin d)) = 1 := by
      rw [mFourier_apply_eq_toCircle]; simp
    rw [Pi.zero_apply, h0]
    simpa using hε
  obtain ⟨m, hm, hmU⟩ := ((mapClusterPt_iff_frequently.1 hcl _ hU).and_eventually
    (eventually_ge_atTop N)).exists
  refine ⟨m, hmU, fun i => ?_⟩
  have h := hm i
  have e : UnitAddTorus.mFourier k ((m • b) i)
      = UnitAddTorus.mFourier (Pi.single (0 : Fin d) (m : ℤ)) (b i) := by
    rw [mFourier_apply_eq_toCircle, mFourier_apply_eq_toCircle]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, hk]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  rwa [e] at h

/-- **Without a gap, state-dependent weights do not give exact universality.** For **every** finite
family of translations `x ↦ x + bᵢ` of `𝕋^d`, `d ≥ 1` (closed under inversion or not, ergodic or
not), and every `δ > 0`, one continuous source density `f_init ≥ 0`, `|f_init − 1| ≤ δ`,
`∫ f_init = 1`, from which **no** generative flow with an EGF policy on these moves, whatever its
measurable weights and its finite outflow (`≪ λ` or not), is flow matching to the uniform target.
`f_init` depends on `b`: `1 + δ' ∑ⱼ 2^{−j−1} cos(2πmⱼx₀)`, `δ' = min(δ, 1)`, with
`|e_{mⱼ}(bᵢ) − 1| < 4^{−j}`; duality with the test functions `cos(2πmⱼx₀)` would give
`F_out(𝕋^d) ≥ δ' 2ʲ/4` for all `j`. -/
theorem translations_exists_source_without_exact_flow [NeZero d]
    (b : Fin p → UnitAddTorus (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ finit : UnitAddTorus (Fin d) → ℝ, Continuous finit ∧ (∀ x, 0 ≤ finit x) ∧
      (∀ x, |finit x - 1| ≤ δ) ∧ ∫ x, finit x = 1 ∧
      ∀ (F : GenerativeFlow (UnitAddTorus (Fin d))) (Ψ : Fin p → UnitAddTorus (Fin d) →
        UnitAddTorus (Fin d)) (α : Fin p → UnitAddTorus (Fin d) → ℝ), (∀ i x, Ψ i x = x + b i) →
        IsEGFPolicy F.policy Ψ α →
        ¬ F.IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (finit x)) volume := by
  -- frequencies `m₀ < m₁ < …`
  have hstep : ∀ j N : ℕ, ∃ m, N < m ∧ ∀ i,
      ‖UnitAddTorus.mFourier (Pi.single (0 : Fin d) (m : ℤ)) (b i) - 1‖ < (1 / 4) ^ j := fun j N =>
    let ⟨m, h1, h2⟩ := exists_frequency_near_one b (ε := (1 / 4) ^ j) (by positivity) (N + 1)
    ⟨m, h1, h2⟩
  choose g hg1 hg2 using hstep
  set m : ℕ → ℕ := fun j => Nat.rec (g 0 0) (fun j mj => g (j + 1) mj) j with hmdef
  have hms : ∀ j, m (j + 1) = g (j + 1) (m j) := fun j => rfl
  have hmono : StrictMono m := strictMono_nat_of_lt_succ fun j => by rw [hms]; exact hg1 _ _
  have hm0 : ∀ j, 0 < m j := fun j =>
    lt_of_lt_of_le (hg1 0 0 : 0 < m 0) (hmono.monotone (Nat.zero_le j))
  have hmε : ∀ j i, ‖UnitAddTorus.mFourier (Pi.single (0 : Fin d) (m j : ℤ)) (b i) - 1‖
      < (1 / 4) ^ j := by
    rintro (_ | j) i
    · exact hg2 0 0 i
    · exact hg2 (j + 1) (m j) i
  -- the perturbation
  set δ' : ℝ := min δ 1 with hδ'
  have hδ0 : 0 < δ' := lt_min hδ one_pos
  set a : ℕ → ℝ := fun j => δ' * (1 / 2) ^ (j + 1) with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => by positivity
  have hasum : HasSum a δ' := by
    have h := (hasSum_geometric_two' (δ' : ℝ))
    refine h.congr_fun ?_ |> fun h => h
    intro j
    simp only [ha]
    rw [pow_succ, one_div, inv_pow]
    field_simp
  set φ : UnitAddTorus (Fin d) → ℝ := fun x => ∑' j, a j * cosWave (m j) x with hφ
  have hterm : ∀ j x, ‖a j * cosWave (d := d) (m j) x‖ ≤ a j := fun j x => by
    rw [norm_mul, Real.norm_of_nonneg (ha0 j)]
    exact mul_le_of_le_one_right (ha0 j) (abs_cosWave_le_one _ x)
  have hφc : Continuous φ := continuous_tsum
    (fun j => continuous_const.mul (continuous_cosWave _)) hasum.summable hterm
  have hφb : ∀ x, |φ x| ≤ δ' := fun x => by
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hasum fun j => hterm j x
  -- integrals against bounded continuous functions
  have hswap : ∀ ψ : UnitAddTorus (Fin d) → ℝ, Continuous ψ → (∀ x, |ψ x| ≤ 1) →
      HasSum (fun j => a j * ∫ x, cosWave (m j) x * ψ x) (∫ x, φ x * ψ x) := by
    intro ψ hψ hψ1
    have hF : ∀ j x, ‖a j * (cosWave (d := d) (m j) x * ψ x)‖ ≤ a j := fun j x => by
      rw [← mul_assoc, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hψ1 x)).trans (hterm j x)
    have hFi : ∀ j, Integrable (fun x : UnitAddTorus (Fin d) =>
        a j * (cosWave (m j) x * ψ x)) volume := fun j =>
      Integrable.of_bound (continuous_const.mul
        ((continuous_cosWave _).mul hψ)).aestronglyMeasurable (a j) (ae_of_all _ (hF j))
    have hsumm : Summable fun j => ∫ x : UnitAddTorus (Fin d),
        ‖a j * (cosWave (m j) x * ψ x)‖ := by
      refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _)
        (fun j => ?_) hasum.summable
      refine (integral_mono (hFi j).norm (integrable_const (a j)) fun x => hF j x).trans ?_
      simp
    have h := hasSum_integral_of_summable_integral_norm hFi hsumm
    simp only [integral_const_mul] at h
    have e : ∫ x, φ x * ψ x = ∫ x, ∑' j, a j * (cosWave (m j) x * ψ x) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hφ]
      rw [← tsum_mul_right]
      exact tsum_congr fun j => by ring
    rw [e]
    exact h
  have hφ0 : ∫ x, φ x = 0 := by
    have h := hswap (fun _ => 1) continuous_const fun _ => by simp
    simp only [mul_one, integral_cosWave (hm0 _), mul_zero] at h
    exact h.unique hasSum_zero
  have hφi : Integrable φ volume := Integrable.of_bound hφc.aestronglyMeasurable δ'
    (ae_of_all _ hφb)
  have hφk : ∀ k, ∫ x, φ x * cosWave (m k) x = a k * (1 / 2) := fun k => by
    have h := hswap (cosWave (m k)) (continuous_cosWave _) (abs_cosWave_le_one _)
    refine h.unique ?_
    have e : ∀ j, a j * ∫ x : UnitAddTorus (Fin d), cosWave (m j) x * cosWave (m k) x
        = if j = k then a k * (1 / 2) else 0 := fun j => by
      rw [integral_cosWave_mul (hm0 j) (hm0 k)]
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [if_neg fun h => hjk (hmono.injective h), if_neg hjk, mul_zero]
    simp only [e]
    exact hasSum_ite_eq k (a k * (1 / 2))
  have hf0 : ∀ x, 0 ≤ 1 + φ x := fun x => by
    have := (abs_le.1 (hφb x)).1
    linarith [min_le_right δ 1]
  have hfi : Integrable (fun x => 1 + φ x) volume := (integrable_const _).add hφi
  refine ⟨fun x => 1 + φ x, continuous_const.add hφc, hf0, fun x => ?_, ?_,
    fun F Ψ α hΨ hπ hFM => ?_⟩
  · rw [add_sub_cancel_left]; exact (hφb x).trans (min_le_left _ _)
  · rw [integral_add (integrable_const _) hφi, hφ0]; simp
  · haveI : IsFiniteMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity
        fun x => ENNReal.ofReal (1 + φ x)) := isFiniteMeasure_withDensity_ofReal hfi.2
    have hR : ∀ k : ℕ, δ' * 2 ^ k ≤ 4 * F.outflow.real Set.univ := fun k => by
      have h := hπ.integral_sub_le_outflow hFM (ψ := cosWave (m k))
        (continuous_cosWave _).measurable (abs_cosWave_le_one _) (a := (1 / 4) ^ k) fun i x => by
          rw [hΨ]
          exact (le_abs_self _).trans ((abs_cosWave_sub_le _ _ _).trans (hmε k i).le)
      rw [integral_cosWave (hm0 k), sub_zero, integral_withDensity_eq_integral_toReal_smul₀
        (f := fun x => ENNReal.ofReal (1 + φ x))
        (continuous_const.add hφc).measurable.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
      have e : ∫ x, (ENNReal.ofReal (1 + φ x)).toReal • cosWave (m k) x = a k * (1 / 2) := by
        rw [← hφk k]
        have e2 : ∀ x, (ENNReal.ofReal (1 + φ x)).toReal • cosWave (m k) x
            = cosWave (m k) x + φ x * cosWave (m k) x := fun x => by
          rw [ENNReal.toReal_ofReal (hf0 x), smul_eq_mul]; ring
        simp only [e2]
        rw [integral_add, integral_cosWave (hm0 k), zero_add]
        · exact Integrable.of_bound (continuous_cosWave _).aestronglyMeasurable 1
            (ae_of_all _ (abs_cosWave_le_one _))
        · exact Integrable.of_bound (hφc.mul (continuous_cosWave _)).aestronglyMeasurable δ'
            (ae_of_all _ fun x => by
              rw [norm_mul]
              exact (mul_le_of_le_one_right (norm_nonneg _) (abs_cosWave_le_one _ x)).trans
                (hφb x))
      rw [e] at h
      simp only [ha] at h
      have e4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      have h3 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * 4 ^ k)
      have l1 : 4 * (4 : ℝ) ^ k * (δ' * (1 / 2) ^ (k + 1) * (1 / 2)) = δ' * 2 ^ k := by
        rw [e4, pow_succ, one_div, inv_pow]; field_simp; norm_num
      have l2 : 4 * (4 : ℝ) ^ k * ((1 / 4) ^ k * F.outflow.real Set.univ)
          = 4 * F.outflow.real Set.univ := by
        rw [one_div, inv_pow]; field_simp
      rwa [l1, l2] at h3
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 * F.outflow.real Set.univ / δ')
      (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ hδ0] at hk
    linarith [hR k]

/-- **No family of flows on finitely many fixed translations of `𝕋^d`, `d ≥ 1`, is universal as
printed**, whatever the weights (which may depend on the flow, the translations not). -/
theorem translations_not_isUniversalFamily [NeZero d] (b : Fin p → UnitAddTorus (Fin d))
    {𝓕 : Set (GenerativeFlow (UnitAddTorus (Fin d)))}
    (h𝓕 : ∀ F ∈ 𝓕, ∃ (Ψ : Fin p → UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
      (α : Fin p → UnitAddTorus (Fin d) → ℝ), (∀ i x, Ψ i x = x + b i) ∧
      IsEGFPolicy F.policy Ψ α) : ¬ IsUniversalFamily volume 𝓕 := by
  obtain ⟨f, hc, h0, h1, hint, hno⟩ := translations_exists_source_without_exact_flow b one_pos
  intro h
  have hi : Integrable f volume := Integrable.of_bound hc.aestronglyMeasurable 2
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; linarith [(abs_le.1 (h1 x)).2])
  have hprob : IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (f x)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), hint, ENNReal.ofReal_one]
  obtain ⟨F, hF, hFM⟩ := h volume (volume.withDensity fun x => ENNReal.ofReal (f x)) inferInstance
    hprob .rfl (withDensity_absolutelyContinuous _ _)
    ⟨1, (Measure.rnDeriv_self volume).mono fun x hx => by rw [hx]; simp⟩
    ⟨2, by
      filter_upwards [Measure.rnDeriv_withDensity (volume : Measure (UnitAddTorus (Fin d)))
        (f := fun x => ENNReal.ofReal (f x)) hc.measurable.ennreal_ofReal] with x hx
      rw [hx]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      have := (abs_le.1 (h1 x)).2
      simp only [ENNReal.coe_ofNat, ENNReal.toReal_ofNat]
      linarith⟩
  obtain ⟨Ψ, α, hΨ, hπ⟩ := h𝓕 F hF
  exact hno F Ψ α hΨ hπ hFM

/-- **The gap hypothesis of exact universality cannot be replaced by ergodicity.** For an ergodic
translation `T : x ↦ x + b` of `𝕋^d`, `d ≥ 1` (`e_k(b) ≠ 1` for `k ≠ 0`; an irrational rotation for
`d = 1`), the softmax family of `T, T⁻¹` (measurable logits, `f_out ≥ 0` in `L²(λ)`) is
`ε`-universal and not universal as printed. The moves preserve `λ` and are inverse to each other, so
by `isUniversalFamily_softmaxL2Family` the uniform policy has no one-sided gap (last clause). -/
theorem torus_translation_eps_universal_not_exact [NeZero d] {b : UnitAddTorus (Fin d)}
    (hb : ∀ k : Fin d → ℤ, k ≠ 0 → UnitAddTorus.mFourier k b ≠ 1) :
    IsUniversalFamilyEps volume
        (softmaxL2Family volume (stepMoves (torusAffineMEquiv 1 b (by simp)))) ∧
      ¬ IsUniversalFamily volume
        (softmaxL2Family volume (stepMoves (torusAffineMEquiv 1 b (by simp)))) ∧
      ∀ hΦ : ∀ i, MeasurePreserving (stepMoves (torusAffineMEquiv 1 b (by simp)) i) volume volume,
        ¬ HasOneSidedGap (markovOp₀ ℝ (fun _ : Fin 2 => 1 / ((2 : ℕ) : ℝ)) hΦ) := by
  set T := torusAffineMEquiv (1 : Matrix (Fin d) (Fin d) ℤ) b (by simp) with hT
  have hneg : ¬ IsUniversalFamily volume (softmaxL2Family volume (stepMoves T)) := by
    refine translations_not_isUniversalFamily (p := 2) ![b, -b] ?_
    rintro F ⟨s, f, -, hπ, -⟩
    refine ⟨_, _, fun i x => ?_, hπ⟩
    fin_cases i
    · change torusAffine 1 b x = x + b
      rw [torusAffine_eq]; simp only [torusLin_one]
    · change torusAffine (1 : Matrix (Fin d) (Fin d) ℤ)⁻¹
        (-torusLin (1 : Matrix (Fin d) (Fin d) ℤ)⁻¹ b) x = x + -b
      rw [torusAffine_eq, inv_one]; simp only [torusLin_one]
  refine ⟨?_, hneg, fun hΦ hgap => hneg (isUniversalFamily_softmaxL2Family hΦ
    burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight (Equiv.swap 0 1) (fun i x => ?_)
    (fun _ => rfl) hgap)⟩
  · intro μ ν hμ hν hμl hνl _ _ ε hε
    have hs : ∀ i : Fin 2, Measurable ((fun _ _ => 0 : Fin 2 → UnitAddTorus (Fin d) → ℝ) i) :=
      fun _ => measurable_const
    obtain ⟨f, f0, -, f2, f3⟩ := isUniversalPolicy_torus_translation hb _ hs ν μ hν hμ hνl hμl ε hε
    have hπ := isEGFPolicy_softmaxStepKernel T _ hs
    haveI := hπ.isMarkovKernel
    exact ⟨⟨softmaxStepKernel T _ hs, volume.withDensity fun x => ENNReal.ofReal (f x),
      inferInstance,
      isFiniteMeasure_withDensity_ofReal (f2.integrable one_le_two).2⟩,
      ⟨_, f, hs, hπ, f2, f0, rfl⟩, f3⟩
  · fin_cases i
    · rfl
    · change T x = (T.symm).symm x
      rw [MeasurableEquiv.symm_symm]

end NoGap

end

end EGF
