import EGF.Quant.ExactSteering
import EGF.Quant.ExactGeneric
import EGF.FamiliesOfRecord

/-!
# Finitely many parameters: some continuous source is joined to `λ` by no flow of the family

`theo:universality_tori` — `main.tex:291` (statement `main.tex:291–292`, the family `main.tex:288`;
the notion of universality is `def:universal_family`, `main.tex:249–252`)

Target `T-egf-quant-finite-parameters`. The label is not marked: see SCOPE.

> Given that $(\Phi_i)_{i=1}^p$ are all in $\mathrm{Aff}(\mathbb R^d)$, we can build a continuous
> family of generative flows using equation \eqref{equ:forward_policy}, which is then parameterized
> by the translation part of each $\Phi_i$ together with  a model having a softmax head
> $\forwardalpha$ and a scalar head $\foutstar$. We call such a family an {\it affine toroidal}
> family. (`main.tex:288`)

> Any affine toroidal family is a universal EGF family provided mild technical assumptions on the
> $(\Phi_i)_{i=1}^p$. (`main.tex:291`)

> On a state space $(\Statespace,\lambda)$, a family of generative flow family is universal if for
> any two distributions $\mu,\nu\ll \lambda$ with bounded density there is a flow
> $(\foutstar,\ForwardPolicyStar)$ in the family that is flow matching for $\Finit=\nu$ and
> $\Fterm=\mu$. (`main.tex:250–251`)

"Universal as printed" is `EGF.IsUniversalFamily`: exact flow matching, probabilities (C-19).
"`ε`-universal" is `EGF.IsUniversalFamilyEps`, the form of record (C-18).

## The argument

`𝕋^d`, moves `Φ_{θ,i} x = Aᵢx + bᵢ(θ)`, `det Aᵢ = ±1`, weights `α_θ,i`, outflow `f_θ⁺ λ`. With
`J_i(θ, x) = α_θ,i(x) f_θ(x)⁺` (`edge`) and
`D(θ) = ∑ᵢ J_i(θ, ·) − ∑ᵢ J_i(θ, Φ_{θ,i}⁻¹ ·)` (`divergence`), the flow of `θ` matches `g λ` to `λ`
iff `g − 1 = D(θ)` a.e. Three separate claims follow.

* **(0)** `J_i(θ, ·)` continuous for each `θ`: `D(θ)` is continuous, and `2·1_E − 1`, `λ(E) = ½`, is
  a.e. equal to no continuous function. The number of parameters plays no role.
* **(2)** `θ ↦ D(θ) ∈ L¹(λ)` norm-continuous, `Θ` σ-compact: the matched sources lie in countably
  many compact sets of `L¹(λ)`. Each has empty interior among the continuous sources: around any
  source `g` there are the sources `(1 − t) g + t + s cos(2πk x₀)`, `k ≥ 1`, `t` and `s > 0` small,
  at mutual `L¹` distance `≥ s/2`. Baire concludes, in the complete space `contSources d δ`
  (uniform distance). The missed source is continuous.
* **(3)** a concrete family with countably many finite-dimensional pieces, `ε`-universal and not
  universal as printed.

## What is proved (no `sorry`)

| | |
|---|---|
| `AffineToroidalModel.isFlowMatching_volume_iff`, `AffineToroidalModel.ae_eq_of_isFlowMatching` | the equation of densities, measurable edges; any target `ν` (then `ν ≪ λ` is a consequence) |
| **(0)** `AffineToroidalModel.not_isFlowMatching_half`, `not_isUniversalFamily_of_stateContinuous` | edges continuous in the **state**, `d ≥ 1`: no flow from `2·1_E λ` to `λ`, `λ(E) = ½`; any union of such models, no topology on the parameters, is not universal as printed |
| (1) `isMeagre_range_of_sigmaCompact`, `dense_compl_range_of_sigmaCompact` | abstract: a continuous map from a σ-compact space to an infinite-dimensional real normed space has meagre range; in a Banach space the complement is dense. It explains (2) and is not used by it; `not_finiteDimensional_continuousMap_torus` |
| `isNowhereDense_contSources_of_isCompact` | the continuous sources whose class lies in a given compact set of `L¹(λ)` are nowhere dense |
| **(2)** `isMeagre_matched_sources`, **`exists_continuous_source_missed`**, `not_isUniversalFamily_of_finiteParameters` | countably many models (`p`, `A`, `Θ` may vary) with `Θ` σ-compact and **(H1)**, countably many targets (any measures): the matched continuous sources are meagre; for every `δ > 0` a continuous `g ≥ 0`, `|g − 1| ≤ δ`, `∫ g = 1`, is matched to no target; not universal as printed |
| `AffineToroidalModel.hasL1ContinuousDivergence_of_continuous` | (H1) from **(C1)** |
| `AffineToroidalModel.hasL1ContinuousDivergence_of_edges`, `AffineToroidalModel.hasL1ContinuousDivergence_of_dominated` | (H1) from edges continuous into `L¹(λ)`; from **(C2)** |
| **(3)** `trigModel`, `trigModel_hasL1ContinuousDivergence`, `isRichToroidalModel_trigFamily`, `trigFamily_exists_continuous_source_missed` | free translations, softmax of trigonometric polynomials, `f_out` the exponential of one, of every degree at once: (H1) holds, the family is rich, a continuous source is missed |
| **`minimalMoves_trig_eps_universal_not_exact`** | the minimal four moves of `𝕋²`: that family is `ε`-universal, all its flows are EGFs, it misses a continuous source within any `δ` of `1`, it is not universal as printed; it is a subfamily of all measurable heads, universal as printed |
| `trig_all_moves_exists_continuous_source_missed` | one continuous source missed for every number `p ≥ 1` of moves, all integer matrices of `det = ±1` and all degrees at once |
| `networkModel`, `networkModel_hasL1ContinuousDivergence` | **networks**: any jointly continuous functions of (parameters, encoding), of any depth, on any measurable bounded encoding of the state: (H1) holds |
| `hiddenLayer_exists_continuous_source_missed`, `hiddenLayer_periodic_raw_source_missed` | one hidden layer, any continuous activation (ReLU, tanh, SiLU), all widths at once, on `(cos 2πx_j, sin 2πx_j)` and on the raw coordinates in `[0, 1)`: a continuous source is missed |

## Hypothesis checklist

| name | hypothesis | where used, and who satisfies it |
|---|---|---|
| **state** | `J_i(θ, ·)` continuous for each `θ` | (0) only. Networks on a continuous encoding of `𝕋^d`; **not** raw coordinates, cut at `0` |
| **σ-compact** | `Θ` σ-compact | (2). Finitely many real weights and translations; countable unions of architectures. **Not** an `L²` cone of heads with its norm (`l2ToroidalModel`, `softmaxToroidalModelFree`) |
| **(H1)** | `θ ↦ D(θ)` continuous into `L¹(λ)` with its norm, edges measurable | (2). Implied by (C1), and by (C2) |
| **(C1), joint** | `θ ↦ bᵢ(θ)` continuous; `(θ, x) ↦ J_i(θ, x)` continuous on `Θ × 𝕋^d` | continuous activations and continuous encoding, softmax, `f_out` a continuous function of the last layer (`exp`, softplus, ReLU) |
| **(C2), parameter alone** | `Θ` first countable; `θ ↦ bᵢ(θ)` continuous; for each `θ₀` and a.e. `x`, `θ ↦ J_i(θ, x)` continuous at `θ₀`; near `θ₀`, `J_i ≤ B` a.e., `B` integrable. **Nothing in the state** | the same networks on any measurable bounded encoding: raw coordinates (`rawCoord`), a fixed hash |
| printed: "Any affine toroidal family" | `AffineToroidalModel`: positive weights of sum `1`, free or tied translations, finite outflow | ⚠ (0) and (2) are negative results on the subclasses above |
| printed: "mild technical assumptions on the `Φᵢ`" | none in (0), (2): every `Aᵢ` with `det = ±1` | gaps and ergodicity do not help |

## SCOPE (disclosed)

The label is not marked: its form of record is `ε`-universality (`EGF/FamiliesOfRecord.lean`,
C-18, C-28, C-31), untouched. **Everything negative here concerns the exact definition.** Nothing is
said against `ε`-universality, which (3) satisfies, nor about the error reached at a given size.
**The missed source of (2) is not explicit**: Baire gives it, after the countable family, the
targets and `δ`. The missed source of (0) is explicit, `E = {x | x₀ ∈ [−¼, ¼]}` for instance, and
discontinuous. (0) alone already makes the family of (3) not universal as printed; (2) adds that a
discontinuity of the source is not the reason. **Nothing for smooth sources**: the argument uses
perturbations small in `C⁰` and separated in `L¹`, and a ball of `C^k`, `k ≥ 1`, is relatively
compact in `L¹`.

*In Lean and by hand.* In Lean: (C1) and (C2) give (H1); (H1) for `networkModel`; the trigonometric
family; one hidden layer. By hand: ReLU, tanh, SiLU and softplus are continuous, a deeper network of
such layers is jointly continuous in its weights and its input, and a fixed hash with finitely many
values is a measurable bounded encoding (its trainable table is then part of the weights).

*The paper's networks* (`main.tex:433`): two `tanh` networks, for `f_out` and for `α`. The paper
states neither the activation of the scalar output nor the encoding of the state; (2) applies if
the first is continuous and the second fixed, measurable and bounded. The runs reported on `𝕋²`
parameterized `f_in` and the backward policy instead (C-78). By hand, not proved here: under the
same hypotheses (2) applies to the reversed flow, on the inverse moves, and the pair missed by the
family is `λ` to `g λ`.

*Not covered*: infinite-dimensional heads, and heads that at some `θ₀` are discontinuous in the
parameters on a set of states of positive measure, as `1{θ₁x₀ + θ₂ > 0}` at `θ₀ = 0` and hashes or
`argmax` with such ties (an `argmax` policy has zero weights, which `AffineToroidalModel` excludes).
A threshold `1{x₀ < θ}` alone does satisfy (C2). In floating-point arithmetic the family is finite
and the statement trivial. (2) needs some continuity in `θ`: by hand, not proved here, the pairs of
bounded densities on `𝕋²`, up to null sets, have the cardinality of `ℝ`, so a discontinuous
parameterization by `ℝ` of exact softmax flows
(`minimalMoves_free_softmax_isUniversalFamily`) is universal as printed. Whether the family with
free translations, uniform weights and all `f_out` in the `L²` cone is universal as printed stays
open (`EGF/Quant/ExactGeneric.lean`): the cone is not σ-compact for the norm of `L²`. (C1) and (C2)
are sufficient for (H1), not shown necessary. Moves are affine on `𝕋^d`; spheres are not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-finite-parameters` (`papers/egf/programme/roadmap.toml`), from the statement by hand of
`campaign/T-egf-quant-exact-steering/AUDIT-3.json`. Nothing is ported from GFNBounds.
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-! ## The divergence of a flow of the model -/

section Divergence

variable {d p : ℕ}

/-- The edge flow of the parameter `θ`: `J_i(θ, x) = α_θ,i(x) f_θ(x)⁺`. -/
def AffineToroidalModel.edge (M : AffineToroidalModel d p) (θ : M.Θ) (i : Fin p)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  M.α θ i x * max (M.f θ x) 0

/-- **The divergence of the parameter `θ`**, outflow density minus inflow density:
`D(θ)(x) = ∑ᵢ J_i(θ, x) − ∑ᵢ J_i(θ, Φ_{θ,i}⁻¹ x)`, `Φ_{θ,i} x = Aᵢx + bᵢ(θ)`. -/
def AffineToroidalModel.divergence (M : AffineToroidalModel d p)
    {A : Fin p → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i, IsUnit (A i).det) (θ : M.Θ) :
    UnitAddTorus (Fin d) → ℝ :=
  edgeDiv (fun i => torusAffineMEquiv (A i) (M.b θ i) (hA i)) (M.edge θ)

variable {A : Fin p → Matrix (Fin d) (Fin d) ℤ}

/-- `Φ_{θ,i}⁻¹ x = Aᵢ⁻¹x − Aᵢ⁻¹bᵢ(θ)`. -/
theorem AffineToroidalModel.divergence_apply (M : AffineToroidalModel d p)
    (hA : ∀ i, IsUnit (A i).det) (θ : M.Θ) (x : UnitAddTorus (Fin d)) :
    M.divergence hA θ x = ∑ i, M.edge θ i x
      - ∑ i, M.edge θ i (torusLin (A i)⁻¹ x + -torusLin (A i)⁻¹ (M.b θ i)) := rfl

/-- The outflow of a flow of the model is the sum of its edges. -/
theorem AffineToroidalModel.sum_edge (M : AffineToroidalModel d p) (θ : M.Θ)
    (x : UnitAddTorus (Fin d)) : ∑ i, M.edge θ i x = max (M.f θ x) 0 := by
  simp only [AffineToroidalModel.edge]
  rw [← Finset.sum_mul, M.α_sum, one_mul]

/-- Measurable edges give a measurable outflow density. -/
theorem AffineToroidalModel.measurable_max_f (M : AffineToroidalModel d p) {θ : M.Θ}
    (h : ∀ i, Measurable (M.edge θ i)) : Measurable fun x => max (M.f θ x) 0 := by
  simp only [← M.sum_edge]
  exact Finset.measurable_sum _ fun i _ => h i

/-- **Flow matching along the model is an equation of densities.** `g ≥ 0` measurable and
integrable, `ν` any measure (neither finite nor `≪ λ` a priori: both follow): if the flow of `θ`
matches `g λ` to `ν`, then `g = dν/dλ + D(θ)` a.e. The edges need only be measurable. -/
theorem AffineToroidalModel.ae_eq_of_isFlowMatching (M : AffineToroidalModel d p)
    (hA : ∀ i, IsUnit (A i).det) {θ : M.Θ} (hf : ∀ i, Measurable (M.edge θ i))
    {g : UnitAddTorus (Fin d) → ℝ} (hg : Integrable g volume) (hgm : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x)
    {ν : Measure (UnitAddTorus (Fin d))}
    (h : (M.flow A θ).IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (g x)) ν) :
    ∀ᵐ x, g x = (ν.rnDeriv volume x).toReal + M.divergence hA θ x := by
  set Φ : Fin p → UnitAddTorus (Fin d) ≃ᵐ UnitAddTorus (Fin d) :=
    fun i => torusAffineMEquiv (A i) (M.b θ i) (hA i) with hΦ
  have hmp : ∀ i, MeasurePreserving (Φ i) volume volume :=
    measurePreserving_torusAffineMEquiv hA (M.b θ)
  have hπ : IsEGFPolicy (M.flow A θ).policy (fun i => ⇑(Φ i)) (M.α θ) := isEGFPolicy_flow M A θ
  have hout : (M.flow A θ).outflow
      = volume.withDensity fun x => ENNReal.ofReal (max (M.f θ x) 0) := by
    change volume.withDensity (fun x => ENNReal.ofReal (M.f θ x)) = _
    congr 1
    funext x
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  have hfm := M.measurable_max_f hf
  haveI : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (g x)) :=
    isFiniteMeasure_withDensity_ofReal hg.2
  have hin := inflow_eq_withDensity_measurePreserving volume (M.flow A θ) Φ hmp hπ
    hfm.ennreal_ofReal hout
  have h' : (volume.withDensity fun x => ENNReal.ofReal (g x))
      + inflow (M.flow A θ).policy (M.flow A θ).outflow = ν + (M.flow A θ).outflow := h
  have hle : ν ≤ (volume.withDensity fun x => ENNReal.ofReal (g x))
      + inflow (M.flow A θ).policy (M.flow A θ).outflow := h' ▸ Measure.le_add_right le_rfl
  have hac : ν ≪ volume := (Measure.absolutelyContinuous_of_le hle).trans
    ((withDensity_absolutelyContinuous _ _).add_left
      (hin ▸ withDensity_absolutelyContinuous _ _))
  haveI : IsFiniteMeasure (inflow (M.flow A θ).policy (M.flow A θ).outflow) :=
    inferInstanceAs (IsFiniteMeasure ((M.flow A θ).outflow.bind (M.flow A θ).policy))
  haveI : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hle
  have key := (hπ.isFlowMatching_iff_edgeDiv hmp hfm (fun x => le_max_right _ _) hout
    (withDensity_absolutelyContinuous _ _) hac).1 h
  filter_upwards [key, Measure.rnDeriv_withDensity volume hgm.ennreal_ofReal] with x h1 h2
  rw [densityDiff, h2, ENNReal.toReal_ofReal (hg0 x)] at h1
  change g x = _ + edgeDiv Φ (fun i x => M.α θ i x * max (M.f θ x) 0) x
  rw [h1]
  ring

/-- **Uniform target**: for an integrable measurable `g ≥ 0`, the flow of `θ` matches `g λ` to `λ`
iff `g = 1 + D(θ)` a.e. -/
theorem AffineToroidalModel.isFlowMatching_volume_iff (M : AffineToroidalModel d p)
    (hA : ∀ i, IsUnit (A i).det) {θ : M.Θ} (hf : ∀ i, Measurable (M.edge θ i))
    {g : UnitAddTorus (Fin d) → ℝ} (hg : Integrable g volume) (hgm : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) :
    (M.flow A θ).IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (g x)) volume ↔
      ∀ᵐ x, g x = 1 + M.divergence hA θ x := by
  constructor
  · intro h
    filter_upwards [M.ae_eq_of_isFlowMatching hA hf hg hgm hg0 h,
      Measure.rnDeriv_self (volume : Measure (UnitAddTorus (Fin d)))] with x h1 h2
    rw [h1, h2, ENNReal.toReal_one]
  · intro h
    haveI : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (g x)) :=
      isFiniteMeasure_withDensity_ofReal hg.2
    have hout : (M.flow A θ).outflow
        = volume.withDensity fun x => ENNReal.ofReal (max (M.f θ x) 0) := by
      change volume.withDensity (fun x => ENNReal.ofReal (M.f θ x)) = _
      congr 1
      funext x
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    have hπ : IsEGFPolicy (M.flow A θ).policy
        (fun i => ⇑(torusAffineMEquiv (A i) (M.b θ i) (hA i))) (M.α θ) := isEGFPolicy_flow M A θ
    refine (hπ.isFlowMatching_iff_edgeDiv (measurePreserving_torusAffineMEquiv hA (M.b θ))
      (M.measurable_max_f hf) (fun x => le_max_right _ _) hout
      (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl).2 ?_
    filter_upwards [h, Measure.rnDeriv_withDensity volume hgm.ennreal_ofReal,
      Measure.rnDeriv_self (volume : Measure (UnitAddTorus (Fin d)))] with x h1 h2 h3
    rw [densityDiff, h2, h3, ENNReal.toReal_ofReal (hg0 x), ENNReal.toReal_one, h1]
    change M.divergence hA θ x = _
    ring

end Divergence

/-! ## (0) Heads continuous in the state -/

section StateContinuous

variable {d p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ}

/-- If the edges are continuous in the state, so is the divergence. -/
theorem AffineToroidalModel.continuous_divergence (M : AffineToroidalModel d p)
    (hA : ∀ i, IsUnit (A i).det) {θ : M.Θ} (h : ∀ i, Continuous (M.edge θ i)) :
    Continuous (M.divergence hA θ) := by
  refine (continuous_finsetSum _ fun i _ => h i).sub (continuous_finsetSum _ fun i _ => ?_)
  exact (h i).comp ((continuous_torusLin _).add continuous_const)

/-- On `𝕋^d` no continuous function is a.e. `1` on `E` and `−1` off `E` when `λ(E) = 1/2`. -/
theorem not_ae_eq_sign_of_continuous {E : Set (UnitAddTorus (Fin d))} (hE : MeasurableSet E)
    (hvol : volume E = ENNReal.ofReal (1 / 2)) {u : UnitAddTorus (Fin d) → ℝ} (hu : Continuous u) :
    ¬ ∀ᵐ x, E.indicator (fun _ => (2 : ℝ)) x = 1 + u x := by
  intro h
  have hsq : (fun x => u x * u x) = fun _ => 1 := by
    refine Continuous.ae_eq_iff_eq volume (hu.mul hu) continuous_const |>.1 ?_
    filter_upwards [h] with x hx
    by_cases hxE : x ∈ E
    · rw [Set.indicator_of_mem hxE] at hx
      have : u x = 1 := by linarith
      rw [Pi.mul_apply, this, one_mul]
    · rw [Set.indicator_of_notMem hxE] at hx
      have : u x = -1 := by linarith
      rw [Pi.mul_apply, this]; norm_num
  have h1 : (∀ x, u x = 1) ∨ ∀ x, u x = -1 := by
    have := (isPreconnected_univ (α := UnitAddTorus (Fin d))).eq_or_eq_neg_of_sq_eq
      (f := u) (g := fun _ => 1) hu.continuousOn continuousOn_const
      (fun x _ => by
        have := congrFun hsq x
        simp only [Pi.pow_apply, pow_two, this, one_mul])
      (fun _ => one_ne_zero)
    simpa [Set.EqOn] using this
  have hhalf : volume Eᶜ ≠ 0 := by
    rw [prob_compl_eq_one_sub hE, hvol, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have hhalf' : volume E ≠ 0 := by rw [hvol]; norm_num
  rcases h1 with h1 | h1
  · refine hhalf (measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
    rw [Set.mem_setOf_eq, Set.indicator_of_notMem hx, h1 x]
    norm_num
  · refine hhalf' (measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
    rw [Set.mem_setOf_eq, Set.indicator_of_mem hx, h1 x]
    norm_num

/-- **(0), one flow.** If the edges `α_θ,i f_θ⁺` are continuous in the **state** (for instance if
the heads `α_θ,i` and `f_θ` are), the flow of `θ` is not flow matching from `2·1_E λ` to `λ`, for
any measurable `E` with `λ(E) = 1/2`. Nothing is asked of the dependence on `θ`. -/
theorem AffineToroidalModel.not_isFlowMatching_half (M : AffineToroidalModel d p)
    (hA : ∀ i, IsUnit (A i).det) {θ : M.Θ}
    (h : ∀ i, Continuous (M.edge θ i)) {E : Set (UnitAddTorus (Fin d))} (hE : MeasurableSet E)
    (hvol : volume E = ENNReal.ofReal (1 / 2)) :
    ¬ (M.flow A θ).IsFlowMatching
      (volume.withDensity fun x => ENNReal.ofReal (E.indicator (fun _ => (2 : ℝ)) x)) volume := by
  intro hF
  exact not_ae_eq_sign_of_continuous hE hvol (M.continuous_divergence hA h)
    ((M.isFlowMatching_volume_iff hA (fun i => (h i).measurable)
      ((integrable_const (2 : ℝ)).indicator hE)
      (measurable_const.indicator hE)
      (fun x => Set.indicator_nonneg (fun _ _ => zero_le_two) x)).1 hF)

/-- A family that misses one probability of bounded density `g`, uniform target, is not universal
as printed. -/
theorem not_isUniversalFamily_of_missed {𝓕 : Set (GenerativeFlow (UnitAddTorus (Fin d)))}
    {g : UnitAddTorus (Fin d) → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {C : ℝ}
    (hC : ∀ x, g x ≤ C) (h1 : ∫ x, g x = 1)
    (h : ∀ F ∈ 𝓕, ¬ F.IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (g x)) volume) :
    ¬ IsUniversalFamily volume 𝓕 := by
  intro hU
  have hgi : Integrable g volume := Integrable.of_bound hgm.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hC x)
  obtain ⟨F, hF, hFM⟩ := hU volume (volume.withDensity fun x => ENNReal.ofReal (g x)) inferInstance
    (isProbabilityMeasure_sourceMeasure hgi (ae_of_all _ hg0) h1) Measure.AbsolutelyContinuous.rfl
    (withDensity_absolutelyContinuous _ _)
    ⟨1, (Measure.rnDeriv_self _).mono fun x hx => by rw [hx]; simp⟩
    ⟨C.toNNReal, (Measure.rnDeriv_withDensity volume hgm.ennreal_ofReal).mono fun x hx => by
      rw [hx]; exact ENNReal.ofReal_le_ofReal (hC x)⟩
  exact h F hF hFM

/-- **(0) Heads continuous in the state are never universal as printed, whatever the parameters.**
`d ≥ 1`, any union (not nec. countable) of affine toroidal models with moves of `det = ±1` whose
edges are continuous in the state at each parameter; no topology on the parameters. The missed pair
is `2·1_E λ` to `λ`, `λ(E) = 1/2`. The obstruction is the regularity of the source; for continuous
sources see `exists_continuous_source_missed`. -/
theorem not_isUniversalFamily_of_stateContinuous (hd : 0 < d) {ι : Type*} {p : ι → ℕ}
    {A : ∀ j, Fin (p j) → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ j i, IsUnit (A j i).det)
    (M : ∀ j, AffineToroidalModel d (p j))
    (h : ∀ j θ i, Continuous ((M j).edge θ i)) :
    ¬ IsUniversalFamily volume (⋃ j, affineToroidalFamily (A j) (M j)) := by
  obtain ⟨E, hE, hvol⟩ := exists_measurableSet_volume_half hd
  refine not_isUniversalFamily_of_missed (g := E.indicator fun _ => (2 : ℝ)) (C := 2)
    (measurable_const.indicator hE) (fun x => Set.indicator_nonneg (fun _ _ => zero_le_two) x)
    (fun x => Set.indicator_le_self' (fun _ _ => zero_le_two) x) ?_ ?_
  · rw [integral_indicator hE, setIntegral_const, Measure.real, hvol,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · intro F hF
    obtain ⟨j, θ, rfl⟩ := Set.mem_iUnion.1 hF
    exact (M j).not_isFlowMatching_half (hA j) (h j θ) hE hvol

end StateContinuous

/-! ## (1) Abstract -/

section Abstract

/-- Riesz: a compact set of an infinite-dimensional real normed space has empty interior. -/
theorem interior_eq_empty_of_isCompact_of_infinite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E) {K : Set E} (hK : IsCompact K) :
    interior K = ∅ := by
  by_contra h
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 h
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  exact hE (FiniteDimensional.of_isCompact_closedBall ℝ hr
    (hK.of_isClosed_subset Metric.isClosed_closedBall hb))

/-- **(1)** `Θ` σ-compact, `E` an infinite-dimensional real normed space, `D : Θ → E` continuous for
the norm: the range of `D` is meagre. Not used by (2), which works in `L¹(λ)` with the continuous
sources. -/
theorem isMeagre_range_of_sigmaCompact {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : ¬ FiniteDimensional ℝ E) [TopologicalSpace Θ] [SigmaCompactSpace Θ] {D : Θ → E}
    (hD : Continuous D) : IsMeagre (Set.range D) := by
  rw [← Set.image_univ, ← iUnion_compactCovering, Set.image_iUnion]
  refine isMeagre_iUnion fun n => IsNowhereDense.isMeagre ?_
  have hK := (isCompact_compactCovering Θ n).image hD
  rw [hK.isClosed.isNowhereDense_iff]
  exact interior_eq_empty_of_isCompact_of_infinite hE hK

/-- **(1)** in a Banach space: the points that `D` misses are dense. -/
theorem dense_compl_range_of_sigmaCompact {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hE : ¬ FiniteDimensional ℝ E) [TopologicalSpace Θ] [SigmaCompactSpace Θ]
    {D : Θ → E} (hD : Continuous D) : Dense (Set.range D)ᶜ :=
  dense_of_mem_residual (isMeagre_range_of_sigmaCompact hE hD)

end Abstract

/-! ## (2) The continuous sources and the compact sets of `L¹` -/

section Sources

variable {d : ℕ}

/-- **The continuous source densities within `δ` of uniform**: `g ∈ C(𝕋^d)`, `g ≥ 0`,
`|g − 1| ≤ δ` everywhere, `∫ g dλ = 1`, with the uniform distance. -/
def contSources (d : ℕ) (δ : ℝ) : Set C(UnitAddTorus (Fin d), ℝ) :=
  {g | (∀ x, 0 ≤ g x) ∧ (∀ x, |g x - 1| ≤ δ) ∧ ∫ x, g x = 1}

/-- The class in `L¹(λ)` of a continuous function. -/
def contToL1 (d : ℕ) : C(UnitAddTorus (Fin d), ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure (UnitAddTorus
    (Fin d))) :=
  ContinuousMap.toLp 1 volume ℝ

theorem coeFn_contToL1 (g : C(UnitAddTorus (Fin d), ℝ)) : contToL1 d g =ᵐ[volume] g :=
  ContinuousMap.coeFn_toLp volume g

theorem dist_contToL1 (g h : C(UnitAddTorus (Fin d), ℝ)) :
    dist (contToL1 d g) (contToL1 d h) = ∫ x, |g x - h x| := by
  rw [L1.dist_eq_integral_dist]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_contToL1 g, coeFn_contToL1 h] with x h1 h2
  simp only [h1, h2, Real.dist_eq]

theorem isClosed_contSources (δ : ℝ) : IsClosed (contSources d δ) := by
  have h : Continuous fun g : C(UnitAddTorus (Fin d), ℝ) => ∫ x, g x := by
    have h1 : (fun g : C(UnitAddTorus (Fin d), ℝ) => ∫ x, g x)
        = fun g => ∫ x, contToL1 d g x := by
      funext g
      exact integral_congr_ae (coeFn_contToL1 g).symm
    rw [h1]
    exact continuous_integral.comp (contToL1 d).continuous
  simp only [contSources, Set.setOf_and, Set.setOf_forall]
  exact (isClosed_iInter fun x => isClosed_le continuous_const
    (continuous_eval_const x)).inter ((isClosed_iInter fun x => isClosed_le
      ((continuous_eval_const x).sub continuous_const).abs continuous_const).inter
        (isClosed_eq h continuous_const))

instance completeSpace_contSources (δ : ℝ) : CompleteSpace (contSources d δ) :=
  (isClosed_contSources δ).completeSpace_coe

theorem one_mem_contSources {δ : ℝ} (hδ : 0 ≤ δ) : (1 : C(UnitAddTorus (Fin d), ℝ))
    ∈ contSources d δ :=
  ⟨fun _ => zero_le_one, fun x => by simpa using hδ, by simp⟩

/-- `cos(2π(k+1)x₀)` as a continuous map. -/
def cosMap (d : ℕ) [NeZero d] (k : ℕ) : C(UnitAddTorus (Fin d), ℝ) :=
  ⟨cosWave (k + 1), continuous_cosWave (k + 1)⟩

/-- The cosine waves are `½`-separated in `L¹(λ)`. -/
theorem half_le_integral_abs_cosWave_sub [NeZero d] {j k : ℕ} (hjk : j ≠ k) :
    1 / 2 ≤ ∫ x : UnitAddTorus (Fin d), |cosWave (j + 1) x - cosWave (k + 1) x| := by
  have hc : ∀ m, Continuous (cosWave (d := d) m) := continuous_cosWave
  have hi : ∀ {u : UnitAddTorus (Fin d) → ℝ}, Continuous u → Integrable u volume := fun hu =>
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∫ x : UnitAddTorus (Fin d), (cosWave (j + 1) x - cosWave (k + 1) x) ^ 2 = 1 := by
    have e : ∀ x : UnitAddTorus (Fin d), (cosWave (j + 1) x - cosWave (k + 1) x) ^ 2
        = cosWave (j + 1) x * cosWave (j + 1) x - 2 * (cosWave (j + 1) x * cosWave (k + 1) x)
          + cosWave (k + 1) x * cosWave (k + 1) x := fun x => by ring
    simp only [e]
    rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
      integral_cosWave_mul (Nat.succ_pos _) (Nat.succ_pos _),
      integral_cosWave_mul (Nat.succ_pos _) (Nat.succ_pos _),
      integral_cosWave_mul (Nat.succ_pos _) (Nat.succ_pos _), if_pos rfl, if_pos rfl,
      if_neg (by omega)]
    norm_num
  have h2 : ∫ x : UnitAddTorus (Fin d), (cosWave (j + 1) x - cosWave (k + 1) x) ^ 2
      ≤ ∫ x : UnitAddTorus (Fin d), 2 * |cosWave (j + 1) x - cosWave (k + 1) x| := by
    refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => ?_
    have h3 : |cosWave (j + 1) x - cosWave (k + 1) x| ≤ 2 := by
      have a := abs_le.1 (abs_cosWave_le_one (j + 1) x)
      have b := abs_le.1 (abs_cosWave_le_one (k + 1) x)
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    simp only
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  rw [integral_const_mul] at h2
  linarith

/-- The cosine waves `cos(2π(k+1)x₀)`, `k ∈ ℕ`, are linearly independent. -/
theorem linearIndependent_cosMap (d : ℕ) [NeZero d] : LinearIndependent ℝ (cosMap d) := by
  rw [linearIndependent_iff']
  intro s c hc j hj
  have h1 : ∫ x : UnitAddTorus (Fin d), (∑ k ∈ s, c k • cosMap d k) x * cosWave (j + 1) x = 0 := by
    rw [hc]; simp
  have hi : ∀ {u : UnitAddTorus (Fin d) → ℝ}, Continuous u → Integrable u volume := fun hu =>
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : ∀ x : UnitAddTorus (Fin d), (∑ k ∈ s, c k • cosMap d k) x * cosWave (j + 1) x
      = ∑ k ∈ s, c k * (cosWave (k + 1) x * cosWave (j + 1) x) := fun x => by
    rw [ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  simp only [e] at h1
  rw [integral_finsetSum _ fun k _ => hi (by
    have := continuous_cosWave (d := d); fun_prop)] at h1
  simp only [integral_const_mul, integral_cosWave_mul (Nat.succ_pos _) (Nat.succ_pos _),
    Nat.succ_inj] at h1
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [if_neg (by omega), mul_zero])
    (fun h => (h hj).elim), if_pos rfl] at h1
  linarith

/-- `C(𝕋^d, ℝ)`, `d ≥ 1`, is infinite-dimensional: **(1)** applies to it. -/
theorem not_finiteDimensional_continuousMap_torus (d : ℕ) [NeZero d] :
    ¬ FiniteDimensional ℝ C(UnitAddTorus (Fin d), ℝ) := by
  intro h
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ) (linearIndependent_cosMap d).finite

/-- **The continuous sources lying in a compact set of `L¹(λ)` are nowhere dense**, `δ > 0`,
`d ≥ 1`. If they contained a ball around `g`, they would contain
`(1 − t) g + t + s cos(2π(k+1)x₀)` for small `t, s > 0` and all `k`, a sequence with mutual `L¹`
distances `≥ s/2`. -/
theorem isNowhereDense_contSources_of_isCompact [NeZero d] {δ : ℝ} (hδ : 0 < δ)
    {K : Set (Lp ℝ 1 (volume : Measure (UnitAddTorus (Fin d))))} (hK : IsCompact K) :
    IsNowhereDense {g : contSources d δ | contToL1 d g ∈ K} := by
  have hcl : IsClosed {g : contSources d δ | contToL1 d g ∈ K} :=
    hK.isClosed.preimage ((contToL1 d).continuous.comp continuous_subtype_val)
  rw [hcl.isNowhereDense_iff]
  by_contra hne
  obtain ⟨⟨g, hg0, hgδ, hg1⟩, hg⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hg
  set t : ℝ := min 1 (ρ / (4 * δ)) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htρ : t * δ ≤ ρ / 4 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (ρ / (4 * δ))) hδ.le
    have e : ρ / (4 * δ) * δ = ρ / 4 := by field_simp
    rw [e] at h; exact h
  set s : ℝ := t * min 1 δ with hs
  have hs0 : 0 < s := mul_pos ht0 (lt_min one_pos hδ)
  have hst : s ≤ t := by
    have := mul_le_mul_of_nonneg_left (min_le_left 1 δ) ht0.le
    rwa [mul_one] at this
  have hsδ : s ≤ t * δ := mul_le_mul_of_nonneg_left (min_le_right 1 δ) ht0.le
  -- the perturbations `gₖ = (1 − t) g + t + s cos(2π(k+1)x₀)`
  let u : ℕ → C(UnitAddTorus (Fin d), ℝ) := fun k => (1 - t) • g + t • 1 + s • cosMap d k
  have hu : ∀ k x, u k x = (1 - t) * g x + t + s * cosWave (k + 1) x := fun k x => by
    simp [u, cosMap]
  have hcos : ∀ k (x : UnitAddTorus (Fin d)), -s ≤ s * cosWave (k + 1) x
      ∧ s * cosWave (k + 1) x ≤ s := fun k x => by
    have := abs_le.1 (abs_cosWave_le_one (k + 1) x)
    constructor <;> nlinarith [this.1, this.2]
  have hi : ∀ {u : UnitAddTorus (Fin d) → ℝ}, Continuous u → Integrable u volume := fun hu =>
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmem : ∀ k, u k ∈ contSources d δ := by
    refine fun k => ⟨fun x => ?_, fun x => ?_, ?_⟩
    · rw [hu]
      have := mul_nonneg (sub_nonneg.2 ht1) (hg0 x)
      linarith [(hcos k x).1]
    · rw [hu]
      have h1 := abs_le.1 (hgδ x)
      have h2 := mul_le_mul_of_nonneg_left h1.1 (sub_nonneg.2 ht1)
      have h3 := mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.2 ht1)
      rw [abs_le]
      constructor <;> nlinarith [(hcos k x).1, (hcos k x).2]
    · simp only [hu]
      have c1 := g.continuous
      have c2 := continuous_cosWave (d := d) (k + 1)
      rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
        integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
        integral_const_mul, hg1, integral_cosWave (Nat.succ_pos _)]
      simp
  have hK' : ∀ k, contToL1 d (u k) ∈ K := by
    intro k
    have hin : (⟨u k, hmem k⟩ : contSources d δ) ∈ Metric.ball ⟨g, hg0, hgδ, hg1⟩ ρ → _ :=
      fun h => interior_subset (hball h)
    refine hin ?_
    rw [Metric.mem_ball, Subtype.dist_eq]
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (C := ρ / 2) (by positivity)).2 fun x => ?_)
      (by linarith)
    rw [hu, Real.dist_eq]
    have h1 := abs_le.1 (hgδ x)
    have h2 := mul_le_mul_of_nonneg_left h1.1 ht0.le
    have h3 := mul_le_mul_of_nonneg_left h1.2 ht0.le
    change |(1 - t) * g x + t + s * cosWave (k + 1) x - g x| ≤ ρ / 2
    rw [abs_le]
    constructor <;> nlinarith [(hcos k x).1, (hcos k x).2]
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hK'
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (s / 2) (by positivity)
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  simp only [Function.comp_apply] at hlt
  rw [dist_contToL1] at hlt
  have e : ∀ x, |u (φ N) x - u (φ (N + 1)) x|
      = s * |cosWave (φ N + 1) x - cosWave (φ (N + 1) + 1) x| := fun x => by
    rw [hu, hu, ← abs_of_pos hs0, ← abs_mul, abs_of_pos hs0]
    congr 1; ring
  simp only [e] at hlt
  rw [integral_const_mul] at hlt
  have h3 := half_le_integral_abs_cosWave_sub (d := d) (hφ (Nat.lt_succ_self N)).ne
  have h4 := mul_le_mul_of_nonneg_left h3 hs0.le
  linarith

end Sources

/-! ## (2) Finitely many parameters -/

section FiniteParameters

variable {d : ℕ}

/-- **(H1)**: the edges are measurable and the divergence `θ ↦ D(θ)` is continuous from the
parameters to `L¹(λ)` with its **norm**. Two sufficient conditions:
`hasL1ContinuousDivergence_of_continuous` (joint continuity) and
`hasL1ContinuousDivergence_of_dominated` (continuity in the parameter alone, dominated). -/
def AffineToroidalModel.HasL1ContinuousDivergence {p : ℕ} (M : AffineToroidalModel d p)
    [TopologicalSpace M.Θ] {A : Fin p → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i, IsUnit (A i).det) :
    Prop :=
  (∀ θ i, Measurable (M.edge θ i)) ∧
    ∃ D : M.Θ → Lp ℝ 1 (volume : Measure (UnitAddTorus (Fin d))), Continuous D ∧
      ∀ θ, D θ =ᵐ[volume] M.divergence hA θ

/-- **(2), Baire form.** On `𝕋^d`, `d ≥ 1`: countably many affine toroidal models, each with its own
moves (`det = ±1`), a σ-compact parameter space and (H1); countably many targets `ν_k`, arbitrary
measures. For `δ > 0`, the continuous sources within `δ` of uniform from which some flow of some
model matches some `ν_k` form a meagre set. -/
theorem isMeagre_matched_sources [NeZero d] {ι κ : Type*} [Countable ι] [Countable κ] {p : ι → ℕ}
    {A : ∀ j, Fin (p j) → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ j i, IsUnit (A j i).det)
    (M : ∀ j, AffineToroidalModel d (p j)) [∀ j, TopologicalSpace (M j).Θ]
    [∀ j, SigmaCompactSpace (M j).Θ] (hD : ∀ j, (M j).HasL1ContinuousDivergence (hA j))
    (ν : κ → Measure (UnitAddTorus (Fin d))) {δ : ℝ} (hδ : 0 < δ) :
    IsMeagre {g : contSources d δ | ∃ j k θ, ((M j).flow (A j) θ).IsFlowMatching
      (volume.withDensity fun x => ENNReal.ofReal (g.1 x)) (ν k)} := by
  simp only [Set.setOf_exists]
  refine isMeagre_iUnion fun j => isMeagre_iUnion fun k => ?_
  obtain ⟨hm, D, hDc, hDe⟩ := hD j
  rw [← Set.setOf_exists]
  -- `g − D(θ) = dν/dλ` for every match
  have key : ∀ (g : contSources d δ) (θ : (M j).Θ), ((M j).flow (A j) θ).IsFlowMatching
      (volume.withDensity fun x => ENNReal.ofReal (g.1 x)) (ν k) →
      ∀ᵐ x, contToL1 d g x - D θ x = ((ν k).rnDeriv volume x).toReal := by
    intro g θ h
    have h1 := (M j).ae_eq_of_isFlowMatching (hA j) (hm θ)
      (g.1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      g.1.continuous.measurable g.2.1 h
    filter_upwards [h1, coeFn_contToL1 g.1, hDe θ] with x h1 h2 h3
    rw [h2, h3, h1]; ring
  rcases Set.eq_empty_or_nonempty {g : contSources d δ | ∃ θ, ((M j).flow (A j) θ).IsFlowMatching
      (volume.withDensity fun x => ENNReal.ofReal (g.1 x)) (ν k)} with h0 | ⟨g₀, θ₀, h₀⟩
  · rw [h0]; exact IsMeagre.empty
  set c := contToL1 d g₀ - D θ₀ with hc
  have hsub : {g : contSources d δ | ∃ θ, ((M j).flow (A j) θ).IsFlowMatching
      (volume.withDensity fun x => ENNReal.ofReal (g.1 x)) (ν k)} ⊆
      ⋃ n, {g : contSources d δ | contToL1 d g ∈
        (fun θ => c + D θ) '' compactCovering (M j).Θ n} := by
    rintro g ⟨θ, hθ⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ((iUnion_compactCovering (M j).Θ).symm ▸ Set.mem_univ θ)
    refine Set.mem_iUnion.2 ⟨n, θ, hn, ?_⟩
    have e : c = contToL1 d g - D θ := by
      refine Lp.ext ?_
      filter_upwards [key g θ hθ, key g₀ θ₀ h₀, Lp.coeFn_sub (contToL1 d g₀.1) (D θ₀),
        Lp.coeFn_sub (contToL1 d g.1) (D θ)] with x h1 h2 h3 h4
      rw [hc, h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2]
    change c + D θ = _
    rw [e, sub_add_cancel]
  exact IsMeagre.mono hsub (isMeagre_iUnion fun n =>
    (isNowhereDense_contSources_of_isCompact hδ ((isCompact_compactCovering _ n).image
      (continuous_const.add hDc))).isMeagre)

/-- **(2) Finitely many parameters miss a continuous source.** On `𝕋^d`, `d ≥ 1`: for countably many
affine toroidal models with moves of `det = ±1`, σ-compact parameters and (H1), countably many
targets `ν_k` (for instance `λ` alone) and every `δ > 0`, some continuous `g ≥ 0` with
`|g − 1| ≤ δ` and `∫ g = 1` is joined to no `ν_k` by any flow of the union. `g` depends on the
models, the targets and `δ`, and is not explicit. Exact flow matching only: approximations are not
excluded. -/
theorem exists_continuous_source_missed [NeZero d] {ι κ : Type*} [Countable ι] [Countable κ]
    {p : ι → ℕ} {A : ∀ j, Fin (p j) → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ j i, IsUnit (A j i).det)
    (M : ∀ j, AffineToroidalModel d (p j)) [∀ j, TopologicalSpace (M j).Θ]
    [∀ j, SigmaCompactSpace (M j).Θ] (hD : ∀ j, (M j).HasL1ContinuousDivergence (hA j))
    (ν : κ → Measure (UnitAddTorus (Fin d))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : UnitAddTorus (Fin d) → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, |g x - 1| ≤ δ) ∧
      ∫ x, g x = 1 ∧ ∀ k, ∀ F ∈ ⋃ j, affineToroidalFamily (A j) (M j),
        ¬ F.IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (g x)) (ν k) := by
  haveI : Nonempty (contSources d δ) := ⟨⟨1, one_mem_contSources hδ.le⟩⟩
  obtain ⟨g, hg⟩ := (dense_of_mem_residual (isMeagre_matched_sources hA M hD ν hδ)).nonempty
  refine ⟨g.1, g.1.continuous, g.2.1, g.2.2.1, g.2.2.2, fun k F hF hFM => hg ?_⟩
  obtain ⟨j, θ, rfl⟩ := Set.mem_iUnion.1 hF
  exact ⟨j, k, θ, hFM⟩

/-- **(2)** Such a union is not universal as printed (Definition 3.2 with exact flow matching). Its
`ε`-universality is not excluded, see `minimalMoves_trig_eps_universal_not_exact`. -/
theorem not_isUniversalFamily_of_finiteParameters [NeZero d] {ι : Type*} [Countable ι]
    {p : ι → ℕ} {A : ∀ j, Fin (p j) → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ j i, IsUnit (A j i).det)
    (M : ∀ j, AffineToroidalModel d (p j)) [∀ j, TopologicalSpace (M j).Θ]
    [∀ j, SigmaCompactSpace (M j).Θ] (hD : ∀ j, (M j).HasL1ContinuousDivergence (hA j)) :
    ¬ IsUniversalFamily volume (⋃ j, affineToroidalFamily (A j) (M j)) := by
  obtain ⟨g, hg, hg0, hg1, hgi, hF⟩ := exists_continuous_source_missed hA M hD
    (fun _ : Unit => volume) one_pos
  exact not_isUniversalFamily_of_missed hg.measurable hg0
    (fun x => by linarith [(abs_le.1 (hg1 x)).2] : ∀ x, g x ≤ 2) hgi (hF ())

end FiniteParameters

/-! ### Two sufficient conditions for (H1) -/

section Sufficient

variable {d p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ}

/-- `(θ, x) ↦ Φ_{θ,i}⁻¹ x` is continuous when the translations are. -/
theorem continuous_inverse_move (B : Matrix (Fin d) (Fin d) ℤ) {Θ : Type*} [TopologicalSpace Θ]
    {b : Θ → UnitAddTorus (Fin d)} (hb : Continuous b) :
    Continuous fun q : Θ × UnitAddTorus (Fin d) => torusLin B q.2 + -torusLin B (b q.1) :=
  ((continuous_torusLin _).comp continuous_snd).add
    ((continuous_torusLin _).comp (hb.comp continuous_fst)).neg

/-- **(C1) implies (H1)**: `θ ↦ bᵢ(θ)` continuous and `(θ, x) ↦ α_θ,i(x) f_θ(x)⁺` **jointly**
continuous on `Θ × 𝕋^d`. The divergence is then continuous into `C(𝕋^d)`. No countability. -/
theorem AffineToroidalModel.hasL1ContinuousDivergence_of_continuous (M : AffineToroidalModel d p)
    [TopologicalSpace M.Θ] (hA : ∀ i, IsUnit (A i).det) (hb : ∀ i, Continuous fun θ => M.b θ i)
    (hJ : ∀ i, Continuous fun q : M.Θ × UnitAddTorus (Fin d) => M.edge q.1 i q.2) :
    M.HasL1ContinuousDivergence hA := by
  have hθ : ∀ θ i, Continuous (M.edge θ i) := fun θ i => (hJ i).comp (Continuous.prodMk_right θ)
  have hc : Continuous fun q : M.Θ × UnitAddTorus (Fin d) => M.divergence hA q.1 q.2 := by
    simp only [M.divergence_apply]
    exact (continuous_finsetSum _ fun i _ => hJ i).sub (continuous_finsetSum _ fun i _ =>
      (hJ i).comp (continuous_fst.prodMk (continuous_inverse_move _ (hb i))))
  refine ⟨fun θ i => (hθ θ i).measurable,
    fun θ => contToL1 d ⟨M.divergence hA θ, M.continuous_divergence hA (hθ θ)⟩,
    (contToL1 d).continuous.comp (ContinuousMap.continuous_of_continuous_uncurry _ hc),
    fun θ => coeFn_contToL1 _⟩

/-- **Edges continuous into `L¹(λ)` give (H1)**, trainable translations included: `θ ↦ bᵢ(θ)`
continuous, each `θ ↦ J_i(θ, ·)` continuous from `Θ` to `L¹(λ)` with its norm. The moves act on
`L¹(λ)` by isometries depending strongly continuously on the translation
(`Continuous.compMeasurePreservingLp`). -/
theorem AffineToroidalModel.hasL1ContinuousDivergence_of_edges (M : AffineToroidalModel d p)
    [TopologicalSpace M.Θ] (hA : ∀ i, IsUnit (A i).det) (hb : ∀ i, Continuous fun θ => M.b θ i)
    (hm : ∀ θ i, Measurable (M.edge θ i))
    {J : Fin p → M.Θ → Lp ℝ 1 (volume : Measure (UnitAddTorus (Fin d)))}
    (hJ : ∀ i, Continuous (J i)) (hJe : ∀ i θ, J i θ =ᵐ[volume] M.edge θ i) :
    M.HasL1ContinuousDivergence hA := by
  let g : Fin p → M.Θ → C(UnitAddTorus (Fin d), UnitAddTorus (Fin d)) := fun i θ =>
    ⟨torusAffine (A i)⁻¹ (-torusLin (A i)⁻¹ (M.b θ i)), continuous_torusAffine _ _⟩
  have hg : ∀ i, Continuous (g i) := fun i =>
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_inverse_move (A i)⁻¹ (hb i))
  have hgm : ∀ i θ, MeasurePreserving (g i θ) volume volume := fun i θ =>
    MeasurePreserving.symm (torusAffineMEquiv (A i) (M.b θ i) (hA i))
      (measurePreserving_torusAffineMEquiv hA (M.b θ) i)
  refine ⟨hm, fun θ => ∑ i, J i θ - ∑ i, Lp.compMeasurePreserving (g i θ) (hgm i θ) (J i θ),
    (continuous_finsetSum _ fun i _ => hJ i).sub (continuous_finsetSum _ fun i _ =>
      (hJ i).compMeasurePreservingLp (hg i) (hgm i) (by simp)), fun θ => ?_⟩
  have h1 : ∀ᵐ x, ∀ i, J i θ x = M.edge θ i x := ae_all_iff.2 fun i => hJe i θ
  have h2 : ∀ᵐ x, ∀ i, Lp.compMeasurePreserving (g i θ) (hgm i θ) (J i θ) x
      = M.edge θ i (g i θ x) := ae_all_iff.2 fun i => by
    filter_upwards [Lp.coeFn_compMeasurePreserving (J i θ) (hgm i θ),
      (hgm i θ).quasiMeasurePreserving.ae (hJe i θ)] with x h3 h4
    rw [h3, Function.comp_apply, h4]
  filter_upwards [h1, h2, Lp.coeFn_sub (∑ i, J i θ)
      (∑ i, Lp.compMeasurePreserving (g i θ) (hgm i θ) (J i θ)),
    Lp.coeFn_finsetSum Finset.univ fun i => J i θ,
    Lp.coeFn_finsetSum Finset.univ fun i =>
      Lp.compMeasurePreserving (g i θ) (hgm i θ) (J i θ)] with x h1 h2 h3 h4 h5
  rw [h3, Pi.sub_apply, h4, h5, Finset.sum_apply, Finset.sum_apply, M.divergence_apply]
  simp only [h1, h2]
  rfl

/-- **(C2) implies (H1)**: `Θ` first countable, `θ ↦ bᵢ(θ)` continuous, measurable edges, and for
every `θ₀`: for almost every state `x`, `θ ↦ J_i(θ, x)` is continuous at `θ₀` (**in the parameter
alone**), and near `θ₀` the edges are bounded a.e. by one integrable function. Dominated
convergence. **No continuity in the state.** -/
theorem AffineToroidalModel.hasL1ContinuousDivergence_of_dominated (M : AffineToroidalModel d p)
    [TopologicalSpace M.Θ] [FirstCountableTopology M.Θ] (hA : ∀ i, IsUnit (A i).det)
    (hb : ∀ i, Continuous fun θ => M.b θ i) (hm : ∀ θ i, Measurable (M.edge θ i))
    (hJ : ∀ θ₀ i, ∀ᵐ x, ContinuousAt (fun θ => M.edge θ i x) θ₀)
    (hbd : ∀ θ₀ i, ∃ B : UnitAddTorus (Fin d) → ℝ, Integrable B volume ∧
      ∀ᶠ θ in 𝓝 θ₀, ∀ᵐ x, M.edge θ i x ≤ B x) :
    M.HasL1ContinuousDivergence hA := by
  have hnn : ∀ θ i x, 0 ≤ M.edge θ i x := fun θ i x =>
    mul_nonneg (M.α_pos θ i x).le (le_max_right _ _)
  have hi : ∀ θ i, Integrable (M.edge θ i) volume := fun θ i => by
    obtain ⟨B, hB, h⟩ := hbd θ i
    refine hB.mono' (hm θ i).aestronglyMeasurable ?_
    filter_upwards [h.self_of_nhds] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (hnn θ i x)]
  refine M.hasL1ContinuousDivergence_of_edges hA hb hm (J := fun i θ => (hi θ i).toL1 _)
    (fun i => continuous_iff_continuousAt.2 fun θ₀ => ?_) fun i θ => (hi θ i).coeFn_toL1
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have e : ∀ θ, dist ((hi θ i).toL1 (M.edge θ i)) ((hi θ₀ i).toL1 (M.edge θ₀ i))
      = ∫ x, |M.edge θ i x - M.edge θ₀ i x| := fun θ => by
    rw [L1.dist_eq_integral_dist]
    refine integral_congr_ae ?_
    filter_upwards [(hi θ i).coeFn_toL1, (hi θ₀ i).coeFn_toL1] with x h1 h2
    rw [h1, h2, Real.dist_eq]
  simp only [e]
  have hz : ∫ x : UnitAddTorus (Fin d), |M.edge θ₀ i x - M.edge θ₀ i x| = 0 := by simp
  rw [← hz]
  obtain ⟨B, hB, hBθ⟩ := hbd θ₀ i
  refine tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun θ => ((hm θ i).sub (hm θ₀ i)).aestronglyMeasurable.norm)
    (hBθ.mono fun θ hθ => ?_) hB ?_
  · filter_upwards [hθ, hBθ.self_of_nhds] with x h1 h2
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [hnn θ i x, hnn θ₀ i x]
  · filter_upwards [hJ θ₀ i] with x hx
    exact Tendsto.abs (Tendsto.sub hx tendsto_const_nhds)

end Sufficient

/-! ## (3) Trigonometric heads -/

section Trig

variable {d p : ℕ}

/-- The frequencies `k ∈ ℤ^d` with `|k_j| ≤ n` for all `j`. -/
def trigBox (d n : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- The real trigonometric polynomial `x ↦ ∑_k Re(c_k e_k(x))`, `|k_j| ≤ n`, with complex
coefficients `c_k` (a redundant parameterization: `k` and `−k` give the same functions). -/
def trigPoly {n : ℕ} (c : trigBox d n → ℂ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ k, (c k * UnitAddTorus.mFourier k.1 x).re

theorem continuous_trigPoly_uncurry (d n : ℕ) :
    Continuous fun q : (trigBox d n → ℂ) × UnitAddTorus (Fin d) => trigPoly q.1 q.2 := by
  unfold trigPoly
  fun_prop

theorem continuous_trigPoly {n : ℕ} (c : trigBox d n → ℂ) : Continuous (trigPoly c) :=
  (continuous_trigPoly_uncurry d n).comp (Continuous.prodMk_right c)

theorem trigPoly_zero (n : ℕ) (x : UnitAddTorus (Fin d)) :
    trigPoly (0 : trigBox d n → ℂ) x = 0 := by
  simp [trigPoly]

/-- **The trigonometric model of degree `n`** on `𝕋^d` with `p ≥ 1` moves: the parameters are the
`p` translations and the coefficients of `p + 1` real trigonometric polynomials of degree `≤ n`
(finitely many real numbers and `p` points of `𝕋^d`); the weights are the softmax of the first `p`,
`f_out` is the exponential of the last. -/
def trigModel (d p n : ℕ) [NeZero p] : AffineToroidalModel d p where
  Θ := (Fin p → UnitAddTorus (Fin d)) × (Fin p → trigBox d n → ℂ) × (trigBox d n → ℂ)
  nonempty := ⟨0⟩
  b θ := θ.1
  α θ := softmaxWeights fun i => trigPoly (θ.2.1 i)
  f θ x := Real.exp (trigPoly θ.2.2 x)
  measurable_α _ := measurable_softmaxWeights fun _ => (continuous_trigPoly _).measurable
  α_pos _ := softmaxWeights_pos _
  α_sum _ := sum_softmaxWeights _
  lintegral_f_ne_top θ := Markov.lintegral_ofReal_ne_top
    ((Real.continuous_exp.comp (continuous_trigPoly θ.2.2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

instance (d p n : ℕ) [NeZero p] : TopologicalSpace (trigModel d p n).Θ :=
  inferInstanceAs (TopologicalSpace ((Fin p → UnitAddTorus (Fin d)) ×
    (Fin p → trigBox d n → ℂ) × (trigBox d n → ℂ)))

instance (d p n : ℕ) [NeZero p] : SigmaCompactSpace (trigModel d p n).Θ :=
  inferInstanceAs (SigmaCompactSpace ((Fin p → UnitAddTorus (Fin d)) ×
    (Fin p → trigBox d n → ℂ) × (trigBox d n → ℂ)))

/-- A softmax of continuous logits times the positive part of a continuous scalar is continuous. -/
theorem continuous_softmaxWeights_mul {Y : Type*} [TopologicalSpace Y] [NeZero p]
    {s : Fin p → Y → ℝ} (hs : ∀ i, Continuous (s i)) {f : Y → ℝ} (hf : Continuous f) (i : Fin p) :
    Continuous fun y => softmaxWeights s i y * max (f y) 0 := by
  unfold softmaxWeights
  refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun y => ?_) (by fun_prop)
  exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

/-- **(H1) holds for the trigonometric model**, through (C1). -/
theorem trigModel_hasL1ContinuousDivergence (n : ℕ) [NeZero p]
    {A : Fin p → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i, IsUnit (A i).det) :
    (trigModel d p n).HasL1ContinuousDivergence hA := by
  have hc := continuous_trigPoly_uncurry d n
  refine (trigModel d p n).hasL1ContinuousDivergence_of_continuous hA
    (fun i => (continuous_apply i).comp continuous_fst) fun i => ?_
  exact continuous_softmaxWeights_mul (Y := (trigModel d p n).Θ × UnitAddTorus (Fin d))
    (s := fun i q => trigPoly (q.1.2.1 i) q.2) (f := fun q => Real.exp (trigPoly q.1.2.2 q.2))
    (fun i => hc.comp (f := fun q : (trigModel d p n).Θ × UnitAddTorus (Fin d) =>
      (q.1.2.1 i, q.2)) (((continuous_apply i).comp (continuous_fst.comp
        (continuous_snd.comp continuous_fst))).prodMk continuous_snd))
    (Real.continuous_exp.comp (hc.comp ((continuous_snd.comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd))) i

/-- **The trigonometric family** on the moves of linear parts `A`: the models of all degrees. -/
def trigFamily [NeZero p] (A : Fin p → Matrix (Fin d) (Fin d) ℤ) :
    Set (GenerativeFlow (UnitAddTorus (Fin d))) :=
  ⋃ n, affineToroidalFamily A (trigModel d p n)

/-- Real trigonometric polynomials are dense in `C(𝕋^d, ℝ)` for the uniform distance. -/
theorem mem_closure_trigPoly (u : C(UnitAddTorus (Fin d), ℝ)) :
    u ∈ closure {v : C(UnitAddTorus (Fin d), ℝ) | ∃ n, ∃ c : trigBox d n → ℂ, ⇑v = trigPoly c} := by
  let re : C(UnitAddTorus (Fin d), ℂ) → C(UnitAddTorus (Fin d), ℝ) :=
    ContinuousMap.comp ⟨Complex.re, Complex.continuous_re⟩
  let uC : C(UnitAddTorus (Fin d), ℂ) := ContinuousMap.comp ⟨_, Complex.continuous_ofReal⟩ u
  have h1 : uC ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d)))
      : Set C(UnitAddTorus (Fin d), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  have h2 : re uC = u := by ext x; simp [re, uC]
  rw [← h2]
  refine closure_mono ?_ (image_closure_subset_closure_image
    (ContinuousMap.continuous_postcomp _) (Set.mem_image_of_mem re h1))
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hP
  set n : ℕ := ∑ k ∈ c.support, ∑ i, (k i).natAbs with hn
  have hbox : ∀ k ∈ c.support, k ∈ trigBox d n := by
    intro k hk
    refine Fintype.mem_piFinset.2 fun i => ?_
    have a1 : (k i).natAbs ≤ ∑ i, (k i).natAbs :=
      Finset.single_le_sum (f := fun i => (k i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have a2 : ∑ i, (k i).natAbs ≤ n :=
      Finset.single_le_sum (f := fun k : Fin d → ℤ => ∑ i, (k i).natAbs)
        (fun _ _ => Nat.zero_le _) hk
    rw [Finset.mem_Icc]
    omega
  refine ⟨n, fun k => c k.1, ?_⟩
  funext x
  have e1 : trigPoly (fun k : trigBox d n => c k.1) x
      = ∑ k ∈ trigBox d n, (c k * UnitAddTorus.mFourier k x).re :=
    Finset.sum_coe_sort (trigBox d n) fun k => (c k * UnitAddTorus.mFourier k x).re
  rw [e1]
  change ((c.sum fun i a => a • UnitAddTorus.mFourier i) x).re = _
  rw [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, Complex.re_sum]
  refine Finset.sum_subset hbox fun k _ hk => ?_
  rw [Finsupp.notMem_support_iff.1 hk]
  simp

/-- **Exponentials of trigonometric polynomials are dense in the non-negative cone of `L²(λ)`.** -/
theorem isDenseNonnegConeL2_exp_trigPoly (d : ℕ) : IsDenseNonnegConeL2 volume
    {f : UnitAddTorus (Fin d) → ℝ | ∃ n, ∃ c : trigBox d n → ℂ,
      f = fun x => Real.exp (trigPoly c x)} := by
  intro g hg hg0 η hη
  obtain ⟨s, hs0, hsη⟩ : ∃ s : ℝ, 0 < s ∧ ENNReal.ofReal s * 3 < η := by
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
    have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
    refine ⟨r / 3, by positivity, lt_of_le_of_lt (le_of_eq ?_) hr⟩
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by positivity)]
    simp
  obtain ⟨h, hh, -⟩ := hg.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
    (ENNReal.ofReal_pos.2 hs0).ne'
  -- `q = h⁺ + s` is continuous and positive
  let q : UnitAddTorus (Fin d) → ℝ := fun x => max (h x) 0 + s
  have hqc : Continuous q := (h.continuous.max continuous_const).add continuous_const
  have hq0 : ∀ x, 0 < q x := fun x => add_pos_of_nonneg_of_pos (le_max_right _ _) hs0
  let Q : C(UnitAddTorus (Fin d), ℝ) := ⟨fun x => Real.log (q x), hqc.log fun x => (hq0 x).ne'⟩
  let E : C(UnitAddTorus (Fin d), ℝ) → C(UnitAddTorus (Fin d), ℝ) :=
    ContinuousMap.comp ⟨Real.exp, Real.continuous_exp⟩
  obtain ⟨-, ⟨v, ⟨n, c, hv⟩, rfl⟩, hd⟩ := Metric.mem_closure_iff.1
    (image_closure_subset_closure_image (ContinuousMap.continuous_postcomp _)
      (Set.mem_image_of_mem E (mem_closure_trigPoly Q))) s hs0
  have hfc : Continuous fun x => Real.exp (trigPoly c x) :=
    Real.continuous_exp.comp (continuous_trigPoly c)
  refine ⟨_, ⟨n, c, rfl⟩, hfc.aestronglyMeasurable, ?_⟩
  have hfq : ∀ x, |Real.exp (trigPoly c x) - q x| ≤ s := fun x => by
    have h1 := (ContinuousMap.dist_apply_le_dist (f := E Q) (g := E v) x).trans hd.le
    have h2 : E Q x = q x := Real.exp_log (hq0 x)
    have h3 : E v x = Real.exp (trigPoly c x) := by
      change Real.exp (v x) = _
      rw [hv]
    rwa [h2, h3, dist_comm, Real.dist_eq] at h1
  have hb : ∀ x, ‖Real.exp (trigPoly c x) - g x‖ ≤ ‖2 * s + ‖h x - g x‖‖ := fun x => by
    have h1 := abs_le.1 (hfq x)
    have h2 : |max (h x) 0 - g x| ≤ |h x - g x| := by
      have := abs_max_sub_max_le_abs (h x) (g x) 0
      rwa [max_eq_left (hg0 x)] at this
    have h3 := abs_le.1 h2
    simp only [q] at h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (a := 2 * s + |h x - g x|) (by positivity), abs_le]
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  have hm : AEStronglyMeasurable (fun x => h x - g x) volume :=
    h.continuous.aestronglyMeasurable.sub hg.1
  calc eLpNorm ((fun x => Real.exp (trigPoly c x)) - g) 2 volume
      ≤ eLpNorm (fun x => 2 * s + ‖h x - g x‖) 2 volume := eLpNorm_mono hb
    _ ≤ eLpNorm (fun _ : UnitAddTorus (Fin d) => 2 * s) 2 volume
        + eLpNorm (fun x => ‖h x - g x‖) 2 volume :=
      eLpNorm_add_le aestronglyMeasurable_const hm.norm (by norm_num)
    _ ≤ ENNReal.ofReal (2 * s) + ENNReal.ofReal s := by
      refine add_le_add ?_ ((eLpNorm_norm _).le.trans (le_of_eq_of_le ?_ hh))
      · refine (eLpNorm_le_of_ae_bound (C := 2 * s) (ae_of_all _ fun x => ?_)).trans ?_
        · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        · simp
      · exact eLpNorm_sub_comm (h : UnitAddTorus (Fin d) → ℝ) g 2 volume
    _ = ENNReal.ofReal s * 3 := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring
    _ < η := hsη

/-- The trigonometric family is rich (`IsRichToroidalModel`) at every choice of the translations:
zero logits give the uniform policy. -/
theorem isRichToroidalModel_trigFamily [NeZero p] (A : Fin p → Matrix (Fin d) (Fin d) ℤ)
    (b : Fin p → UnitAddTorus (Fin d)) : IsRichToroidalModel A b (trigFamily A) := by
  refine ⟨_, isDenseNonnegConeL2_exp_trigPoly d, ?_⟩
  rintro f ⟨n, c, rfl⟩
  refine ⟨(trigModel d p n).flow A (b, 0, c), Set.mem_iUnion.2 ⟨n, _, rfl⟩, ?_, rfl⟩
  ext x : 1
  change ∑ i, ENNReal.ofReal (softmaxWeights (fun _ => trigPoly 0) i x) •
      Measure.dirac (torusAffine (A i) (b i) x) =
    ∑ i, ENNReal.ofReal (1 / (p : ℝ)) • Measure.dirac (torusAffine (A i) (b i) x)
  simp [softmaxWeights, trigPoly_zero]

/-- **The trigonometric family misses a continuous source**, `d ≥ 1`, `p ≥ 1`, any moves of
`det = ±1`: for every `δ > 0` a continuous `g ≥ 0`, `|g − 1| ≤ δ`, `∫ g = 1`, is joined to `λ` by no
flow of the family, whatever the degree. An instance of `exists_continuous_source_missed`. -/
theorem trigFamily_exists_continuous_source_missed [NeZero d] [NeZero p]
    {A : Fin p → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i, IsUnit (A i).det) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : UnitAddTorus (Fin d) → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, |g x - 1| ≤ δ) ∧
      ∫ x, g x = 1 ∧ ∀ F ∈ trigFamily A,
        ¬ F.IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (g x)) volume := by
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_continuous_source_missed (ι := ℕ) (κ := Unit)
    (p := fun _ => p) (A := fun _ => A) (fun _ => hA) (fun n => trigModel d p n)
    (fun n => trigModel_hasL1ContinuousDivergence n hA) (fun _ => volume) hδ
  exact ⟨g, h1, h2, h3, h4, h5 ()⟩

/-- The trigonometric heads are among the measurable heads. -/
theorem trigFamily_subset_free [NeZero p] (A : Fin p → Matrix (Fin d) (Fin d) ℤ) :
    trigFamily A ⊆ affineToroidalFamily A (softmaxToroidalModelFree d p) := by
  intro F hF
  obtain ⟨n, θ, rfl⟩ := Set.mem_iUnion.1 hF
  have hc : Continuous fun x => Real.exp (trigPoly θ.2.2 x) :=
    Real.continuous_exp.comp (continuous_trigPoly θ.2.2)
  exact ⟨(θ.1, ⟨fun i => trigPoly (θ.2.1 i), fun i => (continuous_trigPoly _).measurable⟩,
    ⟨fun x => Real.exp (trigPoly θ.2.2 x),
      hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      fun x => (Real.exp_pos _).le⟩), rfl⟩

/-- **One source for all moves and all degrees**: for `δ > 0`, one continuous `g ≥ 0`,
`|g − 1| ≤ δ`, `∫ g = 1`, is joined to `λ` by no trigonometric flow, whatever the number of moves
(at least one), their integer matrices of `det = ±1`, their translations and the degree. -/
theorem trig_all_moves_exists_continuous_source_missed [NeZero d] {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : UnitAddTorus (Fin d) → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, |g x - 1| ≤ δ) ∧
      ∫ x, g x = 1 ∧ ∀ (p : ℕ) (A : Fin (p + 1) → Matrix (Fin d) (Fin d) ℤ),
        (∀ i, IsUnit (A i).det) → ∀ F ∈ trigFamily A,
          ¬ F.IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (g x)) volume := by
  haveI : Countable (Matrix (Fin d) (Fin d) ℤ) :=
    inferInstanceAs (Countable (Fin d → Fin d → ℤ))
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_continuous_source_missed (κ := Unit)
    (ι := (Σ p : ℕ, {A : Fin (p + 1) → Matrix (Fin d) (Fin d) ℤ // ∀ i, IsUnit (A i).det}) × ℕ)
    (p := fun j => j.1.1 + 1) (A := fun j => j.1.2.1) (fun j => j.1.2.2)
    (fun j => trigModel d (j.1.1 + 1) j.2)
    (fun j => trigModel_hasL1ContinuousDivergence j.2 j.1.2.2) (fun _ => volume) hδ
  refine ⟨g, h1, h2, h3, h4, fun p A hA F hF => ?_⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hF
  exact h5 () F (Set.mem_iUnion.2 ⟨(⟨p, A, hA⟩, n), hn⟩)

/-- **(3) A concrete family, `ε`-universal and not universal as printed.** `𝕋²`, the minimal four
moves `x ↦ Aᵢx + bᵢ`, `Aᵢ = S^{±1}, T^{±1}`, the four translations `bᵢ` independent and trainable,
softmax and exponential heads of real trigonometric polynomials, all degrees at once (`trigFamily`):
1. the family is `ε`-universal, and each of its flows is an EGF (`EGF.IsEGFErgodic`);
2. for every `δ > 0`, some continuous source density within `δ` of `1` is joined to `λ` by no flow
   of the family;
3. so it is not universal as printed (this alone also follows from (0));
4. it is contained in the family of all measurable heads on the same moves, `f_out` in `L²(λ)`, and
5. that larger family is universal as printed (`minimalMoves_free_softmax_isUniversalFamily`). -/
theorem minimalMoves_trig_eps_universal_not_exact :
    (IsUniversalFamilyEps volume (trigFamily minimalMoves) ∧
      ∀ n θ, IsEGFErgodic volume ((trigModel 2 4 n).flow minimalMoves θ)
        (fun i => torusAffineME (minimalMoves i) (θ.1 i) (isUnit_det_minimalMoves i))
        ((trigModel 2 4 n).α θ)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ g : UnitAddTorus (Fin 2) → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, |g x - 1| ≤ δ) ∧ ∫ x, g x = 1 ∧ ∀ F ∈ trigFamily minimalMoves,
        ¬ F.IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (g x)) volume) ∧
    ¬ IsUniversalFamily volume (trigFamily minimalMoves) ∧
    trigFamily minimalMoves ⊆ affineToroidalFamily minimalMoves (softmaxToroidalModelFree 2 4) ∧
    IsUniversalFamily volume
      (affineToroidalFamily minimalMoves (softmaxToroidalModelFree 2 4)) := by
  have hrec := fun b => universality_tori_of_record minimalMoves isUnit_det_minimalMoves b _
    (isRichToroidalModel_trigFamily minimalMoves b) (isGroupErgodic_minimalMoves b)
  have hmiss := fun (δ : ℝ) (hδ : 0 < δ) =>
    trigFamily_exists_continuous_source_missed isUnit_det_minimalMoves hδ
  refine ⟨⟨(hrec 0).1, fun n θ => (hrec θ.1).2.2 _ (Set.mem_iUnion.2 ⟨n, θ, rfl⟩) _
    (isEGFPolicy_flow (trigModel 2 4 n) minimalMoves θ)⟩, hmiss, ?_,
    trigFamily_subset_free _, minimalMoves_free_softmax_isUniversalFamily⟩
  obtain ⟨g, hg, hg0, hg1, hgi, hF⟩ := hmiss 1 one_pos
  exact not_isUniversalFamily_of_missed hg.measurable hg0
    (fun x => by linarith [(abs_le.1 (hg1 x)).2] : ∀ x, g x ≤ 2) hgi hF

end Trig

/-! ## Networks -/

section Network

variable {d p : ℕ} {κ : Type} [Fintype κ]

/-- **A network model**: the heads read the state through an encoding `enc : 𝕋^d → ℝ^κ`, measurable
and bounded; the `p` logits `s θ i` and the outflow density `g θ` are **jointly continuous** in the
parameters and the encoded state (any composition of linear maps with trainable coefficients and
continuous activations, of any depth; `g` includes its last activation: `exp`, softplus, ReLU). The
translations `tr` are any function of the parameters. -/
def networkModel [NeZero p] (Θ : Type) [TopologicalSpace Θ] [Nonempty Θ]
    {enc : UnitAddTorus (Fin d) → κ → ℝ} (henc : Measurable enc)
    (hbd : ∃ C, ∀ x j, |enc x j| ≤ C) {tr : Θ → Fin p → UnitAddTorus (Fin d)}
    {s : Θ → Fin p → (κ → ℝ) → ℝ} (hs : ∀ i, Continuous fun q : Θ × (κ → ℝ) => s q.1 i q.2)
    {g : Θ → (κ → ℝ) → ℝ} (hg : Continuous fun q : Θ × (κ → ℝ) => g q.1 q.2) :
    AffineToroidalModel d p where
  Θ := Θ
  nonempty := inferInstance
  b := tr
  α θ := softmaxWeights fun i x => s θ i (enc x)
  f θ x := g θ (enc x)
  measurable_α θ := measurable_softmaxWeights fun i =>
    ((hs i).comp (Continuous.prodMk_right θ)).measurable.comp henc
  α_pos θ := softmaxWeights_pos _
  α_sum θ := sum_softmaxWeights _
  lintegral_f_ne_top θ := by
    have hgθ : Continuous (g θ) := hg.comp (Continuous.prodMk_right θ)
    obtain ⟨C, hC⟩ := hbd
    obtain ⟨B, hB⟩ := ((isCompact_univ_pi fun _ : κ => isCompact_Icc (a := -C) (b := C)).image
      hgθ).isBounded.exists_norm_le
    exact Markov.lintegral_ofReal_ne_top (Integrable.of_bound
      (hgθ.measurable.comp henc).aestronglyMeasurable B (ae_of_all _ fun x =>
        hB _ (Set.mem_image_of_mem _ fun j _ => abs_le.1 (hC x j))))

variable [NeZero p] {Θ : Type} [TopologicalSpace Θ] [Nonempty Θ]
  {enc : UnitAddTorus (Fin d) → κ → ℝ} {henc : Measurable enc}
  {hbd : ∃ C, ∀ x j, |enc x j| ≤ C} {tr : Θ → Fin p → UnitAddTorus (Fin d)}
  {s : Θ → Fin p → (κ → ℝ) → ℝ} {hs : ∀ i, Continuous fun q : Θ × (κ → ℝ) => s q.1 i q.2}
  {g : Θ → (κ → ℝ) → ℝ} {hg : Continuous fun q : Θ × (κ → ℝ) => g q.1 q.2}

instance : TopologicalSpace (networkModel Θ henc hbd (tr := tr) hs hg).Θ :=
  inferInstanceAs (TopologicalSpace Θ)

instance [SigmaCompactSpace Θ] : SigmaCompactSpace (networkModel Θ henc hbd (tr := tr) hs hg).Θ :=
  inferInstanceAs (SigmaCompactSpace Θ)

/-- **(H1) holds for networks**, through (C2): `Θ` first countable and locally compact (finitely
many real weights and translations), continuous translations, any measurable bounded encoding. -/
theorem networkModel_hasL1ContinuousDivergence [FirstCountableTopology Θ]
    [WeaklyLocallyCompactSpace Θ] {A : Fin p → Matrix (Fin d) (Fin d) ℤ}
    (hA : ∀ i, IsUnit (A i).det) (htr : Continuous tr) :
    (networkModel Θ henc hbd (tr := tr) hs hg).HasL1ContinuousDivergence hA := by
  set M := networkModel Θ henc hbd (tr := tr) hs hg with hM
  let G : Fin p → Θ × (κ → ℝ) → ℝ := fun i q =>
    softmaxWeights (fun i (q : Θ × (κ → ℝ)) => s q.1 i q.2) i q * max (g q.1 q.2) 0
  have hG : ∀ i, Continuous (G i) := fun i => continuous_softmaxWeights_mul hs hg i
  haveI : FirstCountableTopology M.Θ := inferInstanceAs (FirstCountableTopology Θ)
  refine M.hasL1ContinuousDivergence_of_dominated hA (fun i => (continuous_apply i).comp htr)
    (fun θ i => ?_) (fun θ i => ae_of_all _ fun x => ?_) fun θ₀ i => ?_
  · exact ((hG i).comp (Continuous.prodMk_right θ)).measurable.comp henc
  · exact ((hG i).comp (Continuous.prodMk_left (enc x))).continuousAt
  · obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (X := Θ) θ₀
    obtain ⟨C, hC⟩ := hbd
    obtain ⟨B, hB⟩ := ((hK.prod (isCompact_univ_pi fun _ : κ =>
      isCompact_Icc (a := -C) (b := C))).image (hG i)).isBounded.exists_norm_le
    refine ⟨fun _ => B, integrable_const B, Filter.mem_of_superset hKn fun θ hθ =>
      ae_of_all _ fun x => (le_abs_self _).trans (hB _ ?_)⟩
    exact ⟨(θ, enc x), ⟨hθ, fun j _ => abs_le.1 (hC x j)⟩, rfl⟩

/-- **The raw coordinates** of a point of `𝕋^d`, in `[0, 1)`; discontinuous where some `x_j = 0`. -/
def rawCoord (d : ℕ) (x : UnitAddTorus (Fin d)) (j : Fin d) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 (x j) : ℝ)

theorem measurable_rawCoord (d : ℕ) : Measurable (rawCoord d) :=
  measurable_pi_lambda _ fun j => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply j))

theorem abs_rawCoord_le (d : ℕ) (x : UnitAddTorus (Fin d)) (j : Fin d) : |rawCoord d x j| ≤ 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 (x j)).2
  rw [abs_le]
  refine ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans h.1, h.2.le.trans (by norm_num)⟩

/-- The periodic encoding `(cos 2πx_j, sin 2πx_j)`. -/
def periodicEnc (d : ℕ) (x : UnitAddTorus (Fin d)) : Fin d ⊕ Fin d → ℝ :=
  Sum.elim (fun j => (fourier 1 (x j) : ℂ).re) fun j => (fourier 1 (x j) : ℂ).im

theorem continuous_periodicEnc (d : ℕ) : Continuous (periodicEnc d) := by
  refine continuous_pi fun j => ?_
  rcases j with j | j
  · exact Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply j))
  · exact Complex.continuous_im.comp ((fourier 1).continuous.comp (continuous_apply j))

theorem abs_periodicEnc_le (d : ℕ) (x : UnitAddTorus (Fin d)) (j : Fin d ⊕ Fin d) :
    |periodicEnc d x j| ≤ 1 := by
  have h : ∀ y : UnitAddCircle, ‖(fourier 1 y : ℂ)‖ = 1 := fun y => by
    rw [fourier_apply, Circle.norm_coe]
  rcases j with j | j
  · exact (Complex.abs_re_le_norm _).trans (h _).le
  · exact (Complex.abs_im_le_norm _).trans (h _).le

/-- The parameters of one hidden layer of width `w` with `p + 1` outputs: the `p` translations, the
input weights and biases, the output weights and biases (`some i`: the logit `i`; `none`: `f_out`).
Both heads share the hidden layer; separate layers of width `w` embed in width `2w`. -/
abbrev HiddenLayerParams (d p : ℕ) (κ : Type) (w : ℕ) : Type :=
  (Fin p → UnitAddTorus (Fin d)) × (Fin w → κ → ℝ) × (Fin w → ℝ) ×
    (Option (Fin p) → Fin w → ℝ) × (Option (Fin p) → ℝ)

/-- The output `o` of the hidden layer: `∑_h V_{o,h} σ(∑_j W_{h,j} z_j + β_h) + c_o`. -/
def hiddenLayer {w : ℕ} (σ : ℝ → ℝ) (θ : HiddenLayerParams d p κ w) (o : Option (Fin p))
    (z : κ → ℝ) : ℝ :=
  ∑ h, θ.2.2.2.1 o h * σ (∑ j, θ.2.1 h j * z j + θ.2.2.1 h) + θ.2.2.2.2 o

omit [NeZero p] in
theorem continuous_hiddenLayer {w : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) (o : Option (Fin p)) :
    Continuous fun q : HiddenLayerParams d p κ w × (κ → ℝ) => hiddenLayer σ q.1 o q.2 := by
  unfold hiddenLayer
  fun_prop

/-- **The one-hidden-layer model of width `w`**: continuous activation `σ`, encoding `enc`, softmax
of the first `p` outputs, `f_out = exp` of the last, trainable translations. -/
def hiddenLayerModel (d p w : ℕ) [NeZero p] {κ : Type} [Fintype κ] {σ : ℝ → ℝ} (hσ : Continuous σ)
    {enc : UnitAddTorus (Fin d) → κ → ℝ} (henc : Measurable enc)
    (hbd : ∃ C, ∀ x j, |enc x j| ≤ C) : AffineToroidalModel d p :=
  networkModel (HiddenLayerParams d p κ w) henc hbd (tr := fun θ => θ.1)
    (s := fun θ i => hiddenLayer σ θ (some i)) (fun i => continuous_hiddenLayer hσ (some i))
    (g := fun θ z => Real.exp (hiddenLayer σ θ none z))
    (Real.continuous_exp.comp (continuous_hiddenLayer hσ none))

/-- **One hidden layer of any width misses a continuous source**: `d ≥ 1`, `p ≥ 1`, any moves of
`det = ±1`, any continuous activation, any measurable bounded encoding. No claim on the
`ε`-universality of this family (it would need a universal approximation theorem). -/
theorem hiddenLayer_exists_continuous_source_missed [NeZero d] {σ : ℝ → ℝ} (hσ : Continuous σ)
    (henc : Measurable enc) (hbd : ∃ C, ∀ x j, |enc x j| ≤ C)
    {A : Fin p → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i, IsUnit (A i).det) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : UnitAddTorus (Fin d) → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, |g x - 1| ≤ δ) ∧
      ∫ x, g x = 1 ∧ ∀ F ∈ ⋃ w, affineToroidalFamily A (hiddenLayerModel d p w hσ henc hbd),
        ¬ F.IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (g x)) volume := by
  letI : ∀ w, TopologicalSpace (hiddenLayerModel d p w hσ henc hbd).Θ := fun w =>
    inferInstanceAs (TopologicalSpace (HiddenLayerParams d p κ w))
  haveI : ∀ w, SigmaCompactSpace (hiddenLayerModel d p w hσ henc hbd).Θ := fun w =>
    inferInstanceAs (SigmaCompactSpace (HiddenLayerParams d p κ w))
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_continuous_source_missed (ι := ℕ) (κ := Unit)
    (p := fun _ => p) (A := fun _ => A) (fun _ => hA)
    (fun w => hiddenLayerModel d p w hσ henc hbd)
    (fun w => networkModel_hasL1ContinuousDivergence hA continuous_fst) (fun _ => volume) hδ
  exact ⟨g, h1, h2, h3, h4, h5 ()⟩

/-- **The two usual encodings**: the periodic one `(cos 2πx_j, sin 2πx_j)`, where the heads are
continuous in the state, and the raw coordinates in `[0, 1)`, where they are not. Each family misses
a continuous source within `δ` of `1`; the two sources may differ. -/
theorem hiddenLayer_periodic_raw_source_missed [NeZero d]
    {A : Fin p → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i, IsUnit (A i).det) {δ : ℝ} (hδ : 0 < δ)
    {σ : ℝ → ℝ} (hσ : Continuous σ) :
    (∃ g : UnitAddTorus (Fin d) → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, |g x - 1| ≤ δ) ∧
      ∫ x, g x = 1 ∧ ∀ F ∈ ⋃ w, affineToroidalFamily A (hiddenLayerModel d p w hσ
          (continuous_periodicEnc d).measurable ⟨1, abs_periodicEnc_le d⟩),
        ¬ F.IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (g x)) volume) ∧
    ∃ g : UnitAddTorus (Fin d) → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, |g x - 1| ≤ δ) ∧
      ∫ x, g x = 1 ∧ ∀ F ∈ ⋃ w, affineToroidalFamily A (hiddenLayerModel d p w hσ
          (measurable_rawCoord d) ⟨1, abs_rawCoord_le d⟩),
        ¬ F.IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (g x)) volume :=
  ⟨hiddenLayer_exists_continuous_source_missed hσ _ _ hA hδ,
    hiddenLayer_exists_continuous_source_missed hσ _ _ hA hδ⟩

end Network

end

end EGF
