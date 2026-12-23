import EGF.Quant.ExactSteering
import EGF.Quant.SourceHead
import EGF.SpectralGap.EstimatorTorus
import EGF.SpectralGap.CitedBenoistDeSaxce

/-!
# Two scalar functions: exact flows between bounded densities without inverse moves

`def:universal_family` — `main.tex:249` (statement `main.tex:249–252`; v2 at `dd23fb9`, l.277–283)

Target `T-egf-quant-two-heads`. The label is not marked: see SCOPE.

> On a state space $(\Statespace,\lambda)$, a family of generative flow family is universal if for
> any two distributions $\mu,\nu\ll \lambda$ with bounded density there is a flow
> $(\foutstar,\ForwardPolicyStar)$ in the family that is flow matching for $\Finit=\nu$ and
> $\Fterm=\mu$. (`main.tex:250–251`)

**Hypotheses, by letter.** (S) `λ` a probability; `Φ₁, …, Φ_p` measurable bijections with measurable
inverse, preserving `λ`; constants `wᵢ ≥ 0`, `∑ wᵢ = 1`. **Not assumed: closure under inversion.**
(H) `‖Pᵀ‖ ≤ ρ` on `L²₀(λ)` for some `T`, with `√2 ρ < 1`, where `Pu = ∑ᵢ wᵢ u∘Φᵢ`; (H') some power
of `P` is a strict contraction of `L²₀(λ)`. (H') gives (H) (`exists_powContraction_sqrt_two`); a
norm gap `‖P‖ < 1` gives both, and is not needed.

**Three notions, kept apart.** *Exactly flow matching*: `F_init + F_out π = F_term + F_out`, no
error. *Exact sampling*: `s_τ ~ F_term`; it follows (`sampling_theorem`). *`ε`-universal*: defect
`< ε` for each `ε > 0` (`IsUniversalFamilyEps`). "Universal as printed" is `IsUniversalFamily`:
exactly flow matching, for all probabilities of bounded density.

**The flow.** `U, V ≥ 0`, `Jᵢ(x) = wᵢ (U(x) + V(Φᵢ x))`; policy `αᵢ = Jᵢ/∑ⱼJⱼ`, outflow
`(U + PV)λ`; `div J = (U − P*U) − (V − PV)`, `P*u = ∑ᵢ wᵢ u∘Φᵢ⁻¹`. `V = 0`: constant forward
weights. `U = 0`: the source head of `EGF/Quant/SourceHead.lean`.
**One round** on a mean-zero `φ`: `U = ∑_{t<T} P*ᵗφ⁺`, `V = ∑_{t<T} Pᵗφ⁻` leave `P*ᵀφ⁺ − Pᵀφ⁻`;
`φ⁺` and `φ⁻` have the same mean, which cancels, so the norm is `≤ √2 ρ ‖φ‖₂`. Iterate.

## What is proved (no `sorry`)

| | |
|---|---|
| `isFlowMatching_twoHeadFlow_iff` | (1) (S), `λ` finite, `U, V ≥ 0` in `L²(λ)`, `F_init, F_term ≪ λ` finite: exactly flow matching iff `(U − P*U) − (V − PV) = f_init − f_term` a.e. |
| `twoHeadWeights_eq`, `twoHeadWeights_zero_left`, `twoHeadWeights_zero_right` | (1) the weights; the cases `U = 0`, `V = 0` |
| `norm_round_le`, `exists_pair_L2` | (2), (3) one round, and the iteration, in `L²(λ)` |
| **`exact_twoHead`** | (3) (S), (H), `F_init, F_term ≪ λ` finite of equal mass, `φ = f_init − f_term ∈ L²(λ)`: a two-head flow exactly flow matching, `F_out(𝒮) ≤ T‖φ‖₂/(1 − √2 ρ)`; if `F_term ≠ 0`, exact sampling, `𝔼τ ≤ 1 + F_out(𝒮)/F_init(𝒮)` |
| **`exact_twoHead_of_bounded`** | (4) (S), (H), probabilities `F_init ≤ M₀λ`, `F_term ≤ M₁λ`, any `k, l`: exact, `𝔼τ ≤ 1 + k + l + T(‖Pᵏ‖√(M₀−1) + ‖Pˡ‖√(M₁−1))/(1 − √2 ρ)`; `twoHeadFamily_exact_of_bounded`: with `U ≥ η > 0`, plus `η` |
| `twoHeadFamily_log_length` | (4) (S), (H'): `𝔼τ ≤ C + K log(M₀M₁)`, exact; `C, K` depend on `λ`, `Φ`, `w` only |
| **`isUniversalFamily_twoHeadFamily`** | (5) (S), (H'): the two-head family (`U ≥ η > 0`) and the softmax family (`softmaxL2Family`) are universal **as printed**; `twoHeadFamily_subset_softmaxL2Family`: the first lies in the second if all `wᵢ > 0` |
| **`minimalMoves_twoHead`**, `minimalMoves_twoHead_numbers`, `minimalMoves_twoHead_log` | (6a) `𝕋²`, minimal four moves, **every** translation: two heads universal as printed, uniform weights only `ε`-universal; numbers below |
| **`twoMoves_twoHead`**, `twoMoves_twoHead_number` | (6b) `𝕋²`, `{S, T}` without inverses, every translation, `‖P‖ = 1`: universal as printed; `𝔼τ ≤ 8441` from `λ` to `ν ≤ 10λ` |
| `torus_twoHead`, `coverMoves_twoHead` | (6c) `𝕋^d` under (H') for the uniform weights; `d ≥ 2`, the minimal moves on covering pairs of coordinates, every translation |
| `so3Pair_twoHead_of_bourgainGamburd` | (6d) `S²`, two rotations, no inverses, **conditional** on the named Prop `BourgainGamburdTheorem1` |
| `inflowDensity_twoHead`, `backwardWeight_twoHead` | (7) star inflow density `P*U + V`; backward weights `wᵢ(U(Φᵢ⁻¹y) + V(y))/(P*U + V)(y)` |
| `isQuantSampler_twoHead`, `isQuantSampler_edgeFlow` | (7) the first round alone, (S) without (H): defect `≤ ε = ‖Pᵏ‖√(M₀−1) + ‖Pˡ‖√(M₁−1)`, `𝔼τ ≤ 1 + k + l + ε/2`; not exact |
| `twoHead_instance` | all hypotheses of the two principal theorems at one concrete pair |

**Cited theorems.** (6a), (6b), (6c) assume none. Only (6d) has a named `Prop` as hypothesis.

Upper bounds on `𝔼τ` of one flow, `𝕋²`, minimal four moves:

| | `M = 10` | `M = 1000` | translations |
|---|---|---|---|
| two heads, `λ` to `ν ≤ Mλ`, exact | `147.5` | `269.3` | any `b` |
| two heads, `μ ≤ Mλ` to `ν ≤ Mλ`, exact | `293.9` | `537.6` | any `b` |
| source head, `λ` to `ν`, error `1/100` (`EGF.minimalMoves_sourceHead_numbers`) | `297.01` | `418.01` | any `b` |
| potential flow, `λ` to `ν`, exact (`EGF.minimalMoves_exact_steering_numbers`) | `16.34` | `111.7` | paired `b` |

## Hypothesis checklist

| printed, or `EGF/Quant/ExactSteering.lean` | here |
|---|---|
| printed: "any two distributions" | read as probabilities (C-19, DEC-141) |
| printed: "a family" | ⚠ strengthened: measurable heads in `L²(λ)` on fixed `λ`-preserving moves, under (H') |
| there: moves closed under inversion | ⚠ weakened: not assumed |
| there: a one-sided gap | ⚠ changed: (H'), two-sided. Neither theorem contains the other |

## SCOPE (disclosed)

Not marked: the form of record is `ε`-universality (C-18), true and untouched. C-18's refutations
concern one fixed policy, or countably many pairs (constant weights, translations), and stand.
`U, V` are measurable, in `L²(λ)`, not shown bounded or continuous, and depend on the pair (and on
`k, l, T`); nothing says that training finds them, nor
that a network represents them exactly. The moves must preserve `λ`. (H') is sufficient, not claimed
necessary; without any gap the statement on all bounded densities can fail
(`EGF.translations_not_isUniversalFamily`). At paired translations the potential flow has smaller
proved bounds. Only upper bounds on `𝔼τ` are compared: the least `𝔼τ` is not determined. The bound
for `{S, T}` is large because its certified contraction is weak. The iteration is the usual
successive approximation.

**Prior work** (`references/egf-spectral-gap/SYNTHESIS.md`, Q13). *Policy.* The edge flow of the
first round of (4) adds two walks: `k` steps by the `Φᵢ` from `F_init`, and `l` steps by the `Φᵢ⁻¹`
from `F_term`, read backwards. The ends of the two legs differ, which is the defect left to (3). On
finite connected undirected graphs the oblivious routing of schapira2017oblivious (Algorithm 1) has
the same two legs, with steps that depend on the time, and is exact between two points. That a
process with a `σ`-finite visit measure has the visits of one memoryless policy is laroche2022non
(Theorem 3, Markov decision processes). *Exactness.* Routing the residual again is a known device
(sherman2013nearly, maximum flow on finite undirected graphs). By hand, not proved here: on a
standard Borel space, a one-sided gap and lovasz2021flows (Theorem 4.11, a cut condition) give exact
flows between any two bounded densities, without inverse moves, with an outflow mass linear in the
bounds and no formula. *Length.* The routing of schapira2017oblivious has `2k` steps, `k` of the
order of `log(2/π_min)` over the logarithm of the inverse second eigenvalue: `O(log n)` on regular
expanders, not on every graph. Not found in the literature round of 2026-12-23: the memoryless
policy given by two functions, and its exactness and logarithmic length on measure-preserving
families. "Not found" is not a claim of novelty.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-two-heads` (`papers/egf/programme/roadmap.toml`). `exists_softmax_of_edgeFlow` repeats
the construction of `EGF.exists_softmax_exact`. Nothing from GFNBounds.
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

noncomputable section

/-! ## (2) One round, and its iteration, in `L²(λ)` -/

section Operators

variable {X : Type*} [MeasurableSpace X] {lam : Measure X}

/-- The mean `u ↦ ∫ u dλ` as a continuous linear form on `L²(λ)`, `λ` finite. -/
def meanL (lam : Measure X) [IsFiniteMeasure lam] : Lp ℝ 2 lam →L[ℝ] ℝ :=
  innerSL ℝ (Lp.const 2 lam (1 : ℝ))

theorem meanL_apply [IsFiniteMeasure lam] (u : Lp ℝ 2 lam) : meanL lam u = ∫ x, u x ∂lam :=
  inner_const_one_left u

theorem meanL_le_norm [IsProbabilityMeasure lam] (u : Lp ℝ 2 lam) : meanL lam u ≤ ‖u‖ := by
  have h1 : ‖Lp.const 2 lam (1 : ℝ)‖ = 1 := by
    rw [Lp.norm_const 2 lam (1 : ℝ) two_ne_zero]; simp
  calc _ ≤ ‖Lp.const 2 lam (1 : ℝ)‖ * ‖u‖ := real_inner_le_norm _ _
    _ = _ := by rw [h1, one_mul]

/-- `u⁺ + u⁻` has the norm of `u`. -/
theorem norm_posPart_add_negPart (u : Lp ℝ 2 lam) : ‖Lp.posPart u + Lp.negPart u‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_ <;> refine Lp.norm_le_norm_of_ae_le ?_ <;>
    filter_upwards [Lp.coeFn_add (Lp.posPart u) (Lp.negPart u), Lp.coeFn_posPart u,
      Lp.coeFn_negPart_eq_max u] with x h1 h2 h3 <;>
    rw [h1, Pi.add_apply, h2, h3, Real.norm_eq_abs, Real.norm_eq_abs] <;>
    refine le_of_eq ?_ <;>
    rcases le_total 0 (u x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_neg]
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_neg]

theorem posPart_sub_negPart (u : Lp ℝ 2 lam) : Lp.posPart u - Lp.negPart u = u := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (Lp.posPart u) (Lp.negPart u), Lp.coeFn_posPart u,
    Lp.coeFn_negPart_eq_max u] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]
  rcases le_total 0 (u x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- `‖u⁺‖² + ‖u⁻‖² = ‖u‖²`, by the parallelogram law. -/
theorem norm_sq_posPart_add_norm_sq_negPart (u : Lp ℝ 2 lam) :
    ‖Lp.posPart u‖ ^ 2 + ‖Lp.negPart u‖ ^ 2 = ‖u‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ (Lp.posPart u) (Lp.negPart u)
  rw [norm_posPart_add_negPart, posPart_sub_negPart] at h
  nlinarith

theorem posPart_nonneg' (u : Lp ℝ 2 lam) : 0 ≤ Lp.posPart u := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_posPart u] with x h
  rw [h]; exact le_max_right _ _

theorem negPart_nonneg' (u : Lp ℝ 2 lam) : 0 ≤ Lp.negPart u := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_negPart_eq_max u] with x h
  rw [h]; exact le_max_right _ _

/-- The partial Neumann sum `∑_{t<n} Aᵗ`. -/
def orbitSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E) (n : ℕ) :
    E →L[ℝ] E := ∑ t ∈ Finset.range n, A ^ t

/-- `(I − A) ∑_{t<n} Aᵗ u = u − Aⁿ u`. -/
theorem orbitSum_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E) (n : ℕ)
    (u : E) : orbitSum A n u - A (orbitSum A n u) = u - (A ^ n) u := by
  have h := congrArg (fun B : E →L[ℝ] E => B u) (mul_neg_geom_sum A n)
  exact h

theorem orbitSum_nonneg {A : Lp ℝ 2 lam →L[ℝ] Lp ℝ 2 lam} (hA : ∀ u, 0 ≤ u → 0 ≤ A u) (n : ℕ)
    {u : Lp ℝ 2 lam} (hu : 0 ≤ u) : 0 ≤ orbitSum A n u := by
  have h : ∀ t, 0 ≤ (A ^ t) u := fun t => by
    induction t with
    | zero => exact hu
    | succ t ih => rw [pow_succ']; exact hA _ ih
  rw [orbitSum, _root_.sum_apply]
  exact Finset.sum_nonneg fun t _ => h t

theorem meanL_pow [IsFiniteMeasure lam] {A : Lp ℝ 2 lam →L[ℝ] Lp ℝ 2 lam}
    (hA : ∀ u, meanL lam (A u) = meanL lam u) (n : ℕ) (u : Lp ℝ 2 lam) :
    meanL lam ((A ^ n) u) = meanL lam u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ']; exact (hA _).trans ih

theorem meanL_orbitSum [IsFiniteMeasure lam] {A : Lp ℝ 2 lam →L[ℝ] Lp ℝ 2 lam}
    (hA : ∀ u, meanL lam (A u) = meanL lam u) (n : ℕ) (u : Lp ℝ 2 lam) :
    meanL lam (orbitSum A n u) = n * meanL lam u := by
  rw [orbitSum, _root_.sum_apply, map_sum]
  simp only [meanL_pow hA, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **(2)–(3) Successive approximation.** `λ` a probability; `P, Q` continuous linear on `L²(λ)`,
positive and mean-preserving; `T`, `q < 1` such that one round `e ↦ Qᵀe⁺ − Pᵀe⁻` contracts the
mean-zero functions by `q`. Then every mean-zero `φ` is `(U − QU) − (V − PV)` for some `U, V ≥ 0` in
`L²(λ)` with `∫U + ∫V ≤ T‖φ‖₂/(1 − q)`. -/
theorem exists_pair_of_round [IsProbabilityMeasure lam] {P Q : Lp ℝ 2 lam →L[ℝ] Lp ℝ 2 lam}
    (hP0 : ∀ u, 0 ≤ u → 0 ≤ P u) (hQ0 : ∀ u, 0 ≤ u → 0 ≤ Q u)
    (hPm : ∀ u, meanL lam (P u) = meanL lam u) (hQm : ∀ u, meanL lam (Q u) = meanL lam u)
    {T : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hround : ∀ e, meanL lam e = 0 →
      ‖(Q ^ T) (Lp.posPart e) - (P ^ T) (Lp.negPart e)‖ ≤ q * ‖e‖)
    {φ : Lp ℝ 2 lam} (hφ : meanL lam φ = 0) :
    ∃ U V : Lp ℝ 2 lam, 0 ≤ U ∧ 0 ≤ V ∧ (U - Q U) - (V - P V) = φ ∧
      meanL lam U + meanL lam V ≤ T * ‖φ‖ / (1 - q) := by
  set R : Lp ℝ 2 lam → Lp ℝ 2 lam := fun e =>
    (Q ^ T) (Lp.posPart e) - (P ^ T) (Lp.negPart e) with hR
  set e : ℕ → Lp ℝ 2 lam := fun n => R^[n] φ with he
  have hsucc : ∀ n, e (n + 1) = R (e n) := fun n => Function.iterate_succ_apply' R n φ
  have hRm : ∀ u, meanL lam (R u) = meanL lam u := fun u => by
    simp only [hR]
    rw [map_sub, meanL_pow hQm, meanL_pow hPm, ← map_sub, posPart_sub_negPart]
  have hmean : ∀ n, meanL lam (e n) = 0 := fun n => by
    induction n with
    | zero => exact hφ
    | succ n ih => rw [hsucc, hRm, ih]
  have hnorm : ∀ n, ‖e n‖ ≤ q ^ n * ‖φ‖ := fun n => by
    induction n with
    | zero => simp [he]
    | succ n ih =>
      rw [hsucc]
      calc _ ≤ q * ‖e n‖ := hround _ (hmean n)
        _ ≤ q * (q ^ n * ‖φ‖) := by gcongr
        _ = _ := by ring
  have hgeo : HasSum (fun n => q ^ n * ‖φ‖) ((1 - q)⁻¹ * ‖φ‖) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_right _
  have hpos : ∀ u : Lp ℝ 2 lam, ‖Lp.posPart u‖ ≤ ‖u‖ ∧ ‖Lp.negPart u‖ ≤ ‖u‖ := fun u => by
    have h := norm_sq_posPart_add_norm_sq_negPart u
    exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖Lp.negPart u‖]),
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖Lp.posPart u‖])⟩
  set u : ℕ → Lp ℝ 2 lam := fun n => orbitSum Q T (Lp.posPart (e n)) with hu
  set v : ℕ → Lp ℝ 2 lam := fun n => orbitSum P T (Lp.negPart (e n)) with hv
  have hus : Summable u := by
    refine Summable.of_norm_bounded (hgeo.summable.mul_left ‖orbitSum Q T‖) fun n => ?_
    exact ((orbitSum Q T).le_opNorm _).trans (by gcongr; exact ((hpos _).1).trans (hnorm n))
  have hvs : Summable v := by
    refine Summable.of_norm_bounded (hgeo.summable.mul_left ‖orbitSum P T‖) fun n => ?_
    exact ((orbitSum P T).le_opNorm _).trans (by gcongr; exact ((hpos _).2).trans (hnorm n))
  refine ⟨∑' n, u n, ∑' n, v n, tsum_nonneg fun n => orbitSum_nonneg hQ0 T (posPart_nonneg' _),
    tsum_nonneg fun n => orbitSum_nonneg hP0 T (negPart_nonneg' _), ?_, ?_⟩
  · have h1 : HasSum (fun n => (u n - Q (u n)) - (v n - P (v n)))
        ((∑' n, u n - Q (∑' n, u n)) - (∑' n, v n - P (∑' n, v n))) :=
      (hus.hasSum.sub (hus.hasSum.mapL Q)).sub (hvs.hasSum.sub (hvs.hasSum.mapL P))
    have h2 : ∀ n, (u n - Q (u n)) - (v n - P (v n)) = e n - e (n + 1) := fun n => by
      simp only [hu, hv]
      rw [orbitSum_sub, orbitSum_sub, hsucc]
      simp only [hR]
      calc _ = (Lp.posPart (e n) - Lp.negPart (e n))
            - ((Q ^ T) (Lp.posPart (e n)) - (P ^ T) (Lp.negPart (e n))) := by abel
        _ = _ := by rw [posPart_sub_negPart]
    simp only [h2] at h1
    have h3 := h1.tendsto_sum_nat
    simp only [Finset.sum_range_sub'] at h3
    have h4 : Tendsto e atTop (𝓝 0) :=
      squeeze_zero_norm hnorm (by simpa using hgeo.summable.tendsto_atTop_zero)
    have h5 : Tendsto (fun n => e 0 - e n) atTop (𝓝 (φ - 0)) := tendsto_const_nhds.sub h4
    rw [sub_zero] at h5
    exact tendsto_nhds_unique h3 h5
  · have h1 := (hus.hasSum.mapL (meanL lam)).add (hvs.hasSum.mapL (meanL lam))
    refine (hasSum_le (fun n => ?_) h1 (hgeo.mul_left (T : ℝ))).trans (le_of_eq ?_)
    · simp only [hu, hv]
      rw [meanL_orbitSum hQm, meanL_orbitSum hPm, ← mul_add, ← map_add]
      gcongr
      exact (meanL_le_norm _).trans ((norm_posPart_add_negPart _).trans_le (hnorm n))
    · rw [div_eq_mul_inv]; ring

end Operators

section Rounds

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} {p : ℕ} {w : Fin p → ℝ}
  {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)

include hΦ in
/-- The inverse moves preserve `λ`. -/
theorem measurePreserving_symm (i : Fin p) : MeasurePreserving (Φ i).symm lam lam :=
  MeasurePreserving.symm (Φ i) (hΦ i)

/-- `Pu = ∑ᵢ wᵢ u∘Φᵢ` a.e., with the everywhere-defined average `headAvg`. -/
theorem coeFn_markovOp_real (u : Lp ℝ 2 lam) :
    (markovOp ℝ w hΦ u : X → ℝ) =ᵐ[lam] headAvg w (fun i => ⇑(Φ i)) u := by
  filter_upwards [coeFn_markovOp w hΦ u] with x hx
  rw [hx]
  simp only [RCLike.ofReal_real_eq_id, id_eq, headAvg]

theorem markovOp_nonneg (hw0 : ∀ i, 0 ≤ w i) (u : Lp ℝ 2 lam) (hu : 0 ≤ u) :
    0 ≤ markovOp ℝ w hΦ u := by
  rw [← Lp.coeFn_nonneg] at hu ⊢
  have h1 : ∀ᵐ x ∂lam, ∀ i, 0 ≤ (u : X → ℝ) (Φ i x) :=
    ae_all_iff.2 fun i => (hΦ i).quasiMeasurePreserving.ae hu
  filter_upwards [h1, coeFn_markovOp_real (w := w) hΦ u] with x h2 h3
  rw [h3]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (h2 i)

theorem meanL_markovOp [IsFiniteMeasure lam] (hw1 : ∑ i, w i = 1) (u : Lp ℝ 2 lam) :
    meanL lam (markovOp ℝ w hΦ u) = meanL lam u := by
  rw [markovOp, avgOp_apply, map_sum]
  simp only [map_smul, meanL_apply, integral_koopman, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq]
  rw [← Finset.sum_mul, hw1, one_mul]

variable [IsProbabilityMeasure lam]

theorem coe_markovOp₀_pow (n : ℕ) (g : L2Zero ℝ lam) :
    ((markovOp₀ ℝ w hΦ ^ n) g : Lp ℝ 2 lam) = (markovOp ℝ w hΦ ^ n) (g : Lp ℝ 2 lam) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, coe_markovOp₀_apply, ih]

theorem markovOp_pow_const (hw1 : ∑ i, w i = 1) (n : ℕ) :
    (markovOp ℝ w hΦ ^ n) (Lp.const 2 lam (1 : ℝ)) = Lp.const 2 lam (1 : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, markovOp_const_of_sum_eq_one hΦ hw1]

/-- `‖(P*)ⁿ‖ = ‖Pⁿ‖` on `L²₀`, `P* u = ∑ᵢ wᵢ u∘Φᵢ⁻¹` the adjoint. -/
theorem norm_markovOp₀_symm_pow (n : ℕ) :
    ‖markovOp₀ ℝ w (measurePreserving_symm hΦ) ^ n‖ = ‖markovOp₀ ℝ w hΦ ^ n‖ := by
  rw [← norm_adjoint_pow (markovOp₀ ℝ w hΦ), adjoint_markovOp₀]

/-- `Aⁿu = Aⁿg + m` for `u = g + m`, `g ∈ L²₀`, `m` constant. -/
theorem markovOp_pow_add_const (hw1 : ∑ i, w i = 1) (n : ℕ) (g : L2Zero ℝ lam) (m : ℝ) :
    (markovOp ℝ w hΦ ^ n) ((g : Lp ℝ 2 lam) + m • Lp.const 2 lam (1 : ℝ))
      = ((markovOp₀ ℝ w hΦ ^ n) g : Lp ℝ 2 lam) + m • Lp.const 2 lam (1 : ℝ) := by
  rw [map_add, map_smul, markovOp_pow_const hΦ hw1, coe_markovOp₀_pow]

omit hΦ in
/-- The centred part `u − ∫u ∈ L²₀`, of norm at most `‖u‖₂`. -/
theorem exists_centred (u : Lp ℝ 2 lam) : ∃ g : L2Zero ℝ lam,
    u = (g : Lp ℝ 2 lam) + meanL lam u • Lp.const 2 lam (1 : ℝ) ∧ ‖g‖ ≤ ‖u‖ := by
  have h1 : ‖Lp.const 2 lam (1 : ℝ)‖ = 1 := by
    rw [Lp.norm_const 2 lam (1 : ℝ) two_ne_zero]; simp
  have h2 : ⟪Lp.const 2 lam (1 : ℝ), u⟫_ℝ = meanL lam u := rfl
  refine ⟨⟨u - meanL lam u • Lp.const 2 lam (1 : ℝ), ?_⟩, (sub_add_cancel _ _).symm, ?_⟩
  · rw [L2Zero, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      inner_smul_right, h2, real_inner_self_eq_norm_sq, h1]
    ring
  · change ‖u - meanL lam u • Lp.const 2 lam (1 : ℝ)‖ ≤ ‖u‖
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, h2, norm_smul, h1, mul_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (meanL lam u)]

/-- **One round contracts**: for a mean-zero `e`, `‖P*ᵀe⁺ − Pᵀe⁻‖₂ ≤ √2 ρ ‖e‖₂` if `‖Pᵀ‖ ≤ ρ` on
`L²₀`: the means of `e⁺` and `e⁻` are equal and cancel, and `‖e⁺‖₂² + ‖e⁻‖₂² = ‖e‖₂²`. -/
theorem norm_round_le (hw1 : ∑ i, w i = 1) {T : ℕ} {ρ : ℝ}
    (hT : PowContraction (markovOp₀ ℝ w hΦ) T ρ) {e : Lp ℝ 2 lam} (he : meanL lam e = 0) :
    ‖(markovOp ℝ w (measurePreserving_symm hΦ) ^ T) (Lp.posPart e)
      - (markovOp ℝ w hΦ ^ T) (Lp.negPart e)‖ ≤ Real.sqrt 2 * ρ * ‖e‖ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg (markovOp₀ ℝ w hΦ ^ T)).trans hT
  have hT' : ‖markovOp₀ ℝ w (measurePreserving_symm hΦ) ^ T‖ ≤ ρ := by
    rw [norm_markovOp₀_symm_pow]; exact hT
  obtain ⟨a, ha, ha'⟩ := exists_centred (lam := lam) (Lp.posPart e)
  obtain ⟨b, hb, hb'⟩ := exists_centred (lam := lam) (Lp.negPart e)
  have hm : meanL lam (Lp.posPart e) = meanL lam (Lp.negPart e) := by
    rw [← sub_eq_zero, ← map_sub, posPart_sub_negPart, he]
  have e1 : (markovOp ℝ w (measurePreserving_symm hΦ) ^ T) (Lp.posPart e)
      - (markovOp ℝ w hΦ ^ T) (Lp.negPart e)
      = (((markovOp₀ ℝ w (measurePreserving_symm hΦ) ^ T) a
        - (markovOp₀ ℝ w hΦ ^ T) b : L2Zero ℝ lam) : Lp ℝ 2 lam) := by
    conv_lhs => rw [ha, hb]
    rw [markovOp_pow_add_const _ hw1, markovOp_pow_add_const _ hw1, hm, add_sub_add_right_eq_sub,
      Submodule.coe_sub]
  rw [e1, ← Submodule.coe_norm]
  have h1 : ‖(markovOp₀ ℝ w (measurePreserving_symm hΦ) ^ T) a‖ ≤ ρ * ‖Lp.posPart e‖ :=
    ((markovOp₀ ℝ w (measurePreserving_symm hΦ) ^ T).le_opNorm a).trans
      (mul_le_mul hT' ha' (norm_nonneg _) hρ0)
  have h2 : ‖(markovOp₀ ℝ w hΦ ^ T) b‖ ≤ ρ * ‖Lp.negPart e‖ :=
    ((markovOp₀ ℝ w hΦ ^ T).le_opNorm b).trans (mul_le_mul hT hb' (norm_nonneg _) hρ0)
  have h3 := norm_sq_posPart_add_norm_sq_negPart e
  have h4 : ‖Lp.posPart e‖ + ‖Lp.negPart e‖ ≤ Real.sqrt 2 * ‖e‖ := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (‖Lp.posPart e‖ - ‖Lp.negPart e‖)]
  calc _ ≤ ρ * ‖Lp.posPart e‖ + ρ * ‖Lp.negPart e‖ := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = ρ * (‖Lp.posPart e‖ + ‖Lp.negPart e‖) := by ring
    _ ≤ ρ * (Real.sqrt 2 * ‖e‖) := by gcongr
    _ = _ := by ring

/-- **(3) in `L²(λ)`**: `‖Pᵀ‖ ≤ ρ` on `L²₀` and `√2 ρ < 1`; every `φ ∈ L²₀` is
`(U − P*U) − (V − PV)` with `U, V ≥ 0` in `L²(λ)` and `∫U + ∫V ≤ T‖φ‖₂/(1 − √2 ρ)`. -/
theorem exists_pair_L2 (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {T : ℕ} {ρ : ℝ}
    (hT : PowContraction (markovOp₀ ℝ w hΦ) T ρ) (hρ : Real.sqrt 2 * ρ < 1) (φ : L2Zero ℝ lam) :
    ∃ U V : Lp ℝ 2 lam, 0 ≤ U ∧ 0 ≤ V ∧
      (U - markovOp ℝ w (measurePreserving_symm hΦ) U) - (V - markovOp ℝ w hΦ V) = φ ∧
      meanL lam U + meanL lam V ≤ T * ‖φ‖ / (1 - Real.sqrt 2 * ρ) :=
  exists_pair_of_round (markovOp_nonneg hΦ hw0) (markovOp_nonneg (measurePreserving_symm hΦ) hw0)
    (meanL_markovOp hΦ hw1) (meanL_markovOp _ hw1)
    (mul_nonneg (Real.sqrt_nonneg 2) ((norm_nonneg (markovOp₀ ℝ w hΦ ^ T)).trans hT)) hρ
    (fun _ he => norm_round_le hΦ hw1 hT he)
    ((meanL_apply _).trans (mem_L2Zero_iff.1 φ.2))

/-- **A first round of any lengths `k, l`** on the densities themselves: for `φ₀, φ₁ ≥ −1` in `L²₀`,
`U = ∑_{t<k} P*ᵗ(1 + φ₀)` and `V = ∑_{t<l} Pᵗ(1 + φ₁)` are `≥ 0`, of total mass `k + l`, and miss
`φ₀ − φ₁` by `P*ᵏφ₀ − Pˡφ₁`. -/
theorem exists_first_round (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {φ₀ φ₁ : L2Zero ℝ lam}
    (h₀ : ∀ᵐ x ∂lam, -1 ≤ (φ₀ : X → ℝ) x) (h₁ : ∀ᵐ x ∂lam, -1 ≤ (φ₁ : X → ℝ) x) (k l : ℕ) :
    ∃ U V : Lp ℝ 2 lam, 0 ≤ U ∧ 0 ≤ V ∧
      (U - markovOp ℝ w (measurePreserving_symm hΦ) U) - (V - markovOp ℝ w hΦ V)
        = ((φ₀ - φ₁ - ((markovOp₀ ℝ w (measurePreserving_symm hΦ) ^ k) φ₀
          - (markovOp₀ ℝ w hΦ ^ l) φ₁) : L2Zero ℝ lam) : Lp ℝ 2 lam) ∧
      meanL lam U + meanL lam V = k + l := by
  set c : Lp ℝ 2 lam := Lp.const 2 lam (1 : ℝ) with hc
  have hc1 : meanL lam c = 1 := by
    change ⟪c, c⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hc, Lp.norm_const 2 lam (1 : ℝ) two_ne_zero]; simp
  have hf : ∀ φ : L2Zero ℝ lam, (∀ᵐ x ∂lam, -1 ≤ (φ : X → ℝ) x) →
      0 ≤ (φ : Lp ℝ 2 lam) + (1 : ℝ) • c ∧ meanL lam ((φ : Lp ℝ 2 lam) + (1 : ℝ) • c) = 1 :=
    fun φ h => by
      constructor
      · rw [one_smul, ← Lp.coeFn_nonneg]
        filter_upwards [h, Lp.coeFn_add (φ : Lp ℝ 2 lam) c, Lp.coeFn_const 2 lam (1 : ℝ)]
          with x h1 h2 h3
        rw [h2, Pi.add_apply, h3, Function.const_apply, Pi.zero_apply]
        linarith
      · rw [map_add, map_smul, hc1, (meanL_apply _).trans (mem_L2Zero_iff.1 φ.2)]; simp
  obtain ⟨a1, a2⟩ := hf φ₀ h₀
  obtain ⟨b1, b2⟩ := hf φ₁ h₁
  refine ⟨orbitSum (markovOp ℝ w (measurePreserving_symm hΦ)) k _,
    orbitSum (markovOp ℝ w hΦ) l _,
    orbitSum_nonneg (markovOp_nonneg _ hw0) k a1, orbitSum_nonneg (markovOp_nonneg hΦ hw0) l b1,
    ?_, ?_⟩
  · rw [orbitSum_sub, orbitSum_sub, markovOp_pow_add_const _ hw1, markovOp_pow_add_const _ hw1]
    simp only [Submodule.coe_sub]
    abel
  · rw [meanL_orbitSum (meanL_markovOp _ hw1), meanL_orbitSum (meanL_markovOp hΦ hw1), a2, b2,
      mul_one, mul_one]

/-- **(4) in `L²(λ)`**: a first round of lengths `k, l`, then (3) on what is left. -/
theorem exists_pair_L2_of_ge (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {T : ℕ} {ρ : ℝ}
    (hT : PowContraction (markovOp₀ ℝ w hΦ) T ρ) (hρ : Real.sqrt 2 * ρ < 1)
    {φ₀ φ₁ : L2Zero ℝ lam} (h₀ : ∀ᵐ x ∂lam, -1 ≤ (φ₀ : X → ℝ) x)
    (h₁ : ∀ᵐ x ∂lam, -1 ≤ (φ₁ : X → ℝ) x) (k l : ℕ) :
    ∃ U V : Lp ℝ 2 lam, 0 ≤ U ∧ 0 ≤ V ∧
      (U - markovOp ℝ w (measurePreserving_symm hΦ) U) - (V - markovOp ℝ w hΦ V)
        = ((φ₀ - φ₁ : L2Zero ℝ lam) : Lp ℝ 2 lam) ∧
      meanL lam U + meanL lam V ≤ k + l + T * (‖markovOp₀ ℝ w hΦ ^ k‖ * ‖φ₀‖
        + ‖markovOp₀ ℝ w hΦ ^ l‖ * ‖φ₁‖) / (1 - Real.sqrt 2 * ρ) := by
  obtain ⟨U, V, a1, a2, a3, a4⟩ := exists_first_round hΦ hw0 hw1 h₀ h₁ k l
  set ψ := (markovOp₀ ℝ w (measurePreserving_symm hΦ) ^ k) φ₀ - (markovOp₀ ℝ w hΦ ^ l) φ₁ with hψ
  obtain ⟨U', V', b1, b2, b3, b4⟩ := exists_pair_L2 hΦ hw0 hw1 hT hρ ψ
  refine ⟨U + U', V + V', add_nonneg a1 b1, add_nonneg a2 b2, ?_, ?_⟩
  · rw [map_add, map_add]
    calc _ = ((U - markovOp ℝ w (measurePreserving_symm hΦ) U) - (V - markovOp ℝ w hΦ V))
          + ((U' - markovOp ℝ w (measurePreserving_symm hΦ) U') - (V' - markovOp ℝ w hΦ V')) := by
          abel
      _ = _ := by rw [a3, b3, ← Submodule.coe_add, sub_add_cancel]
  · have h1 : ‖ψ‖ ≤ ‖markovOp₀ ℝ w hΦ ^ k‖ * ‖φ₀‖ + ‖markovOp₀ ℝ w hΦ ^ l‖ * ‖φ₁‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (ContinuousLinearMap.le_opNorm _ _))
      rw [← norm_markovOp₀_symm_pow]
      exact ContinuousLinearMap.le_opNorm _ _
    have h2 : 0 < 1 - Real.sqrt 2 * ρ := by linarith
    rw [map_add, map_add]
    have h3 : (T : ℝ) * ‖ψ‖ / (1 - Real.sqrt 2 * ρ) ≤ T * (‖markovOp₀ ℝ w hΦ ^ k‖ * ‖φ₀‖
        + ‖markovOp₀ ℝ w hΦ ^ l‖ * ‖φ₁‖) / (1 - Real.sqrt 2 * ρ) := by gcongr
    linarith

end Rounds

/-! ## (1) The two-head edge flow -/

section Defs

variable {X : Type*} {p : ℕ}

/-- **The two-head edge flow** `Jᵢ(x) = wᵢ (U(x) + V(Φᵢ x))`: one function read at the point, one at
the destination. `V = 0` is a constant forward policy, `U = 0` the source head `sourceEdge`. -/
def twoHeadEdge (w : Fin p → ℝ) (Φ : Fin p → X → X) (U V : X → ℝ) (i : Fin p) (x : X) : ℝ :=
  w i * (U x + V (Φ i x))

/-- **The two-head weights** `αᵢ(x) = wᵢ (U(x) + V(Φᵢ x))/(U + PV)(x)` (`twoHeadWeights_eq`), and
`wᵢ` where `U + PV` vanishes; `PV = ∑ⱼ wⱼ V∘Φⱼ` (`headAvg`). -/
def twoHeadWeights (w : Fin p → ℝ) (Φ : Fin p → X → X) (U V : X → ℝ) : Fin p → X → ℝ :=
  edgeWeights w (twoHeadEdge w Φ U V)

variable {w : Fin p → ℝ} {Φ : Fin p → X → X} {U V : X → ℝ}

/-- `∑ᵢ Jᵢ = U + PV`. -/
theorem sum_twoHeadEdge (hw1 : ∑ i, w i = 1) (x : X) :
    ∑ i, twoHeadEdge w Φ U V i x = U x + headAvg w Φ V x := by
  simp only [twoHeadEdge, mul_add, Finset.sum_add_distrib, headAvg]
  rw [← Finset.sum_mul, hw1, one_mul]

theorem twoHeadWeights_eq (hw1 : ∑ i, w i = 1) (i : Fin p) {x : X}
    (hx : 0 < U x + headAvg w Φ V x) :
    twoHeadWeights w Φ U V i x = w i * (U x + V (Φ i x)) / (U x + headAvg w Φ V x) := by
  rw [twoHeadWeights, edgeWeights, sum_twoHeadEdge hw1, if_pos hx, twoHeadEdge]

/-- `U = 0`: the source head of `EGF/Quant/SourceHead.lean`. -/
theorem twoHeadWeights_zero_left : twoHeadWeights w Φ 0 V = sourceWeights w Φ V := by
  have e : twoHeadEdge w Φ 0 V = sourceEdge w Φ V := by
    funext i x; simp [twoHeadEdge, sourceEdge]
  rw [twoHeadWeights, e, sourceWeights]

/-- `V = 0`: the constant forward weights. -/
theorem twoHeadWeights_zero_right (hw1 : ∑ i, w i = 1) (i : Fin p) (x : X) :
    twoHeadWeights w Φ U 0 i x = w i := by
  have h0 : headAvg w Φ 0 x = 0 := by simp [headAvg]
  rw [twoHeadWeights, edgeWeights, sum_twoHeadEdge hw1, h0, add_zero]
  split_ifs with h
  · rw [twoHeadEdge, Pi.zero_apply, add_zero, mul_div_cancel_right₀ _ h.ne']
  · rfl

/-- For `wᵢ > 0`, `U > 0`, `V ≥ 0` the policy is the softmax of
`log wᵢ + log (U(x) + V(Φᵢ x))`. -/
theorem twoHeadWeights_eq_softmax (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hU : ∀ x, 0 < U x)
    (hV : ∀ x, 0 ≤ V x) : twoHeadWeights w Φ U V
      = softmaxWeights fun i x => Real.log (w i * (U x + V (Φ i x))) := by
  have hpos : ∀ i x, 0 < w i * (U x + V (Φ i x)) := fun i x =>
    mul_pos (hw i) (add_pos_of_pos_of_nonneg (hU x) (hV _))
  funext i x
  rw [twoHeadWeights_eq hw1 i (add_pos_of_pos_of_nonneg (hU x)
    (headAvg_nonneg (fun i => (hw i).le) hV x)), softmaxWeights, ← sum_twoHeadEdge hw1]
  simp only [Real.exp_log (hpos _ _), twoHeadEdge]

end Defs

section Flow

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- **An admissible pair of heads**: `U, V : X → ℝ` measurable, non-negative, in `L²(λ)`. -/
structure IsTwoHead (lam : Measure X) (U V : X → ℝ) : Prop where
  measurable_left : Measurable U
  measurable_right : Measurable V
  nonneg_left : ∀ x, 0 ≤ U x
  nonneg_right : ∀ x, 0 ≤ V x
  memLp_left : MemLp U 2 lam
  memLp_right : MemLp V 2 lam

variable {lam : Measure X} [IsFiniteMeasure lam] {w : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X} {U V : X → ℝ}

omit [IsFiniteMeasure lam] in
/-- **The divergence of the two-head flow**, everywhere: `(U − P*U) − (V − PV)`,
`P*U = ∑ᵢ wᵢ U∘Φᵢ⁻¹`. -/
theorem edgeDiv_twoHeadEdge (hw1 : ∑ i, w i = 1) (U V : X → ℝ) (x : X) :
    edgeDiv Φ (twoHeadEdge w (fun i => ⇑(Φ i)) U V) x
      = (U x - headAvg w (fun i => ⇑(Φ i).symm) U x)
        - (V x - headAvg w (fun i => ⇑(Φ i)) V x) := by
  rw [edgeDiv, sum_twoHeadEdge hw1]
  simp only [twoHeadEdge, MeasurableEquiv.apply_symm_apply, mul_add, Finset.sum_add_distrib,
    headAvg]
  rw [← Finset.sum_mul, hw1, one_mul]
  ring

theorem isEdgeFlow_twoHeadEdge (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (h : IsTwoHead lam U V) : IsEdgeFlow lam (twoHeadEdge w (fun i => ⇑(Φ i)) U V) where
  measurable i := measurable_const.mul
    (h.measurable_left.add (h.measurable_right.comp (Φ i).measurable))
  nonneg i _ := mul_nonneg (hw0 i) (add_nonneg (h.nonneg_left _) (h.nonneg_right _))
  integrable i := ((h.memLp_left.integrable one_le_two).add
    ((hΦ i).integrable_comp_of_integrable (h.memLp_right.integrable one_le_two))).const_mul (w i)

omit [IsFiniteMeasure lam] in
theorem memLp_headAvg (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hV : MemLp V 2 lam) :
    MemLp (headAvg w (fun i => ⇑(Φ i)) V) 2 lam :=
  memLp_finsetSum _ fun i _ => (hV.comp_measurePreserving (hΦ i)).const_mul (w i)

variable (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
  (h : IsTwoHead lam U V)

/-- **The two-head flow of `(U, V)`**: policy `∑ᵢ αᵢ δ_{Φᵢ}` with the two-head weights, star outflow
`(U + PV) λ`. -/
def twoHeadFlow : GenerativeFlow X := edgeFlow Φ hw0 hw1 (isEdgeFlow_twoHeadEdge hΦ hw0 h)

theorem isEGFPolicy_twoHeadFlow : IsEGFPolicy (twoHeadFlow hΦ hw0 hw1 h).policy (fun i => ⇑(Φ i))
    (twoHeadWeights w (fun i => ⇑(Φ i)) U V) :=
  isEGFPolicy_edgeFlow hw0 hw1 (isEdgeFlow_twoHeadEdge hΦ hw0 h)

theorem twoHeadFlow_outflow : (twoHeadFlow hΦ hw0 hw1 h).outflow
    = lam.withDensity fun x => ENNReal.ofReal (U x + headAvg w (fun i => ⇑(Φ i)) V x) := by
  simp only [← sum_twoHeadEdge (Φ := fun i => ⇑(Φ i)) (U := U) (V := V) hw1]
  rfl

/-- The outflow mass is `∫U dλ + ∫V dλ`. -/
theorem twoHeadFlow_outflow_univ : (twoHeadFlow hΦ hw0 hw1 h).outflow Set.univ
    = ENNReal.ofReal (∫ x, U x ∂lam + ∫ x, V x ∂lam) := by
  refine (edgeFlow_outflow_univ hw0 hw1 (isEdgeFlow_twoHeadEdge hΦ hw0 h)).trans ?_
  simp only [sum_twoHeadEdge (Φ := fun i => ⇑(Φ i)) (U := U) (V := V) hw1]
  rw [integral_add (h.memLp_left.integrable one_le_two)
    ((memLp_headAvg hΦ h.memLp_right).integrable one_le_two),
    integral_headAvg hΦ hw1 (h.memLp_right.integrable one_le_two)]

/-- **(1) Flow matching is linear in `(U, V)`**: exact flow matching from `F_init` to `F_term`,
finite and `≪ λ`, iff `(U − P*U) − (V − PV) = f_init − f_term` a.e. -/
theorem isFlowMatching_twoHeadFlow_iff {Finit Fterm : Measure X} [IsFiniteMeasure Finit]
    [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam) :
    (twoHeadFlow hΦ hw0 hw1 h).IsFlowMatching Finit Fterm ↔
      ∀ᵐ x ∂lam, (U x - headAvg w (fun i => ⇑(Φ i).symm) U x)
        - (V x - headAvg w (fun i => ⇑(Φ i)) V x)
        = (Finit.rnDeriv lam x).toReal - (Fterm.rnDeriv lam x).toReal := by
  refine (isFlowMatching_edgeFlow_iff hw0 hw1 (isEdgeFlow_twoHeadEdge hΦ hw0 h) hΦ hinit
    hterm).trans ?_
  refine eventually_congr (ae_of_all _ fun x => ?_)
  rw [edgeDiv_twoHeadEdge hw1]
  rfl

/-! ### (7) The backward weights -/

include hΦ hw0 hw1 h in
/-- The printed term `(αⁱ f_out)∘Φᵢ⁻¹` (`main.tex:736`) is `wᵢ (U∘Φᵢ⁻¹ + V)`. -/
theorem inflowTerm_twoHead (i : Fin p) (s : X) :
    inflowTerm Φ (twoHeadWeights w (fun i => ⇑(Φ i)) U V)
      (fun x => ENNReal.ofReal (U x + headAvg w (fun i => ⇑(Φ i)) V x)) (fun _ _ => 1) i s
      = ENNReal.ofReal (w i * (U ((Φ i).symm s) + V s)) := by
  have e := (isEdgeFlow_twoHeadEdge hΦ hw0 h).edgeWeights_mul_sum (w := w) i ((Φ i).symm s)
  rw [sum_twoHeadEdge hw1] at e
  rw [inflowTerm, mul_one, ← ENNReal.ofReal_mul
    ((isEGFPolicy_twoHeadFlow hΦ hw0 hw1 h).weight_nonneg i _), twoHeadWeights, e, twoHeadEdge,
    MeasurableEquiv.apply_symm_apply]

include hΦ hw0 hw1 h in
/-- **(7) The printed star-inflow density** (`main.tex:737`) is `P*U + V`, everywhere. -/
theorem inflowDensity_twoHead (s : X) :
    inflowDensity Φ (twoHeadWeights w (fun i => ⇑(Φ i)) U V)
      (fun x => ENNReal.ofReal (U x + headAvg w (fun i => ⇑(Φ i)) V x)) (fun _ _ => 1) s
      = ENNReal.ofReal (headAvg w (fun i => ⇑(Φ i).symm) U s + V s) := by
  rw [inflowDensity, Finset.sum_congr rfl fun i _ => inflowTerm_twoHead hΦ hw0 hw1 h i s,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (hw0 i) (add_nonneg (h.nonneg_left _) (h.nonneg_right _))]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib, headAvg]
  rw [← Finset.sum_mul, hw1, one_mul]

include hΦ hw0 hw1 h in
/-- **(7) The printed backward weights** (`main.tex:736`) are
`βⁱ(y) = wᵢ (U(Φᵢ⁻¹ y) + V(y))/(P*U + V)(y)`, everywhere (`0/0 = 0`): the two heads exchange their
roles, `V` being read at the point and `U` at the origin of the move. -/
theorem backwardWeight_twoHead (i : Fin p) (y : X) :
    backwardWeight Φ (twoHeadWeights w (fun i => ⇑(Φ i)) U V)
      (fun x => ENNReal.ofReal (U x + headAvg w (fun i => ⇑(Φ i)) V x)) (fun _ _ => 1) i y
      = w i * (U ((Φ i).symm y) + V y) / (headAvg w (fun i => ⇑(Φ i).symm) U y + V y) := by
  have h1 : 0 ≤ w i * (U ((Φ i).symm y) + V y) :=
    mul_nonneg (hw0 i) (add_nonneg (h.nonneg_left _) (h.nonneg_right _))
  have h2 : 0 ≤ headAvg w (fun i => ⇑(Φ i).symm) U y + V y :=
    add_nonneg (headAvg_nonneg hw0 h.nonneg_left y) (h.nonneg_right y)
  rw [backwardWeight, inflowTerm_twoHead hΦ hw0 hw1 h, inflowDensity_twoHead hΦ hw0 hw1 h,
    ENNReal.toReal_div, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]

end Flow

/-! ## (3) Exact steering without inverse moves -/

section Exact

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {lam : Measure X} [IsProbabilityMeasure lam]
  {w : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)

omit [IsProbabilityMeasure lam] in
/-- A non-negative class of `L²(λ)` has a measurable representative non-negative everywhere. -/
theorem exists_nonneg_rep {U : Lp ℝ 2 lam} (hU : 0 ≤ U) : ∃ u : X → ℝ, Measurable u ∧
    (∀ x, 0 ≤ u x) ∧ MemLp u 2 lam ∧ u =ᵐ[lam] (U : X → ℝ) := by
  have e : (fun x => max ((U : X → ℝ) x) 0) =ᵐ[lam] (U : X → ℝ) := by
    filter_upwards [(Lp.coeFn_nonneg U).2 hU] with x hx
    exact max_eq_left hx
  exact ⟨_, (Lp.stronglyMeasurable U).measurable.max measurable_const, fun x => le_max_right _ _,
    (Lp.memLp U).ae_eq e.symm, e⟩

include hΦ in
omit [IsProbabilityMeasure lam] in
theorem headAvg_congr_ae {u v : X → ℝ} (huv : u =ᵐ[lam] v) :
    headAvg w (fun i => ⇑(Φ i)) u =ᵐ[lam] headAvg w (fun i => ⇑(Φ i)) v := by
  have h1 : ∀ᵐ x ∂lam, ∀ i, u (Φ i x) = v (Φ i x) :=
    ae_all_iff.2 fun i => (hΦ i).quasiMeasurePreserving.ae huv
  filter_upwards [h1] with x hx
  simp only [headAvg, hx]

/-- From a pair in `L²(λ)` to a pair of functions. -/
theorem exists_isTwoHead_of_L2 (hw1 : ∑ i, w i = 1) {U V : Lp ℝ 2 lam} (hU : 0 ≤ U) (hV : 0 ≤ V)
    {φ : Lp ℝ 2 lam}
    (hφ : (U - markovOp ℝ w (measurePreserving_symm hΦ) U) - (V - markovOp ℝ w hΦ V) = φ) :
    ∃ u v : X → ℝ, IsTwoHead lam u v ∧
      edgeDiv Φ (twoHeadEdge w (fun i => ⇑(Φ i)) u v) =ᵐ[lam] (φ : X → ℝ) ∧
      ∫ x, u x ∂lam = meanL lam U ∧ ∫ x, v x ∂lam = meanL lam V := by
  obtain ⟨u, u1, u2, u3, u4⟩ := exists_nonneg_rep hU
  obtain ⟨v, v1, v2, v3, v4⟩ := exists_nonneg_rep hV
  refine ⟨u, v, ⟨u1, v1, u2, v2, u3, v3⟩, ?_, by rw [meanL_apply, integral_congr_ae u4],
    by rw [meanL_apply, integral_congr_ae v4]⟩
  rw [← hφ]
  filter_upwards [u4, v4, headAvg_congr_ae (w := w) (measurePreserving_symm hΦ) u4,
    headAvg_congr_ae (w := w) hΦ v4, coeFn_markovOp_real (w := w) (measurePreserving_symm hΦ) U,
    coeFn_markovOp_real (w := w) hΦ V,
    Lp.coeFn_sub (U - markovOp ℝ w (measurePreserving_symm hΦ) U) (V - markovOp ℝ w hΦ V),
    Lp.coeFn_sub U (markovOp ℝ w (measurePreserving_symm hΦ) U),
    Lp.coeFn_sub V (markovOp ℝ w hΦ V)] with x a1 a2 a3 a4 a5 a6 a7 a8 a9
  rw [edgeDiv_twoHeadEdge hw1, a7, Pi.sub_apply, a8, a9, Pi.sub_apply, Pi.sub_apply, a5, a6, a3, a4,
    a1, a2]

/-- Exact sampling from exact flow matching between probabilities, with the bound on `𝔼τ`
(`EGF.sampling_theorem`). -/
theorem GenerativeFlow.IsFlowMatching.sampling_prob {F : GenerativeFlow X} {Finit Fterm : Measure X}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] (hFM : F.IsFlowMatching Finit Fterm)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : F.outflow Set.univ ≤ ENNReal.ofReal B) :
    F.pathLaw Finit Fterm {ω | stopTime ω = ⊤} = 0 ∧
      (F.pathLaw Finit Fterm).map sampledState = Fterm ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) ≤ ENNReal.ofReal (1 + B) := by
  obtain ⟨-, c1, c2, c3⟩ := sampling_theorem F (IsProbabilityMeasure.ne_zero Fterm) hFM
  rw [normalize_eq_self] at c3
  rw [measure_univ (μ := Finit), div_one] at c1
  refine ⟨c2, c3, c1.trans ?_⟩
  rw [ENNReal.ofReal_add zero_le_one hB0, ENNReal.ofReal_one, add_comm]
  gcongr

/-- **(3) Exact steering without inverse moves.** `λ` a probability; `Φ₁, …, Φ_p` invertible
measurable `λ`-preserving moves; constants `wᵢ ≥ 0` of sum `1`; **no closure under inversion**;
hypothesis (H): `‖Pᵀ‖ ≤ ρ` on `L²₀(λ)` and `√2 ρ < 1`, `Pu = ∑ᵢ wᵢ u∘Φᵢ`. For finite
`F_init, F_term ≪ λ` of equal mass with `f_init − f_term ∈ L²(λ)` there are measurable `U, V ≥ 0` in
`L²(λ)` whose two-head flow (weights `wᵢ(U(x) + V(Φᵢ x))/(U + PV)(x)`, outflow `(U + PV)λ`)
* is **exactly flow matching**, `F_init + F_out π = F_term + F_out`;
* has `F_out(𝒮) = ∫U + ∫V ≤ T ‖f_init − f_term‖₂/(1 − √2 ρ)`;
* if `F_term ≠ 0`, samples `F_term/F_term(𝒮)` **exactly**, `τ < ∞` a.s.,
  `𝔼τ ≤ 1 + F_out(𝒮)/F_init(𝒮)`. -/
theorem exact_twoHead (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {T : ℕ} {ρ : ℝ}
    (hT : PowContraction (markovOp₀ ℝ w hΦ) T ρ) (hρ : Real.sqrt 2 * ρ < 1)
    {Finit Fterm : Measure X} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam)
    (hterm : Fterm ≪ lam) (hmass : Finit Set.univ = Fterm Set.univ)
    (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) :
    ∃ (U V : X → ℝ) (h : IsTwoHead lam U V),
      let F := twoHeadFlow hΦ hw0 hw1 h
      F.IsFlowMatching Finit Fterm ∧
      F.outflow Set.univ = ENNReal.ofReal (∫ x, U x ∂lam + ∫ x, V x ∂lam) ∧
      ∫ x, U x ∂lam + ∫ x, V x ∂lam
        ≤ T * (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal / (1 - Real.sqrt 2 * ρ) ∧
      (Fterm ≠ 0 →
        F.pathLaw Finit Fterm {ω | stopTime ω = ⊤} = 0 ∧
        (F.pathLaw Finit Fterm).map sampledState = normalize Fterm ∧
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)
          ≤ F.outflow Set.univ / Finit Set.univ + 1) := by
  obtain ⟨U, V, a1, a2, a3, a4⟩ := exists_pair_L2 hΦ hw0 hw1 hT hρ
    (densityDiffL2 hinit hterm hmass hL2)
  obtain ⟨u, v, h, b1, b2, b3⟩ := exists_isTwoHead_of_L2 hΦ hw1 a1 a2 a3
  have hFM : (twoHeadFlow hΦ hw0 hw1 h).IsFlowMatching Finit Fterm :=
    (isFlowMatching_edgeFlow_iff hw0 hw1 (isEdgeFlow_twoHeadEdge hΦ hw0 h) hΦ hinit hterm).2
      (b1.trans (coeFn_densityDiffL2 hinit hterm hmass hL2))
  refine ⟨u, v, h, hFM, twoHeadFlow_outflow_univ hΦ hw0 hw1 h, ?_, fun hne => ?_⟩
  · rw [b2, b3, ← norm_densityDiffL2 hinit hterm hmass hL2]; exact a4
  · obtain ⟨-, c1, c2, c3⟩ := sampling_theorem _ hne hFM
    exact ⟨c2, c3, c1⟩

/-! ## (4) Between bounded densities: a first round on the densities themselves -/

/-- The heads of (4): for probabilities `F_init ≤ M₀λ`, `F_term ≤ M₁λ` and any `k, l`. -/
theorem exists_isTwoHead_of_bounded (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {T : ℕ} {ρ : ℝ}
    (hT : PowContraction (markovOp₀ ℝ w hΦ) T ρ) (hρ : Real.sqrt 2 * ρ < 1)
    {Finit Fterm : Measure X} [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm]
    {M₀ M₁ : ℝ≥0}
    (h₀ : Finit ≤ (M₀ : ℝ≥0∞) • lam) (h₁ : Fterm ≤ (M₁ : ℝ≥0∞) • lam) (k l : ℕ) :
    ∃ U V : X → ℝ, IsTwoHead lam U V ∧
      edgeDiv Φ (twoHeadEdge w (fun i => ⇑(Φ i)) U V) =ᵐ[lam] densityDiff lam Finit Fterm ∧
      ∫ x, U x ∂lam + ∫ x, V x ∂lam ≤ k + l + T * (‖markovOp₀ ℝ w hΦ ^ k‖ * Real.sqrt (M₀ - 1)
        + ‖markovOp₀ ℝ w hΦ ^ l‖ * Real.sqrt (M₁ - 1)) / (1 - Real.sqrt 2 * ρ) := by
  obtain ⟨φ₀, p1, p2, p3⟩ := exists_centredDensity h₀
  obtain ⟨φ₁, q1, q2, q3⟩ := exists_centredDensity h₁
  obtain ⟨U, V, a1, a2, a3, a4⟩ := exists_pair_L2_of_ge hΦ hw0 hw1 hT hρ p2 q2 k l
  obtain ⟨u, v, h, b1, b2, b3⟩ := exists_isTwoHead_of_L2 hΦ hw1 a1 a2 a3
  refine ⟨u, v, h, b1.trans ?_, ?_⟩
  · filter_upwards [p1, q1, Lp.coeFn_sub (φ₀ : Lp ℝ 2 lam) (φ₁ : Lp ℝ 2 lam)] with x h1 h2 h3
    rw [Submodule.coe_sub, h3, Pi.sub_apply, h1, h2, densityDiff]
    ring
  · rw [b2, b3]
    refine a4.trans ?_
    have h2 : 0 < 1 - Real.sqrt 2 * ρ := by linarith
    gcongr

/-- `0 ≤` the bound of (4). -/
theorem twoHead_bound_nonneg {T : ℕ} {ρ : ℝ} (hρ : Real.sqrt 2 * ρ < 1) (M₀ M₁ : ℝ≥0) (k l : ℕ) :
    0 ≤ (k : ℝ) + l + T * (‖markovOp₀ ℝ w hΦ ^ k‖ * Real.sqrt (M₀ - 1)
        + ‖markovOp₀ ℝ w hΦ ^ l‖ * Real.sqrt (M₁ - 1)) / (1 - Real.sqrt 2 * ρ) := by
  have h2 : 0 < 1 - Real.sqrt 2 * ρ := by linarith
  positivity

/-- **(4) Between probabilities of bounded density.** Setting and (H) of `exact_twoHead`,
`F_init ≤ M₀λ`, `F_term ≤ M₁λ`. For any `k, l` some two-head flow is exactly flow matching from
`F_init` to `F_term`, samples `F_term` exactly, and
`𝔼τ ≤ 1 + k + l + T (‖Pᵏ‖√(M₀ − 1) + ‖Pˡ‖√(M₁ − 1))/(1 − √2 ρ)`, norms on `L²₀(λ)`.
From `F_init = λ` take `M₀ = 1`, `k = 0`. The flow may depend on `k, l`. -/
theorem exact_twoHead_of_bounded (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {T : ℕ} {ρ : ℝ}
    (hT : PowContraction (markovOp₀ ℝ w hΦ) T ρ) (hρ : Real.sqrt 2 * ρ < 1)
    {Finit Fterm : Measure X} [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm]
    {M₀ M₁ : ℝ≥0}
    (h₀ : Finit ≤ (M₀ : ℝ≥0∞) • lam) (h₁ : Fterm ≤ (M₁ : ℝ≥0∞) • lam) (k l : ℕ) :
    ∃ (U V : X → ℝ) (h : IsTwoHead lam U V),
      let F := twoHeadFlow hΦ hw0 hw1 h
      F.IsFlowMatching Finit Fterm ∧ F.pathLaw Finit Fterm {ω | stopTime ω = ⊤} = 0 ∧
      (F.pathLaw Finit Fterm).map sampledState = Fterm ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) ≤ ENNReal.ofReal
        (1 + (k + l + T * (‖markovOp₀ ℝ w hΦ ^ k‖ * Real.sqrt (M₀ - 1)
          + ‖markovOp₀ ℝ w hΦ ^ l‖ * Real.sqrt (M₁ - 1)) / (1 - Real.sqrt 2 * ρ))) := by
  obtain ⟨U, V, h, a1, a2⟩ := exists_isTwoHead_of_bounded hΦ hw0 hw1 hT hρ h₀ h₁ k l
  have hFM : (twoHeadFlow hΦ hw0 hw1 h).IsFlowMatching Finit Fterm :=
    (isFlowMatching_edgeFlow_iff hw0 hw1 (isEdgeFlow_twoHeadEdge hΦ hw0 h) hΦ
      (Measure.absolutelyContinuous_of_le_smul h₀)
      (Measure.absolutelyContinuous_of_le_smul h₁)).2 a1
  exact ⟨U, V, h, hFM, hFM.sampling_prob (twoHead_bound_nonneg hΦ hρ M₀ M₁ k l)
    ((twoHeadFlow_outflow_univ hΦ hw0 hw1 h).le.trans (ENNReal.ofReal_le_ofReal a2))⟩

/-! ## (5) The two-head family, the softmax family, and Definition 3.2 as printed -/

omit [IsProbabilityMeasure lam] in
/-- **The two-head family** of the moves `Φ` and the constants `w`: the flows of policy
`∑ᵢ αᵢ δ_{Φᵢ}`, `αᵢ(x) = wᵢ (U(x) + V(Φᵢ x))/(U + PV)(x)`, and star outflow `(U + PV)λ`, for `U, V`
measurable, in `L²(λ)`, `V ≥ 0` and `U ≥ η` for some constant `η > 0`. -/
def twoHeadFamily (lam : Measure X) (w : Fin p → ℝ) (Φ : Fin p → X ≃ᵐ X) :
    Set (GenerativeFlow X) :=
  {F | ∃ (U V : X → ℝ) (η : ℝ), IsTwoHead lam U V ∧ 0 < η ∧ (∀ x, η ≤ U x) ∧
    IsEGFPolicy F.policy (fun i => ⇑(Φ i)) (twoHeadWeights w (fun i => ⇑(Φ i)) U V) ∧
    F.outflow = lam.withDensity fun x =>
      ENNReal.ofReal (U x + headAvg w (fun i => ⇑(Φ i)) V x)}

omit [IsProbabilityMeasure lam] in
/-- For `wᵢ > 0` the two-head family lies in the softmax family of the same moves. -/
theorem twoHeadFamily_subset_softmaxL2Family (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) : twoHeadFamily lam w Φ ⊆ softmaxL2Family lam Φ := by
  rintro F ⟨U, V, η, h, hη, hU, hπ, hout⟩
  have hU0 : ∀ x, 0 < U x := fun x => hη.trans_le (hU x)
  refine ⟨fun i x => Real.log (w i * (U x + V (Φ i x))),
    fun x => U x + headAvg w (fun i => ⇑(Φ i)) V x,
    fun i => Real.measurable_log.comp (measurable_const.mul
      (h.measurable_left.add (h.measurable_right.comp (Φ i).measurable))), ?_,
    h.memLp_left.add (memLp_headAvg hΦ h.memLp_right),
    fun x => add_nonneg (h.nonneg_left x) (headAvg_nonneg (fun i => (hw i).le) h.nonneg_right x),
    hout⟩
  rwa [twoHeadWeights_eq_softmax hw hw1 hU0 h.nonneg_right] at hπ

include hΦ in
/-- **A constant added to `U` is a circulation**: from admissible heads whose divergence is
`f_init − f_term`, for every `η > 0` a member of the two-head family, of outflow density `≥ η`,
exactly flow matching, with outflow mass exactly `η` more. -/
theorem exists_mem_twoHeadFamily (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {U V : X → ℝ}
    (h : IsTwoHead lam U V) {Finit Fterm : Measure X} [IsFiniteMeasure Finit]
    [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    (hdiv : edgeDiv Φ (twoHeadEdge w (fun i => ⇑(Φ i)) U V) =ᵐ[lam] densityDiff lam Finit Fterm)
    {η : ℝ} (hη : 0 < η) :
    ∃ F ∈ twoHeadFamily lam w Φ, ENNReal.ofReal η • lam ≤ F.outflow ∧
      F.IsFlowMatching Finit Fterm ∧
      F.outflow Set.univ = ENNReal.ofReal (∫ x, U x ∂lam + ∫ x, V x ∂lam + η) := by
  have h' : IsTwoHead lam (fun x => U x + η) V :=
    ⟨h.measurable_left.add_const _, h.measurable_right,
      fun x => add_nonneg (h.nonneg_left x) hη.le, h.nonneg_right,
      h.memLp_left.add (memLp_const η), h.memLp_right⟩
  refine ⟨twoHeadFlow hΦ hw0 hw1 h', ⟨_, V, η, h', hη,
    fun x => le_add_of_nonneg_left (h.nonneg_left x), isEGFPolicy_twoHeadFlow hΦ hw0 hw1 h',
    twoHeadFlow_outflow hΦ hw0 hw1 h'⟩, ?_, ?_, ?_⟩
  · rw [twoHeadFlow_outflow, ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
    linarith [h.nonneg_left x, headAvg_nonneg (Φ := fun i => ⇑(Φ i)) hw0 h.nonneg_right x]
  · refine (isFlowMatching_edgeFlow_iff hw0 hw1 (isEdgeFlow_twoHeadEdge hΦ hw0 h') hΦ hinit
      hterm).2 ?_
    filter_upwards [hdiv] with x hx
    rw [← hx, edgeDiv_twoHeadEdge hw1, edgeDiv_twoHeadEdge hw1]
    simp only [headAvg, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw1]
    ring
  · rw [twoHeadFlow_outflow_univ, integral_add (h.memLp_left.integrable one_le_two)
      (integrable_const η)]
    congr 1
    simp only [integral_const, probReal_univ, one_smul]
    ring

omit [IsProbabilityMeasure lam] in
/-- **Any edge flow with the right divergence, by a softmax head**: adding `η/p` to every `Jᵢ` is a
circulation. `λ` finite; `∑ᵢ Jᵢ ∈ L²(λ)`. (The construction of `exists_softmax_exact`, for any
`J`.) -/
theorem exists_softmax_of_edgeFlow [IsFiniteMeasure lam] [NeZero p] {J : Fin p → X → ℝ}
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hJ : IsEdgeFlow lam J) (hJ2 : MemLp (fun x => ∑ i, J i x) 2 lam) {Finit Fterm : Measure X}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    (hdiv : edgeDiv Φ J =ᵐ[lam] densityDiff lam Finit Fterm) {η : ℝ} (hη : 0 < η) :
    ∃ F ∈ softmaxL2Family lam Φ, ENNReal.ofReal η • lam ≤ F.outflow ∧
      F.IsFlowMatching Finit Fterm := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  set K : Fin p → X → ℝ := fun i x => J i x + η / p with hK
  have hK0 : ∀ i x, 0 < K i x := fun i x => add_pos_of_nonneg_of_pos (hJ.nonneg i x) (by positivity)
  have hKe : IsEdgeFlow lam K := ⟨fun i => (hJ.measurable i).add_const _, fun i x => (hK0 i x).le,
    fun i => (hJ.integrable i).add (integrable_const _)⟩
  have hsum : ∀ x, ∑ i, K i x = ∑ i, J i x + η := fun x => by
    simp only [hK]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hp.ne']
  have hdiv' : edgeDiv Φ K = edgeDiv Φ J := by
    funext x
    simp only [edgeDiv, hK, Finset.sum_add_distrib]
    ring
  have hw0 : ∀ i : Fin p, (0 : ℝ) ≤ (fun _ => 1 / (p : ℝ)) i := burgerTorus_uniformWeight_nonneg
  have hw1 : ∑ i : Fin p, (fun _ => 1 / (p : ℝ)) i = 1 := burgerTorus_sum_uniformWeight
  have hweights : edgeWeights (fun _ => 1 / (p : ℝ)) K
      = softmaxWeights fun i x => Real.log (K i x) := by
    funext i x
    have hpos : 0 < ∑ j, K j x := Finset.sum_pos (fun j _ => hK0 j x) Finset.univ_nonempty
    rw [edgeWeights, if_pos hpos, softmaxWeights, Real.exp_log (hK0 i x)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (Real.exp_log (hK0 j x)).symm
  refine ⟨edgeFlow Φ hw0 hw1 hKe, ⟨fun i x => Real.log (K i x), fun x => ∑ i, K i x, fun i =>
    Real.measurable_log.comp (hKe.measurable i), ?_, ?_, hKe.sum_nonneg, rfl⟩, ?_, ?_⟩
  · rw [← hweights]; exact isEGFPolicy_edgeFlow hw0 hw1 hKe
  · simp only [hsum]; exact hJ2.add (memLp_const η)
  · rw [← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
    rw [hsum]; linarith [hJ.sum_nonneg x]
  · refine (isFlowMatching_edgeFlow_iff hw0 hw1 hKe hΦ hinit hterm).2 ?_
    rw [hdiv']; exact hdiv

/-- **(4) in the two-head family**: `exact_twoHead_of_bounded` with positive heads, `F_out ≥ ηλ`,
for any `η > 0`, at the cost of `η` in the bound on `𝔼τ`. -/
theorem twoHeadFamily_exact_of_bounded (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {T : ℕ} {ρ : ℝ}
    (hT : PowContraction (markovOp₀ ℝ w hΦ) T ρ) (hρ : Real.sqrt 2 * ρ < 1)
    {Finit Fterm : Measure X} [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm]
    {M₀ M₁ : ℝ≥0}
    (h₀ : Finit ≤ (M₀ : ℝ≥0∞) • lam) (h₁ : Fterm ≤ (M₁ : ℝ≥0∞) • lam) (k l : ℕ) {η : ℝ}
    (hη : 0 < η) :
    ∃ F ∈ twoHeadFamily lam w Φ, ENNReal.ofReal η • lam ≤ F.outflow ∧
      F.IsFlowMatching Finit Fterm ∧ F.pathLaw Finit Fterm {ω | stopTime ω = ⊤} = 0 ∧
      (F.pathLaw Finit Fterm).map sampledState = Fterm ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) ≤ ENNReal.ofReal
        (1 + (k + l + T * (‖markovOp₀ ℝ w hΦ ^ k‖ * Real.sqrt (M₀ - 1)
          + ‖markovOp₀ ℝ w hΦ ^ l‖ * Real.sqrt (M₁ - 1)) / (1 - Real.sqrt 2 * ρ) + η)) := by
  obtain ⟨U, V, h, a1, a2⟩ := exists_isTwoHead_of_bounded hΦ hw0 hw1 hT hρ h₀ h₁ k l
  obtain ⟨F, hF, b1, b2, b3⟩ := exists_mem_twoHeadFamily hΦ hw0 hw1 h
    (Measure.absolutelyContinuous_of_le_smul h₀) (Measure.absolutelyContinuous_of_le_smul h₁) a1 hη
  exact ⟨F, hF, b1, b2, b2.sampling_prob
    (add_nonneg (twoHead_bound_nonneg hΦ hρ M₀ M₁ k l) hη.le)
    (b3.le.trans (ENNReal.ofReal_le_ofReal (by linarith)))⟩

/-- **Hypothesis (H) from the gap notion of the paper's mixing criterion** (C-30): if some power of
`P` is a strict contraction of `L²₀(λ)` (a Gelfand radius `< 1`), a further power is a contraction
by `ρ` with `√2 ρ < 1`, and `‖Pⁿ‖ ≤ C rⁿ` with `C ≥ 1`, `0 < r < 1`. -/
theorem exists_powContraction_sqrt_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} (hA : HasPowContraction A) : ∃ (T : ℕ) (ρ C r : ℝ), PowContraction A T ρ ∧
      Real.sqrt 2 * ρ < 1 ∧ 1 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ n, ‖A ^ n‖ ≤ C * r ^ n := by
  obtain ⟨C, r, hC, hr0, hr1, h⟩ := (spectralRadiusLt_one_iff.2 hA).exists_norm_pow_le
  have hC' : (0 : ℝ) < max C 1 := lt_max_of_lt_right one_pos
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (y := r) (x := 1 / (2 * max C 1)) (by positivity) hr1
  refine ⟨T, _, max C 1, r, le_rfl, ?_, le_max_right _ _, hr0, hr1, fun n =>
    (h n).trans (by gcongr; exact le_max_left _ _)⟩
  have h1 : ‖A ^ T‖ ≤ 1 / 2 := by
    refine (h T).trans ?_
    calc C * r ^ T ≤ max C 1 * (1 / (2 * max C 1)) := by gcongr; exact le_max_left _ _
      _ = 1 / 2 := by field_simp
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith [norm_nonneg (A ^ T), Real.sqrt_nonneg 2]

/-- **(5) Exact universality without inverse moves: Definition 3.2 as printed** (`main.tex:249–252`,
"distributions" read as probabilities). `λ` a probability; `Φ₁, …, Φ_p` invertible measurable
`λ`-preserving moves; constants `wᵢ ≥ 0` of sum `1`; some power of `Pu = ∑ᵢ wᵢ u∘Φᵢ` a strict
contraction of `L²₀(λ)`. Then for any two probabilities `≪ λ` of bounded density the two-head family
of these moves contains a flow that is **exactly** flow matching, and so does their softmax family.
The heads are measurable and depend on the pair. The moves need not be closed under inversion. -/
theorem isUniversalFamily_twoHeadFamily (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hgap : HasPowContraction (markovOp₀ ℝ w hΦ)) :
    IsUniversalFamily lam (twoHeadFamily lam w Φ) ∧
      IsUniversalFamily lam (softmaxL2Family lam Φ) := by
  obtain ⟨T, ρ, -, -, hT, hρ, -⟩ := exists_powContraction_sqrt_two hgap
  haveI : NeZero p := ⟨by rintro rfl; simp at hw1⟩
  have key : ∀ μ ν : Measure X, IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ ≪ lam →
      ν ≪ lam → (∃ C : ℝ≥0, ∀ᵐ s ∂lam, μ.rnDeriv lam s ≤ C) →
      (∃ C : ℝ≥0, ∀ᵐ s ∂lam, ν.rnDeriv lam s ≤ C) → ∃ U V : X → ℝ, IsTwoHead lam U V ∧
        edgeDiv Φ (twoHeadEdge w (fun i => ⇑(Φ i)) U V) =ᵐ[lam] densityDiff lam ν μ := by
    intro μ ν hμ hν hμl hνl ⟨C, hC⟩ ⟨C', hC'⟩
    have hb : ∀ {m : Measure X} {K : ℝ≥0}, m ≪ lam → IsProbabilityMeasure m →
        (∀ᵐ s ∂lam, m.rnDeriv lam s ≤ K) → m ≤ (K : ℝ≥0∞) • lam := fun {m K} hm _ h => by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq m lam hm]
      rw [← withDensity_const]
      exact withDensity_mono h
    obtain ⟨U, V, h, a1, -⟩ := exists_isTwoHead_of_bounded hΦ hw0 hw1 hT hρ (hb hνl hν hC')
      (hb hμl hμ hC) 0 0
    exact ⟨U, V, h, a1⟩
  constructor <;> intro μ ν hμ hν hμl hνl hC hC' <;>
    obtain ⟨U, V, h, a1⟩ := key μ ν hμ hν hμl hνl hC hC'
  · obtain ⟨F, hF, -, hFM, -⟩ := exists_mem_twoHeadFamily hΦ hw0 hw1 h hνl hμl a1 one_pos
    exact ⟨F, hF, hFM⟩
  · have hJ2 : MemLp (fun x => ∑ i, twoHeadEdge w (fun i => ⇑(Φ i)) U V i x) 2 lam := by
      simp only [sum_twoHeadEdge hw1]
      exact h.memLp_left.add (memLp_headAvg hΦ h.memLp_right)
    obtain ⟨F, hF, -, hFM⟩ := exists_softmax_of_edgeFlow hΦ (isEdgeFlow_twoHeadEdge hΦ hw0 h) hJ2
      hνl hμl a1 one_pos
    exact ⟨F, hF, hFM⟩

/-- **(4) The logarithmic length**: under the hypotheses of `isUniversalFamily_twoHeadFamily` there
are constants `C, K ≥ 0`, depending on `λ`, the moves and the weights only, such that for all
probabilities `F_init ≤ M₀λ`, `F_term ≤ M₁λ` some flow of the two-head family is exactly flow
matching, samples `F_term` exactly, and `𝔼τ ≤ C + K log(M₀M₁)`. -/
theorem twoHeadFamily_log_length (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hgap : HasPowContraction (markovOp₀ ℝ w hΦ)) : ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (Finit Fterm : Measure X) [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm]
        (M₀ M₁ : ℝ≥0), Finit ≤ (M₀ : ℝ≥0∞) • lam → Fterm ≤ (M₁ : ℝ≥0∞) • lam →
        ∃ F ∈ twoHeadFamily lam w Φ, F.IsFlowMatching Finit Fterm ∧
          F.pathLaw Finit Fterm {ω | stopTime ω = ⊤} = 0 ∧
          (F.pathLaw Finit Fterm).map sampledState = Fterm ∧
          ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)
            ≤ ENNReal.ofReal (C + K * Real.log (M₀ * M₁)) := by
  obtain ⟨T, ρ, D, r, hT, hρ, hD, hr0, hr1, hpow⟩ := exists_powContraction_sqrt_two hgap
  have hg : 0 < 1 - r := by linarith
  have hq : 0 < 1 - Real.sqrt 2 * ρ := by linarith
  set c : ℝ := 1 + T * D / (1 - Real.sqrt 2 * ρ) with hc
  have hc1 : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
  -- one side
  have side : ∀ M : ℝ≥0, 1 ≤ (M : ℝ) → ∃ k : ℕ, k + T * (‖markovOp₀ ℝ w hΦ ^ k‖
      * Real.sqrt (M - 1)) / (1 - Real.sqrt 2 * ρ)
      ≤ 2 + (Real.log c + Real.log M / 2) / (1 - r) := fun M hM => by
    have hM0 : (0 : ℝ) < M := by linarith
    have hs : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM
    obtain ⟨k, hk⟩ := exists_nat_add_pow_mul_le hr0.le hr1 (A := c * Real.sqrt M) (by positivity)
    refine ⟨k, le_trans ?_ (hk.trans (le_of_eq ?_))⟩
    · have h1 : T * (‖markovOp₀ ℝ w hΦ ^ k‖ * Real.sqrt (M - 1)) / (1 - Real.sqrt 2 * ρ)
          ≤ T * (D * r ^ k * Real.sqrt M) / (1 - Real.sqrt 2 * ρ) := by
        gcongr
        · exact hpow k
        · linarith
      have h2 : T * (D * r ^ k * Real.sqrt M) / (1 - Real.sqrt 2 * ρ)
          = r ^ k * (T * D / (1 - Real.sqrt 2 * ρ) * Real.sqrt M) := by ring
      have h3 : r ^ k * (T * D / (1 - Real.sqrt 2 * ρ) * Real.sqrt M)
          ≤ r ^ k * (c * Real.sqrt M) := by
        gcongr
        rw [hc]; linarith
      linarith
    · rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt hM0.le,
        max_eq_right (div_nonneg (add_nonneg hlc (div_nonneg (Real.log_nonneg hM) (by norm_num)))
          hg.le)]
  refine ⟨6 + 2 * Real.log c / (1 - r), 1 / (2 * (1 - r)), by positivity, by positivity, ?_⟩
  intro Finit Fterm _ _ M₀ M₁ h₀ h₁
  have hone : ∀ {m : Measure X} [IsProbabilityMeasure m] {M : ℝ≥0}, m ≤ (M : ℝ≥0∞) • lam →
      (1 : ℝ) ≤ M := fun {m _ M} h => by
    have h := Measure.le_iff'.1 h Set.univ
    rw [Measure.smul_apply, measure_univ, measure_univ, smul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hM₀ := hone h₀
  have hM₁ := hone h₁
  obtain ⟨k, hk⟩ := side M₀ hM₀
  obtain ⟨l, hl⟩ := side M₁ hM₁
  obtain ⟨F, hF, -, a1, a2, a3, a4⟩ := twoHeadFamily_exact_of_bounded hΦ hw0 hw1 hT hρ h₀ h₁ k l
    one_pos
  refine ⟨F, hF, a1, a2, a3, a4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [Real.log_mul (by linarith) (by linarith)]
  rw [mul_add, add_div]
  have e : 6 + 2 * Real.log c / (1 - r) + 1 / (2 * (1 - r)) * (Real.log M₀ + Real.log M₁)
      = 2 + (2 + (Real.log c + Real.log M₀ / 2) / (1 - r))
        + (2 + (Real.log c + Real.log M₁ / 2) / (1 - r)) := by
    field_simp
    ring
  rw [e]
  linarith

end Exact

/-! ## (7) The first round alone: an error `ε`, with no gap needed -/

section Eps

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {lam : Measure X} {w : Fin p → ℝ}
  {Φ : Fin p → X ≃ᵐ X}

/-- **The defect of an edge flow is `∫ |div J − (f_init − f_term)| dλ`** at most: `λ` finite,
`λ`-preserving invertible moves, probabilities `F_init, F_term ≪ λ`, any edge flow `J` of mass
`≤ B`. -/
theorem isQuantSampler_edgeFlow [IsFiniteMeasure lam] {J : Fin p → X → ℝ}
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hJ : IsEdgeFlow lam J) {Finit Fterm : Measure X} [IsProbabilityMeasure Finit]
    [IsProbabilityMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam) {ε : ℝ≥0∞} {B : ℝ}
    (hε : ∫⁻ x, ENNReal.ofReal |edgeDiv Φ J x - densityDiff lam Finit Fterm x| ∂lam ≤ ε)
    (hB : ∫ x, ∑ i, J i x ∂lam ≤ B) :
    IsQuantSampler (edgeFlow Φ hw0 hw1 hJ) lam Finit Fterm ε (ENNReal.ofReal B) := by
  set F := edgeFlow Φ hw0 hw1 hJ with hF
  have hπ : IsEGFPolicy F.policy (fun i => ⇑(Φ i)) (edgeWeights w J) :=
    isEGFPolicy_edgeFlow hw0 hw1 hJ
  have hout : F.outflow = lam.withDensity fun x => ENNReal.ofReal (∑ i, J i x) := rfl
  refine isQuantSampler_of_errors_le F (withDensity_absolutelyContinuous _ _)
    ((edgeFlow_outflow_univ hw0 hw1 hJ).le.trans (ENNReal.ofReal_le_ofReal hB)) ?_
  set G : X → ℝ := fun x => ∑ i, J i ((Φ i).symm x) with hG
  have hGm : Measurable G := Finset.measurable_sum _ fun i _ =>
    (hJ.measurable i).comp (Φ i).symm.measurable
  have hG0 : ∀ x, 0 ≤ G x := fun x => Finset.sum_nonneg fun i _ => hJ.nonneg i _
  have hin : inflow F.policy F.outflow = lam.withDensity fun x => ENNReal.ofReal (G x) := by
    rw [inflow_eq_withDensity_measurePreserving lam F Φ hΦ hπ hJ.measurable_sum.ennreal_ofReal hout]
    congr 1
    funext x
    rw [hG, ENNReal.ofReal_sum_of_nonneg fun i _ => hJ.nonneg i _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_mul (hπ.weight_nonneg i _), hJ.edgeWeights_mul_sum]
  have hI := Measure.measurable_rnDeriv Finit lam
  have hT := Measure.measurable_rnDeriv Fterm lam
  have e1 : Finit + inflow F.policy F.outflow
      = lam.withDensity (Finit.rnDeriv lam + fun x => ENNReal.ofReal (G x)) := by
    rw [withDensity_add_left hI, Measure.withDensity_rnDeriv_eq _ _ hinit, hin]
  have e2 : Fterm + F.outflow
      = lam.withDensity (Fterm.rnDeriv lam + fun x => ENNReal.ofReal (∑ i, J i x)) := by
    rw [withDensity_add_left hT, Measure.withDensity_rnDeriv_eq _ _ hterm, hout]
  rw [errors_eq_tvMass, e1, e2]
  refine (tvMass_withDensity_le lam (hI.add hGm.ennreal_ofReal)
    (hT.add hJ.measurable_sum.ennreal_ofReal)).trans ((lintegral_congr_ae ?_).trans_le hε)
  filter_upwards [Measure.rnDeriv_lt_top Finit lam, Measure.rnDeriv_lt_top Fterm lam] with x h1 h2
  have h3 := hJ.sum_nonneg x
  have a0 : 0 ≤ (Finit.rnDeriv lam x).toReal + G x := add_nonneg ENNReal.toReal_nonneg (hG0 x)
  have b0 : 0 ≤ (Fterm.rnDeriv lam x).toReal + ∑ i, J i x := add_nonneg ENNReal.toReal_nonneg h3
  have a1 : Finit.rnDeriv lam x + ENNReal.ofReal (G x)
      = ENNReal.ofReal ((Finit.rnDeriv lam x).toReal + G x) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (hG0 x), ENNReal.ofReal_toReal h1.ne]
  have b1 : Fterm.rnDeriv lam x + ENNReal.ofReal (∑ i, J i x)
      = ENNReal.ofReal ((Fterm.rnDeriv lam x).toReal + ∑ i, J i x) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg h3, ENNReal.ofReal_toReal h2.ne]
  have e3 : edgeDiv Φ J x - densityDiff lam Finit Fterm x
      = ((Fterm.rnDeriv lam x).toReal + ∑ i, J i x) - ((Finit.rnDeriv lam x).toReal + G x) := by
    simp only [edgeDiv, densityDiff, hG]; ring
  rw [a1, b1, e3, ← ENNReal.ofReal_sub _ b0, ← ENNReal.ofReal_sub _ a0]
  rcases le_total ((Fterm.rnDeriv lam x).toReal + ∑ i, J i x) ((Finit.rnDeriv lam x).toReal + G x)
    with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonpos (sub_nonpos.2 h),
      neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_of_nonneg (sub_nonneg.2 h)]

/-- **(7) The `ε` form, by the first round alone and without (H).** `λ` a probability, `Φᵢ`
invertible `λ`-preserving moves, constants `wᵢ ≥ 0` of sum `1`, probabilities `F_init ≤ M₀λ`,
`F_term ≤ M₁λ`, any `k, l`: some two-head flow of outflow mass `≤ k + l` has total defect
`≤ ε = ‖Pᵏ‖√(M₀ − 1) + ‖Pˡ‖√(M₁ − 1)`; `IsQuantSampler`: `TV(s_τ, F_term) ≤ ε`,
`𝔼τ ≤ 1 + k + l + ε/2`. Not exact; `ε` is small only if the powers of `P` are. -/
theorem isQuantSampler_twoHead [IsProbabilityMeasure lam]
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {Finit Fterm : Measure X} [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm]
    {M₀ M₁ : ℝ≥0}
    (h₀ : Finit ≤ (M₀ : ℝ≥0∞) • lam) (h₁ : Fterm ≤ (M₁ : ℝ≥0∞) • lam) (k l : ℕ) :
    ∃ (U V : X → ℝ) (h : IsTwoHead lam U V),
      IsQuantSampler (twoHeadFlow hΦ hw0 hw1 h) lam Finit Fterm
        (ENNReal.ofReal (‖markovOp₀ ℝ w hΦ ^ k‖ * Real.sqrt (M₀ - 1)
          + ‖markovOp₀ ℝ w hΦ ^ l‖ * Real.sqrt (M₁ - 1))) (ENNReal.ofReal (k + l)) := by
  obtain ⟨φ₀, p1, p2, p3⟩ := exists_centredDensity h₀
  obtain ⟨φ₁, q1, q2, q3⟩ := exists_centredDensity h₁
  obtain ⟨U, V, a1, a2, a3, a4⟩ := exists_first_round hΦ hw0 hw1 p2 q2 k l
  set ψ := (markovOp₀ ℝ w (measurePreserving_symm hΦ) ^ k) φ₀ - (markovOp₀ ℝ w hΦ ^ l) φ₁ with hψ
  obtain ⟨u, v, h, b1, b2, b3⟩ := exists_isTwoHead_of_L2 hΦ hw1 a1 a2 a3
  have hψn : ‖ψ‖ ≤ ‖markovOp₀ ℝ w hΦ ^ k‖ * Real.sqrt (M₀ - 1)
      + ‖markovOp₀ ℝ w hΦ ^ l‖ * Real.sqrt (M₁ - 1) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [← norm_markovOp₀_symm_pow]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  refine ⟨u, v, h, isQuantSampler_edgeFlow hΦ hw0 hw1 _
    (Measure.absolutelyContinuous_of_le_smul h₀) (Measure.absolutelyContinuous_of_le_smul h₁) ?_ ?_⟩
  · calc _ = eLpNorm (ψ : X → ℝ) 1 lam := by
          rw [eLpNorm_one_eq_lintegral_enorm]
          refine lintegral_congr_ae ?_
          filter_upwards [b1, p1, q1,
            Lp.coeFn_sub ((φ₀ - φ₁ : L2Zero ℝ lam) : Lp ℝ 2 lam) (ψ : Lp ℝ 2 lam),
            Lp.coeFn_sub (φ₀ : Lp ℝ 2 lam) (φ₁ : Lp ℝ 2 lam)] with x c1 c2 c3 c4 c5
          rw [c1, Submodule.coe_sub, c4, Pi.sub_apply, Submodule.coe_sub, c5, Pi.sub_apply, c2, c3,
            Real.enorm_eq_ofReal_abs, densityDiff, ← abs_neg]
          congr 2
          ring
      _ ≤ eLpNorm (ψ : X → ℝ) 2 lam :=
          eLpNorm_le_eLpNorm_of_exponent_le one_le_two (Lp.aestronglyMeasurable _)
      _ = ENNReal.ofReal ‖ψ‖ := by
          rw [Submodule.coe_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hψn
  · simp only [sum_twoHeadEdge hw1]
    rw [integral_add (h.memLp_left.integrable one_le_two)
      ((memLp_headAvg hΦ h.memLp_right).integrable one_le_two),
      integral_headAvg hΦ hw1 (h.memLp_right.integrable one_le_two), b2, b3, a4]

end Eps

/-! ## (6) Instances -/

/-- `‖A‖ ≤ r` gives `‖Aⁿ‖ ≤ rⁿ`. -/
theorem NormGap.powContraction_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {r : ℝ} (h : NormGap A r) (n : ℕ) : PowContraction A n (r ^ n) :=
  (norm_opPow_le A n).trans (pow_le_pow_left₀ (norm_nonneg A) h n)

section Gap

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {lam : Measure X}
  {w : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)

/-- (4) in the two-head family under a norm gap `‖P‖ ≤ r` on `L²₀(λ)`: any `k, l`, any `T` with
`√2 rᵀ < 1`, any `η > 0`. -/
theorem twoHeadFamily_exact_of_normGap [IsProbabilityMeasure lam] (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {r : ℝ} (hr : NormGap (markovOp₀ ℝ w hΦ) r) {T : ℕ}
    (hT : Real.sqrt 2 * r ^ T < 1) {Finit Fterm : Measure X} [IsProbabilityMeasure Finit]
    [IsProbabilityMeasure Fterm] {M₀ M₁ : ℝ≥0} (h₀ : Finit ≤ (M₀ : ℝ≥0∞) • lam)
    (h₁ : Fterm ≤ (M₁ : ℝ≥0∞) • lam) (k l : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ F ∈ twoHeadFamily lam w Φ, ENNReal.ofReal η • lam ≤ F.outflow ∧
      F.IsFlowMatching Finit Fterm ∧ F.pathLaw Finit Fterm {ω | stopTime ω = ⊤} = 0 ∧
      (F.pathLaw Finit Fterm).map sampledState = Fterm ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm) ≤ ENNReal.ofReal
        (1 + (k + l + T * (r ^ k * Real.sqrt (M₀ - 1) + r ^ l * Real.sqrt (M₁ - 1))
          / (1 - Real.sqrt 2 * r ^ T) + η)) := by
  have hr0 : 0 ≤ r := (norm_nonneg (markovOp₀ ℝ w hΦ)).trans hr
  have hpow : ∀ n, ‖markovOp₀ ℝ w hΦ ^ n‖ ≤ r ^ n := hr.powContraction_pow
  obtain ⟨F, hF, a1, a2, a3, a4, a5⟩ := twoHeadFamily_exact_of_bounded hΦ hw0 hw1 (hpow T) hT h₀ h₁
    k l hη
  refine ⟨F, hF, a1, a2, a3, a4, a5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h2 : 0 < 1 - Real.sqrt 2 * r ^ T := by linarith
  gcongr
  · exact hpow k
  · exact hpow l

/-- A power contraction on `L²₀(λ)` is one on `L²₀(cλ)`, `0 < c < ∞`. -/
theorem hasPowContraction_smul [IsFiniteMeasure lam] {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞)
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ = c • lam)
    (he : ∀ i, MeasurePreserving (Φ i) μ μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (h : HasPowContraction (markovOp₀ ℝ w hΦ)) : HasPowContraction (markovOp₀ ℝ w he) := by
  obtain ⟨m, C, hm, hC1, hC⟩ := h
  lift c to ℝ≥0 using hc
  have e : μ = c • lam := hμ
  subst e
  refine ⟨m, C, hm, hC1, ?_⟩
  haveI := isMarkovKernel_egfKernelConst hΦ hw0 hw1
  have hT : PowContraction (transferOp₀ (egfKernelConst w hΦ) lam (bind_egfKernelConst hΦ hw0 hw1))
      m C := by
    rw [PowContraction, transferOp₀_egfKernelConst hΦ hw0 hw1, norm_adjoint_pow]
    exact hC
  have h1 := powContraction_transferOp₀_smul (egfKernelConst w hΦ)
    (bind_egfKernelConst hΦ hw0 hw1) (fun h => hc0 (by rw [h]; rfl))
    (bind_egfKernelConst he hw0 hw1) hT
  have h2 := transferOp₀_egfKernelConst he hw0 hw1
  rw [PowContraction, ← norm_adjoint_pow, ← h2]
  exact h1

end Gap

section Torus

variable {d p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ}

/-- The two-head family of affine toral moves at the translations `b`, uniform constants `1/p`. -/
abbrev torusTwoHeads (hA : ∀ i, IsUnit (A i).det) (b : Fin p → UnitAddTorus (Fin d)) :
    Set (GenerativeFlow (UnitAddTorus (Fin d))) :=
  twoHeadFamily volume (fun _ : Fin p => 1 / (p : ℝ)) (torusMoves hA b)

/-- **`𝕋^d`, any translations, no inverses**: affine moves `x ↦ Aᵢx + bᵢ`, `det Aᵢ = ±1`, some power
of the uniform operator `P_b` a strict contraction of `L²₀`. The two-head family is universal as
printed; it lies in the affine toroidal family of the softmax model at `b`, which is universal as
printed too. -/
theorem torus_twoHead [NeZero p] (hA : ∀ i, IsUnit (A i).det) (b : Fin p → UnitAddTorus (Fin d))
    (hgap : HasPowContraction (markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ))
      (measurePreserving_torusAffineMEquiv hA b))) :
    IsUniversalFamily volume (torusTwoHeads hA b) ∧
      torusTwoHeads hA b ⊆ affineToroidalFamily A (softmaxToroidalModel b) ∧
      IsUniversalFamily volume (affineToroidalFamily A (softmaxToroidalModel b)) := by
  have hs : torusTwoHeads hA b ⊆ affineToroidalFamily A (softmaxToroidalModel b) := by
    rw [← softmaxL2Family_torusMoves hA b]
    exact twoHeadFamily_subset_softmaxL2Family (measurePreserving_torusAffineMEquiv hA b)
      (fun _ => one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))))
      burgerTorus_sum_uniformWeight
  have hU := (isUniversalFamily_twoHeadFamily (measurePreserving_torusAffineMEquiv hA b)
    burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight hgap).1
  exact ⟨hU, hs, hU.mono hs⟩

end Torus

section Minimal

/-- **(6a) `𝕋²`, the minimal four moves at EVERY translation** `b : Fin 4 → 𝕋²`, four independent
ones allowed. Uniform weights: `ε`-universal and **not** universal as printed. Two heads: universal
**as printed**; the family lies in the softmax toroidal family at `b`, universal as printed too, and
all flows of the latter are EGFs (`IsEGFErgodic`). No cited theorem is assumed. -/
theorem minimalMoves_twoHead (b : Fin 4 → UnitAddTorus (Fin 2)) :
    (IsUniversalFamilyEps volume
        (affineToroidalFamily minimalMoves (l2ToroidalModel (by norm_num) b)) ∧
      ¬ IsUniversalFamily volume
        (affineToroidalFamily minimalMoves (l2ToroidalModel (by norm_num) b))) ∧
    IsUniversalFamily volume (torusTwoHeads isUnit_det_minimalMoves b) ∧
    torusTwoHeads isUnit_det_minimalMoves b
      ⊆ affineToroidalFamily minimalMoves (softmaxToroidalModel b) ∧
    IsUniversalFamily volume (affineToroidalFamily minimalMoves (softmaxToroidalModel b)) ∧
    ∀ F ∈ affineToroidalFamily minimalMoves (softmaxToroidalModel b),
      ∃ α, IsEGFErgodic volume F
        (fun i => torusAffineME (minimalMoves i) (b i) (isUnit_det_minimalMoves i)) α := by
  obtain ⟨h1, -, h3, -, h5⟩ := minimalMoves_eps_universal_not_exact b
  obtain ⟨a1, a2, a3⟩ := torus_twoHead isUnit_det_minimalMoves b
    ⟨1, 92593 / 94400, one_pos, by norm_num, (minimalMoves_normGap_real b).powContraction_one⟩
  refine ⟨⟨h1, h5⟩, a1, a2, a3, ?_⟩
  rintro F ⟨θ, rfl⟩
  obtain ⟨G, hG⟩ := affineToroidalFamily_nonempty minimalMoves (l2ToroidalModel (by norm_num) b)
  exact ⟨_, isEGFPolicy_flow (softmaxToroidalModel b) minimalMoves θ,
    fun i => nonsingular_torusAffineME _ _ _, (h3 G hG).2.ergodic⟩

/-- Some translations of the minimal four moves are not paired, so `EGF/Quant/ExactSteering.lean`
does not cover them: `b₁ = (1/2, 1/2)`, the others `0`. -/
theorem exists_not_isPairedTranslation :
    ∃ b : Fin 4 → UnitAddTorus (Fin 2), ¬ IsPairedTranslation minimalMoves burgerPairing b := by
  set c : UnitAddTorus (Fin 2) := fun _ => ((1 / 2 : ℝ) : UnitAddCircle) with hc
  refine ⟨Pi.single 1 c, fun h => ?_⟩
  have h0 := h 0
  have e0 : burgerPairing 0 = 1 := rfl
  rw [e0, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), map_zero, neg_zero] at h0
  have h1 := congrFun h0 0
  rw [hc, Pi.zero_apply, AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h3 := Int.cast_injective h2
  omega

/-- The real arithmetic of `minimalMoves_twoHead_numbers`, `c = 92593/94400`, `T = 56`. -/
theorem twoHead_counts {s : ℝ} (hs : s ≤ 1.41422) :
    s * (92593 / 94400) ^ 56 < 1 ∧
    56 * (3 * (92593 / 94400) ^ 95) / (1 - s * (92593 / 94400) ^ 56) ≤ 51.43 ∧
    56 * (31.607 * (92593 / 94400) ^ 217) / (1 - s * (92593 / 94400) ^ 56) ≤ 51.27 := by
  have h1 : (92593 / 94400 : ℝ) ^ 56 ≤ 0.338802 := by norm_num
  have h2 : (92593 / 94400 : ℝ) ^ 95 ≤ 0.15944 := by norm_num
  have h3 : (92593 / 94400 : ℝ) ^ 217 ≤ 0.015085 := by norm_num
  have h4 : s * (92593 / 94400 : ℝ) ^ 56 ≤ 1.41422 * 0.338802 :=
    mul_le_mul hs h1 (by positivity) (by norm_num)
  have h5 : 0 < 1 - s * (92593 / 94400 : ℝ) ^ 56 := by linarith
  refine ⟨by linarith, ?_, ?_⟩ <;> rw [div_le_iff₀ h5] <;> linarith

/-- The same for `minimalMoves_twoHead_log`. -/
theorem twoHead_log_counts {s : ℝ} (hs : s ≤ 1.41422) : s * (92593 / 94400) ^ 56 < 1 ∧
    56 / (1 - s * (92593 / 94400) ^ 56) ≤ 2.06 * (94400 / 1807) := by
  have h1 : (92593 / 94400 : ℝ) ^ 56 ≤ 0.338802 := by norm_num
  have h4 : s * (92593 / 94400 : ℝ) ^ 56 ≤ 1.41422 * 0.338802 :=
    mul_le_mul hs h1 (by positivity) (by norm_num)
  have h5 : 0 < 1 - s * (92593 / 94400 : ℝ) ^ 56 := by linarith
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ h5]
  linarith

/-- **(6a) In numbers**, minimal four moves, **every** translation, with no error: some flow of the
two-head family is exactly flow matching from `F_init` to `F_term`, samples `F_term` exactly, and
* from `F_init = λ`: `𝔼τ ≤ 147.5` for `F_term ≤ 10λ`, `≤ 269.3` for `F_term ≤ 1000λ`;
* `𝔼τ ≤ 293.9` for `F_init, F_term ≤ 10λ`, `≤ 537.6` for `F_init, F_term ≤ 1000λ`. -/
theorem minimalMoves_twoHead_numbers (b : Fin 4 → UnitAddTorus (Fin 2))
    {μ ν : Measure (UnitAddTorus (Fin 2))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    let Good : Measure (UnitAddTorus (Fin 2)) → ℝ → Prop := fun κ B =>
      ∃ F ∈ torusTwoHeads isUnit_det_minimalMoves b, F.IsFlowMatching κ ν ∧
        (F.pathLaw κ ν).map sampledState = ν ∧
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw κ ν) ≤ ENNReal.ofReal B
    (ν ≤ ((10 : ℝ≥0) : ℝ≥0∞) • volume → Good volume 147.5) ∧
    (ν ≤ ((1000 : ℝ≥0) : ℝ≥0∞) • volume → Good volume 269.3) ∧
    (μ ≤ ((10 : ℝ≥0) : ℝ≥0∞) • volume → ν ≤ ((10 : ℝ≥0) : ℝ≥0∞) • volume → Good μ 293.9) ∧
    (μ ≤ ((1000 : ℝ≥0) : ℝ≥0∞) • volume → ν ≤ ((1000 : ℝ≥0) : ℝ≥0∞) • volume →
      Good μ 537.6) := by
  intro Good
  have hs : Real.sqrt 2 ≤ 1.41422 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  obtain ⟨c0, c1, c2⟩ := twoHead_counts hs
  have hq : 0 < 1 - Real.sqrt 2 * (92593 / 94400) ^ 56 := by linarith
  have h1 : Real.sqrt (((10 : ℝ≥0) : ℝ) - 1) ≤ 3 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 : Real.sqrt (((1000 : ℝ≥0) : ℝ) - 1) ≤ 31.607 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h0 : (volume : Measure (UnitAddTorus (Fin 2))) ≤ ((1 : ℝ≥0) : ℝ≥0∞) • volume := by simp
  have d1 : (56 : ℝ) * ((92593 / 94400) ^ 95 * Real.sqrt (((10 : ℝ≥0) : ℝ) - 1))
      / (1 - Real.sqrt 2 * (92593 / 94400) ^ 56) ≤ 51.43 := by
    refine le_trans ?_ c1
    rw [mul_comm ((92593 / 94400 : ℝ) ^ 95)]
    gcongr
  have d2 : (56 : ℝ) * ((92593 / 94400) ^ 217 * Real.sqrt (((1000 : ℝ≥0) : ℝ) - 1))
      / (1 - Real.sqrt 2 * (92593 / 94400) ^ 56) ≤ 51.27 := by
    refine le_trans ?_ c2
    rw [mul_comm ((92593 / 94400 : ℝ) ^ 217)]
    gcongr
  have key : ∀ (κ : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure κ] (M₀ M₁ : ℝ≥0)
      (k l : ℕ) (B : ℝ), κ ≤ (M₀ : ℝ≥0∞) • volume → ν ≤ (M₁ : ℝ≥0∞) • volume →
      1 + ((k : ℝ) + l + (56 : ℕ) * ((92593 / 94400) ^ k * Real.sqrt (M₀ - 1)
        + (92593 / 94400) ^ l * Real.sqrt (M₁ - 1)) / (1 - Real.sqrt 2 * (92593 / 94400) ^ 56)
        + 1 / 100) ≤ B → Good κ B := by
    intro κ _ M₀ M₁ k l B hκ hν hB
    obtain ⟨F, hF, -, a2, -, a4, a5⟩ := twoHeadFamily_exact_of_normGap
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)
      burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight (minimalMoves_normGap_real b)
      c0 hκ hν k l (η := 1 / 100) (by norm_num)
    exact ⟨F, hF, a2, a4, a5.trans (ENNReal.ofReal_le_ofReal hB)⟩
  refine ⟨fun hν => key volume 1 10 0 95 _ h0 hν ?_, fun hν => key volume 1 1000 0 217 _ h0 hν ?_,
    fun hμ hν => key μ 10 10 95 95 _ hμ hν ?_, fun hμ hν => key μ 1000 1000 217 217 _ hμ hν ?_⟩
  · rw [NNReal.coe_one, sub_self, Real.sqrt_zero, mul_zero, zero_add]
    push_cast at d1 ⊢
    linarith
  · rw [NNReal.coe_one, sub_self, Real.sqrt_zero, mul_zero, zero_add]
    push_cast at d2 ⊢
    linarith
  · rw [mul_add, add_div]
    push_cast at d1 ⊢
    linarith
  · rw [mul_add, add_div]
    push_cast at d2 ⊢
    linarith

/-- `k + (1 − g)ᵏ A ≤ 1 + 1/g + max(0, log(gA)/g)` for some `k`. -/
theorem exists_nat_add_one_sub_pow_le {g A : ℝ} (hg : 0 < g) (hg1 : 0 ≤ 1 - g) (hA : 0 ≤ A) :
    ∃ k : ℕ, k + (1 - g) ^ k * A ≤ 1 + 1 / g + max 0 (1 / g * Real.log (A * g)) := by
  set m := max 0 (1 / g * Real.log (A * g)) with hm
  have h1 : (⌈m⌉₊ : ℝ) ≤ m + 1 := (Nat.ceil_lt_add_one (le_max_left _ _)).le
  have h2 := mul_one_sub_pow_le (n := ⌈m⌉₊) hA hg hg1 (one_div_pos.2 hg)
    (by rw [div_div_eq_mul_div, div_one]; exact (le_max_right _ _).trans (Nat.le_ceil m))
  refine ⟨⌈m⌉₊, ?_⟩
  rw [mul_comm] at h2
  linarith

/-- **(6a) The logarithmic length on `𝕋²`, explicit**, minimal four moves, **every** translation,
no error, any probabilities `μ ≤ M₀λ`, `ν ≤ M₁λ`: with
`L(M) = max(0, (94400/1807) log(2.06 √(M − 1)))`, some flow of the two-head family is exactly flow
matching from `λ` to `ν` with `𝔼τ ≤ 54.3 + L(M₁)`, and one from `μ` to `ν` with
`𝔼τ ≤ 107.5 + L(M₀) + L(M₁)`; both sample `ν` exactly. The constants do not depend on `b`. -/
theorem minimalMoves_twoHead_log (b : Fin 4 → UnitAddTorus (Fin 2))
    {μ ν : Measure (UnitAddTorus (Fin 2))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {M₀ M₁ : ℝ≥0} (hμ : μ ≤ (M₀ : ℝ≥0∞) • volume) (hν : ν ≤ (M₁ : ℝ≥0∞) • volume) :
    let L : ℝ≥0 → ℝ := fun M => max 0 (94400 / 1807 * Real.log (2.06 * Real.sqrt (M - 1)))
    let Good : Measure (UnitAddTorus (Fin 2)) → ℝ → Prop := fun κ B =>
      ∃ F ∈ torusTwoHeads isUnit_det_minimalMoves b, F.IsFlowMatching κ ν ∧
        (F.pathLaw κ ν).map sampledState = ν ∧
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw κ ν) ≤ ENNReal.ofReal B
    Good volume (54.3 + L M₁) ∧ Good μ (107.5 + L M₀ + L M₁) := by
  intro L Good
  have hs : Real.sqrt 2 ≤ 1.41422 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  obtain ⟨c0, c1⟩ := twoHead_log_counts hs
  have hq : 0 < 1 - Real.sqrt 2 * (92593 / 94400) ^ 56 := by linarith
  have h0 : (volume : Measure (UnitAddTorus (Fin 2))) ≤ ((1 : ℝ≥0) : ℝ≥0∞) • volume := by simp
  have side : ∀ M : ℝ≥0, ∃ k : ℕ, (k : ℝ) + (56 : ℕ) * ((92593 / 94400) ^ k * Real.sqrt (M - 1))
      / (1 - Real.sqrt 2 * (92593 / 94400) ^ 56) ≤ 53.2414 + L M := fun M => by
    obtain ⟨k, hk⟩ := exists_nat_add_one_sub_pow_le (g := 1807 / 94400)
      (A := 2.06 * (94400 / 1807) * Real.sqrt (M - 1)) (by norm_num) (by norm_num) (by positivity)
    refine ⟨k, ?_⟩
    rw [show (1 - 1807 / 94400 : ℝ) = 92593 / 94400 by norm_num,
      show 2.06 * (94400 / 1807) * Real.sqrt ((M : ℝ) - 1) * (1807 / 94400)
        = 2.06 * Real.sqrt (M - 1) by ring,
      show (1 / (1807 / 94400) : ℝ) = 94400 / 1807 by norm_num] at hk
    have e : ((56 : ℕ) : ℝ) * ((92593 / 94400) ^ k * Real.sqrt (M - 1))
        / (1 - Real.sqrt 2 * (92593 / 94400) ^ 56)
        = (92593 / 94400) ^ k * (56 / (1 - Real.sqrt 2 * (92593 / 94400) ^ 56)
          * Real.sqrt (M - 1)) := by
      push_cast; ring
    have h1 : ((92593 / 94400 : ℝ)) ^ k * (56 / (1 - Real.sqrt 2 * (92593 / 94400) ^ 56)
        * Real.sqrt (M - 1)) ≤ (92593 / 94400) ^ k * (2.06 * (94400 / 1807) * Real.sqrt (M - 1)) :=
      by gcongr
    have h2 : (1 + 94400 / 1807 : ℝ) ≤ 53.2414 := by norm_num
    rw [e]
    simp only [L]
    linarith
  have key : ∀ (κ : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure κ] (M : ℝ≥0)
      (k l : ℕ) (B : ℝ), κ ≤ (M : ℝ≥0∞) • volume →
      1 + ((k : ℝ) + l + (56 : ℕ) * ((92593 / 94400) ^ k * Real.sqrt (M - 1)
        + (92593 / 94400) ^ l * Real.sqrt (M₁ - 1)) / (1 - Real.sqrt 2 * (92593 / 94400) ^ 56)
        + 1 / 100) ≤ B → Good κ B := by
    intro κ _ M k l B hκ hB
    obtain ⟨F, hF, -, a2, -, a4, a5⟩ := twoHeadFamily_exact_of_normGap
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)
      burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight (minimalMoves_normGap_real b)
      c0 hκ hν k l (η := 1 / 100) (by norm_num)
    exact ⟨F, hF, a2, a4, a5.trans (ENNReal.ofReal_le_ofReal hB)⟩
  obtain ⟨k, hk⟩ := side M₀
  obtain ⟨l, hl⟩ := side M₁
  constructor
  · refine key volume 1 0 l _ h0 ?_
    rw [NNReal.coe_one, sub_self, Real.sqrt_zero, mul_zero, zero_add, Nat.cast_zero, zero_add]
    linarith
  · refine key μ M₀ k l _ hμ ?_
    rw [mul_add, add_div]
    linarith

/-- **A concrete instance of every hypothesis of `exact_twoHead_of_bounded`** (and of
`exact_twoHead`): `𝕋²`, the minimal four moves at any translation `b`, e.g. an unpaired one,
weights `1/4`, `T = 56`, `ρ = (92593/94400)⁵⁶`; `F_init` the uniform law of the centred square of
area `1/10`, `F_term` that of the band of area `1/10`, `M₀ = M₁ = 10`. -/
theorem twoHead_instance (b : Fin 4 → UnitAddTorus (Fin 2)) :
    (∀ i, MeasurePreserving (torusMoves isUnit_det_minimalMoves b i) volume volume) ∧
    (∀ i : Fin 4, (0 : ℝ) ≤ (fun _ => 1 / ((4 : ℕ) : ℝ)) i) ∧
    ∑ i : Fin 4, (fun _ => 1 / ((4 : ℕ) : ℝ)) i = 1 ∧
    PowContraction (markovOp₀ ℝ (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ))
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)) 56
      ((92593 / 94400) ^ 56) ∧
    Real.sqrt 2 * (92593 / 94400) ^ 56 < 1 ∧
    IsProbabilityMeasure (squareTarget 10) ∧ IsProbabilityMeasure (torusTarget 2 10) ∧
    squareTarget 10 ≤ ((10 : ℝ≥0) : ℝ≥0∞) • volume ∧
    torusTarget 2 10 ≤ ((10 : ℝ≥0) : ℝ≥0∞) • volume ∧
    squareTarget 10 ≪ volume ∧ torusTarget 2 10 ≪ volume ∧
    squareTarget 10 Set.univ = torusTarget 2 10 Set.univ ∧
    MemLp (densityDiff volume (squareTarget 10) (torusTarget 2 10)) 2 volume := by
  have hM : (1 : ℝ≥0) ≤ 10 := by norm_num
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := 2) hM
  obtain ⟨hP', hle', -⟩ := squareTarget_spec hM
  have hs : Real.sqrt 2 ≤ 1.41422 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨measurePreserving_torusAffineMEquiv _ b, burgerTorus_uniformWeight_nonneg,
    burgerTorus_sum_uniformWeight,
    (minimalMoves_normGap_real b).powContraction_pow 56,
    (twoHead_counts hs).1, hP', hP, hle', hle,
    Measure.absolutelyContinuous_of_le_smul hle', Measure.absolutelyContinuous_of_le_smul hle,
    by rw [measure_univ, measure_univ], memLp_densityDiff_of_le hle' hle⟩

end Minimal

section TwoMoves

/-- `{S, T}` with weights `1/2`, every translation: `‖P_b²‖ ≤ √(1 − 51/38048)` on the real
`L²₀(𝕋²)` (`ablST2_paper`, on the complex one). -/
theorem twoMoves_powContraction_real (b : Fin 2 → UnitAddTorus (Fin 2)) :
    PowContraction (markovOp₀ ℝ (fun _ : Fin 2 => 1 / ((2 : ℕ) : ℝ))
      (measurePreserving_torusAffineMEquiv isUnit_det_twoMoves b)) 2
      (Real.sqrt (1 - 51 / 38048)) := by
  have key : ∀ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (hA : ∀ i, IsUnit (A i).det), A = twoMoves →
      PowContraction (markovOp₀ ℝ (fun _ : Fin 2 => 1 / ((2 : ℕ) : ℝ))
        (measurePreserving_torusAffineMEquiv hA b)) 2 (Real.sqrt (1 - 51 / 38048)) →
      PowContraction (markovOp₀ ℝ (fun _ : Fin 2 => 1 / ((2 : ℕ) : ℝ))
        (measurePreserving_torusAffineMEquiv isUnit_det_twoMoves b)) 2
        (Real.sqrt (1 - 51 / 38048)) := by
    rintro A hA rfl h
    exact h
  refine key ablST2.A (TorusFamily.isUnit_det ablST2_valid) ablST2_A ?_
  have h := (ablST2_paper b).1
  have hw : (fun i => (ablST2.w i : ℝ)) = fun _ : Fin 2 => 1 / ((2 : ℕ) : ℝ) := by
    funext i; norm_num [ablST2]
  unfold TorusFamily.op at h
  rw [hw] at h
  rw [PowContraction, ← norm_markovOp₀_pow_complex]
  exact h

/-- **(6b) The two moves `{S, T}` of `𝕋²` alone, no inverses, at every translation**: `‖P_b‖ = 1`,
no norm gap; yet the two-head family is universal **as printed**, so is the softmax toroidal family
at `b`, whose flows are all EGFs. No cited theorem is assumed. -/
theorem twoMoves_twoHead (b : Fin 2 → UnitAddTorus (Fin 2)) :
    ‖markovOp₀ ℝ (fun _ : Fin 2 => 1 / ((2 : ℕ) : ℝ))
      (measurePreserving_torusAffineMEquiv isUnit_det_twoMoves b)‖ = 1 ∧
    IsUniversalFamily volume (torusTwoHeads isUnit_det_twoMoves b) ∧
    torusTwoHeads isUnit_det_twoMoves b
      ⊆ affineToroidalFamily twoMoves (softmaxToroidalModel b) ∧
    IsUniversalFamily volume (affineToroidalFamily twoMoves (softmaxToroidalModel b)) ∧
    ∀ F ∈ affineToroidalFamily twoMoves (softmaxToroidalModel b),
      ∃ α, IsEGFErgodic volume F
        (fun i => torusAffineME (twoMoves i) (b i) (isUnit_det_twoMoves i)) α := by
  obtain ⟨a1, a2, a3⟩ := torus_twoHead isUnit_det_twoMoves b
    ⟨2, _, two_pos, by rw [Real.sqrt_lt' one_pos]; norm_num, twoMoves_powContraction_real b⟩
  refine ⟨norm_markovOp₀_twoMoves_eq_one ℝ b burgerTorus_uniformWeight_nonneg
    burgerTorus_sum_uniformWeight, a1, a2, a3, ?_⟩
  rintro F ⟨θ, rfl⟩
  have hrich := isRichToroidalModel_l2ToroidalModel (d := 2) (p := 2) (by norm_num) twoMoves b
  obtain ⟨G, θ', hG⟩ := affineToroidalFamily_nonempty twoMoves
    (l2ToroidalModel (by norm_num : 0 < 2) b)
  exact ⟨_, isEGFPolicy_flow (softmaxToroidalModel b) twoMoves θ,
    fun i => nonsingular_torusAffineME _ _ _, ((universality_tori_two_moves b _ hrich).2 _ ⟨θ', rfl⟩
      _ (isEGFPolicy_flow (l2ToroidalModel (by norm_num) b) twoMoves θ')).ergodic⟩

/-- From `‖A²‖ ≤ √(1 − 51/38048)`: `‖A⁴ⁿ‖ ≤ (1 − 51/38048)ⁿ`. -/
theorem powContraction_four_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} (hA : PowContraction A 2 (Real.sqrt (1 - 51 / 38048))) (n : ℕ) :
    PowContraction A (4 * n) ((1 - 51 / 38048) ^ n) := by
  have h := NormGap.powContraction_pow hA (2 * n)
  rw [PowContraction, ← pow_mul, pow_mul (Real.sqrt _), Real.sq_sqrt (by norm_num)] at h
  rw [PowContraction, show 4 * n = 2 * (2 * n) by ring]
  exact h

set_option exponentiation.threshold 2000 in
/-- The real arithmetic of `twoMoves_twoHead_number`, `g = 1 − 51/38048`. -/
theorem twoMoves_counts {s x y : ℝ} (hs : s ≤ 1.41422) (hx : x ≤ (1 - 51 / 38048) ^ 1364)
    (hy0 : 0 ≤ y) (hy : y ≤ 3) : s * (1 - 51 / 38048) ^ 800 < 1 ∧
    1 + (((0 : ℕ) : ℝ) + (4 * 1364 : ℕ) + (4 * 800 : ℕ) * (0 + x * y)
      / (1 - s * (1 - 51 / 38048) ^ 800) + 1 / 10) ≤ 8441 := by
  have h1 : (1 - 51 / 38048 : ℝ) ^ 800 ≤ 0.341965 := by norm_num
  have h2 : (1 - 51 / 38048 : ℝ) ^ 1364 ≤ 0.160487 := by norm_num
  have h4 : s * (1 - 51 / 38048 : ℝ) ^ 800 ≤ 1.41422 * 0.341965 :=
    mul_le_mul hs h1 (by positivity) (by norm_num)
  have h5 : 0 < 1 - s * (1 - 51 / 38048 : ℝ) ^ 800 := by linarith
  have h6 : x * y ≤ 0.160487 * 3 := mul_le_mul (hx.trans h2) hy hy0 (by norm_num)
  have h7 : 3200 * (x * y) / (1 - s * (1 - 51 / 38048) ^ 800) ≤ 2983.6 := by
    rw [div_le_iff₀ h5]; linarith
  refine ⟨by linarith, ?_⟩
  rw [zero_add (x * y)]
  norm_num at h7 ⊢
  linarith

/-- **(6b) A number for `{S, T}`**, every translation, `F_init = λ`, any probability `ν ≤ 10λ`:
exact flow matching and exact sampling with `𝔼τ ≤ 8441`. (The certified contraction is weak:
`‖P_b⁴‖ ≤ 1 − 51/38048`.) -/
theorem twoMoves_twoHead_number (b : Fin 2 → UnitAddTorus (Fin 2))
    {ν : Measure (UnitAddTorus (Fin 2))} [IsProbabilityMeasure ν]
    (hν : ν ≤ ((10 : ℝ≥0) : ℝ≥0∞) • volume) :
    ∃ F ∈ torusTwoHeads isUnit_det_twoMoves b, F.IsFlowMatching volume ν ∧
      (F.pathLaw volume ν).map sampledState = ν ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw volume ν) ≤ ENNReal.ofReal 8441 := by
  have hs : Real.sqrt 2 ≤ 1.41422 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h0 : (volume : Measure (UnitAddTorus (Fin 2))) ≤ ((1 : ℝ≥0) : ℝ≥0∞) • volume := by simp
  have h3 : Real.sqrt (((10 : ℝ≥0) : ℝ) - 1) ≤ 3 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hpow := powContraction_four_mul (twoMoves_powContraction_real b)
  obtain ⟨c0, c1⟩ := twoMoves_counts hs (hpow 1364) (Real.sqrt_nonneg _) h3
  obtain ⟨F, hF, -, a2, -, a4, a5⟩ := twoHeadFamily_exact_of_bounded
    (measurePreserving_torusAffineMEquiv isUnit_det_twoMoves b)
    burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight (hpow 800) c0 h0 hν 0
    (4 * 1364) (η := 1 / 10) (by norm_num)
  rw [NNReal.coe_one, sub_self, Real.sqrt_zero, mul_zero] at a5
  exact ⟨F, hF, a2, a4, a5.trans (ENNReal.ofReal_le_ofReal c1)⟩

end TwoMoves

section Dim

/-- **(6c) Every dimension `d ≥ 2`**: the minimal four moves on the covering pairs of coordinates
(`coverMoves`), at every translation. No cited theorem is assumed. -/
theorem coverMoves_twoHead {d : ℕ} (hd : 2 ≤ d)
    (b : Fin ((d + 1) / 2 * 4) → UnitAddTorus (Fin d)) :
    haveI : NeZero ((d + 1) / 2 * 4) := ⟨by omega⟩
    IsUniversalFamily volume
        (torusTwoHeads (isUnit_det_coverMoves hd isUnit_det_minimalMoves) b) ∧
      IsUniversalFamily volume
        (affineToroidalFamily (coverMoves hd minimalMoves) (softmaxToroidalModel b)) := by
  haveI : NeZero ((d + 1) / 2 * 4) := ⟨by omega⟩
  have hc : (0 : ℝ) < ((d + 1) / 2 : ℕ) := by exact_mod_cast (by omega : 0 < (d + 1) / 2)
  have hg := torus_normGap_real_of_complex (isUnit_det_coverMoves hd isUnit_det_minimalMoves) b
    ((coverMoves_minimalMoves_normGap hd).1 b)
  have hr1 : 1 - 1807 / 94400 / (((d + 1) / 2 : ℕ) : ℝ) < 1 := by
    have : 0 < 1807 / 94400 / (((d + 1) / 2 : ℕ) : ℝ) := by positivity
    linarith
  obtain ⟨a1, -, a3⟩ := torus_twoHead (isUnit_det_coverMoves hd isUnit_det_minimalMoves) b
    ⟨1, _, one_pos, hr1, hg.powContraction_one⟩
  exact ⟨a1, a3⟩

end Dim

section Sphere

/-- **(6d) `S²`, two rotations without their inverses, CONDITIONAL on Bourgain–Gamburd's Theorem 1**
(`EGF.BourgainGamburdTheorem1`, a named `Prop`, a hypothesis here, not proved in this library): the
rotations of cosine `3/5` about two axes (`so3Pair`, not closed under inversion:
`EGF.not_so3Pair_inv`). Their two-head family and their softmax family are universal as printed, for
the uniform probability of `S²`. No number. -/
theorem so3Pair_twoHead_of_bourgainGamburd (hBG : BourgainGamburdTheorem1) :
    IsUniversalFamily (sphereProb 3) (twoHeadFamily (sphereProb 3)
        (fun _ : Fin 2 => 1 / ((2 : ℕ) : ℝ)) fun i => rotMEquiv (so3Pair i)) ∧
      IsUniversalFamily (sphereProb 3)
        (softmaxL2Family (sphereProb 3) fun i => rotMEquiv (so3Pair i)) := by
  have hv : ∀ i, MeasurePreserving (rotMEquiv (so3Pair i)) (sphereVolume 3) (sphereVolume 3) :=
    fun i => measurePreserving_rotSphere (so3Pair i)
  have he : ∀ i, MeasurePreserving (rotMEquiv (so3Pair i)) (sphereProb 3) (sphereProb 3) :=
    fun i => (measurePreserving_rotSphere (so3Pair i)).smul_measure _
  have h0 : sphereVolume 3 Set.univ ≠ 0 := sphereVolume_univ_ne_zero (n := 3) (by norm_num)
  obtain ⟨c, hc1, hc⟩ := (spectralRadiusLt_so3Pair hBG (α := fun _ : Fin 2 => 1 / ((2 : ℕ) : ℝ))
    (fun _ => by norm_num) (by norm_num)).1
  have hT : HasPowContraction (markovOp₀ ℝ (fun _ : Fin 2 => 1 / ((2 : ℕ) : ℝ)) hv) := by
    refine ⟨2, c, two_pos, hc1, ?_⟩
    rw [← markovOp₀_congr (𝕜 := ℝ) (fun _ : Fin 2 => 1 / ((2 : ℕ) : ℝ))
      (fun i => measurePreserving_rotSphere (so3Pair i)) hv fun i x => rfl]
    exact hc
  exact isUniversalFamily_twoHeadFamily he burgerTorus_uniformWeight_nonneg
    burgerTorus_sum_uniformWeight (hasPowContraction_smul hv
      (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) (ENNReal.inv_ne_top.2 h0) rfl he
      burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight hT)

end Sphere

end

end EGF
