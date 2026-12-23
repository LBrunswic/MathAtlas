import EGF.Alpha.Dirichlet

/-!
# The conductance class: `αᵢ = cᵢ/∑ⱼcⱼ` with edge-symmetric `cᵢ` has the explicit reversible `λ̂ = (∑c/∫∑c)λ`, and `‖T|L²₀(λ̂)‖ ≤ 1 − (a/A)(1 − ‖P_u|L²₀(λ)‖)`

`def:summably_mixing` — `main.tex:262` (not marked here: the definition is certified in
`EGF/Defs.lean`; this file proves it for a class of policies with an explicit `λ̂`, see SCOPE)

Target `T-egf-alpha-conductance` (DEC-305 (1); SYNTHESIS "Q5–Q8", Q6 "Better constants in three
classes" 2; "For the α Lean plan" A4, B8).

> A Markov kernel $\pi$ on $(\Statespace,\lambda)$ is summably $L^2$-mixing if $\pi$ admits an
> invariant measure $\widehat \lambda$ equivalent to $\lambda$ and such that the $L^2$-mixing
> coefficients given by, $\gamma_n := \sup_{\varphi \in H} \int_{s\in \Statespace}
> \left(\varphi\pi^n(s)\right)^2 d\widehat \lambda(s)$, with $H = \{\varphi \in L^2(\lambda)~|~
> \|\varphi\|_2 = 1 \text{ and } \int_{s\in \Statespace} \varphi(s)=0\}$ are summable:
> $\sum_{n\geq 0} \gamma_n < +\infty$. (`main.tex:262–269`)

Setting: `λ`-preserving invertible moves `Φᵢ`, closed under inversion by an involution `bar` of the
indices (`Φ_{bar i} = Φᵢ⁻¹`), and conductances `cᵢ ≥ 0`, `∑ᵢcᵢ > 0`, with the edge symmetry
`c_{bar i}(Φᵢ x) = cᵢ(x)` (`IsConductanceFamily`). The policy is `π(x) = ∑ᵢ αᵢ(x) δ_{Φᵢx}`,
`αᵢ = cᵢ/∑ⱼcⱼ` (`condKernel`); for `cᵢ = exp sᵢ` it is a softmax head with edge-symmetric logits.

Notation: `Z = ∫ ∑ⱼcⱼ dλ`, `λ̂ = condMeasure λ c`, `T = transferOp₀ π λ̂ _` on `L²₀(λ̂)`,
`P_w = markovOp₀ ℝ w hΦ` on `L²₀(λ)`, `u = (1/p, …, 1/p)`.

## What is proved (no `sorry`)

| | |
|---|---|
| `condWeights`, `condDensity`, `condMeasure`, `isEGFPolicy_condKernel`, `isProbabilityMeasure_condMeasure`, `isConductanceFamily_exp` | (1) the definitions; an EGF policy; `λ̂` a probability; edge-symmetric logits |
| `isReversible_condKernel`, `invariant_condMeasure`, `isReversibleL2_of_isReversible`, `isSelfAdjoint_transferOp₀_condKernel` | (2) detailed balance, `λ̂π = λ̂`, `T` self-adjoint; no bound on `c`, any `λ` for the first two (trivial when `∑c` is not integrable) |
| `condDensity_mem`, `condMeasure_bounds` | (3) `a/A ≤ dλ̂/dλ ≤ A/a` |
| `sumForm`, `IsEGFPolicy.neg_le_inner_transferOp₀_of_rnDeriv`, `IsEGFPolicy.normGap_transferOp₀_of_rnDeriv_of_isSelfAdjoint` | (4) for **any** EGF policy with an invariant `λ̂` of bounded density: the comparison at the bottom of the spectrum, and the linear norm bound `1 − (κ/M)(1 − r)` when `T` is self-adjoint |
| `normGap_condKernel_of_weights`, `normGap_condKernel`, `oneSidedGap_condKernel`, `spectralRadiusLt_condKernel_iff` | (4) `‖T‖ ≤ 1 − (a/A)(1 − r)`; norm and Gelfand radius coincide |
| `mixingCoeff_condKernel_le`, `mixing_universal_condKernel`, `mixing_universal_softmax` | (5) `γₙ ≤ (A/a)² (1 − (a/A)(1 − r))^{2n}`, summable mixing with this `λ̂`, universality, ergodicity; softmax: `a/A = e^{−2B}` |
| `ConductanceZMod3.witness` | non-vacuity: non-constant `c`, `λ̂ = (3, 2, 3)/8 ≠ λ`, `λ` not invariant, `‖T‖ ≤ 3/4` |

## Hypothesis checklist

| paper | here |
|---|---|
| `π` Markov on `(𝒮, λ)` (`:262`) | ⚠ strengthened: an EGF policy (`:219`) with weights in conductance form and a symmetric family of moves (`IsConductanceFamily`, **added hypothesis**); `λ` a probability in (3), (5), finite and non-zero in (4) |
| `λ̂` invariant, `λ̂ ~ λ` (`:262`) | ✓ **proved**, `λ̂` explicit; the equivalence from `0 < a ≤ cᵢ ≤ A` (**added hypothesis**) |
| `Φᵢ` diffeomorphisms (`:217`) | ⚠ strengthened: `λ`-preserving (`hΦ`, **added hypothesis**); ⚠ weakened: measurable equivalences |
| a spectral gap (`:273`) | ⚠ asked of the constant-weight `P_u` on `L²₀(λ)`, `‖P_u‖ ≤ r < 1` (**added hypothesis**); the gap of `π` is derived |

## SCOPE (disclosed)

`def:summably_mixing` is not marked: this is a sufficient condition, not a printed statement. The
constant `1 − (a/A)(1 − ρ_u)` is a SYNTHESIS `[D]` item, proved here; no literature item is an
input (`biskup2011recent` Lemma 1.1 has the reversible measure of the walk on `ℤᵈ`, Lemma 2.1 that
of its environment chain). (2) has content only for `∑c` integrable: otherwise `condMeasure` is `0`.
`[NeZero p]` appears only where the hypotheses do not give `p ≥ 1`. Not proved: that this class is all of the reversible
policies when the family acts freely a.e. (SYNTHESIS Q5); Peskun's comparison for non-reversible
weights (B11, optional in the plan); the `𝕋²` instance (`T-egf-alpha-torus`). A generic softmax head
is not edge-symmetric. Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-alpha-conductance` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

/-! ## (1) The conductance form -/

section Defs

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- **The weights of the conductances `c`**: `αᵢ = cᵢ/∑ⱼcⱼ`. -/
def condWeights (c : Fin p → X → ℝ) : Fin p → X → ℝ := fun i x => c i x / ∑ j, c j x

/-- **The density of `λ̂`**: `∑ⱼcⱼ / ∫ ∑ⱼcⱼ dλ`. -/
def condDensity (lam : Measure X) (c : Fin p → X → ℝ) : X → ℝ :=
  fun x => (∑ j, c j x) / ∫ y, ∑ j, c j y ∂lam

/-- **The reversible measure** `λ̂ = (∑c/∫∑c) λ`. -/
def condMeasure (lam : Measure X) (c : Fin p → X → ℝ) : Measure X :=
  lam.withDensity fun x => ENNReal.ofReal (condDensity lam c x)

/-- **A conductance family**: the moves are closed under inversion, `Φ_{bar i} = Φᵢ⁻¹` for an
involution `bar` of the indices, and the measurable `cᵢ ≥ 0`, of positive sum, take the same value
on an edge and on the reversed edge: `c_{bar i}(Φᵢ x) = cᵢ(x)`. -/
structure IsConductanceFamily (bar : Fin p → Fin p) (Φ : Fin p → X ≃ᵐ X) (c : Fin p → X → ℝ) :
    Prop where
  involutive : Function.Involutive bar
  symm_apply : ∀ i x, Φ (bar i) x = (Φ i).symm x
  measurable : ∀ i, Measurable (c i)
  nonneg : ∀ i x, 0 ≤ c i x
  sum_pos : ∀ x, 0 < ∑ i, c i x
  edge_symm : ∀ i x, c (bar i) (Φ i x) = c i x

variable {bar : Fin p → Fin p} {Φ : Fin p → X ≃ᵐ X} {c : Fin p → X → ℝ}

/-- Conductances bounded below by `a > 0`, as the plan states them, with at least one move. -/
theorem IsConductanceFamily.of_le [NeZero p] (hbar : Function.Involutive bar)
    (hsymm : ∀ i x, Φ (bar i) x = (Φ i).symm x) (hc : ∀ i, Measurable (c i)) {a : ℝ} (ha : 0 < a)
    (hac : ∀ i x, a ≤ c i x) (hedge : ∀ i x, c (bar i) (Φ i x) = c i x) :
    IsConductanceFamily bar Φ c :=
  ⟨hbar, hsymm, hc, fun i x => ha.le.trans (hac i x),
    fun x => Finset.sum_pos (fun i _ => ha.trans_le (hac i x)) Finset.univ_nonempty, hedge⟩

/-- **Softmax with edge-symmetric logits**: `s_{bar i}(Φᵢ x) = sᵢ(x)` makes `cᵢ = exp sᵢ` a
conductance family; `condWeights` is then `exp sᵢ/∑ⱼ exp sⱼ`, by definition. -/
theorem isConductanceFamily_exp [NeZero p] (hbar : Function.Involutive bar)
    (hsymm : ∀ i x, Φ (bar i) x = (Φ i).symm x) {s : Fin p → X → ℝ} (hs : ∀ i, Measurable (s i))
    (hedge : ∀ i x, s (bar i) (Φ i x) = s i x) :
    IsConductanceFamily bar Φ fun i x => Real.exp (s i x) :=
  ⟨hbar, hsymm, fun i => (hs i).exp, fun _ _ => (Real.exp_pos _).le,
    fun _ => Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty,
    fun i x => by rw [hedge]⟩

variable (hc : IsConductanceFamily bar Φ c)

include hc

/-- `∑ⱼcⱼ` is measurable. -/
theorem IsConductanceFamily.measurable_sum : Measurable fun x => ∑ j, c j x :=
  Finset.measurable_sum _ fun i _ => hc.measurable i

/-- (1) The weights are measurable. -/
theorem IsConductanceFamily.measurable_condWeights (i : Fin p) : Measurable (condWeights c i) :=
  (hc.measurable i).div hc.measurable_sum

/-- (1) The weights are non-negative. -/
theorem IsConductanceFamily.condWeights_nonneg (i : Fin p) (x : X) : 0 ≤ condWeights c i x :=
  div_nonneg (hc.nonneg i x) (hc.sum_pos x).le

/-- (1) The weights are positive where the conductance is. -/
theorem IsConductanceFamily.condWeights_pos {i : Fin p} {x : X} (h : 0 < c i x) :
    0 < condWeights c i x :=
  div_pos h (hc.sum_pos x)

/-- (1) The weights sum to `1`. -/
theorem IsConductanceFamily.sum_condWeights (x : X) : ∑ i, condWeights c i x = 1 := by
  simp only [condWeights]
  rw [← Finset.sum_div, div_self (hc.sum_pos x).ne']

omit hc in
/-- **The policy** `π(x) = ∑ᵢ (cᵢ(x)/∑ⱼcⱼ(x)) δ_{Φᵢx}` (`main.tex:219`). -/
def condKernel (hc : IsConductanceFamily bar Φ c) : Kernel X X :=
  egfKernel (fun i => ⇑(Φ i)) (condWeights c) (fun i => (Φ i).measurable) hc.measurable_condWeights

/-- (1) `condKernel` is the forward policy of an EGF. -/
theorem isEGFPolicy_condKernel :
    IsEGFPolicy (condKernel hc) (fun i => ⇑(Φ i)) (condWeights c) :=
  isEGFPolicy_egfKernel _ _ _ _ hc.condWeights_nonneg hc.sum_condWeights

/-- `condKernel` is Markov. -/
instance isMarkovKernel_condKernel : IsMarkovKernel (condKernel hc) :=
  (isEGFPolicy_condKernel hc).isMarkovKernel

/-- Every EGF policy with these moves and weights is `condKernel`. -/
theorem IsEGFPolicy.eq_condKernel {π : Kernel X X}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) (condWeights c)) : π = condKernel hc := by
  ext1 x
  rw [hπ.apply_eq, (isEGFPolicy_condKernel hc).apply_eq]

/-- `Z = ∫ ∑c dλ ≥ 0`. -/
theorem IsConductanceFamily.integral_nonneg (lam : Measure X) : 0 ≤ ∫ y, ∑ j, c j y ∂lam :=
  MeasureTheory.integral_nonneg fun y => (hc.sum_pos y).le

/-- The density is measurable. -/
theorem IsConductanceFamily.measurable_condDensity (lam : Measure X) :
    Measurable (condDensity lam c) :=
  hc.measurable_sum.div_const _

/-- The density is non-negative. -/
theorem IsConductanceFamily.condDensity_nonneg (lam : Measure X) (x : X) :
    0 ≤ condDensity lam c x :=
  div_nonneg (hc.sum_pos x).le (hc.integral_nonneg lam)

omit hc in
/-- `∑c/Z` is always integrable: `Z = 0` when `∑c` is not. -/
theorem integrable_condDensity (lam : Measure X) (c : Fin p → X → ℝ) :
    Integrable (condDensity lam c) lam := by
  by_cases h : Integrable (fun y => ∑ j, c j y) lam
  · exact h.div_const _
  · have e : condDensity lam c = fun _ => 0 := by
      funext x; rw [condDensity, integral_undef h, div_zero]
    rw [e]; exact integrable_zero _ _ _

omit hc in
/-- `λ̂` is always finite. -/
instance isFiniteMeasure_condMeasure (lam : Measure X) (c : Fin p → X → ℝ) :
    IsFiniteMeasure (condMeasure lam c) :=
  isFiniteMeasure_withDensity_ofReal (integrable_condDensity lam c).2

/-- (1) **`λ̂` is a probability** as soon as `∑c` is integrable with a non-zero integral. -/
theorem isProbabilityMeasure_condMeasure {lam : Measure X} (hZ : ∫ y, ∑ j, c j y ∂lam ≠ 0) :
    IsProbabilityMeasure (condMeasure lam c) := by
  refine ⟨?_⟩
  rw [condMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_condDensity lam c)
      (ae_of_all _ (hc.condDensity_nonneg lam))]
  simp only [condDensity]
  rw [integral_div, div_self hZ, ENNReal.ofReal_one]

/-- `ρ αᵢ = cᵢ/Z`, `ρ = dλ̂/dλ`: the density cancels the denominator of the weights. -/
theorem IsConductanceFamily.condDensity_mul_condWeights (lam : Measure X) (i : Fin p) (x : X) :
    condDensity lam c x * condWeights c i x = c i x / ∫ y, ∑ j, c j y ∂lam := by
  have h := (hc.sum_pos x).ne'
  rw [condDensity, condWeights, div_mul_div_comm, mul_comm, mul_div_mul_right _ _ h]

end Defs

/-! ## (2) Reversibility -/

section Reversible

variable {X : Type*} [MeasurableSpace X]

/-- **Detailed balance gives `L²`-reversibility**: `Kernel.IsReversible π ν` (Mathlib, on sets)
makes the paper's transfer `φ ↦ d((φν)π)/dν` symmetric on `L²(ν)` (`IsReversibleL2`): the measure
`ν ⊗ π` on `X × X` is invariant under the swap, and `∫ (Tφ)ψ dν = ∫ φ(x)ψ(y) d(ν ⊗ π)`. -/
theorem isReversibleL2_of_isReversible {π : Kernel X X} [IsMarkovKernel π] {ν : Measure X}
    [IsFiniteMeasure ν] (h : Kernel.IsReversible π ν) : IsReversibleL2 π ν := by
  have hinv : ν.bind π = ν := h.invariant
  have hswap : (ν ⊗ₘ π).map Prod.swap = ν ⊗ₘ π := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.map_apply measurable_swap (hs.prod ht), Set.preimage_swap_prod,
      Measure.compProd_apply_prod ht hs, Measure.compProd_apply_prod hs ht]
    exact h ht hs
  have hfst : MeasurePreserving Prod.fst (ν ⊗ₘ π) ν :=
    ⟨measurable_fst, Measure.fst_compProd ν π⟩
  have hsnd : MeasurePreserving Prod.snd (ν ⊗ₘ π) ν :=
    ⟨measurable_snd, (Measure.snd_compProd ν π).trans hinv⟩
  have key : ∀ {f g : X → ℝ}, MemLp f 2 ν → MemLp g 2 ν →
      ∫ x, f x * kernelIntegral π g x ∂ν = ∫ z, f z.1 * g z.2 ∂(ν ⊗ₘ π) := by
    intro f g hf hg
    have hi : Integrable (fun z : X × X => f z.1 * g z.2) (ν ⊗ₘ π) :=
      (hf.comp_measurePreserving hfst).integrable_mul (hg.comp_measurePreserving hsnd)
    rw [Measure.integral_compProd hi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [kernelIntegral]
    rw [integral_const_mul]
  intro φ ψ hφ hψ
  have e2 : ∫ s, φ s * transfer π ν 1 ψ s ∂ν = ∫ s, ψ s * kernelIntegral π φ s ∂ν := by
    rw [← integral_transfer_mul_eq_integral_mul_kernelIntegral hinv hψ hφ]
    simp only [mul_comm]
  rw [e2, integral_transfer_mul_eq_integral_mul_kernelIntegral hinv hφ hψ, key hφ hψ, key hψ hφ]
  have hsw : MeasurePreserving (MeasurableEquiv.prodComm : X × X ≃ᵐ X × X) (ν ⊗ₘ π) (ν ⊗ₘ π) :=
    ⟨MeasurableEquiv.prodComm.measurable, hswap⟩
  rw [← hsw.integral_comp' fun z : X × X => ψ z.1 * φ z.2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact mul_comm _ _

variable {p : ℕ} {bar : Fin p → Fin p} {Φ : Fin p → X ≃ᵐ X} {c : Fin p → X → ℝ} {lam : Measure X}
  (hc : IsConductanceFamily bar Φ c)

/-- The mass flowing from `A` to `B`: `∫_A π(x, B) dλ̂ = ∑ᵢ ∫ (cᵢ/Z) 1_A · 1_B∘Φᵢ dλ`. -/
theorem setLIntegral_condKernel {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, condKernel hc x B ∂(condMeasure lam c)
      = ∑ i, ∫⁻ x, ENNReal.ofReal (c i x / ∫ y, ∑ j, c j y ∂lam) *
          (A.indicator 1 x * B.indicator 1 (Φ i x)) ∂lam := by
  have hd := (hc.measurable_condDensity lam).ennreal_ofReal
  have hi : ∀ i, Measurable fun x => ENNReal.ofReal (c i x / ∫ y, ∑ j, c j y ∂lam) *
      (A.indicator (1 : X → ℝ≥0∞) x * B.indicator (1 : X → ℝ≥0∞) (Φ i x)) := fun i =>
    ((hc.measurable i).div_const _).ennreal_ofReal.mul
      ((measurable_one.indicator hA).mul ((measurable_one.indicator hB).comp (Φ i).measurable))
  rw [← lintegral_finsetSum _ fun i _ => hi i, ← lintegral_indicator hA, condMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hd (((condKernel hc).measurable_coe hB).indicator hA)]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, (isEGFPolicy_condKernel hc).apply_set x hB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (hc.condDensity_nonneg lam x), hc.condDensity_mul_condWeights]
  · simp [Set.indicator_of_notMem hx]

/-- **(2) Detailed balance**: the policy of a conductance family of `λ`-preserving moves is
reversible for `λ̂ = (∑c/Z)λ` (`ProbabilityTheory.Kernel.IsReversible`). Change of variables
`y = Φᵢ x` in the `i`-th term, then the reindexing `i ↦ bar i`. No bound on `c`, no finiteness of
`λ`; when `∑c` is not integrable `condMeasure` is `0` and the statement is trivial. -/
theorem isReversible_condKernel (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) :
    Kernel.IsReversible (condKernel hc) (condMeasure lam c) := by
  intro A B hA hB
  rw [setLIntegral_condKernel hc hA hB, setLIntegral_condKernel hc hB hA,
    ← Equiv.sum_comp hc.involutive.toPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.Involutive.coe_toPerm]
  rw [← (hΦ i).lintegral_comp_emb (Φ i).measurableEmbedding]
  refine lintegral_congr fun x => ?_
  rw [hc.edge_symm, hc.symm_apply, MeasurableEquiv.symm_apply_apply,
    mul_comm (A.indicator 1 (Φ i x))]

/-- **(2) `λ̂` is invariant**: `λ̂π = λ̂`. -/
theorem invariant_condMeasure (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) :
    (condMeasure lam c).bind (condKernel hc) = condMeasure lam c :=
  (isReversible_condKernel hc hΦ).invariant

/-- **(2) `T` is self-adjoint** on `L²₀(λ̂)`. -/
theorem isSelfAdjoint_transferOp₀_condKernel (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) :
    IsSelfAdjoint (transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ)) :=
  isSelfAdjoint_transferOp₀ _ (isReversibleL2_of_isReversible (isReversible_condKernel hc hΦ))

/-- **(4) Two-sided: norm and Gelfand radius coincide** for the conductance class. -/
theorem spectralRadiusLt_condKernel_iff (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (r : ℝ) :
    SpectralRadiusLt
        (transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ)) r ↔
      0 < r ∧
        ‖transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ)‖ < r :=
  spectralRadiusLt_iff_of_isSelfAdjoint (isSelfAdjoint_transferOp₀_condKernel hc hΦ) r

/-- **(4) C-30's criterion (some power of norm `< 1`) is the norm gap** for the conductance
class. -/
theorem hasPowContraction_condKernel_iff (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) :
    HasPowContraction
        (transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ)) ↔
      HasNormGap
        (transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ)) :=
  hasPowContraction_iff_hasNormGap_of_isSelfAdjoint (isSelfAdjoint_transferOp₀_condKernel hc hΦ)

end Reversible

/-! ## (4) The comparison at the bottom of the spectrum, for any EGF policy -/

section Bottom

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- **The sum form** `½ ∫ ∑ᵢ αᵢ (f∘Φᵢ + f)² dν`, the quadratic form of `1 + P`. -/
def sumForm (Φ : Fin p → X → X) (α : Fin p → X → ℝ) (ν : Measure X) (f : X → ℝ) : ℝ :=
  (1 / 2) * ∫ x, ∑ i, α i x * (f (Φ i x) + f x) ^ 2 ∂ν

variable {π : Kernel X X} {ν lam : Measure X} {Φ : Fin p → X → X} {α : Fin p → X → ℝ}
  [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
/-- `∑ αᵢ(uᵢ + t)² = 2∑ αᵢuᵢ² + 2t² − ∑ αᵢ(uᵢ − t)²`. -/
theorem IsEGFPolicy.sum_mul_add_sq (hπ : IsEGFPolicy π Φ α) (f : X → ℝ) (x : X) :
    ∑ i, α i x * (f (Φ i x) + f x) ^ 2 = 2 * ∑ i, α i x * f (Φ i x) ^ 2 + 2 * f x ^ 2
      - ∑ i, α i x * (f (Φ i x) - f x) ^ 2 := by
  have h : 2 * f x ^ 2 = ∑ i, α i x * (2 * f x ^ 2) := by
    rw [← Finset.sum_mul, hπ.weight_sum, one_mul]
  rw [h, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The integrand of the sum form is integrable for `f ∈ L²(ν)`. -/
theorem IsEGFPolicy.integrable_sumForm (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν)
    {f : X → ℝ} (hf : MemLp f 2 ν) :
    Integrable (fun x => ∑ i, α i x * (f (Φ i x) + f x) ^ 2) ν := by
  simp_rw [hπ.sum_mul_add_sq f]
  exact (((hπ.integrable_sum_and_integral_eq hinv hf.integrable_sq).1.const_mul 2).add
    (hf.integrable_sq.const_mul 2)).sub (hπ.integrable_dirForm hinv hf)

/-- `sumForm = 2‖f‖² − dirForm`, for any EGF policy and any finite invariant `ν`. -/
theorem IsEGFPolicy.sumForm_eq (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν) {f : X → ℝ}
    (hf : MemLp f 2 ν) : sumForm Φ α ν f = 2 * ∫ x, f x ^ 2 ∂ν - dirForm Φ α ν f := by
  obtain ⟨h1, e1⟩ := hπ.integrable_sum_and_integral_eq hinv hf.integrable_sq
  have h2 := hf.integrable_sq
  have h3 : Integrable (fun x => 2 * ∑ i, α i x * f (Φ i x) ^ 2 + 2 * f x ^ 2) ν :=
    (h1.const_mul 2).add (h2.const_mul 2)
  rw [sumForm, dirForm]
  simp_rw [hπ.sum_mul_add_sq f]
  rw [integral_sub h3 (hπ.integrable_dirForm hinv hf),
    integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul, e1]
  ring

/-- **The third identity**: `∫ f² dν + ∫ f · ∑ᵢ αᵢ f∘Φᵢ dν = ½ ∫ ∑ᵢ αᵢ (f∘Φᵢ + f)² dν`. -/
theorem IsEGFPolicy.integral_sq_add_eq_sumForm (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν)
    {f : X → ℝ} (hf : MemLp f 2 ν) :
    ∫ x, f x ^ 2 ∂ν + ∫ x, f x * ∑ i, α i x * f (Φ i x) ∂ν = sumForm Φ α ν f := by
  rw [hπ.sumForm_eq hinv hf, ← hπ.integral_sq_sub_eq_dirForm hinv hf]
  ring

/-- In operator form on `L²₀(ν)`: `‖x‖² + ⟪Tx, x⟫ = sumForm Φ α ν x`. -/
theorem IsEGFPolicy.norm_sq_add_inner_transferOp₀ [IsMarkovKernel π] (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) (x : L2Zero ℝ ν) :
    ‖x‖ ^ 2 + ⟪transferOp₀ π ν hinv x, x⟫_ℝ = sumForm Φ α ν (x : X → ℝ) := by
  have h := hπ.norm_sq_sub_inner_transferOp₀ hinv x
  have h2 : ‖x‖ ^ 2 = ∫ s, (x : X → ℝ) s ^ 2 ∂ν := by
    rw [Submodule.coe_norm, norm_sq_eq_integral_sq]
  rw [hπ.sumForm_eq hinv (Lp.memLp _)]
  linarith

omit [IsFiniteMeasure ν] in
/-- The sum form is non-negative. -/
theorem IsEGFPolicy.sumForm_nonneg (hπ : IsEGFPolicy π Φ α) (f : X → ℝ) : 0 ≤ sumForm Φ α ν f :=
  mul_nonneg (by norm_num) (integral_nonneg fun x => Finset.sum_nonneg fun i _ =>
    mul_nonneg (hπ.weight_nonneg i x) (sq_nonneg _))

variable [IsFiniteMeasure lam] {w : Fin p → ℝ} {m M κ : ℝ}

/-- **The comparison of the sum forms**: `κ wᵢ ≤ ρ αᵢ` `λ`-a.e., `ρ = dν/dλ`, gives
`κ · sumForm Φ w λ f ≤ sumForm Φ α ν f`. -/
theorem IsEGFPolicy.mul_sumForm_le (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν)
    (hac : ν ≪ lam) (hκ0 : 0 ≤ κ) (hw0 : ∀ i, 0 ≤ w i)
    (hκ : ∀ᵐ x ∂lam, ∀ i, κ * w i ≤ (ν.rnDeriv lam x).toReal * α i x) {f : X → ℝ}
    (hf : MemLp f 2 ν) : κ * sumForm Φ (fun i _ => w i) lam f ≤ sumForm Φ α ν f := by
  have hG' := (integrable_rnDeriv_smul_iff hac).2 (hπ.integrable_sumForm hinv hf)
  have h : κ * ∫ x, ∑ i, w i * (f (Φ i x) + f x) ^ 2 ∂lam
      ≤ ∫ x, ∑ i, α i x * (f (Φ i x) + f x) ^ 2 ∂ν := by
    rw [← integral_rnDeriv_smul hac, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg hκ0
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _))) hG' ?_
    filter_upwards [hκ] with x hx
    simp only [smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx i) (sq_nonneg _)
  simp only [sumForm]
  linarith

variable [IsMarkovKernel π]

/-- **(4) The comparison at the bottom of the spectrum**, for any EGF policy with `λ`-preserving
moves and an invariant `λ̂`, `mλ ≤ λ̂ ≤ Mλ`, `κ wᵢ ≤ ρ αᵢ` a.e.: `⟪P_w y, y⟫ ≥ −r‖y‖²` on `L²₀(λ)`
gives `⟪Tx, x⟫ ≥ −(1 − (κ/M)(1 − r))‖x‖²` on `L²₀(λ̂)`. With `x = y + t` `λ`-a.e., `y ∈ L²₀(λ)`:
`sumForm_w x = 2‖x‖²_λ − dirForm_w y ≥ ‖y‖² + ⟪P_w y, y⟫`, and `‖x‖²_λ̂ ≤ M‖y‖²_λ`.
No reversibility. The companion of `IsEGFPolicy.oneSidedGap_transferOp₀_of_rnDeriv`. -/
theorem IsEGFPolicy.neg_le_inner_transferOp₀_of_rnDeriv (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hm : 0 < m) (hM : 0 < M) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) (hκ0 : 0 ≤ κ)
    (hκ : ∀ᵐ x ∂lam, ∀ i, κ * w i ≤ (ν.rnDeriv lam x).toReal * α i x) {r : ℝ}
    (hr : ∀ y, -r * ‖y‖ ^ 2 ≤ ⟪markovOp₀ ℝ w hΦ y, y⟫_ℝ) (x : L2Zero ℝ ν) :
    -(1 - κ / M * (1 - r)) * ‖x‖ ^ 2 ≤ ⟪transferOp₀ π ν hinv x, x⟫_ℝ := by
  have hD := hπ.norm_sq_add_inner_transferOp₀ hinv x
  obtain ⟨y, t, hy, hxy⟩ := exists_centered_of_bounds hm hM.le hlow hup x
  have hxl : MemLp (x : X → ℝ) 2 lam := dirichlet_memLp_of_ofReal_smul_le hm hlow (Lp.memLp _)
  have h1 := hπ.mul_sumForm_le hinv (Measure.absolutelyContinuous_of_le_smul hup) hκ0 hw0 hκ
    (Lp.memLp (x : Lp ℝ 2 ν))
  have h2 : dirForm Φ (fun i _ => w i) lam (x : X → ℝ)
      = ‖y‖ ^ 2 - ⟪markovOp₀ ℝ w hΦ y, y⟫_ℝ := by
    rw [norm_sq_sub_inner_markovOp₀ hΦ hw0 hw1 y,
      dirForm_congr_ae _ (fun i => (hΦ i).quasiMeasurePreserving) hy, dirForm_sub_const]
  have h3 : ‖y‖ ^ 2 ≤ ∫ s, (x : X → ℝ) s ^ 2 ∂lam := by
    have hyi : Integrable (y : X → ℝ) lam := Markov.integrable_of_Lp (y : Lp ℝ 2 lam)
    have hy2 : Integrable (fun s => (y : X → ℝ) s ^ 2) lam := (Lp.memLp _).integrable_sq
    have hy0 : ∫ s, (y : X → ℝ) s ∂lam = 0 := mem_L2Zero_iff.1 y.2
    have e : ∫ s, (x : X → ℝ) s ^ 2 ∂lam
        = ∫ s, ((y : X → ℝ) s ^ 2 + 2 * t * (y : X → ℝ) s + t ^ 2) ∂lam := by
      refine integral_congr_ae (hy.mono fun s hs => ?_)
      beta_reduce
      rw [hs]; ring
    have h5 : 0 ≤ t ^ 2 * lam.real Set.univ := mul_nonneg (sq_nonneg _) measureReal_nonneg
    have i1 : Integrable (fun s => (y : X → ℝ) s ^ 2 + 2 * t * (y : X → ℝ) s) lam :=
      hy2.add (hyi.const_mul _)
    rw [e, integral_add i1 (integrable_const _), integral_add hy2 (hyi.const_mul _),
      integral_const_mul, hy0, integral_const, smul_eq_mul, Submodule.coe_norm,
      norm_sq_eq_integral_sq]
    linarith
  have h4 : κ * ((1 - r) * ‖y‖ ^ 2) ≤ sumForm Φ α ν (x : X → ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ0) h1
    haveI := isMarkovKernel_egfKernelConst hΦ hw0 hw1
    rw [(isEGFPolicy_egfKernelConst hΦ hw0 hw1).sumForm_eq (bind_egfKernelConst hΦ hw0 hw1) hxl, h2]
    linarith [hr y]
  have h5 : κ / M * (1 - r) * ‖x‖ ^ 2 ≤ sumForm Φ α ν (x : X → ℝ) := by
    rcases le_or_gt r 1 with hr1 | hr1
    · refine le_trans ?_ h4
      calc κ / M * (1 - r) * ‖x‖ ^ 2 ≤ κ / M * (1 - r) * (M * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hxy
              (mul_nonneg (div_nonneg hκ0 hM.le) (sub_nonneg.2 hr1))
        _ = κ * ((1 - r) * ‖y‖ ^ 2) := by field_simp
    · refine le_trans ?_ (hπ.sumForm_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg hκ0 hM.le) (by linarith)) (sq_nonneg _)
  have e : -(1 - κ / M * (1 - r)) * ‖x‖ ^ 2 = κ / M * (1 - r) * ‖x‖ ^ 2 - ‖x‖ ^ 2 := by ring
  rw [e]
  linarith

/-- **(4) The linear norm bound for a self-adjoint transfer**: `‖P_w‖ ≤ r` on `L²₀(λ)` gives
`‖T‖ ≤ 1 − (κ/M)(1 − r)` on `L²₀(λ̂)`, `κ = inf ρ αᵢ/wᵢ`, `M = sup ρ`: no loss of a square, unlike
`IsEGFPolicy.normGap_transferOp₀_of_rnDeriv`. -/
theorem IsEGFPolicy.normGap_transferOp₀_of_rnDeriv_of_isSelfAdjoint (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) (hsa : IsSelfAdjoint (transferOp₀ π ν hinv)) (hlam : lam ≠ 0)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) (hκ0 : 0 ≤ κ)
    (hκ : ∀ᵐ x ∂lam, ∀ i, κ * w i ≤ (ν.rnDeriv lam x).toReal * α i x) {r : ℝ}
    (hr : NormGap (markovOp₀ ℝ w hΦ) r) :
    NormGap (transferOp₀ π ν hinv) (1 - κ / M * (1 - r)) := by
  haveI : NeZero lam := ⟨hlam⟩
  have hr0 : 0 ≤ r := (norm_nonneg (markovOp₀ ℝ w hΦ)).trans hr
  obtain ⟨x, hx1, hx2⟩ := ((dirichlet_ae_toReal_rnDeriv_mem hm hlow hup).and hκ).exists
  have hM : 0 < M := hm.trans_le (hx1.1.trans hx1.2)
  have hκM : κ ≤ M := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hx2 i
    rw [← Finset.mul_sum, ← Finset.mul_sum, hw1, hπ.weight_sum, mul_one, mul_one] at h
    exact h.trans hx1.2
  have h0 : 0 ≤ 1 - κ / M * (1 - r) := by
    have h1 : κ / M ≤ 1 := (div_le_one hM).2 hκM
    have h2 : 0 ≤ κ / M := div_nonneg hκ0 hM.le
    nlinarith
  rw [normGap_iff_of_isSelfAdjoint hsa h0]
  refine ⟨hπ.oneSidedGap_transferOp₀_of_rnDeriv hinv hΦ hw0 hw1 hm hlow hup hκ0 hκ hr.oneSidedGap,
    fun x => ?_⟩
  rw [RCLike.re_to_real]
  refine hπ.neg_le_inner_transferOp₀_of_rnDeriv hinv hΦ hw0 hw1 hm hM hlow hup hκ0 hκ
    (fun y => ?_) x
  have h := hr.neg_le_re_inner y
  rwa [RCLike.re_to_real] at h

end Bottom

/-! ## (3) The density bounds, and (4) the gap of the conductance class -/

section Gap

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {bar : Fin p → Fin p} {Φ : Fin p → X ≃ᵐ X}
  {c : Fin p → X → ℝ} {lam : Measure X} {a A r : ℝ}

/-- A conductance family with a point has at least one move. -/
theorem IsConductanceFamily.pos (hc : IsConductanceFamily bar Φ c) (x : X) : 0 < p := by
  rcases Nat.eq_zero_or_pos p with rfl | h
  · exact absurd (hc.sum_pos x) (by simp)
  · exact h

/-- `∑c` is integrable for a finite `λ` when bounded. -/
theorem IsConductanceFamily.integrable_sum [IsFiniteMeasure lam] (hc : IsConductanceFamily bar Φ c)
    (hA : ∀ x, ∑ i, c i x ≤ A) : Integrable (fun x => ∑ i, c i x) lam :=
  Integrable.of_bound hc.measurable_sum.aestronglyMeasurable A
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hc.sum_pos x).le]; exact hA x)

/-- `Z ≥ a λ(X)` when `∑c ≥ a`. -/
theorem IsConductanceFamily.le_integral [IsFiniteMeasure lam] (hc : IsConductanceFamily bar Φ c)
    (ha : ∀ x, a ≤ ∑ i, c i x) (hA : ∀ x, ∑ i, c i x ≤ A) :
    a * lam.real Set.univ ≤ ∫ y, ∑ j, c j y ∂lam := by
  have h := integral_mono (integrable_const a) (hc.integrable_sum (lam := lam) hA) ha
  rwa [integral_const, smul_eq_mul, mul_comm] at h

/-- `Z > 0` for a finite `λ ≠ 0` when `∑c` is bounded and bounded below. -/
theorem IsConductanceFamily.integral_pos [IsFiniteMeasure lam] [NeZero lam]
    (hc : IsConductanceFamily bar Φ c) (ha0 : 0 < a) (ha : ∀ x, a ≤ ∑ i, c i x)
    (hA : ∀ x, ∑ i, c i x ≤ A) : 0 < ∫ y, ∑ j, c j y ∂lam :=
  (mul_pos ha0 measureReal_univ_pos).trans_le (hc.le_integral ha hA)

/-- (3) with the sharp constants: `a ≤ ∑c ≤ A` gives `(a/Z) λ ≤ λ̂ ≤ (A/Z) λ`. -/
theorem condMeasure_bounds_integral (hc : IsConductanceFamily bar Φ c)
    (ha : ∀ x, a ≤ ∑ i, c i x) (hA : ∀ x, ∑ i, c i x ≤ A) :
    ENNReal.ofReal (a / ∫ y, ∑ j, c j y ∂lam) • lam ≤ condMeasure lam c ∧
      condMeasure lam c ≤ ENNReal.ofReal (A / ∫ y, ∑ j, c j y ∂lam) • lam :=
  dirichlet_withDensity_bounds (ae_of_all _ fun x =>
    ⟨ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (ha x) (hc.integral_nonneg lam)),
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hA x) (hc.integral_nonneg lam))⟩)

/-- `dλ̂/dλ = ∑c/Z`, `λ`-a.e. -/
theorem toReal_rnDeriv_condMeasure [SigmaFinite lam] (hc : IsConductanceFamily bar Φ c) :
    ∀ᵐ x ∂lam, ((condMeasure lam c).rnDeriv lam x).toReal = condDensity lam c x := by
  filter_upwards [Measure.rnDeriv_withDensity lam (hc.measurable_condDensity lam).ennreal_ofReal]
    with x hx
  rw [condMeasure, hx, ENNReal.toReal_ofReal (hc.condDensity_nonneg lam x)]

/-- **(3) The density bounds**: `a ≤ cᵢ ≤ A`, `a > 0`, and `λ` a probability give
`a/A ≤ dλ̂/dλ ≤ A/a` at every point. -/
theorem condDensity_mem [IsProbabilityMeasure lam] (hc : IsConductanceFamily bar Φ c) (ha : 0 < a)
    (hac : ∀ i x, a ≤ c i x) (hcA : ∀ i x, c i x ≤ A) (x : X) :
    a / A ≤ condDensity lam c x ∧ condDensity lam c x ≤ A / a := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (hc.pos x)
  have hlow : ∀ y, p * a ≤ ∑ i, c i y := fun y => by
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun i => c i y) a fun i _ => hac i y
  have hup : ∀ y, ∑ i, c i y ≤ p * A := fun y => by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => c i y) A fun i _ => hcA i y
  have hA : 0 < A := ha.trans_le ((hac ⟨0, hc.pos x⟩ x).trans (hcA _ x))
  have hZ1 : p * a ≤ ∫ y, ∑ j, c j y ∂lam := by
    simpa using hc.le_integral (lam := lam) hlow hup
  have hZ2 : ∫ y, ∑ j, c j y ∂lam ≤ p * A := by
    have h := integral_mono (hc.integrable_sum (lam := lam) hup) (integrable_const (p * A)) hup
    simpa using h
  have hZ : 0 < ∫ y, ∑ j, c j y ∂lam := (mul_pos hp ha).trans_le hZ1
  constructor
  · rw [condDensity, ← mul_div_mul_left a A hp.ne']
    exact div_le_div₀ (hc.sum_pos x).le (hlow x) hZ hZ2
  · rw [condDensity, ← mul_div_mul_left A a hp.ne']
    exact div_le_div₀ (mul_pos hp hA).le (hup x) (mul_pos hp ha) hZ1

/-- **(3) as measures**: `(a/A) λ ≤ λ̂ ≤ (A/a) λ`; in particular `λ̂ ~ λ`. -/
theorem condMeasure_bounds [IsProbabilityMeasure lam] (hc : IsConductanceFamily bar Φ c)
    (ha : 0 < a) (hac : ∀ i x, a ≤ c i x) (hcA : ∀ i x, c i x ≤ A) :
    ENNReal.ofReal (a / A) • lam ≤ condMeasure lam c ∧
      condMeasure lam c ≤ ENNReal.ofReal (A / a) • lam :=
  dirichlet_withDensity_bounds (ae_of_all _ fun x =>
    ⟨ENNReal.ofReal_le_ofReal (condDensity_mem hc ha hac hcA x).1,
      ENNReal.ofReal_le_ofReal (condDensity_mem hc ha hac hcA x).2⟩)

section Weights

variable {w : Fin p → ℝ}

omit [MeasurableSpace X] in
/-- `a wᵢ ≤ cᵢ` with `∑w = 1` gives `a ≤ ∑c`. -/
theorem le_sum_of_mul_le (hw1 : ∑ i, w i = 1) (hac : ∀ i x, a * w i ≤ c i x) (x : X) :
    a ≤ ∑ i, c i x := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hac i x
  rwa [← Finset.mul_sum, hw1, mul_one] at h

/-- `(a/Z) wᵢ ≤ ρ αᵢ`, `λ`-a.e.: the constant `κ` of the comparison. -/
theorem ae_mul_le_rnDeriv_condMeasure [SigmaFinite lam] (hc : IsConductanceFamily bar Φ c)
    (hac : ∀ i x, a * w i ≤ c i x) :
    ∀ᵐ x ∂lam, ∀ i, a / (∫ y, ∑ j, c j y ∂lam) * w i
      ≤ ((condMeasure lam c).rnDeriv lam x).toReal * condWeights c i x := by
  filter_upwards [toReal_rnDeriv_condMeasure (lam := lam) hc] with x hx i
  rw [hx, hc.condDensity_mul_condWeights, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hac i x) (hc.integral_nonneg lam)

variable [IsFiniteMeasure lam] [NeZero lam]

/-- **(4) The gap of the conductance class, for any reference weights `w`**: `a wᵢ ≤ cᵢ`,
`∑ᵢcᵢ ≤ A`, `a > 0`, and `‖P_w‖ ≤ r` on `L²₀(λ)` give `‖T‖ ≤ 1 − (a/A)(1 − r)` on `L²₀(λ̂)`.
Only the sum of the conductances is bounded above. -/
theorem normGap_condKernel_of_weights (hc : IsConductanceFamily bar Φ c)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ha : 0 < a) (hac : ∀ i x, a * w i ≤ c i x) (hA : ∀ x, ∑ i, c i x ≤ A)
    (hr : NormGap (markovOp₀ ℝ w hΦ) r) :
    NormGap (transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ))
      (1 - a / A * (1 - r)) := by
  have hZ := hc.integral_pos (lam := lam) ha (le_sum_of_mul_le hw1 hac) hA
  obtain ⟨h1, h2⟩ := condMeasure_bounds_integral (lam := lam) hc (le_sum_of_mul_le hw1 hac) hA
  have h := (isEGFPolicy_condKernel hc).normGap_transferOp₀_of_rnDeriv_of_isSelfAdjoint
    (invariant_condMeasure hc hΦ) (isSelfAdjoint_transferOp₀_condKernel hc hΦ) (NeZero.ne lam) hΦ
    hw0 hw1 (div_pos ha hZ) h1 h2 (div_pos ha hZ).le (ae_mul_le_rnDeriv_condMeasure hc hac) hr
  rwa [div_div_div_cancel_right₀ hZ.ne'] at h

/-- **(4) one-sided**, from the one-sided gap of `P_w` alone:
`⟪Tx, x⟫ ≤ (1 − (a/A)(1 − g))‖x‖²`. -/
theorem oneSidedGap_condKernel_of_weights (hc : IsConductanceFamily bar Φ c)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ha : 0 < a) (hac : ∀ i x, a * w i ≤ c i x) (hA : ∀ x, ∑ i, c i x ≤ A) {g : ℝ}
    (hg : OneSidedGap (markovOp₀ ℝ w hΦ) g) :
    OneSidedGap (transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ))
      (1 - a / A * (1 - g)) := by
  have hZ := hc.integral_pos (lam := lam) ha (le_sum_of_mul_le hw1 hac) hA
  obtain ⟨h1, h2⟩ := condMeasure_bounds_integral (lam := lam) hc (le_sum_of_mul_le hw1 hac) hA
  have h := (isEGFPolicy_condKernel hc).oneSidedGap_transferOp₀_of_rnDeriv
    (invariant_condMeasure hc hΦ) hΦ
    hw0 hw1 (div_pos ha hZ) h1 h2 (div_pos ha hZ).le (ae_mul_le_rnDeriv_condMeasure hc hac) hg
  rwa [div_div_div_cancel_right₀ hZ.ne'] at h

end Weights

/-- The uniform weights `1/p` of a conductance family: non-negative, of sum `1`, with
`(pa)(1/p) ≤ cᵢ` and `∑c ≤ pA` when `a ≤ cᵢ ≤ A`. -/
theorem IsConductanceFamily.uniform (hc : IsConductanceFamily bar Φ c) (x₀ : X)
    (hac : ∀ i x, a ≤ c i x) (hcA : ∀ i x, c i x ≤ A) :
    (0 : ℝ) < p ∧ (∀ _ : Fin p, (0 : ℝ) ≤ 1 / p) ∧ ∑ _ : Fin p, (1 / p : ℝ) = 1 ∧
      (∀ i x, p * a * (1 / p) ≤ c i x) ∧ ∀ x, ∑ i, c i x ≤ p * A := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (hc.pos x₀)
  refine ⟨hp, fun _ => by positivity, ?_, fun i x => ?_, fun x => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hp.ne']
  · have e : p * a * (1 / p) = a := by field_simp
    rw [e]; exact hac i x
  · simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => c i x) A fun i _ => hcA i x

variable [IsFiniteMeasure lam] [NeZero lam]

/-- **(4) The gap of the conductance class**: `0 < a ≤ cᵢ ≤ A` and `‖P_u‖ ≤ r` on `L²₀(λ)`,
`u = (1/p, …, 1/p)`, give **`‖T‖ ≤ 1 − (a/A)(1 − r)`** on `L²₀(λ̂)`. -/
theorem normGap_condKernel (hc : IsConductanceFamily bar Φ c)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (ha : 0 < a) (hac : ∀ i x, a ≤ c i x)
    (hcA : ∀ i x, c i x ≤ A) (hr : NormGap (markovOp₀ ℝ (fun _ : Fin p => (1 / p : ℝ)) hΦ) r) :
    NormGap (transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ))
      (1 - a / A * (1 - r)) := by
  obtain ⟨x₀⟩ : Nonempty X := Measure.nonempty_of_neZero lam
  obtain ⟨hp, h0, h1, h2, h3⟩ := hc.uniform x₀ hac hcA
  have h := normGap_condKernel_of_weights hc hΦ h0 h1 (mul_pos hp ha) h2 h3 hr
  rwa [mul_div_mul_left _ _ hp.ne'] at h

/-- **(4) one-sided**, from the one-sided gap of `P_u` alone. -/
theorem oneSidedGap_condKernel (hc : IsConductanceFamily bar Φ c)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (ha : 0 < a) (hac : ∀ i x, a ≤ c i x)
    (hcA : ∀ i x, c i x ≤ A) {g : ℝ}
    (hg : OneSidedGap (markovOp₀ ℝ (fun _ : Fin p => (1 / p : ℝ)) hΦ) g) :
    OneSidedGap (transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ))
      (1 - a / A * (1 - g)) := by
  obtain ⟨x₀⟩ : Nonempty X := Measure.nonempty_of_neZero lam
  obtain ⟨hp, h0, h1, h2, h3⟩ := hc.uniform x₀ hac hcA
  have h := oneSidedGap_condKernel_of_weights hc hΦ h0 h1 (mul_pos hp ha) h2 h3 hg
  rwa [mul_div_mul_left _ _ hp.ne'] at h

end Gap

/-! ## (5) Summable `L²`-mixing with the explicit `λ̂`, and universality -/

section Consequences

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {bar : Fin p → Fin p} {Φ : Fin p → X ≃ᵐ X}
  {c : Fin p → X → ℝ} {lam : Measure X} [IsProbabilityMeasure lam] {a A r : ℝ}

/-- **(5) The rate**: `γₙ ≤ (A/a)² (1 − (a/A)(1 − r))^{2n}`, the coefficients of
`def:summably_mixing` (`H ⊆ L²(λ)`, integral against `λ̂ = condMeasure λ c`). -/
theorem mixingCoeff_condKernel_le (hc : IsConductanceFamily bar Φ c)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (ha : 0 < a) (hac : ∀ i x, a ≤ c i x)
    (hcA : ∀ i x, c i x ≤ A) (hr : NormGap (markovOp₀ ℝ (fun _ : Fin p => (1 / p : ℝ)) hΦ) r)
    (n : ℕ) :
    mixingCoeff (condKernel hc) lam (condMeasure lam c) n
      ≤ ENNReal.ofReal ((A / a) ^ 2 * (1 - a / A * (1 - r)) ^ (2 * n)) := by
  obtain ⟨x₀⟩ : Nonempty X := Measure.nonempty_of_neZero lam
  obtain ⟨hp, -, h1, h2, h3⟩ := hc.uniform x₀ hac hcA
  have hlow := le_sum_of_mul_le (c := c) h1 h2
  have hZ := hc.integral_pos (lam := lam) (mul_pos hp ha) hlow h3
  have hZ1 : p * a ≤ ∫ y, ∑ j, c j y ∂lam := by
    simpa using hc.le_integral (lam := lam) hlow h3
  obtain ⟨b1, b2⟩ := condMeasure_bounds_integral (lam := lam) hc hlow h3
  have hT := normGap_condKernel hc hΦ ha hac hcA hr
  refine (mixingCoeff_le_of_norm_transferOp₀_pow_le (C := 1)
    (r := 1 - a / A * (1 - r)) (invariant_condMeasure hc hΦ)
    (div_pos (mul_pos hp ha) hZ) b1 b2 (fun k => ?_) n).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [one_mul]
    exact (norm_opPow_le _ k).trans (pow_le_pow_left₀ (norm_nonneg
      (transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ))) hT k)
  · refine mul_le_mul_of_nonneg_right ?_ (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n)
    generalize (∫ y, ∑ j, c j y ∂lam) = Z at hZ hZ1
    have e : (p * A / Z) ^ 2 * 1 ^ 2 / (p * a / Z) = (p * A) ^ 2 / (p * a * Z) := by
      field_simp
    have e' : (A / a) ^ 2 = (p * A) ^ 2 / (p * a * (p * a)) := by
      field_simp
    rw [e, e']
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hZ1 (by positivity))

/-- **(5) The conductance class, assembled**: `λ`-preserving moves closed under inversion,
edge-symmetric conductances `0 < a ≤ cᵢ ≤ A` and a norm gap `‖P_u‖ ≤ r < 1` of the uniform weights
on `L²₀(λ)`. Then `λ̂ = (∑c/∫∑c)λ` is a reversible invariant probability equivalent to `λ`, with
`(a/A)λ ≤ λ̂ ≤ (A/a)λ`; the transfer relative to `λ̂` has norm `≤ 1 − (a/A)(1 − r) < 1`; the
mixing coefficients of `def:summably_mixing` with this `λ̂` are summable; and `π` is summably
`L²`-mixing, universal for `λ` and ergodic. -/
theorem mixing_universal_condKernel (hc : IsConductanceFamily bar Φ c)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (ha : 0 < a) (hac : ∀ i x, a ≤ c i x)
    (hcA : ∀ i x, c i x ≤ A) (hr1 : r < 1)
    (hr : NormGap (markovOp₀ ℝ (fun _ : Fin p => (1 / p : ℝ)) hΦ) r) :
    IsProbabilityMeasure (condMeasure lam c) ∧
      Kernel.IsReversible (condKernel hc) (condMeasure lam c) ∧
      (ENNReal.ofReal (a / A) • lam ≤ condMeasure lam c ∧
        condMeasure lam c ≤ ENNReal.ofReal (A / a) • lam) ∧
      condMeasure lam c ≪ lam ∧ lam ≪ condMeasure lam c ∧
      NormGap (transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ))
        (1 - a / A * (1 - r)) ∧ 1 - a / A * (1 - r) < 1 ∧
      SpectralRadiusLt
        (transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ)) 1 ∧
      ∑' n, mixingCoeff (condKernel hc) lam (condMeasure lam c) n ≠ ∞ ∧
      IsSummablyL2Mixing (condKernel hc) lam ∧ IsUniversalPolicy lam (condKernel hc) ∧
      IsKernelErgodic (condKernel hc) lam := by
  obtain ⟨x₀⟩ : Nonempty X := Measure.nonempty_of_neZero lam
  obtain ⟨hp, -, h1, h2, h3⟩ := hc.uniform x₀ hac hcA
  have hZ := hc.integral_pos (lam := lam) (mul_pos hp ha) (le_sum_of_mul_le (c := c) h1 h2) h3
  have hA : 0 < A := ha.trans_le ((hac ⟨0, hc.pos x₀⟩ x₀).trans (hcA _ x₀))
  have hb := condMeasure_bounds (lam := lam) hc ha hac hcA
  have hT := normGap_condKernel hc hΦ ha hac hcA hr
  have hlt : 1 - a / A * (1 - r) < 1 := by
    have := mul_pos (div_pos ha hA) (sub_pos.2 hr1)
    linarith
  have h0 : 0 ≤ 1 - a / A * (1 - r) := (norm_nonneg
    (transferOp₀ (condKernel hc) (condMeasure lam c) (invariant_condMeasure hc hΦ))).trans hT
  have hac' := Measure.absolutelyContinuous_of_le_smul hb.2
  have hca' := dirichlet_lam_ac (div_pos ha hA) hb.1
  have hsum : ∑' n, mixingCoeff (condKernel hc) lam (condMeasure lam c) n ≠ ∞ := by
    refine dirichlet_tsum_ne_top_of_le_geometric (sq_nonneg _) (pow_lt_one₀ h0 hlt two_ne_zero)
      (K := (A / a) ^ 2) fun n => ?_
    rw [← pow_mul]
    exact mixingCoeff_condKernel_le hc hΦ ha hac hcA hr n
  have hmix : IsSummablyL2Mixing (condKernel hc) lam :=
    ⟨condMeasure lam c, invariant_condMeasure hc hΦ, hac', hca', hsum⟩
  exact ⟨isProbabilityMeasure_condMeasure hc hZ.ne', isReversible_condKernel hc hΦ, hb, hac', hca',
    hT, hlt, (spectralRadiusLt_condKernel_iff hc hΦ 1).2 ⟨one_pos, lt_of_le_of_lt hT hlt⟩, hsum,
    hmix, isUniversalPolicy_of_isSummablyL2Mixing lam _ hmix,
    isKernelErgodic_of_isSummablyL2Mixing lam _ hmix⟩

/-- **(1), (4), (5) for a softmax head with edge-symmetric logits** `s_{bar i}(Φᵢ x) = sᵢ(x)`,
`|sᵢ| ≤ B`: every EGF policy `π` with weights `exp sᵢ/∑ⱼ exp sⱼ` satisfies
`‖T‖ ≤ 1 − e^{−2B}(1 − r)` on `L²₀(λ̂)`, `λ̂ = condMeasure λ (exp ∘ s)`,
`γₙ ≤ e^{4B}(1 − e^{−2B}(1 − r))^{2n}`, and is summably `L²`-mixing, universal and ergodic. -/
theorem mixing_universal_softmax {π : Kernel X X} [IsMarkovKernel π]
    {s : Fin p → X → ℝ} {B : ℝ}
    (hbar : Function.Involutive bar) (hsymm : ∀ i x, Φ (bar i) x = (Φ i).symm x)
    (hs : ∀ i, Measurable (s i)) (hedge : ∀ i x, s (bar i) (Φ i x) = s i x)
    (hB : ∀ i x, |s i x| ≤ B)
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) fun i x => Real.exp (s i x) / ∑ j, Real.exp (s j x))
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hr1 : r < 1)
    (hr : NormGap (markovOp₀ ℝ (fun _ : Fin p => (1 / p : ℝ)) hΦ) r) :
    ∃ hinv : (condMeasure lam fun i x => Real.exp (s i x)).bind π
        = condMeasure lam fun i x => Real.exp (s i x),
      NormGap (transferOp₀ π (condMeasure lam fun i x => Real.exp (s i x)) hinv)
        (1 - Real.exp (-(2 * B)) * (1 - r)) ∧
      (∀ n, mixingCoeff π lam (condMeasure lam fun i x => Real.exp (s i x)) n
        ≤ ENNReal.ofReal (Real.exp (4 * B) *
            (1 - Real.exp (-(2 * B)) * (1 - r)) ^ (2 * n))) ∧
      IsSummablyL2Mixing π lam ∧ IsUniversalPolicy lam π ∧ IsKernelErgodic π lam := by
  haveI : NeZero p := ⟨by
    rintro rfl
    obtain ⟨x⟩ := Measure.nonempty_of_neZero lam
    simpa using hπ.weight_sum x⟩
  have hc := isConductanceFamily_exp hbar hsymm hs hedge
  obtain rfl : π = condKernel hc := hπ.eq_condKernel hc
  have h1 : ∀ i x, Real.exp (-B) ≤ Real.exp (s i x) := fun i x =>
    Real.exp_le_exp.2 (abs_le.1 (hB i x)).1
  have h2 : ∀ i x, Real.exp (s i x) ≤ Real.exp B := fun i x =>
    Real.exp_le_exp.2 (abs_le.1 (hB i x)).2
  have e : Real.exp (-B) / Real.exp B = Real.exp (-(2 * B)) := by
    rw [← Real.exp_sub]; congr 1; ring
  have e' : (Real.exp B / Real.exp (-B)) ^ 2 = Real.exp (4 * B) := by
    rw [← Real.exp_sub, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hT := normGap_condKernel hc hΦ (Real.exp_pos _) h1 h2 hr
  have hγ := mixingCoeff_condKernel_le hc hΦ (Real.exp_pos _) h1 h2 hr
  rw [e] at hT
  simp only [e, e'] at hγ
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ :=
    mixing_universal_condKernel hc hΦ (Real.exp_pos _) h1 h2 hr1 hr
  exact ⟨invariant_condMeasure hc hΦ, hT, hγ, h⟩

end Consequences

/-! ## An instance with non-constant conductances and `λ̂ ≠ λ` on `ZMod 3` -/

namespace ConductanceZMod3

/-- The conductance of the edge `{x, x + 1}`: `1, 1, 2` for `{0,1}, {1,2}, {2,0}`. -/
def edge : ZMod 3 → ℝ := fun x => if x = 2 then 2 else 1

/-- The conductances of the moves `x ↦ x + 1` (edge `{x, x + 1}`) and `x ↦ x − 1` (edge
`{x − 1, x}`). -/
def cond : Fin 2 → ZMod 3 → ℝ := ![edge, fun x => edge (x - 1)]

/-- The involution exchanging the two moves. -/
def bar : Fin 2 → Fin 2 := ![1, 0]

/-- `bar` is an involution. -/
theorem bar_involutive : Function.Involutive bar := by
  intro i; fin_cases i <;> rfl

/-- `Φ_{bar i} = Φᵢ⁻¹`. -/
theorem moves_bar : ∀ i x, AlphaCycle3.moves (bar i) x = (AlphaCycle3.moves i).symm x := by
  intro i x
  fin_cases i <;> rfl

/-- `1 ≤ edge ≤ 2`. -/
theorem edge_mem (x : ZMod 3) : 1 ≤ edge x ∧ edge x ≤ 2 := by
  unfold edge; split_ifs <;> norm_num

/-- `1 ≤ cᵢ`. -/
theorem one_le_cond : ∀ i x, 1 ≤ cond i x := by
  intro i x
  fin_cases i
  · exact (edge_mem x).1
  · exact (edge_mem (x - 1)).1

/-- `cᵢ ≤ 2`. -/
theorem cond_le_two : ∀ i x, cond i x ≤ 2 := by
  intro i x
  fin_cases i
  · exact (edge_mem x).2
  · exact (edge_mem (x - 1)).2

/-- The edge symmetry `c_{bar i}(Φᵢ x) = cᵢ(x)`. -/
theorem cond_edge_symm : ∀ i x, cond (bar i) (AlphaCycle3.moves i x) = cond i x := by
  intro i x
  fin_cases i
  · change edge (AlphaCycle3.moves 0 x - 1) = edge x
    rw [AlphaCycle3.moves_zero_apply, add_sub_cancel_right]
  · change edge (AlphaCycle3.moves 1 x) = edge (x - 1)
    rw [AlphaCycle3.moves_one_apply]

/-- The instance is a conductance family. -/
theorem isConductanceFamily : IsConductanceFamily bar AlphaCycle3.moves cond :=
  .of_le bar_involutive moves_bar (fun _ => measurable_of_countable _) one_pos one_le_cond
    cond_edge_symm

/-- **The policy**: `π(0) = ⅓δ₁ + ⅔δ₂`, `π(1) = ½δ₂ + ½δ₀`, `π(2) = ⅔δ₀ + ⅓δ₁`
(`condWeights_eq`). -/
def policy : Kernel (ZMod 3) (ZMod 3) := condKernel isConductanceFamily

/-- The policy is Markov. -/
instance isMarkovKernel_policy : IsMarkovKernel policy := isMarkovKernel_condKernel _

/-- `λ̂ = condMeasure λ c`. -/
def lamHat : Measure (ZMod 3) := condMeasure Cycle3.lam cond

/-- `∑c = (3, 2, 3)`. -/
theorem sum_cond (x : ZMod 3) : ∑ i, cond i x = if x = 1 then 2 else 3 := by
  rw [Fin.sum_univ_two]
  change edge x + edge (x - 1) = _
  rcases AlphaCycle3.zmod3_cases x with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [edge] <;> norm_num

/-- `Z = 8/3`. -/
theorem integral_sum_cond : ∫ x, ∑ i, cond i x ∂Cycle3.lam = 8 / 3 := by
  simp_rw [sum_cond]
  rw [Cycle3.integral_lam]
  simp (config := {decide := true})
  norm_num

/-- `π` puts the state-dependent weights `(1/3, 1/2, 2/3)` on `x ↦ x + 1`. -/
theorem condWeights_eq : condWeights cond 0 0 = 1 / 3 ∧ condWeights cond 0 1 = 1 / 2 ∧
    condWeights cond 0 2 = 2 / 3 := by
  simp only [condWeights, sum_cond]
  refine ⟨?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [cond, edge]

/-- **`λ̂{x} = (3, 2, 3)/8`**. -/
theorem lamHat_singleton : lamHat {0} = ENNReal.ofReal (3 / 8) ∧
    lamHat {1} = ENNReal.ofReal (2 / 8) ∧ lamHat {2} = ENNReal.ofReal (3 / 8) := by
  have h : ∀ x, lamHat {x} = ENNReal.ofReal (condDensity Cycle3.lam cond x / 3) := fun x => by
    rw [lamHat, condMeasure, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
      Cycle3.lam_singleton, div_eq_mul_inv,
      ENNReal.ofReal_mul (isConductanceFamily.condDensity_nonneg _ x),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_ofNat]
  simp only [h, condDensity, integral_sum_cond]
  simp only [sum_cond]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> simp (config := {decide := true}) <;> norm_num

/-- `λ̂ ≠ λ`. -/
theorem lamHat_ne_lam : lamHat ≠ Cycle3.lam := by
  intro h
  have h0 := congrArg (fun m : Measure (ZMod 3) => (m {0}).toReal) h
  simp only [lamHat_singleton.1, Cycle3.lam_singleton] at h0
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h0
  norm_num at h0

/-- **`λ` is not invariant**: `S_α(0) = 2/3 + 1/2 = 7/6`. -/
theorem bind_policy_ne : Cycle3.lam.bind policy ≠ Cycle3.lam := by
  intro h
  have h0 := Cycle3.ae_lam_iff.1 (((isEGFPolicy_condKernel
    isConductanceFamily).invariant_iff_isLambdaPreserving
      AlphaCycle3.measurePreserving_moves).1 h) 0
  rw [weightPushSum, Fin.sum_univ_two, AlphaCycle3.moves_zero_symm, AlphaCycle3.moves_one_symm,
    Pi.one_apply] at h0
  simp only [condWeights, sum_cond] at h0
  simp (config := {decide := true}) [cond, edge] at h0
  norm_num at h0

/-- `‖P_u‖ ≤ 1/2` on `L²₀(λ)`, `u = (1/2, 1/2)` (`DirichletZMod3.normGap_markovOp₀`). -/
theorem normGap_uniform : NormGap (markovOp₀ ℝ (fun _ : Fin 2 => (1 / (2 : ℕ) : ℝ))
    AlphaCycle3.measurePreserving_moves) (1 / 2) := by
  have e : (fun _ : Fin 2 => (1 / (2 : ℕ) : ℝ)) = DirichletZMod3.w := by
    funext i; simp [DirichletZMod3.w]
  rw [e]
  exact DirichletZMod3.normGap_markovOp₀

/-- `λ̂π = λ̂`. -/
theorem invariant_lamHat : lamHat.bind policy = lamHat :=
  invariant_condMeasure isConductanceFamily AlphaCycle3.measurePreserving_moves

/-- `λ̂` is finite. -/
instance isFiniteMeasure_lamHat : IsFiniteMeasure lamHat := isFiniteMeasure_condMeasure _ _

/-- **`‖T‖ ≤ 3/4`** on `L²₀(λ̂)`: `1 − (1/2)(1 − 1/2)`. -/
theorem normGap_transferOp₀ : NormGap (transferOp₀ policy lamHat invariant_lamHat) (3 / 4) := by
  have h := normGap_condKernel isConductanceFamily AlphaCycle3.measurePreserving_moves one_pos
    one_le_cond cond_le_two normGap_uniform
  have e : (1 - 1 / 2 * (1 - 1 / 2) : ℝ) = 3 / 4 := by norm_num
  rwa [e] at h

/-- `γₙ ≤ 4 (3/4)^{2n}`. -/
theorem mixingCoeff_le (n : ℕ) : mixingCoeff policy Cycle3.lam lamHat n
    ≤ ENNReal.ofReal (4 * (3 / 4) ^ (2 * n)) := by
  have h := mixingCoeff_condKernel_le isConductanceFamily AlphaCycle3.measurePreserving_moves
    one_pos one_le_cond cond_le_two normGap_uniform n
  have e : (1 - 1 / 2 * (1 - 1 / 2) : ℝ) = 3 / 4 := by norm_num
  have e' : ((2 / 1) ^ 2 : ℝ) = 4 := by norm_num
  rwa [e, e'] at h

/-- The logits `sᵢ = log cᵢ` of the instance: `exp ∘ s = c`. -/
theorem exp_log_cond : (fun i x => Real.exp (Real.log (cond i x))) = cond := by
  funext i x
  exact Real.exp_log (one_pos.trans_le (one_le_cond i x))

/-- `|log cᵢ| ≤ log 2`. -/
theorem abs_log_cond_le : ∀ i x, |Real.log (cond i x)| ≤ Real.log 2 := fun i x => by
  rw [abs_of_nonneg (Real.log_nonneg (one_le_cond i x))]
  exact Real.log_le_log (one_pos.trans_le (one_le_cond i x)) (cond_le_two i x)

/-- **The softmax form on the instance**: the same policy is the softmax of the non-constant
edge-symmetric logits `log cᵢ`, `B = log 2`, and `mixing_universal_softmax` gives
`‖T‖ ≤ 1 − e^{−2 log 2}(1 − 1/2) = 7/8` (weaker than `3/4`: the logits lie in `[0, log 2]`, not
centred). -/
theorem softmax_normGap :
    IsEGFPolicy policy (fun i => ⇑(AlphaCycle3.moves i))
        (fun i x => Real.exp (Real.log (cond i x)) / ∑ j, Real.exp (Real.log (cond j x))) ∧
      ∃ hinv : (condMeasure Cycle3.lam fun i x => Real.exp (Real.log (cond i x))).bind policy
          = condMeasure Cycle3.lam fun i x => Real.exp (Real.log (cond i x)),
        NormGap (transferOp₀ policy
          (condMeasure Cycle3.lam fun i x => Real.exp (Real.log (cond i x))) hinv) (7 / 8) := by
  have hπ : IsEGFPolicy policy (fun i => ⇑(AlphaCycle3.moves i))
      (fun i x => Real.exp (Real.log (cond i x)) / ∑ j, Real.exp (Real.log (cond j x))) := by
    have e : (fun i x => Real.exp (Real.log (cond i x)) / ∑ j, Real.exp (Real.log (cond j x)))
        = condWeights cond := congrArg condWeights exp_log_cond
    rw [e]
    exact isEGFPolicy_condKernel isConductanceFamily
  refine ⟨hπ, ?_⟩
  obtain ⟨hinv, h, -⟩ := mixing_universal_softmax (lam := Cycle3.lam) (s := fun i x =>
    Real.log (cond i x)) bar_involutive moves_bar (fun _ => measurable_of_countable _)
    (fun i x => by rw [cond_edge_symm]) abs_log_cond_le hπ AlphaCycle3.measurePreserving_moves
    (by norm_num : (1 / 2 : ℝ) < 1) normGap_uniform
  refine ⟨hinv, ?_⟩
  have e : (1 - Real.exp (-(2 * Real.log 2)) * (1 - 1 / 2) : ℝ) = 7 / 8 := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log two_pos]; norm_num
  rwa [e] at h

/-- **The non-vacuity witness, bundled**: on `ZMod 3` with the moves `x ± 1` and the edge
conductances `1, 1, 2`, every hypothesis of `mixing_universal_condKernel` holds with `a = 1`,
`A = 2`, `r = 1/2` (the first block); the conductances and the weights are not constant; `λ` is not
invariant and `λ̂ = (3, 2, 3)/8 ≠ λ`; and the conclusions hold. -/
theorem witness :
    -- the hypotheses
    (Function.Involutive bar ∧
      (∀ i x, AlphaCycle3.moves (bar i) x = (AlphaCycle3.moves i).symm x) ∧
      (∀ i, Measurable (cond i)) ∧
      (∀ i x, cond (bar i) (AlphaCycle3.moves i x) = cond i x) ∧
      (∀ i, MeasurePreserving (AlphaCycle3.moves i) Cycle3.lam Cycle3.lam) ∧
      (∀ i x, 1 ≤ cond i x) ∧ (∀ i x, cond i x ≤ 2) ∧
      NormGap (markovOp₀ ℝ (fun _ : Fin 2 => (1 / (2 : ℕ) : ℝ))
        AlphaCycle3.measurePreserving_moves) (1 / 2)) ∧
    -- non-degeneracy
    (cond 0 0 = 1 ∧ cond 0 2 = 2 ∧ condWeights cond 0 0 = 1 / 3 ∧ condWeights cond 0 1 = 1 / 2 ∧
      condWeights cond 0 2 = 2 / 3 ∧ Cycle3.lam.bind policy ≠ Cycle3.lam ∧
      lamHat {0} = ENNReal.ofReal (3 / 8) ∧ lamHat {1} = ENNReal.ofReal (2 / 8) ∧
      lamHat {2} = ENNReal.ofReal (3 / 8) ∧ lamHat ≠ Cycle3.lam) ∧
    -- the conclusions
    IsEGFPolicy policy (fun i => ⇑(AlphaCycle3.moves i)) (condWeights cond) ∧
      IsProbabilityMeasure lamHat ∧ lamHat.bind policy = lamHat ∧
      Kernel.IsReversible policy lamHat ∧
      NormGap (transferOp₀ policy lamHat invariant_lamHat) (3 / 4) ∧
      (∀ n, mixingCoeff policy Cycle3.lam lamHat n ≤ ENNReal.ofReal (4 * (3 / 4) ^ (2 * n))) ∧
      IsSummablyL2Mixing policy Cycle3.lam ∧ IsUniversalPolicy Cycle3.lam policy ∧
      IsKernelErgodic policy Cycle3.lam := by
  obtain ⟨h1, h2, -, -, -, -, -, -, -, h3⟩ := mixing_universal_condKernel isConductanceFamily
    AlphaCycle3.measurePreserving_moves one_pos one_le_cond cond_le_two
    (by norm_num : (1 / 2 : ℝ) < 1) normGap_uniform
  exact ⟨⟨bar_involutive, moves_bar, fun _ => measurable_of_countable _, cond_edge_symm,
      AlphaCycle3.measurePreserving_moves, one_le_cond, cond_le_two, normGap_uniform⟩,
    ⟨by simp (config := {decide := true}) [cond, edge], by simp [cond, edge], condWeights_eq.1,
      condWeights_eq.2.1, condWeights_eq.2.2, bind_policy_ne, lamHat_singleton.1,
      lamHat_singleton.2.1, lamHat_singleton.2.2, lamHat_ne_lam⟩,
    isEGFPolicy_condKernel _, h1, invariant_lamHat, h2, normGap_transferOp₀, mixingCoeff_le, h3⟩

end ConductanceZMod3

end

end EGF
