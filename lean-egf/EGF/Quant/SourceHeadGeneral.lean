import EGF.Quant.SourceHead
import EGF.Quant.LowerBound
import EGF.Quant.UniformLog

/-!
# One scalar head from any bounded source: `ε`-universal in `O(M₀ log(M₀ + M₁))` steps, an outflow mass of order `M₀` at least, and no exactness

`theo:backward_policy` — `main.tex:733` (statement `main.tex:733–739`, setting `main.tex:731–732`,
proof `main.tex:740–766`)

Target `T-egf-quant-source-head-general`. The label is not marked: see SCOPE.

> Let $(\ForwardPolicyStar,\Foutstar)$ as above, the induced Generative Flow on $\Statespace$ has
> a backward star policy given by
> $\BackwardPolicy^*(s) = \sum_{i=1}^p\backwardalpha^i(s) \delta_{\Phi_i^{-1}(s)}$
> (`main.tex:733–735`)

`EGF/Quant/SourceHead.lean` freezes the backward weights to constants `wᵢ` and takes one function
`V ≥ 0`: `αᵢ = wᵢ V∘Φᵢ/PV`, `F_out = (PV)λ`, `F_in = Vλ`, `P u = ∑ᵢ wᵢ u∘Φᵢ` (`EGF.sourceFlow`).
There the source is `λ`; here it is any `f₀λ`, `f₀ ≤ M₀`.

**Hypotheses.** (S) `λ` a probability; `Φ₁, …, Φ_p` measurable bijections with measurable inverse,
preserving `λ`; constants `wᵢ ≥ 0`, `∑ wᵢ = 1`; no closure under inversion. (N) `‖P‖ ≤ 1 − g` on
`L²₀(λ)`, `g > 0`. **Convention**: `ε` bounds the total defect `δF_init(𝒮) + δF_term(𝒮)`, on both
sides; `TV = tvDist` is half the mass of the difference, and total defect `≤ ε` gives
`TV(s_τ, F_term) ≤ ε`.

## What is proved (no `sorry`)

| | |
|---|---|
| **`isQuantSampler_sourceFlow_pair`** | (1) **principal.** (S), (N), densities `0 ≤ f₀ ≤ M₀`, `0 ≤ f₁ ≤ M₁` of integral `1`, `ψ = f₁ − f₀`, `a ≥ 0`, `(1 − g)ᵀ‖ψ‖₂ ≤ ε`, `V = a + T M₀ + ∑_{t<T} Pᵗψ` (`pairHead`): from `f₀λ`, total defect `≤ ε` to `f₁λ`, `F_out(𝒮) = a + T M₀`, `𝔼τ ≤ 1 + ε/2 + a + T M₀` |
| `sourceHead_pair_steering` | (1) `T = ⌈log((√(M₀ − 1) + √(M₁ − 1))/ε)/g⌉`, any probabilities `ν₀ ≤ M₀λ`, `ν₁ ≤ M₁λ`, `a ≤ V ≤ a + T(M₀ + M₁)`; `pairHead_one`: at `f₀ = 1` the head of `SourceHead.lean` |
| **`sourceHeadFamily_isUniversalFamilyEps`** | (2) (S), (N): `IsUniversalFamilyEps` for the source-head family |
| `GenerativeFlow.errors_reverse`, `GenerativeFlow.leastTime_backward_le` | (3) a flow and its reversal `(B, F_in)` have the same total defect, so, between probabilities, the least `𝔼τ` of `B` from `F_term` to within `ε` of `F_init` is `≤ F_out(𝒮) + 1 + ε/2`; any flow, any Markov backward policy `B` |
| `torus_outflow_ge_of_backward`, `torus_sourceFlow_outflow_ge` | (3) `𝕋^d`, source `torusTarget d M₀`, target `λ`, any `λ`-preserving Markov backward policy, so any source head, any translation, `M₀ ≥ 1`, `0 ≤ ε ≤ 1`: `F_out(𝕋^d) ≥ (1 − ε)²M₀/2 + (1 − ε)/2 − 1 − ε/2` |
| `square_sourceFlow_outflow_ge`, `square_sourceFlow_outflow_ge_log` | (3) minimal four moves, **zero translations**, source `squareTarget M₀`, target `λ`: `F_out(𝕋²) ≥ 4M₀(1 − ε − 1/M₀)² + (1 − ε − 1/M₀)/2 − ε/2` for `M₀ ≥ 1`, `0 ≤ ε ≤ 1 − 1/M₀`; and `≥ M₀ log(1/ε)/20 − 1 − ε/2` for `ε ≤ M₀⁻¹²`, `M₀ ≥ 20` |
| `square_sourceFlow_not_isFlowMatching` | (4) minimal four moves, **zero translations**, `M₀ ≥ 9.06`, any integrable `V ≥ 0`: no source-head flow is exactly flow matching from `squareTarget M₀` to `λ` |
| **`minimalSourceHeads_eps_universal_not_exact`** | (2), (4) minimal four moves, **every** translation: `IsUniversalFamilyEps` and not `IsUniversalFamily` |
| `minimalMoves_sourceHead_pair`, `minimalSourceHeads_outflow_two_sided`, `sourceHead_pair_thousand` | `𝕋²` in numbers; at `M₀ = 1000`, `ε = 1/100`, target `λ`: an outflow mass `417000.001` suffices (band, every translation), `489.5` (band) and `3912.9` (square, zero translations) are needed |
| `sourceHead_pair_instance` | every hypothesis of the principal theorem at one pair: `squareTarget 10` to `torusTarget 2 10`, `T = 331`, `ε = 1/100`, `𝔼τ ≤ 3311.006` |

## Hypothesis checklist

| printed, or roadmap | here |
|---|---|
| `𝒮` a manifold, `Φᵢ` diffeomorphisms | ⚠ weakened: measurable space, measurable bijections |
| `λ ≪` Lebesgue | ⚠ strengthened: `λ` a probability preserved by the moves |
| forward weights given, `βⁱ` computed | ⚠ changed: `β = w` constant and `f_in = V` given, `α` computed |
| (none) | ⚠ added in (1), (2): (N), discharged for the minimal four moves; bounded densities |
| roadmap (3): source-head flows | ⚠ weakened: any flow with a `λ`-preserving Markov backward policy |
| roadmap (4): zero translations | ✓ explicit pair at zero translations; non-universality at every translation |

## SCOPE (disclosed)

Not marked: the printed theorem is certified in `EGF/BackwardPolicy.lean`; this is its special case
of constant `β`. No printed statement is contradicted; no corrections entry. **(3) bounds the mass
`F_out(𝒮)`**, the quantity of the paper's bound on `𝔼τ` (`main.tex:178–190`), **not `𝔼τ` of the flow
itself**: a flow may carry circulation its sampler does not follow, and no lower bound on that `𝔼τ`
is proved here. The upper bound has a factor `log(M₀ + M₁)` that the lower bounds in `M₀` alone do
not match; for the square at zero translations, in the ranges of `square_sourceFlow_outflow_ge_log`,
the order `M₀ log(1/ε)` is that of the upper bound (`minimalMoves_sourceHead_pair`); the constants
differ.
**(4) excludes** exact flow matching only, by a finite outflow (`V` integrable), at zero
translations and `M₀ ≥ 9.06` for the explicit pair; at the other translations the failing pair
is not exhibited (source `λ`, a target of density in `[0, 2]`) and depends on `b`.
Families whose translations or weights `w` vary are not excluded. `V` depends on the pair;
nothing says that training finds it. `S²` is not treated: no unconditional gap is in the library.
**Prior work** (`references/egf-spectral-gap/SYNTHESIS.md`, Q13): on a standard Borel space the
approximation in (2) is a case of brunswic2026universality (preprint, v1, Theorems 8 and 20, at
`p = 2`), which assumes a finite mixing sum, here at most `1/g` by (N), and states no length. What
(1) adds is an explicit bounded `V`, the outflow mass and the bound on `𝔼τ`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-source-head-general` (`papers/egf/programme/roadmap.toml`). Nothing from GFNBounds.
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

noncomputable section

/-! ## (1) From any source of bounded density -/

section Pointwise

variable {X : Type*} {p : ℕ} {w : Fin p → ℝ} {Φ : Fin p → X → X}

/-- **The source head of a pair of densities** `f₀ ≤ M₀`, `f₁`: with `ψ = f₁ − f₀`,
`V = a + T M₀ + ∑_{t<T} Pᵗψ`. -/
def pairHead (w : Fin p → ℝ) (Φ : Fin p → X → X) (f₀ f₁ : X → ℝ) (a M₀ : ℝ) (T : ℕ) : X → ℝ :=
  seriesHead w Φ (fun x => f₁ x - f₀ x) (a + T * M₀) T

/-- `Pᵗ` keeps two-sided bounds, of any sign. -/
theorem headIter_bounds (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {ψ : X → ℝ} {m m' : ℝ}
    (h0 : ∀ x, m ≤ ψ x) (h1 : ∀ x, ψ x ≤ m') (t : ℕ) (x : X) :
    m ≤ headIter w Φ ψ t x ∧ headIter w Φ ψ t x ≤ m' := by
  induction t generalizing x with
  | zero => exact ⟨h0 x, h1 x⟩
  | succ t ih =>
    rw [headIter_succ]
    exact ⟨le_headAvg hw0 hw1 (fun y => (ih y).1) x, headAvg_le hw0 hw1 (fun y => (ih y).2) x⟩

/-- `a ≤ V ≤ a + T(M₀ + M₁)`, everywhere, for `0 ≤ f₀ ≤ M₀` and `0 ≤ f₁ ≤ M₁`. -/
theorem pairHead_mem (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {f₀ f₁ : X → ℝ} {M₀ M₁ : ℝ}
    (h00 : ∀ x, 0 ≤ f₀ x) (h0M : ∀ x, f₀ x ≤ M₀) (h10 : ∀ x, 0 ≤ f₁ x) (h1M : ∀ x, f₁ x ≤ M₁)
    (a : ℝ) (T : ℕ) (x : X) :
    a ≤ pairHead w Φ f₀ f₁ a M₀ T x ∧ pairHead w Φ f₀ f₁ a M₀ T x ≤ a + T * (M₀ + M₁) := by
  have h := headIter_bounds (Φ := Φ) (ψ := fun x => f₁ x - f₀ x) (m := -M₀) (m' := M₁) hw0 hw1
    (fun y => by linarith [h0M y, h10 y]) (fun y => by linarith [h00 y, h1M y])
  have hl := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => (h t x).1
  have hu := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => (h t x).2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hl hu
  rw [pairHead, seriesHead]
  constructor <;> linarith

/-- **The Poisson equation up to `Pᵀψ`**, `ψ = f₁ − f₀`: `f₁ + PV = f₀ + V + Pᵀψ`, everywhere. -/
theorem add_headAvg_pairHead (hw1 : ∑ i, w i = 1) (f₀ f₁ : X → ℝ) (a M₀ : ℝ) (T : ℕ) (x : X) :
    f₁ x + headAvg w Φ (pairHead w Φ f₀ f₁ a M₀ T) x
      = f₀ x + pairHead w Φ f₀ f₁ a M₀ T x + headIter w Φ (fun y => f₁ y - f₀ y) T x := by
  have h := add_headAvg_seriesHead (Φ := Φ) (f := fun x => f₁ x - f₀ x) hw1 (a + T * M₀) T x
  rw [pairHead]
  linarith

/-- At `f₀ = 1`, `M₀ = 1` this is the head `a + ∑_{t<T} Pᵗf₁` of `EGF.isQuantSampler_sourceFlow`. -/
theorem pairHead_one (hw1 : ∑ i, w i = 1) (f : X → ℝ) (a : ℝ) (T : ℕ) :
    pairHead w Φ (fun _ => 1) f a 1 T = seriesHead w Φ f a T := by
  have h : ∀ t x, headIter w Φ (fun y => f y - 1) t x = headIter w Φ f t x - 1 := fun t => by
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro x
      rw [headIter_succ, headIter_succ]
      simp only [headAvg, ih, mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
  funext x
  simp only [pairHead, seriesHead, h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  ring

end Pointwise

/-- `tvMass (uλ) (vλ) ≤ ∫ |u − v| dλ` for real measurable `u, v ≥ 0`. -/
theorem tvMass_withDensity_ofReal_le {X : Type*} [MeasurableSpace X] (lam : Measure X)
    {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v) (hu0 : ∀ x, 0 ≤ u x)
    (hv0 : ∀ x, 0 ≤ v x) :
    tvMass (lam.withDensity fun x => ENNReal.ofReal (u x))
      (lam.withDensity fun x => ENNReal.ofReal (v x))
      ≤ ∫⁻ x, ENNReal.ofReal |u x - v x| ∂lam := by
  refine (tvMass_withDensity_le lam hu.ennreal_ofReal hv.ennreal_ofReal).trans
    (lintegral_mono fun x => ?_)
  simp only
  rw [← ENNReal.ofReal_sub _ (hv0 x), ← ENNReal.ofReal_sub _ (hu0 x)]
  rcases le_total (u x) (v x) with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_of_nonpos (sub_nonpos.2 h),
      neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]

section Upper

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {lam : Measure X} [IsProbabilityMeasure lam]
  {w : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)

/-- **`‖Pᵀψ‖₁ ≤ rᵀ‖ψ‖₂`** for `ψ ∈ L²(λ)` of integral `0`, under `‖P‖ ≤ r` on `L²₀(λ)`. -/
theorem lintegral_abs_headIter_le {ψ : X → ℝ} (hψ : MemLp ψ 2 lam) (hψ0 : ∫ x, ψ x ∂lam = 0)
    {r : ℝ} (hr : NormGap (markovOp₀ ℝ w hΦ) r) (T : ℕ) :
    ∫⁻ x, ENNReal.ofReal |headIter w (fun i => ⇑(Φ i)) ψ T x| ∂lam
      ≤ ENNReal.ofReal (r ^ T * (eLpNorm ψ 2 lam).toReal) := by
  set φ : L2Zero ℝ lam := ⟨hψ.toLp ψ, toLp_mem_L2Zero hψ hψ0⟩ with hφdef
  have hφ : (φ : X → ℝ) =ᵐ[lam] ψ := hψ.coeFn_toLp
  have hn : ‖φ‖ = (eLpNorm ψ 2 lam).toReal := Lp.norm_toLp ψ hψ
  have key : ∀ t : ℕ, ((markovOp₀ ℝ w hΦ ^ t) φ : X → ℝ)
      =ᵐ[lam] headIter w (fun i => ⇑(Φ i)) ψ t := fun t => by
    induction t with
    | zero => simpa [headIter] using hφ
    | succ t ih =>
      have h1 : ∀ᵐ x ∂lam, ∀ i, ((markovOp₀ ℝ w hΦ ^ t) φ : X → ℝ) (Φ i x)
          = headIter w (fun i => ⇑(Φ i)) ψ t (Φ i x) :=
        ae_all_iff.2 fun i => (hΦ i).quasiMeasurePreserving.ae ih
      rw [pow_succ', mul_apply_eq_comp]
      filter_upwards [h1, coeFn_markovOp₀_real hΦ ((markovOp₀ ℝ w hΦ ^ t) φ)] with x h2 h3
      rw [h3, headIter_succ, headAvg]
      simp only [h2]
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
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        ((norm_markovOp₀_pow_apply_le hΦ hr T φ).trans (le_of_eq (by rw [hn])))

/-- **`‖f₁ − f₀‖₂ ≤ √(M₀ − 1) + √(M₁ − 1)`** for probability densities `f₀ ≤ M₀`, `f₁ ≤ M₁`. -/
theorem eLpNorm_sub_le_sqrt {f₀ f₁ : X → ℝ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    {M₀ M₁ : ℝ≥0} (h00 : ∀ x, 0 ≤ f₀ x) (h0M : ∀ x, f₀ x ≤ M₀) (h01 : ∫ x, f₀ x ∂lam = 1)
    (h10 : ∀ x, 0 ≤ f₁ x) (h1M : ∀ x, f₁ x ≤ M₁) (h11 : ∫ x, f₁ x ∂lam = 1) :
    (eLpNorm (fun x => f₁ x - f₀ x) 2 lam).toReal ≤ Real.sqrt (M₀ - 1) + Real.sqrt (M₁ - 1) := by
  have key : ∀ {f : X → ℝ} {M : ℝ≥0}, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ M) →
      ∫ x, f x ∂lam = 1 → ∃ φ : L2Zero ℝ lam, (φ : X → ℝ) =ᵐ[lam] (fun x => f x - 1) ∧
        ‖φ‖ ≤ Real.sqrt (M - 1) := by
    intro f M hf h0 hM h1
    obtain ⟨hP, hle⟩ := withDensity_spec (lam := lam) hf h0 hM h1
    obtain ⟨φ, a1, -, a3⟩ := exists_centredDensity hle
    refine ⟨φ, ?_, a3⟩
    filter_upwards [a1, Measure.rnDeriv_withDensity lam hf.ennreal_ofReal] with x h1 h2
    rw [h1, h2, ENNReal.toReal_ofReal (h0 x)]
  obtain ⟨φ₀, a0, b0⟩ := key hf₀ h00 h0M h01
  obtain ⟨φ₁, a1, b1⟩ := key hf₁ h10 h1M h11
  have e : (fun x => f₁ x - f₀ x) =ᵐ[lam] ((φ₁ - φ₀ : L2Zero ℝ lam) : X → ℝ) := by
    filter_upwards [a0, a1, Lp.coeFn_sub (φ₁ : Lp ℝ 2 lam) (φ₀ : Lp ℝ 2 lam)] with x c0 c1 c2
    rw [Submodule.coe_sub, c2, Pi.sub_apply, c0, c1]
    ring
  rw [eLpNorm_congr_ae e, ← Lp.norm_def, ← Submodule.coe_norm]
  exact (norm_sub_le _ _).trans (by linarith)

section Main

variable {f₀ f₁ : X → ℝ} {M₀ M₁ : ℝ≥0}

/-- `V = a + T M₀ + ∑_{t<T} Pᵗψ` is an admissible source head for `a ≥ 0`. -/
theorem isSourceHead_pairHead (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (h00 : ∀ x, 0 ≤ f₀ x) (h0M : ∀ x, f₀ x ≤ M₀) (h10 : ∀ x, 0 ≤ f₁ x)
    (h1M : ∀ x, f₁ x ≤ M₁) {a : ℝ} (ha : 0 ≤ a) (T : ℕ) :
    IsSourceHead lam (pairHead w (fun i => ⇑(Φ i)) f₀ f₁ a M₀ T) :=
  .of_bounds (measurable_seriesHead (hf₁.sub hf₀) _ T)
    (fun x => ha.trans (pairHead_mem hw0 hw1 h00 h0M h10 h1M a T x).1)
    fun x => (pairHead_mem hw0 hw1 h00 h0M h10 h1M a T x).2

include hΦ in
/-- `∫ V dλ = a + T M₀`, exactly: every `Pᵗψ` has integral `0`. -/
theorem integral_pairHead (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (h00 : ∀ x, 0 ≤ f₀ x) (h0M : ∀ x, f₀ x ≤ M₀) (h01 : ∫ x, f₀ x ∂lam = 1)
    (h10 : ∀ x, 0 ≤ f₁ x) (h1M : ∀ x, f₁ x ≤ M₁) (h11 : ∫ x, f₁ x ∂lam = 1) (a : ℝ) (T : ℕ) :
    ∫ x, pairHead w (fun i => ⇑(Φ i)) f₀ f₁ a M₀ T x ∂lam = a + T * M₀ := by
  have hb := headIter_bounds (Φ := fun i => ⇑(Φ i)) (ψ := fun x => f₁ x - f₀ x) (m := -(M₀ : ℝ))
    (m' := M₁) hw0 hw1 (fun y => by linarith [h0M y, h10 y]) (fun y => by linarith [h00 y, h1M y])
  have hi : ∀ t, Integrable (headIter w (fun i => ⇑(Φ i)) (fun x => f₁ x - f₀ x) t) lam := fun t =>
    Integrable.of_bound (measurable_headIter (hf₁.sub hf₀) t).aestronglyMeasurable (M₀ + M₁ : ℝ)
      (ae_of_all _ fun x => by
        have := hb t x
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [M₀.coe_nonneg, M₁.coe_nonneg])
  have h1 : ∀ t, ∫ x, headIter w (fun i => ⇑(Φ i)) (fun x => f₁ x - f₀ x) t x ∂lam = 0 := by
    intro t
    induction t with
    | zero =>
      change ∫ x, (f₁ x - f₀ x) ∂lam = 0
      rw [integral_sub (IsSourceHead.of_bounds hf₁ h10 h1M).integrable
        (IsSourceHead.of_bounds hf₀ h00 h0M).integrable, h01, h11, sub_self]
    | succ t ih => rw [headIter_succ, integral_headAvg hΦ hw1 (hi t), ih]
  simp only [pairHead, seriesHead]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun t _ => hi t),
    integral_finsetSum _ fun t _ => hi t]
  simp [h1]

/-- **(1) From any source of bounded density to any target of bounded density, one scalar head and a
constant backward policy.** `λ` a probability, `Φᵢ` invertible `λ`-preserving moves, constants
`wᵢ ≥ 0` of sum `1`, `‖P‖ ≤ r` on `L²₀(λ)`, `P u = ∑ᵢ wᵢ u∘Φᵢ` (no closure under inversion). For
measurable `0 ≤ f₀ ≤ M₀`, `0 ≤ f₁ ≤ M₁` of integral `1`, `a ≥ 0`, `T` with `rᵀ‖f₁ − f₀‖₂ ≤ ε`, and
`V = a + T M₀ + ∑_{t<T} Pᵗ(f₁ − f₀)`, the flow of the source head `V`, run from `f₀λ`, has outflow
mass exactly `a + T M₀` and total defect `≤ ε` to `f₁λ`; `IsQuantSampler`: `τ < ∞` a.s.,
`𝔼τ ≤ a + T M₀ + 1 + ε/2`, `TV(s_τ, f₁λ) ≤ ε`, and the cost of stopping at any `t`. -/
theorem isQuantSampler_sourceFlow_pair (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {r : ℝ}
    (hr : NormGap (markovOp₀ ℝ w hΦ) r) (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (h00 : ∀ x, 0 ≤ f₀ x) (h0M : ∀ x, f₀ x ≤ M₀) (h01 : ∫ x, f₀ x ∂lam = 1)
    (h10 : ∀ x, 0 ≤ f₁ x) (h1M : ∀ x, f₁ x ≤ M₁) (h11 : ∫ x, f₁ x ∂lam = 1)
    {a : ℝ} (ha : 0 ≤ a) {T : ℕ} {ε : ℝ}
    (hT : r ^ T * (eLpNorm (fun x => f₁ x - f₀ x) 2 lam).toReal ≤ ε) :
    let F := sourceFlow hΦ hw0 hw1 (isSourceHead_pairHead (lam := lam) (Φ := Φ) hw0 hw1 hf₀ hf₁
      h00 h0M h10 h1M ha T)
    F.outflow Set.univ = ENNReal.ofReal (a + T * M₀) ∧
      IsQuantSampler F lam (lam.withDensity fun x => ENNReal.ofReal (f₀ x))
        (lam.withDensity fun x => ENNReal.ofReal (f₁ x)) (ENNReal.ofReal ε)
        (ENNReal.ofReal (a + T * M₀)) := by
  intro F
  obtain ⟨hP₀, -⟩ := withDensity_spec (lam := lam) hf₀ h00 h0M h01
  obtain ⟨hP₁, -⟩ := withDensity_spec (lam := lam) hf₁ h10 h1M h11
  have hV : IsSourceHead lam (pairHead w (fun i => ⇑(Φ i)) f₀ f₁ a M₀ T) :=
    isSourceHead_pairHead hw0 hw1 hf₀ hf₁ h00 h0M h10 h1M ha T
  have hout : F.outflow Set.univ = ENNReal.ofReal (a + T * M₀) := by
    rw [← integral_pairHead hΦ hw0 hw1 hf₀ hf₁ h00 h0M h01 h10 h1M h11 a T]
    exact sourceFlow_outflow_univ hΦ hw0 hw1 hV
  refine ⟨hout, isQuantSampler_of_errors_le F (withDensity_absolutelyContinuous _ _) hout.le ?_⟩
  have hbd : ∀ x, ‖f₁ x - f₀ x‖ ≤ (M₀ + M₁ : ℝ) := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h00 x, h0M x, h10 x, h1M x, M₀.coe_nonneg, M₁.coe_nonneg]
  have hψ : MemLp (fun x => f₁ x - f₀ x) 2 lam :=
    .of_bound (hf₁.sub hf₀).aestronglyMeasurable _ (ae_of_all _ hbd)
  have hψ0 : ∫ x, (f₁ x - f₀ x) ∂lam = 0 := by
    rw [integral_sub (IsSourceHead.of_bounds hf₁ h10 h1M).integrable
      (IsSourceHead.of_bounds hf₀ h00 h0M).integrable, h01, h11, sub_self]
  have hPV := headAvg_nonneg (Φ := fun i => ⇑(Φ i)) hw0 hV.nonneg
  have hPm := measurable_headAvg (w := w) (Φ := Φ) hV.measurable
  have hF1 : (lam.withDensity fun x => ENNReal.ofReal (f₀ x)) + inflow F.policy F.outflow
      = lam.withDensity fun x =>
        ENNReal.ofReal (f₀ x + pairHead w (fun i => ⇑(Φ i)) f₀ f₁ a M₀ T x) := by
    rw [show inflow F.policy F.outflow = _ from inflow_sourceFlow hΦ hw0 hw1 hV,
      ← withDensity_add_left hf₀.ennreal_ofReal]
    congr 1
    funext x
    rw [Pi.add_apply, ENNReal.ofReal_add (h00 x) (hV.nonneg x)]
  have hF2 : (lam.withDensity fun x => ENNReal.ofReal (f₁ x)) + F.outflow
      = lam.withDensity fun x => ENNReal.ofReal
        (f₁ x + headAvg w (fun i => ⇑(Φ i)) (pairHead w (fun i => ⇑(Φ i)) f₀ f₁ a M₀ T) x) := by
    rw [show F.outflow = _ from sourceFlow_outflow hΦ hw0 hw1 hV,
      ← withDensity_add_left hf₁.ennreal_ofReal]
    congr 1
    funext x
    rw [Pi.add_apply, ENNReal.ofReal_add (h10 x) (hPV x)]
  rw [errors_eq_tvMass, hF1, hF2]
  refine (tvMass_withDensity_ofReal_le lam (hf₀.add hV.measurable) (hf₁.add hPm)
    (fun x => add_nonneg (h00 x) (hV.nonneg x)) fun x => add_nonneg (h10 x) (hPV x)).trans ?_
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
    ((lintegral_abs_headIter_le hΦ hψ hψ0 hr T).trans (ENNReal.ofReal_le_ofReal hT))
  rw [add_headAvg_pairHead hw1, abs_sub_comm, add_sub_cancel_left]

end Main

/-- **(1) Any two probabilities `ν₀ ≤ M₀λ`, `ν₁ ≤ M₁λ`**, any `T` with
`rᵀ(√(M₀ − 1) + √(M₁ − 1)) ≤ ε`: setting of `isQuantSampler_sourceFlow_pair`, for some measurable
`V` with `a ≤ V ≤ a + T(M₀ + M₁)`. -/
theorem sourceHead_pair_steps (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {r : ℝ}
    (hr : NormGap (markovOp₀ ℝ w hΦ) r) {ν₀ ν₁ : Measure X} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure ν₁] {M₀ M₁ : ℝ≥0} (hν₀ : ν₀ ≤ (M₀ : ℝ≥0∞) • lam)
    (hν₁ : ν₁ ≤ (M₁ : ℝ≥0∞) • lam) {ε : ℝ} (hε : 0 ≤ ε) {a : ℝ} (ha : 0 ≤ a) {T : ℕ}
    (hT : r ^ T * (Real.sqrt (M₀ - 1) + Real.sqrt (M₁ - 1)) ≤ ε) :
    ∃ (V : X → ℝ) (hV : IsSourceHead lam V), (∀ x, a ≤ V x ∧ V x ≤ a + T * (M₀ + M₁)) ∧
      let F := sourceFlow hΦ hw0 hw1 hV
      F.outflow Set.univ = ENNReal.ofReal (a + T * M₀) ∧
      IsQuantSampler F lam ν₀ ν₁ (ENNReal.ofReal ε) (ENNReal.ofReal (a + T * M₀)) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw ν₀ (virtualTerm F.policy F.outflow ν₀ ν₁))
        ≤ ENNReal.ofReal (1 + ε / 2 + a + T * M₀) := by
  obtain ⟨f₀, hf₀, h00, h0M, h01, rfl⟩ := exists_bounded_density hν₀
  obtain ⟨f₁, hf₁, h10, h1M, h11, rfl⟩ := exists_bounded_density hν₁
  have hr0 : 0 ≤ r := (norm_nonneg (markovOp₀ ℝ w hΦ)).trans hr
  obtain ⟨h1, h2⟩ := isQuantSampler_sourceFlow_pair hΦ hw0 hw1 hr hf₀ hf₁ h00 h0M h01 h10 h1M h11
    ha (T := T) (ε := ε) ((mul_le_mul_of_nonneg_left
      (eLpNorm_sub_le_sqrt hf₀ hf₁ h00 h0M h01 h10 h1M h11) (pow_nonneg hr0 T)).trans hT)
  refine ⟨_, isSourceHead_pairHead hw0 hw1 hf₀ hf₁ h00 h0M h10 h1M ha T,
    pairHead_mem hw0 hw1 h00 h0M h10 h1M a T, h1, h2,
    (h2.lintegral_stopTime_le hε (by positivity)).trans (le_of_eq ?_)⟩
  congr 1
  ring

/-- **(1) The length `M₀⌈log((√(M₀ − 1) + √(M₁ − 1))/ε)/g⌉`.** `λ` a probability, `Φᵢ` invertible
`λ`-preserving moves, constants `wᵢ ≥ 0` of sum `1`, `‖P‖ ≤ 1 − g` on `L²₀(λ)`, `g > 0`. For all
probabilities `ν₀ ≤ M₀λ`, `ν₁ ≤ M₁λ`, `ε > 0`, `a ≥ 0`, with that `T` (`0` if negative), some
measurable `a ≤ V ≤ a + T(M₀ + M₁)` has a source-head flow which, run from `ν₀`, has outflow mass
exactly `a + T M₀`, total defect `≤ ε` to `ν₁`, `TV(s_τ, ν₁) ≤ ε` and
`𝔼τ ≤ 1 + ε/2 + a + T M₀`. -/
theorem sourceHead_pair_steering (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {g : ℝ} (hg : 0 < g)
    (hgap : NormGap (markovOp₀ ℝ w hΦ) (1 - g)) {ν₀ ν₁ : Measure X} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure ν₁] {M₀ M₁ : ℝ≥0} (hν₀ : ν₀ ≤ (M₀ : ℝ≥0∞) • lam)
    (hν₁ : ν₁ ≤ (M₁ : ℝ≥0∞) • lam) {ε : ℝ} (hε : 0 < ε) {a : ℝ} (ha : 0 ≤ a) :
    let T := ⌈1 / g * Real.log ((Real.sqrt (M₀ - 1) + Real.sqrt (M₁ - 1)) / ε)⌉₊
    ∃ (V : X → ℝ) (hV : IsSourceHead lam V), (∀ x, a ≤ V x ∧ V x ≤ a + T * (M₀ + M₁)) ∧
      let F := sourceFlow hΦ hw0 hw1 hV
      F.outflow Set.univ = ENNReal.ofReal (a + T * M₀) ∧
      IsQuantSampler F lam ν₀ ν₁ (ENNReal.ofReal ε) (ENNReal.ofReal (a + T * M₀)) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw ν₀ (virtualTerm F.policy F.outflow ν₀ ν₁))
        ≤ ENNReal.ofReal (1 + ε / 2 + a + T * M₀) := by
  intro T
  refine sourceHead_pair_steps hΦ hw0 hw1 hgap hν₀ hν₁ hε.le ha ?_
  rw [mul_comm]
  exact mul_one_sub_pow_le (by positivity) hg ((norm_nonneg (markovOp₀ ℝ w hΦ)).trans hgap) hε
    (Nat.le_ceil _)

/-! ## (2) The family is `ε`-universal -/

omit [IsProbabilityMeasure lam] in
/-- A finite `ν ≪ λ` with `dν/dλ ≤ C` a.e. is `≤ Cλ`. -/
theorem le_smul_of_rnDeriv_le [SigmaFinite lam] {ν : Measure X} [SigmaFinite ν] (hν : ν ≪ lam)
    {C : ℝ≥0} (h : ∀ᵐ x ∂lam, ν.rnDeriv lam x ≤ C) : ν ≤ (C : ℝ≥0∞) • lam := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν lam hν]
  rw [← withDensity_const]
  exact withDensity_mono h

include hΦ in
/-- **(2) The source-head family is `ε`-universal** (`IsUniversalFamilyEps`: every pair of
probabilities `≪ λ` with bounded densities, every `ε > 0`), for invertible `λ`-preserving moves and
constant weights whose average has a norm gap `‖P‖ ≤ r < 1` on `L²₀(λ)`. The heads have
`1 ≤ V`, bounded. -/
theorem sourceHeadFamily_isUniversalFamilyEps (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {r : ℝ}
    (hr1 : r < 1) (hr : NormGap (markovOp₀ ℝ w hΦ) r) :
    IsUniversalFamilyEps lam (sourceHeadFamily lam w Φ) := by
  intro μ ν hμ hν hμl hνl hμb hνb ε hε
  obtain ⟨M₁, hM₁⟩ := hμb
  obtain ⟨M₀, hM₀⟩ := hνb
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hδ0' : (0 : ℝ) < δ := by exact_mod_cast hδ0
  obtain ⟨V, hV, hb, -, hQ, -⟩ := sourceHead_pair_steering hΦ hw0 hw1 (g := 1 - r) (by linarith)
    (by rwa [sub_sub_cancel]) (le_smul_of_rnDeriv_le hνl hM₀) (le_smul_of_rnDeriv_le hμl hM₁)
    hδ0' one_pos.le
  refine ⟨_, sourceFlow_mem_family hΦ hw0 hw1 hV one_pos hb, hQ.2.2.1.trans_lt ?_⟩
  rwa [ENNReal.ofReal_coe_nnreal]

end Upper

/-! ## (3) Time reversal: a lower bound on the outflow mass -/

section Reversal

variable {S : Type*} [MeasurableSpace S]

/-- **The reversed flow has the defects of the flow, exchanged**: for a Markov backward policy `B`,
the total defect of `(B, F_in)` from `F_term` to `F_init` is that of `(π, F_out)` from `F_init` to
`F_term`. -/
theorem GenerativeFlow.errors_reverse (F : GenerativeFlow S) {B : Kernel S S} [IsMarkovKernel B]
    (hB : IsBackwardPolicy F.policy F.outflow B) (Finit Fterm : Measure S) :
    initialError (F.reverse B).policy (F.reverse B).outflow Fterm Finit Set.univ
        + terminalError (F.reverse B).policy (F.reverse B).outflow Fterm Finit Set.univ
      = initialError F.policy F.outflow Finit Fterm Set.univ
        + terminalError F.policy F.outflow Finit Fterm Set.univ := by
  rw [errors_eq_tvMass, errors_eq_tvMass, tvMass_comm]
  simp only [GenerativeFlow.reverse]
  rw [hB.inflow_inflow]

/-- **Exact flow matching is reversible in time.** -/
theorem GenerativeFlow.IsFlowMatching.reverse {F : GenerativeFlow S} {B : Kernel S S}
    [IsMarkovKernel B] (hB : IsBackwardPolicy F.policy F.outflow B) {Finit Fterm : Measure S}
    (h : F.IsFlowMatching Finit Fterm) : (F.reverse B).IsFlowMatching Fterm Finit := by
  have h' : Finit + inflow F.policy F.outflow = Fterm + F.outflow := h
  simp only [GenerativeFlow.IsFlowMatching, EGF.IsFlowMatching, GenerativeFlow.reverse]
  rw [hB.inflow_inflow, h']

/-- **The outflow mass of a flow bounds the least time of its backward policy, run in reverse.** For
probabilities `F_init, F_term`, any generative flow of total defect `≤ ε` from `F_init` to `F_term`,
and any Markov backward policy `B` of it: `leastTime(B; F_term → F_init, ε) ≤ F_out(𝒮) + 1 + ε/2`.
So every lower bound on the sampling time of `B` from `F_term` is one on `F_out(𝒮)` (**not** on the
`𝔼τ` of the flow itself). -/
theorem GenerativeFlow.leastTime_backward_le (F : GenerativeFlow S) {B : Kernel S S}
    [IsMarkovKernel B] (hB : IsBackwardPolicy F.policy F.outflow B) {Finit Fterm : Measure S}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] {ε : ℝ≥0∞}
    (herr : initialError F.policy F.outflow Finit Fterm Set.univ
      + terminalError F.policy F.outflow Finit Fterm Set.univ ≤ ε) :
    leastTime B Fterm Finit ε ≤ F.outflow Set.univ + 1 + ε / 2 := by
  have hQ := isQuantSampler_of_errors_le (F.reverse B) (lam := inflow F.policy F.outflow)
    (Finit := Fterm) (Fterm := Finit) (B := F.outflow Set.univ) .rfl
    (bind_univ F.policy F.outflow).le ((F.errors_reverse hB Finit Fterm).trans_le herr)
  exact iInf₂_le_of_le (F.reverse B) _ (iInf₂_le_of_le rfl hQ.2.2.2.2.2.1 hQ.2.2.2.2.1)

/-- The transfer in real numbers: `𝔼τ ≥ c` for `B` in reverse gives `F_out(𝒮) ≥ c − 1 − ε/2`. -/
theorem GenerativeFlow.le_outflow_of_le_leastTime (F : GenerativeFlow S) {B : Kernel S S}
    [IsMarkovKernel B] (hB : IsBackwardPolicy F.policy F.outflow B) {Finit Fterm : Measure S}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] {ε c : ℝ} (hε : 0 ≤ ε)
    (herr : initialError F.policy F.outflow Finit Fterm Set.univ
      + terminalError F.policy F.outflow Finit Fterm Set.univ ≤ ENNReal.ofReal ε)
    (hc : ENNReal.ofReal c ≤ leastTime B Fterm Finit (ENNReal.ofReal ε)) :
    ENNReal.ofReal (c - 1 - ε / 2) ≤ F.outflow Set.univ := by
  have h := hc.trans (F.leastTime_backward_le hB herr)
  have e : (1 : ℝ≥0∞) + ENNReal.ofReal ε / 2 = ENNReal.ofReal (1 + ε / 2) := by
    rw [ENNReal.ofReal_add one_pos.le (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [add_assoc, e] at h
  rw [sub_sub, ENNReal.ofReal_sub _ (by positivity)]
  exact tsub_le_iff_right.2 h

variable {p : ℕ} {w : Fin p → ℝ} {Φ : Fin p → S ≃ᵐ S}

theorem isMarkovKernel_constBackward (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    IsMarkovKernel (constBackward w Φ) :=
  (isEGFPolicy_egfKernel _ _ _ _ (fun i _ => hw0 i) fun _ => hw1).isMarkovKernel

/-- The constant backward policy of `λ`-preserving moves preserves `λ`. -/
theorem bind_constBackward {lam : Measure S} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : lam.bind (constBackward w Φ) = lam :=
  bind_egfKernelConst (fun i => (hΦ i).symm (Φ i)) hw0 hw1

end Reversal

section TorusLower

/-- **(3) The factor `M₀` is needed**, `𝕋^d`, source `torusTarget d M₀ = λ(· | band)`, `M₀ ≥ 1`,
target `λ`, `0 ≤ ε ≤ 1`: every generative flow with a `λ`-preserving Markov backward policy `B`
(`λB ≤ λ`) and total defect `≤ ε` has outflow mass
`F_out(𝕋^d) ≥ (1 − ε)²M₀/2 + (1 − ε)/2 − 1 − ε/2`. The mass, **not** `𝔼τ` of the flow. -/
theorem torus_outflow_ge_of_backward {d : ℕ} [NeZero d] {M₀ : ℝ≥0} (hM : 1 ≤ M₀)
    (F : GenerativeFlow (UnitAddTorus (Fin d)))
    {B : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))} [IsMarkovKernel B]
    (hB : IsBackwardPolicy F.policy F.outflow B) (hinv : volume.bind B ≤ volume) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (herr : initialError F.policy F.outflow (torusTarget d M₀) volume Set.univ
      + terminalError F.policy F.outflow (torusTarget d M₀) volume Set.univ ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal ((1 - ε) ^ 2 * M₀ / 2 + (1 - ε) / 2 - 1 - ε / 2) ≤ F.outflow Set.univ := by
  obtain ⟨hP, -, -⟩ := torusTarget_spec (d := d) hM
  refine F.le_outflow_of_le_leastTime hB hε0 herr ?_
  refine le_iInf₂ fun G Fterm => le_iInf₂ fun hG hTV => ?_
  exact (torus_factor_M_unavoidable hM G Fterm hε0 hε1 hTV).1 (by rwa [hG])

/-- **(3) For every source head** `V ≥ 0`, integrable, on `λ`-preserving bijections of `𝕋^d` with
any constant weights, every translation included: within total defect `ε` from `torusTarget d M₀` to
`λ`, `F_out(𝕋^d) ≥ (1 − ε)²M₀/2 + (1 − ε)/2 − 1 − ε/2`. -/
theorem torus_sourceFlow_outflow_ge {d p : ℕ} [NeZero d] {w : Fin p → ℝ}
    {Φ : Fin p → UnitAddTorus (Fin d) ≃ᵐ UnitAddTorus (Fin d)}
    (hΦ : ∀ i, MeasurePreserving (Φ i) volume volume) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {V : UnitAddTorus (Fin d) → ℝ} (hV : IsSourceHead volume V) {M₀ : ℝ≥0} (hM : 1 ≤ M₀) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let F := sourceFlow hΦ hw0 hw1 hV
    initialError F.policy F.outflow (torusTarget d M₀) volume Set.univ
      + terminalError F.policy F.outflow (torusTarget d M₀) volume Set.univ ≤ ENNReal.ofReal ε →
    ENNReal.ofReal ((1 - ε) ^ 2 * M₀ / 2 + (1 - ε) / 2 - 1 - ε / 2) ≤ F.outflow Set.univ := by
  intro F herr
  haveI := isMarkovKernel_constBackward (Φ := Φ) hw0 hw1
  exact torus_outflow_ge_of_backward hM F (isBackwardPolicy_sourceFlow hΦ hw0 hw1 hV)
    (bind_constBackward hΦ hw0 hw1).le hε0 hε1 herr

/-- The translations of the inverses of the minimal four moves: `b'_j = −A_j b_{j̄}`, `j̄` the index
of `A_j⁻¹`; `0` at `b = 0`. -/
def reversedTranslation (b : Fin 4 → UnitAddTorus (Fin 2)) (j : Fin 4) : UnitAddTorus (Fin 2) :=
  -torusLin (minimalMoves j) (b (minimalMovesSwap j))

theorem reversedTranslation_zero : reversedTranslation 0 = 0 := by
  funext j
  simp [reversedTranslation]

/-- **Reversed, the minimal four moves with uniform weights are the minimal four moves with uniform
weights**, at the translations `reversedTranslation b`. -/
theorem constBackward_minimalMoves (b : Fin 4 → UnitAddTorus (Fin 2)) :
    constBackward (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ)) (torusMoves isUnit_det_minimalMoves b)
      = torusUniformKernel minimalMoves (reversedTranslation b) := by
  ext1 x
  change ∑ i : Fin 4, ENNReal.ofReal (1 / ((4 : ℕ) : ℝ)) • Measure.dirac
      (torusAffine (minimalMoves i)⁻¹ (-torusLin (minimalMoves i)⁻¹ (b i)) x)
    = ∑ j : Fin 4, ENNReal.ofReal (1 / ((4 : ℕ) : ℝ)) • Measure.dirac
      (torusAffine (minimalMoves j) (reversedTranslation b j) x)
  rw [← Equiv.sum_comp minimalMovesSwap_involutive.toPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (minimalMoves (minimalMovesSwap j))⁻¹ = minimalMoves j := by
    rw [← minimalMoves_swap, minimalMovesSwap_involutive j]
  simp only [Function.Involutive.coe_toPerm, h, reversedTranslation]

end TorusLower

section Square

variable {V : UnitAddTorus (Fin 2) → ℝ} (hV : IsSourceHead volume V)

/-- The source-head flow of `V` on `𝕋²`: minimal four moves at the translation `b`, backward weights
`1/4`. -/
abbrev minimalSourceFlow (b : Fin 4 → UnitAddTorus (Fin 2)) :
    GenerativeFlow (UnitAddTorus (Fin 2)) :=
  sourceFlow (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)
    burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight hV

theorem isBackwardPolicy_minimalSourceFlow (b : Fin 4 → UnitAddTorus (Fin 2)) :
    IsBackwardPolicy (minimalSourceFlow hV b).policy (minimalSourceFlow hV b).outflow
      (torusUniformKernel minimalMoves (reversedTranslation b)) := by
  rw [← constBackward_minimalMoves]
  exact isBackwardPolicy_sourceFlow _ _ _ hV

/-- **(3) The centred square as source, zero translations**: minimal four moves, backward weights
`1/4`, `V ≥ 0` integrable, `M₀ ≥ 1`, `0 ≤ ε ≤ 1 − 1/M₀`. Within total defect `ε` from
`squareTarget M₀` to `λ`,
`F_out(𝕋²) ≥ 4M₀(1 − ε − 1/M₀)² + (1 − ε − 1/M₀)/2 − ε/2`. The mass, **not** `𝔼τ` of the flow. -/
theorem square_sourceFlow_outflow_ge {M₀ : ℝ≥0} (hM : 1 ≤ M₀) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : 1 / (M₀ : ℝ) ≤ 1 - ε) :
    let F := minimalSourceFlow hV 0
    initialError F.policy F.outflow (squareTarget M₀) volume Set.univ
      + terminalError F.policy F.outflow (squareTarget M₀) volume Set.univ ≤ ENNReal.ofReal ε →
    ENNReal.ofReal (4 * M₀ * (1 - ε - 1 / M₀) ^ 2 + (1 - ε - 1 / M₀) / 2 - ε / 2)
      ≤ F.outflow Set.univ := by
  intro F herr
  obtain ⟨hP, -, -⟩ := squareTarget_spec hM
  have hB := isBackwardPolicy_minimalSourceFlow hV 0
  rw [reversedTranslation_zero] at hB
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
    (F.le_outflow_of_le_leastTime hB hε0 herr (c := 1 + (4 * M₀ * (1 - ε - 1 / M₀) ^ 2
      + (1 - ε - 1 / M₀) / 2)) ?_)
  exact le_iInf₂ fun G Fterm => le_iInf₂ fun hG hTV =>
    square_lintegral_stopTime_ge hM G hG Fterm hε0 hε hTV

/-- **(3) The factor `log(1/ε)` too**, same flows: if `M₀ ≥ 10` and `ε ≤ M₀⁻¹⁰⁰`, or `M₀ ≥ 20` and
`ε ≤ M₀⁻¹²`, then within total defect `ε` from `squareTarget M₀` to `λ`,
`F_out(𝕋²) ≥ M₀ log(1/ε)/20 − 1 − ε/2`. -/
theorem square_sourceFlow_outflow_ge_log {M₀ : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hrange : (10 ≤ M₀ ∧ ε * (M₀ : ℝ) ^ 100 ≤ 1) ∨ (20 ≤ M₀ ∧ ε * (M₀ : ℝ) ^ 12 ≤ 1)) :
    let F := minimalSourceFlow hV 0
    initialError F.policy F.outflow (squareTarget M₀) volume Set.univ
      + terminalError F.policy F.outflow (squareTarget M₀) volume Set.univ ≤ ENNReal.ofReal ε →
    ENNReal.ofReal (1 / 20 * (M₀ * Real.log (1 / ε)) - 1 - ε / 2) ≤ F.outflow Set.univ := by
  intro F herr
  have hM : 1 ≤ M₀ := by
    rcases hrange with h | h
    · exact le_trans (by norm_num) h.1
    · exact le_trans (by norm_num) h.1
  obtain ⟨hP, -, -⟩ := squareTarget_spec hM
  have hB := isBackwardPolicy_minimalSourceFlow hV 0
  rw [reversedTranslation_zero] at hB
  exact F.le_outflow_of_le_leastTime hB hε.le herr (square_uniform_two_sided hε hrange).1

/-! ## (4) Not exactly universal -/

/-- **(4) A pair no source head matches exactly**: minimal four moves at **zero translations**,
backward weights `1/4`, `M₀ ≥ 9.06`. No source-head flow (`V ≥ 0` measurable and integrable) is
exactly flow matching from `squareTarget M₀` to `λ`. -/
theorem square_sourceFlow_not_isFlowMatching {M₀ : ℝ≥0} (hM : 906 / 100 ≤ M₀) :
    ¬ (minimalSourceFlow hV 0).IsFlowMatching (squareTarget M₀) volume := by
  intro hFM
  have hM1 : (1 : ℝ≥0) ≤ M₀ := by
    refine le_trans ?_ hM
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  obtain ⟨hP, -, -⟩ := squareTarget_spec hM1
  have hB := isBackwardPolicy_minimalSourceFlow hV 0
  rw [reversedTranslation_zero] at hB
  obtain ⟨-, h2, -, h4⟩ := sampling_theorem _ (IsProbabilityMeasure.ne_zero _) (hFM.reverse hB)
  rw [normalize_eq_self] at h4
  rw [(square_uniform_leastTime hM).2.2.1 _ _ rfl h4,
    measure_univ (μ := (volume : Measure (UnitAddTorus (Fin 2)))), div_one, top_le_iff] at h2
  exact ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.one_ne_top⟩ h2

end Square

/-- **(2), (4) `ε`-universal and not universal, at every translation** `b` of the minimal four moves
(four independent ones allowed), uniform backward weights: `IsUniversalFamilyEps` holds and
`IsUniversalFamily` fails. At a general `b` the failing pair is `λ` as source and an unexhibited
target of density within `1` of `1` (`EGF.minimalMoves_exists_source_without_exact_outflow`
reversed); at `b = 0`, `square_sourceFlow_not_isFlowMatching` gives explicit ones. -/
theorem minimalSourceHeads_eps_universal_not_exact (b : Fin 4 → UnitAddTorus (Fin 2)) :
    IsUniversalFamilyEps volume (minimalSourceHeads b) ∧
      ¬ IsUniversalFamily volume (minimalSourceHeads b) := by
  have hP := measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b
  refine ⟨sourceHeadFamily_isUniversalFamilyEps hP burgerTorus_uniformWeight_nonneg
    burgerTorus_sum_uniformWeight (by norm_num) (minimalMoves_normGap_real b), fun h => ?_⟩
  obtain ⟨f, h1, h2, h3, h4, h5⟩ :=
    minimalMoves_exists_source_without_exact_outflow (reversedTranslation b) one_pos
  have h6 : ∀ x, f x ≤ ((2 : ℝ≥0) : ℝ) := fun x => by
    have := (abs_le.1 (h3 x)).2
    push_cast; linarith
  obtain ⟨hprob, -⟩ := withDensity_spec (lam := volume) h1 h2 h6 h4
  obtain ⟨F, hF, hFM⟩ := h (volume.withDensity fun x => ENNReal.ofReal (f x)) volume hprob
    inferInstance (withDensity_absolutelyContinuous _ _) .rfl
    ⟨2, by
      filter_upwards [Measure.rnDeriv_withDensity volume h1.ennreal_ofReal] with x hx
      rw [hx, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (h6 x)⟩
    ⟨1, (Measure.rnDeriv_self volume).mono fun x hx => by rw [hx]; simp⟩
  obtain ⟨V, hV, rfl⟩ := eq_sourceFlow_of_mem hP burgerTorus_uniformWeight_nonneg
    burgerTorus_sum_uniformWeight hF
  have hR := GenerativeFlow.IsFlowMatching.reverse (isBackwardPolicy_minimalSourceFlow hV b) hFM
  exact h5 _ (GenerativeFlow.isFiniteMeasure_outflow _) hR

/-! ## The minimal four moves in numbers -/

/-- **(1) Minimal four moves of `𝕋²`, every translation `b`**, uniform backward weights: any
probabilities `ν₀ ≤ M₀λ`, `ν₁ ≤ M₁λ`, `ε, a > 0`, `T = ⌈(94400/1807) log((√(M₀−1) + √(M₁−1))/ε)⌉`:
some flow of the family has outflow mass exactly `a + T M₀` and `TV(s_τ, ν₁) ≤ ε`,
`𝔼τ ≤ 1 + ε/2 + a + T M₀` from `ν₀`. -/
theorem minimalMoves_sourceHead_pair (b : Fin 4 → UnitAddTorus (Fin 2))
    {ν₀ ν₁ : Measure (UnitAddTorus (Fin 2))} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {M₀ M₁ : ℝ≥0} (hν₀ : ν₀ ≤ (M₀ : ℝ≥0∞) • volume) (hν₁ : ν₁ ≤ (M₁ : ℝ≥0∞) • volume) {ε a : ℝ}
    (hε : 0 < ε) (ha : 0 < a) :
    let T := ⌈94400 / 1807 * Real.log ((Real.sqrt (M₀ - 1) + Real.sqrt (M₁ - 1)) / ε)⌉₊
    ∃ F ∈ minimalSourceHeads b, F.outflow Set.univ = ENNReal.ofReal (a + T * M₀) ∧
      IsQuantSampler F volume ν₀ ν₁ (ENNReal.ofReal ε) (ENNReal.ofReal (a + T * M₀)) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw ν₀ (virtualTerm F.policy F.outflow ν₀ ν₁))
        ≤ ENNReal.ofReal (1 + ε / 2 + a + T * M₀) := by
  intro T
  obtain ⟨V, hV, hb, h1, h2, h3⟩ := sourceHead_pair_steering
    (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)
    burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight (g := 1807 / 94400)
    (by norm_num) (by rw [show (1 - 1807 / 94400 : ℝ) = 92593 / 94400 by norm_num]
                      exact minimalMoves_normGap_real b) hν₀ hν₁ hε ha.le
  rw [show (1 / (1807 / 94400) : ℝ) = 94400 / 1807 by norm_num] at h1 h2 h3 hb
  exact ⟨_, sourceFlow_mem_family _ _ _ hV ha hb, h1, h2, h3⟩

/-- **The outflow mass from a concentrated source, on both sides**, minimal four moves, every
translation, source `torusTarget 2 M₀`, `M₀ ≥ 1`, target `λ`, `0 < ε ≤ 1`: some flow of the family
is within total defect `ε` with `F_out(𝕋²) ≤ 1 + M₀⌈(94400/1807) log(√(M₀ − 1)/ε)⌉`; every one
within `ε` has `F_out(𝕋²) ≥ (1 − ε)²M₀/2 + (1 − ε)/2 − 1 − ε/2`. The logarithm is not matched
here; at zero
translations and the square it is, for small `ε` (`square_sourceFlow_outflow_ge_log`). -/
theorem minimalSourceHeads_outflow_two_sided (b : Fin 4 → UnitAddTorus (Fin 2)) {M₀ : ℝ≥0}
    (hM : 1 ≤ M₀) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∃ F ∈ minimalSourceHeads b,
      initialError F.policy F.outflow (torusTarget 2 M₀) volume Set.univ
        + terminalError F.policy F.outflow (torusTarget 2 M₀) volume Set.univ
          ≤ ENNReal.ofReal ε ∧
      F.outflow Set.univ ≤ ENNReal.ofReal
        (1 + ⌈94400 / 1807 * Real.log (Real.sqrt (M₀ - 1) / ε)⌉₊ * M₀)) ∧
    ∀ F ∈ minimalSourceHeads b,
      initialError F.policy F.outflow (torusTarget 2 M₀) volume Set.univ
        + terminalError F.policy F.outflow (torusTarget 2 M₀) volume Set.univ
          ≤ ENNReal.ofReal ε →
      ENNReal.ofReal ((1 - ε) ^ 2 * M₀ / 2 + (1 - ε) / 2 - 1 - ε / 2) ≤ F.outflow Set.univ := by
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := 2) hM
  constructor
  · obtain ⟨F, hF, h1, h2, -⟩ := minimalMoves_sourceHead_pair b (ν₁ := volume) (M₁ := 1) hle
      (by simp) hε0 one_pos
    refine ⟨F, hF, h2.2.2.1, h1.le.trans (le_of_eq ?_)⟩
    simp
  · intro F hF
    obtain ⟨V, hV, rfl⟩ := eq_sourceFlow_of_mem
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)
      burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight hF
    exact torus_sourceFlow_outflow_ge _ _ _ hV hM hε0.le hε1

/-- **`M₀ = 1000`, `ε = 1/100`, target `λ`**, minimal four moves, uniform backward weights.
* Source `torusTarget 2 1000`, every translation: some flow of the family within total defect
  `1/100` has `F_out(𝕋²) = 417000.001`; every one within `1/100` has `F_out(𝕋²) ≥ 489.5`.
* Source `squareTarget 1000`, **zero translations**: every one within `1/100` has
  `F_out(𝕋²) ≥ 3912.9`, and none is exactly flow matching. -/
theorem sourceHead_pair_thousand :
    (∀ b : Fin 4 → UnitAddTorus (Fin 2),
      (∃ F ∈ minimalSourceHeads b,
        initialError F.policy F.outflow (torusTarget 2 1000) volume Set.univ
          + terminalError F.policy F.outflow (torusTarget 2 1000) volume Set.univ
            ≤ ENNReal.ofReal (1 / 100) ∧
        F.outflow Set.univ = ENNReal.ofReal 417000.001) ∧
      ∀ F ∈ minimalSourceHeads b,
        initialError F.policy F.outflow (torusTarget 2 1000) volume Set.univ
          + terminalError F.policy F.outflow (torusTarget 2 1000) volume Set.univ
            ≤ ENNReal.ofReal (1 / 100) →
        ENNReal.ofReal 489.5 ≤ F.outflow Set.univ) ∧
    ∀ F ∈ minimalSourceHeads 0,
      (initialError F.policy F.outflow (squareTarget 1000) volume Set.univ
          + terminalError F.policy F.outflow (squareTarget 1000) volume Set.univ
            ≤ ENNReal.ofReal (1 / 100) →
        ENNReal.ofReal 3912.9 ≤ F.outflow Set.univ) ∧
      ¬ F.IsFlowMatching (squareTarget 1000) volume := by
  have hM : (1 : ℝ≥0) ≤ 1000 := by norm_num
  obtain ⟨hP, hle, -⟩ := torusTarget_spec (d := 2) hM
  refine ⟨fun b => ⟨?_, fun F hF herr => ?_⟩, fun F hF => ?_⟩
  · obtain ⟨V, hV, hb, h1, h2, -⟩ := sourceHead_pair_steps
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)
      burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight (minimalMoves_normGap_real b)
      (ν₁ := volume) (M₁ := 1) hle (by simp) (ε := 1 / 100) (by norm_num) (a := 1 / 1000)
      (by norm_num) (T := 417) (by simpa using sourceHead_counts.2)
    refine ⟨_, sourceFlow_mem_family _ _ _ hV (by norm_num) hb, h2.2.2.1, h1.trans ?_⟩
    congr 1
    push_cast
    norm_num
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((minimalSourceHeads_outflow_two_sided b hM
      (by norm_num) (by norm_num)).2 F hF herr)
    push_cast
    norm_num
  · obtain ⟨V, hV, rfl⟩ := eq_sourceFlow_of_mem
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves 0)
      burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight hF
    refine ⟨fun herr => ?_, square_sourceFlow_not_isFlowMatching hV ?_⟩
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (square_sourceFlow_outflow_ge hV hM
        (by norm_num) (by norm_num) herr)
      push_cast
      norm_num
    · rw [← NNReal.coe_le_coe]; push_cast; norm_num

set_option exponentiation.threshold 1000 in
/-- `6 c³³¹ ≤ 1/100`, `c = 92593/94400`. -/
theorem sourceHead_pair_count : (92593 / 94400 : ℝ) ^ 331
    * (Real.sqrt (((10 : ℝ≥0) : ℝ) - 1) + Real.sqrt (((10 : ℝ≥0) : ℝ) - 1)) ≤ 1 / 100 := by
  have h1 : Real.sqrt (((10 : ℝ≥0) : ℝ) - 1) ≤ 3 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h1) (by positivity)).trans (by norm_num)

/-- `M 1_s` is a probability density `≤ M` with `(M 1_s)λ = λ(· | s)`, when `λ(s) = 1/M`. -/
theorem indicator_density_spec {X : Type*} [MeasurableSpace X] {lam : Measure X}
    {s : Set X} (hs : MeasurableSet s) {M : ℝ≥0} (hM : 1 ≤ M)
    (hv : lam s = ENNReal.ofReal (1 / M)) :
    Measurable (s.indicator fun _ => (M : ℝ)) ∧ (∀ x, 0 ≤ s.indicator (fun _ => (M : ℝ)) x) ∧
      (∀ x, s.indicator (fun _ => (M : ℝ)) x ≤ M) ∧ ∫ x, s.indicator (fun _ => (M : ℝ)) x ∂lam = 1 ∧
      lam.withDensity (fun x => ENNReal.ofReal (s.indicator (fun _ => (M : ℝ)) x)) = lam[|s] := by
  have hM' : (0 : ℝ) < M := lt_of_lt_of_le one_pos (by exact_mod_cast hM)
  refine ⟨measurable_const.indicator hs, fun x => Set.indicator_nonneg (fun _ _ => hM'.le) x,
    fun x => Set.indicator_le_self' (fun _ _ => hM'.le) x, ?_, ?_⟩
  · rw [integral_indicator hs, setIntegral_const, measureReal_def, hv,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp
  · have e : (fun x => ENNReal.ofReal (s.indicator (fun _ => (M : ℝ)) x))
        = s.indicator fun _ => ENNReal.ofReal M := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [e, withDensity_indicator hs, withDensity_const, ProbabilityTheory.cond, hv, one_div,
      ENNReal.ofReal_inv_of_pos hM', inv_inv]

/-- **A concrete instance of every hypothesis of `isQuantSampler_sourceFlow_pair`, with its
number**: `𝕋²`, minimal four moves at any translation `b`, weights `1/4`, `r = 92593/94400`,
`f₀ = 10 · 1_square`, `f₁ = 10 · 1_band`, `M₀ = M₁ = 10`, `a = 1/1000`, `T = 331`, `ε = 1/100`;
`f₀λ = squareTarget 10`, `f₁λ = torusTarget 2 10`. The flow has `F_out(𝕋²) = 3310.001`,
`TV(s_τ, torusTarget 2 10) ≤ 1/100` and `𝔼τ ≤ 3311.006`. -/
theorem sourceHead_pair_instance (b : Fin 4 → UnitAddTorus (Fin 2)) :
    let f₀ : UnitAddTorus (Fin 2) → ℝ := (torusSquare 10).indicator fun _ => ((10 : ℝ≥0) : ℝ)
    let f₁ : UnitAddTorus (Fin 2) → ℝ := (torusBand 2 10).indicator fun _ => ((10 : ℝ≥0) : ℝ)
    (Measurable f₀ ∧ (∀ x, 0 ≤ f₀ x) ∧ (∀ x, f₀ x ≤ (10 : ℝ≥0)) ∧ ∫ x, f₀ x = 1 ∧
      volume.withDensity (fun x => ENNReal.ofReal (f₀ x)) = squareTarget 10) ∧
    (Measurable f₁ ∧ (∀ x, 0 ≤ f₁ x) ∧ (∀ x, f₁ x ≤ (10 : ℝ≥0)) ∧ ∫ x, f₁ x = 1 ∧
      volume.withDensity (fun x => ENNReal.ofReal (f₁ x)) = torusTarget 2 10) ∧
    NormGap (markovOp₀ ℝ (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ))
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)) (92593 / 94400) ∧
    (92593 / 94400 : ℝ) ^ 331 * (eLpNorm (fun x => f₁ x - f₀ x) 2 volume).toReal ≤ 1 / 100 ∧
    ∃ hV : IsSourceHead volume (pairHead (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ))
        (fun i => ⇑(torusMoves isUnit_det_minimalMoves b i)) f₀ f₁ (1 / 1000) (10 : ℝ≥0) 331),
      let F := minimalSourceFlow hV b
      F.outflow Set.univ = ENNReal.ofReal 3310.001 ∧
      tvDist ((F.pathLaw (squareTarget 10) (virtualTerm F.policy F.outflow (squareTarget 10)
        (torusTarget 2 10))).map sampledState) (torusTarget 2 10) ≤ ENNReal.ofReal (1 / 100) ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw (squareTarget 10) (virtualTerm F.policy F.outflow
        (squareTarget 10) (torusTarget 2 10))) ≤ ENNReal.ofReal 3311.006 := by
  intro f₀ f₁
  have hM : (1 : ℝ≥0) ≤ 10 := by norm_num
  have H₀ := indicator_density_spec (measurableSet_torusSquare 10) hM (volume_torusSquare hM)
  have H₁ := indicator_density_spec (measurableSet_torusBand (d := 2) 10) hM
    (volume_torusBand hM)
  obtain ⟨a1, a2, a3, a4, a5⟩ := H₀
  obtain ⟨c1, c2, c3, c4, c5⟩ := H₁
  have hP := measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b
  have hT : (92593 / 94400 : ℝ) ^ 331 * (eLpNorm (fun x => f₁ x - f₀ x) 2 volume).toReal
      ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left (eLpNorm_sub_le_sqrt a1 c1 a2 a3 a4 c2 c3 c4)
      (by positivity)).trans sourceHead_pair_count
  obtain ⟨h1, h2⟩ := isQuantSampler_sourceFlow_pair hP burgerTorus_uniformWeight_nonneg
    burgerTorus_sum_uniformWeight (minimalMoves_normGap_real b) a1 c1 a2 a3 a4 c2 c3 c4
    (a := 1 / 1000) (by norm_num) hT
  rw [a5, c5] at h2
  refine ⟨⟨a1, a2, a3, a4, a5⟩, ⟨c1, c2, c3, c4, c5⟩, minimalMoves_normGap_real b, hT,
    isSourceHead_pairHead burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight a1 c1 a2 a3
      c2 c3 (by norm_num) 331, h1.trans ?_, h2.2.2.2.2.2.1,
    (h2.lintegral_stopTime_le (by norm_num) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · congr 1
    push_cast
    norm_num
  · push_cast
    norm_num

end

end EGF
