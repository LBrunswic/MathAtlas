import EGF.Quant.Exact
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Minimal four moves: one source with no exact outflow to `λ` at a dense `G_δ` of translations

`def:universal_family` — `main.tex:249` (statement `main.tex:249–252`; v2 at `dd23fb9`, l.277–283)

Target `T-egf-quant-exact-generic`: a question left open by `EGF/Quant/Exact.lean`, answered for
countably many policies, not for all translations at once. The label is not marked: see SCOPE.

> On a state space $(\Statespace,\lambda)$, a family of generative flow family is universal if for
> any two distributions $\mu,\nu\ll \lambda$ with bounded density there is a flow
> $(\foutstar,\ForwardPolicyStar)$ in the family that is flow matching for $\Finit=\nu$ and
> $\Fterm=\mu$. (`main.tex:250–251`)

Notation of `EGF/Quant/Exact.lean`: `λ` a probability, `π` Markov, `λπ = λ` throughout; `L₀` the
transfer on `L²₀(λ)`, `G = (I − L₀)⁻¹` (`greenSol`). Under a one-sided gap (`⟪L₀x, x⟫ ≤ c‖x‖²`,
`c < 1`), a finite exact outflow exists iff `G(f_init − f_term)` is bounded below.
"Constant weights" do not depend on the state.

## The argument

The space is `sourceDensities λ δ = {f ≥ 0, |f − 1| ≤ δ, ∫ f = 1}`, `δ > 0`, with the distance of
`L^∞(λ)`, in which it is closed, so complete. `E_N = {f | G(f − f_term) ≥ −N}` is closed, `G` being
continuous into `L²`. It has empty interior: move `f` slightly towards `1`, so that small mean-zero
`L^∞` perturbations are allowed; take `A`, `λ(A) > 0`, where `G(f − f_term) ≤ K`, and a mean-zero
slow function `s ≥ n` on `B ⊆ A`, `λ(B) > 0`, `|s − Ls| ≤ 1`; adding `−r(s − Ls)` to `f` adds `−rs`
to `G(f − f_term)`. Baire gives one `f` for countably many policies. For fixed `f`,
`θ ↦ G_θ(f − f_term)` is continuous into `L²` when `θ ↦ L_θ` is **strongly** continuous with a
locally uniform gap (on the torus `b ↦ L_b` is not norm continuous: by hand, changing one `bᵢ`
changes the operator `L_b` of the minimal moves by at least `√3/4`; not used). So the `θ` without
exact outflow form a `G_δ`, dense as soon as it contains a dense countable set.

## What is proved (no `sorry`)

| | |
|---|---|
| `HasExactOutflow`, `hasExactOutflow_iff`, `hasExactOutflow_self` | a finite exact outflow, `≪ λ` or not; under a one-sided gap and for `F_init, F_term ≪ λ` finite with `f_init − f_term ∈ L²₀`, it exists iff `Gφ ≥ −N` for some `N` |
| `HasLocalSlowFunctions`, `hasLocalSlowFunctions_egfKernelConst` | slow functions large inside any set of positive measure: constant weights `≥ 0`, invertible `λ`-preserving moves, `λ` without atoms, countably generated space with measurable singletons |
| `sourceDensities`, `isClosed_sourceDensities`, `exists_interior_source` | the complete space of sources, `δ ∈ [0, ∞]`; interior sources are dense, `δ > 0` |
| `isMeagre_hasExactOutflow` | (1)–(3) one policy with a one-sided gap and local slow functions, one target, a probability `≪ λ` with density in `L²`: the sources of `sourceDensities λ δ`, `δ ∈ (0, ∞]`, with an exact outflow are meagre |
| `continuous_greenSol_param`, `isGδ_not_hasExactOutflow` | (4) strongly continuous `θ ↦ L_θ`, locally uniform gap: for **every** pair `≪ λ` of equal finite mass with `f_init − f_term ∈ L²`, a `G_δ` of `θ` (possibly empty) |
| `residual_sources_without_exact_outflow` | (3)–(4) assembled: `Θ` separable, `θ ↦ L_θ` strongly continuous, locally uniform gap, local slow functions; countable `C ⊆ Θ`, countably many targets as above: for all sources but a meagre set, the `θ` without exact outflow contain `C` and form a dense `G_δ` |
| `torus_residual_sources`, `torus_residual_sources_uniform` | the same on `𝕋^d`, `d, p ≥ 1`, `det Aᵢ = ±1`, `θ` = (constant positive weights, translations), or translations at uniform weights; hypothesis: a gap of the uniform policy common to all translations |
| `minimalMoves_isMeagre_sources` | minimal four moves: for a countable set of (constant positive weights, translations) and countably many targets as above, the sources with an exact outflow for one of them are meagre in `sourceDensities λ δ`, `δ ∈ (0, ∞]` |
| **`minimalMoves_one_source_countable_translations`** | uniform weights, uniform target: for all countable `C ⊆ (𝕋²)⁴`, `δ > 0`, one `f_init ≥ 0`, `|f_init − 1| ≤ δ`, `∫ f_init = 1`, with no finite exact outflow for every `b ∈ C`, and for a dense `G_δ` of `b` |
| `minimalMoves_one_source_countable_weights` | (5) the same, uniform target, `C` and the dense `G_δ` in the space of (constant positive weights, translations) |
| `exists_dense_Gδ_null_translations` | some dense `G_δ` of `(𝕋²)⁴` is Haar null |
| `minimalMoves_not_isUniversalFamily_of_countable`, **`minimalMoves_countable_eps_universal_not_exact`**, `minimalMoves_rational_eps_universal_not_exact` | minimal four moves: a family whose policies lie in a countable set of (constant positive weights, translations) is not universal as printed; that of the `L²` model is moreover `ε`-universal if the set contains the uniform weights at some translations |
| `minimalMoves_free_translations_meagre` | the `L²` family with uniform weights and free translations, uniform target: for one source (depending on `C`, `δ`), the translations at which some flow of the family is exact are meagre and miss the countable `C` |

## Hypothesis checklist

| roadmap | here |
|---|---|
| (1)–(3) uniform target, uniform weights, `𝕋²` | ⚠ generalized: any policy with a one-sided gap and local slow functions, any probability target `≪ λ` with density in `L²` |
| (3) `|f_init − 1| ≤ δ`, `∫ f_init = 1`, `C` countable | ✓, and `f_init ≥ 0` for every `δ > 0` |
| (4) `b ↦ L_b` strongly continuous, uniform gap | ✓ discharged for the minimal four moves; on `𝕋^d` strong continuity is proved, and a gap of the uniform policy common to all translations is a hypothesis; the gap is then locally uniform in the weights |
| (5) constant positive weights | ✓ gap `4 (min αᵢ) · 23/2640` (`minimalMoves_oneSidedGap_weights`) |

## SCOPE (disclosed)

The label is not marked: its form of record is `ε`-universality (C-18,
`EGF/UniversalFamily.lean`), untouched here. Quantifiers: `f_init` is chosen after the countable `C`
and `δ`; the `G_δ` depends on `f_init` (it is empty at `f_init = 1`, uniform target,
`hasExactOutflow_self`). **Not proved**: one `f_init` for every translation, or for Haar-almost
every one (a dense `G_δ` can be null, `exists_dense_Gδ_null_translations`); so whether the family
with free translations and uniform weights (`EGF.l2ToroidalModelFree`) is universal as printed stays
open. Weights that depend on the state are not covered here: for the minimal four moves,
with all measurable softmax heads and all `f_out ≥ 0` in `L²`, the family of `main.tex:288` is
universal as printed (`EGF.minimalMoves_free_softmax_isUniversalFamily`,
`EGF/Quant/ExactSteering.lean`). No `f_init` is exhibited. Outflows are
finite measures. Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-exact-generic` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

noncomputable section

/-! ## Exact outflows as a predicate -/

section Predicate

variable {X : Type*} [MeasurableSpace X]

/-- **`π` has a finite exact outflow from `F_init` to `F_term`**: a finite measure `F_out`, `≪ λ` or
not, with `F_init + F_out π = F_term + F_out`. -/
def HasExactOutflow (π : Kernel X X) (Finit Fterm : Measure X) : Prop :=
  ∃ Fout : Measure X, IsFiniteMeasure Fout ∧ IsFlowMatching π Fout Finit Fterm

variable {π : Kernel X X} [IsMarkovKernel π] {lam : Measure X} [IsProbabilityMeasure lam]
  (hinv : lam.bind π = lam)

omit [IsMarkovKernel π] [IsProbabilityMeasure lam] in
/-- From `λ` to itself the zero outflow is exact: at the uniform source the sets of parameters below
without exact outflow (uniform target) are empty, so they do depend on `f_init`. -/
theorem hasExactOutflow_self : HasExactOutflow π lam lam :=
  ⟨0, inferInstance, by
    change lam + (0 : Measure X).bind π = lam + 0
    rw [Measure.bind_zero_left]⟩

/-- Under a one-sided gap, for finite `F_init, F_term ≪ λ` with `φ = f_init − f_term ∈ L²₀`, a
finite exact outflow exists iff `Gφ ≥ −N` a.e. for some `N : ℕ`. -/
theorem hasExactOutflow_iff {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (transferOp₀ π lam hinv) c)
    {Finit Fterm : Measure X} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam)
    (hterm : Fterm ≪ lam) {φ : L2Zero ℝ lam}
    (hφ : (φ : X → ℝ) =ᵐ[lam] densityDiff lam Finit Fterm) :
    HasExactOutflow π Finit Fterm ↔
      ∃ N : ℕ, ∀ᵐ x ∂lam, -(N : ℝ) ≤ (greenSol hinv φ : X → ℝ) x := by
  constructor
  · rintro ⟨Fout, hfin, hFM⟩
    obtain ⟨C, hC⟩ := (leastMass_ne_top_iff hinv φ).1 (ne_top_of_le_ne_top (measure_ne_top Fout _)
      (leastMass_le_outflow hinv hc hgap hinit hterm hFM hφ).2)
    obtain ⟨N, hN⟩ := exists_nat_ge C
    exact ⟨N, hC.mono fun x hx => by linarith⟩
  · rintro ⟨N, hN⟩
    obtain ⟨h1, -, h3⟩ := isFlowMatching_greenSol_add hinv hc hgap hinit hterm hφ (a := N)
      (hN.mono fun x hx => by linarith)
    exact ⟨_, h1, h3⟩

/-- `{g ∈ L²₀ : g ≥ −N a.e.}` is closed in `L²₀(λ)`. -/
theorem isClosed_lowerBounded (lam : Measure X) [IsProbabilityMeasure lam] (N : ℝ) :
    IsClosed {g : L2Zero ℝ lam | ∀ᵐ x ∂lam, -N ≤ (g : X → ℝ) x} := by
  have h : {g : L2Zero ℝ lam | ∀ᵐ x ∂lam, -N ≤ (g : X → ℝ) x}
      = (fun g : L2Zero ℝ lam => (g : Lp ℝ 2 lam)) ⁻¹' Set.Ici (Lp.const 2 lam (-N)) := by
    ext g
    rw [Set.mem_preimage, Set.mem_Ici, ← Lp.coeFn_le, Set.mem_setOf_eq]
    exact eventually_congr ((Lp.coeFn_const 2 lam (-N)).mono fun x hx => by
      rw [hx, Function.const_apply])
  rw [h]
  exact isClosed_Ici.preimage continuous_subtype_val

theorem continuous_greenSol : Continuous (greenSol hinv) :=
  (Ring.inverse (1 - transferOp₀ π lam hinv)).continuous

end Predicate

/-! ## Slow functions centred in a prescribed set -/

section Slow

variable {X : Type*} [MeasurableSpace X]

/-- **Local slow functions**: for every measurable `A` of positive measure and every `n`, a bounded
measurable mean-zero `f` with `f ≥ n` on some `B ⊆ A` of positive measure and `|f − Lf| ≤ 1` a.e.,
`L` the paper's transfer. -/
def HasLocalSlowFunctions (π : Kernel X X) (lam : Measure X) : Prop :=
  ∀ A, MeasurableSet A → 0 < lam A → ∀ n : ℕ, ∃ f : X → ℝ, Measurable f ∧ (∃ M, ∀ x, |f x| ≤ M) ∧
    ∫ x, f x ∂lam = 0 ∧ (∃ B ⊆ A, MeasurableSet B ∧ 0 < lam B ∧ ∀ x ∈ B, (n : ℝ) ≤ f x) ∧
    ∀ᵐ x ∂lam, |f x - transfer π lam 1 f x| ≤ 1

/-- For a finite measure without atoms on a countably generated space with measurable singletons,
every measurable set of positive measure contains sets of positive measure as small as wanted. -/
theorem exists_small_subset [MeasurableSpace.CountablyGenerated X] [MeasurableSingletonClass X]
    (lam : Measure X) [IsFiniteMeasure lam] [NoAtoms lam] {A : Set X} (hA : MeasurableSet A)
    (hA0 : 0 < lam A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B ⊆ A, MeasurableSet B ∧ 0 < lam B ∧ lam B ≤ ε := by
  have h0 : lam.restrict A ≠ 0 := fun h => hA0.ne' (Measure.restrict_eq_zero.1 h)
  obtain ⟨B, hB, h1, h2⟩ := hasSmallSets_of_noAtoms (lam.restrict A) h0 ε hε
  rw [Measure.restrict_apply hB] at h1 h2
  exact ⟨B ∩ A, Set.inter_subset_right, hB.inter hA, h1, h2⟩

/-- **EGF kernels with constant weights, invertible `λ`-preserving moves, `λ` without atoms, have
local slow functions** (no gap), on a countably generated space with measurable singletons: the
centred ramp (`wordRamp`) of `{Φᵢ, Φᵢ⁻¹}` on a small `B ⊆ A`. -/
theorem hasLocalSlowFunctions_egfKernelConst [MeasurableSpace.CountablyGenerated X]
    [MeasurableSingletonClass X] {lam : Measure X} [IsProbabilityMeasure lam] [NoAtoms lam] {p : ℕ}
    {α : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    HasLocalSlowFunctions (egfKernelConst α hΦ) lam := by
  intro A hA hA0 n
  set Ψ : Fin p ⊕ Fin p → X ≃ᵐ X := Sum.elim Φ fun i => (Φ i).symm with hΨ
  have hΨm : ∀ i, MeasurePreserving (Ψ i) lam lam := by
    rintro (i | i)
    · exact hΦ i
    · exact MeasurePreserving.symm (Φ i) (hΦ i)
  have hbar : ∀ i x, Ψ (Sum.swap i) x = (Ψ i).symm x := by rintro (i | i) x <;> rfl
  set c : ℝ := (n + 1 : ℕ) * ∑ k ∈ Finset.range (n + 1), (Fintype.card (Fin p ⊕ Fin p) : ℝ) ^ k
    with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨B, hBA, hB, hBpos, hBle⟩ := exists_small_subset lam hA hA0
    (ε := ENNReal.ofReal (1 / (c + 1))) (ENNReal.ofReal_pos.2 (by positivity))
  have hBr : lam.real B ≤ 1 / (c + 1) := ENNReal.toReal_le_of_le_ofReal (by positivity) hBle
  set f := wordRamp Ψ B (n + 1) with hf
  have hfm : Measurable f := measurable_wordRamp hB _
  have hfa : ∀ x, |f x| ≤ (n + 1 : ℕ) := fun x => by
    rw [abs_of_nonneg (wordRamp_nonneg B _ x)]; exact wordRamp_le B _ x
  have hfi : Integrable f lam := integrable_of_abs_le hfm hfa
  have hI1 : ∫ x, f x ∂lam ≤ 1 := by
    refine (integral_wordRamp_le hΨm hB (n + 1)).trans ?_
    calc c * lam.real B ≤ c * (1 / (c + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  set m : ℝ := ∫ y, f y ∂lam with hm
  have hgm : Measurable fun x => f x - m := hfm.sub_const _
  have hgM : ∀ x, |f x - m| ≤ (n + 1 : ℕ) + |m| := fun x =>
    (abs_sub _ _).trans (by gcongr; exact hfa x)
  refine ⟨fun x => f x - m, hgm, ⟨_, hgM⟩, ?_, ⟨B, hBA, hB, hBpos, fun x hx => ?_⟩, ?_⟩
  · rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  · have h : f x = (n + 1 : ℕ) := wordRamp_eq _ hx
    push_cast at h
    simp only [h]
    linarith
  · filter_upwards [transfer_egfKernelConst_ae_integral hΦ hα0 hα1 1 hgm hgM] with x hx
    rw [hx, pow_one]
    refine (isEGFPolicy_egfKernelConst (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) hα0
      hα1).abs_sub_integral_le hgm fun i => ?_
    rw [sub_sub_sub_cancel_right]
    exact abs_wordRamp_apply_sub_le hbar B _ (Sum.inr i) x

end Slow

/-! ## The complete metric space of sources -/

section Sources

variable {X : Type*} [MeasurableSpace X]

/-- **The bounded source densities within `δ` of uniform**, `δ ∈ [0, ∞]`:
`{f ∈ L^∞(λ) | f ≥ 0, |f − 1| ≤ δ a.e., ∫ f dλ = 1}` with the distance of `L^∞(λ)`. For `δ = ∞`,
all the bounded probability densities. -/
def sourceDensities (lam : Measure X) (δ : ℝ≥0∞) : Set (Lp ℝ ⊤ lam) :=
  {u | (∀ᵐ x ∂lam, 0 ≤ u x) ∧ (∀ᵐ x ∂lam, ENNReal.ofReal |u x - 1| ≤ δ) ∧ ∫ x, u x ∂lam = 1}

/-- The source of density `u`. -/
def sourceMeasure (lam : Measure X) (u : X → ℝ) : Measure X :=
  lam.withDensity fun x => ENNReal.ofReal (u x)

variable {lam : Measure X} [IsProbabilityMeasure lam]

theorem integrable_coeFn_top (u : Lp ℝ ⊤ lam) : Integrable u lam :=
  (Lp.memLp u).integrable le_top

omit [IsProbabilityMeasure lam] in
theorem isProbabilityMeasure_sourceMeasure {u : X → ℝ} (hu : Integrable u lam)
    (h0 : ∀ᵐ x ∂lam, 0 ≤ u x) (h1 : ∫ x, u x ∂lam = 1) :
    IsProbabilityMeasure (sourceMeasure lam u) := by
  constructor
  rw [sourceMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hu h0, h1, ENNReal.ofReal_one]

theorem integral_topToTwo (u : Lp ℝ ⊤ lam) :
    ∫ x, (topToTwo lam u : X → ℝ) x ∂lam = ∫ x, u x ∂lam :=
  integral_congr_ae (coeFn_topToTwo u)

theorem continuous_integral_top : Continuous fun u : Lp ℝ ⊤ lam => ∫ x, u x ∂lam := by
  have h : (fun u : Lp ℝ ⊤ lam => ∫ x, u x ∂lam)
      = fun u => ⟪Lp.const 2 lam (1 : ℝ), topToTwo lam u⟫_ℝ := by
    funext u
    rw [inner_const_one_left, integral_topToTwo]
  rw [h]
  exact continuous_const.inner (topToTwo lam).continuous

/-- Pointwise lower and upper bounds are closed conditions in `L^∞(λ)`. -/
theorem isClosed_setOf_ae_le (a b : ℝ) :
    IsClosed {u : Lp ℝ ⊤ lam | ∀ᵐ x ∂lam, a ≤ u x} ∧
      IsClosed {u : Lp ℝ ⊤ lam | ∀ᵐ x ∂lam, u x ≤ b} := by
  constructor
  · have h : {u : Lp ℝ ⊤ lam | ∀ᵐ x ∂lam, a ≤ u x} = Set.Ici (Lp.const ⊤ lam a) := by
      ext u
      rw [Set.mem_Ici, ← Lp.coeFn_le, Set.mem_setOf_eq]
      exact eventually_congr ((Lp.coeFn_const ⊤ lam a).mono fun x hx => by
        rw [hx, Function.const_apply])
    rw [h]; exact isClosed_Ici
  · have h : {u : Lp ℝ ⊤ lam | ∀ᵐ x ∂lam, u x ≤ b} = Set.Iic (Lp.const ⊤ lam b) := by
      ext u
      rw [Set.mem_Iic, ← Lp.coeFn_le, Set.mem_setOf_eq]
      exact eventually_congr ((Lp.coeFn_const ⊤ lam b).mono fun x hx => by
        rw [hx, Function.const_apply])
    rw [h]; exact isClosed_Iic

/-- **The space of sources is closed in `L^∞(λ)`**, hence a complete metric space. -/
theorem isClosed_sourceDensities (δ : ℝ≥0∞) : IsClosed (sourceDensities lam δ) := by
  have h1 : IsClosed {u : Lp ℝ ⊤ lam | ∫ x, u x ∂lam = 1} :=
    isClosed_singleton.preimage continuous_integral_top
  have h0 := (isClosed_setOf_ae_le (lam := lam) 0 0).1
  have hd : IsClosed {u : Lp ℝ ⊤ lam | ∀ᵐ x ∂lam, ENNReal.ofReal |u x - 1| ≤ δ} := by
    induction δ using ENNReal.recTopCoe with
    | top => simp
    | coe d =>
      have h : {u : Lp ℝ ⊤ lam | ∀ᵐ x ∂lam, ENNReal.ofReal |u x - 1| ≤ d}
          = {u : Lp ℝ ⊤ lam | ∀ᵐ x ∂lam, 1 - (d : ℝ) ≤ u x} ∩
            {u : Lp ℝ ⊤ lam | ∀ᵐ x ∂lam, u x ≤ 1 + d} := by
        ext u
        rw [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_setOf_eq, Set.mem_setOf_eq,
          ← eventually_and]
        refine eventually_congr (ae_of_all _ fun x => ?_)
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff d.coe_nonneg, abs_le]
        constructor
        · rintro ⟨a, b⟩; constructor <;> linarith
        · rintro ⟨a, b⟩; constructor <;> linarith
      rw [h]
      exact (isClosed_setOf_ae_le _ 0).1.inter (isClosed_setOf_ae_le 0 _).2
  exact h0.inter (hd.inter h1)

instance completeSpace_sourceDensities (δ : ℝ≥0∞) : CompleteSpace (sourceDensities lam δ) :=
  (isClosed_sourceDensities δ).completeSpace_coe

/-- The uniform density is a source. -/
theorem const_one_mem_sourceDensities (δ : ℝ≥0∞) :
    Lp.const ⊤ lam (1 : ℝ) ∈ sourceDensities lam δ := by
  have h := Lp.coeFn_const ⊤ lam (1 : ℝ)
  refine ⟨h.mono fun x hx => ?_, h.mono fun x hx => ?_, ?_⟩
  · rw [hx]; exact zero_le_one
  · rw [hx]; simp
  · rw [integral_congr_ae h]; simp

instance nonempty_sourceDensities (δ : ℝ≥0∞) : Nonempty (sourceDensities lam δ) :=
  ⟨⟨_, const_one_mem_sourceDensities δ⟩⟩

omit [IsProbabilityMeasure lam] in
theorem ae_abs_le_norm_top (v : Lp ℝ ⊤ lam) : ∀ᵐ x ∂lam, |v x| ≤ ‖v‖ := by
  filter_upwards [ae_le_eLpNormEssSup (μ := lam) (f := (v : X → ℝ))] with x hx
  rw [← eLpNorm_exponent_top] at hx
  have h := ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) hx
  rwa [toReal_enorm, Real.norm_eq_abs, ← Lp.norm_def] at h

/-- **Every source is approached by interior sources** (`δ > 0`): near every source is one at which
a whole ball of mean-zero perturbations stays in the space (move towards the uniform density). -/
theorem exists_interior_source {δ : ℝ≥0∞} (hδ : 0 < δ) {u : Lp ℝ ⊤ lam}
    (hu : u ∈ sourceDensities lam δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u' ∈ sourceDensities lam δ, dist u' u < ε ∧ ∃ r > 0, ∀ v : Lp ℝ ⊤ lam,
      ∫ x, v x ∂lam = 0 → ‖v‖ ≤ r → u' + v ∈ sourceDensities lam δ := by
  obtain ⟨h0, hd, h1⟩ := hu
  set o : Lp ℝ ⊤ lam := Lp.const ⊤ lam (1 : ℝ) with ho
  have hoae := Lp.coeFn_const ⊤ lam (1 : ℝ)
  set t : ℝ := min 1 (ε / (2 * (‖o - u‖ + 1))) with ht
  have hno : 0 < ‖o - u‖ + 1 := by positivity
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hdist : t * ‖o - u‖ < ε := by
    have h2 : t ≤ ε / (2 * (‖o - u‖ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [norm_nonneg (o - u)]
  obtain ⟨s, hs0, hs1, hsδ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ENNReal.ofReal s ≤ δ := by
    refine ⟨(min δ 1).toReal, ENNReal.toReal_pos (lt_min hδ one_pos).ne' (by simp), ?_, ?_⟩
    · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
    · rw [ENNReal.ofReal_toReal (by simp)]; exact min_le_left _ _
  set u' : Lp ℝ ⊤ lam := u + t • (o - u) with hu'
  have hu'ae : ∀ᵐ x ∂lam, u' x = (1 - t) * u x + t := by
    filter_upwards [Lp.coeFn_add u (t • (o - u)), Lp.coeFn_smul t (o - u), Lp.coeFn_sub o u, hoae]
      with x e1 e2 e3 e4
    rw [hu', e1, Pi.add_apply, e2, Pi.smul_apply, e3, Pi.sub_apply, e4, Function.const_apply,
      smul_eq_mul]
    ring
  have key : ∀ v : Lp ℝ ⊤ lam, ∫ x, v x ∂lam = 0 → ‖v‖ ≤ t * s →
      u' + v ∈ sourceDensities lam δ := by
    intro v hv hvr
    have hwae : ∀ᵐ x ∂lam, (u' + v : Lp ℝ ⊤ lam) x = (1 - t) * u x + t + v x := by
      filter_upwards [Lp.coeFn_add u' v, hu'ae] with x e1 e2
      rw [e1, Pi.add_apply, e2]
    have hts : t * s ≤ t := mul_le_of_le_one_right ht0.le hs1
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hwae, ae_abs_le_norm_top v, h0] with x e1 e2 e3
      rw [e1]
      have := (abs_le.1 (e2.trans hvr)).1
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) e3]
    · filter_upwards [hwae, ae_abs_le_norm_top v, hd] with x e1 e2 e3
      have h4 : |(u' + v : Lp ℝ ⊤ lam) x - 1| ≤ (1 - t) * |u x - 1| + t * s := by
        have e : (u' + v : Lp ℝ ⊤ lam) x - 1 = (1 - t) * (u x - 1) + v x := by rw [e1]; ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ?_ (e2.trans hvr))
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 ht1)]
      calc ENNReal.ofReal |(u' + v : Lp ℝ ⊤ lam) x - 1|
          ≤ ENNReal.ofReal (max |u x - 1| s) := by
            refine ENNReal.ofReal_le_ofReal (h4.trans ?_)
            nlinarith [le_max_left |u x - 1| s, le_max_right |u x - 1| s, sub_nonneg.2 ht1]
        _ ≤ δ := by
            rcases max_choice |u x - 1| s with h | h <;> rw [h]
            · exact e3
            · exact hsδ
    · have i1 : Integrable (fun x => (1 - t) * u x) lam := (integrable_coeFn_top u).const_mul _
      have i2 : Integrable (fun x => (1 - t) * u x + t) lam := i1.add (integrable_const t)
      rw [integral_congr_ae hwae, integral_add i2 (integrable_coeFn_top v),
        integral_add i1 (integrable_const t), integral_const_mul, h1, hv]
      simp
  refine ⟨u', ?_, ?_, t * s, by positivity, key⟩
  · have h := key 0 (by rw [integral_congr_ae (Lp.coeFn_zero ℝ ⊤ lam)]; simp)
      (by rw [norm_zero]; positivity)
    rwa [add_zero] at h
  · rw [dist_eq_norm, hu', add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    exact hdist

omit [IsProbabilityMeasure lam] in
/-- A source has a representative with the bounds everywhere. -/
theorem exists_representative {δ : ℝ≥0∞} {u : Lp ℝ ⊤ lam} (hu : u ∈ sourceDensities lam δ) :
    ∃ finit : X → ℝ, Measurable finit ∧ (∀ x, 0 ≤ finit x) ∧
      (∀ x, ENNReal.ofReal |finit x - 1| ≤ δ) ∧ ∫ x, finit x ∂lam = 1 ∧
      finit =ᵐ[lam] u := by
  obtain ⟨h0, hd, h1⟩ := hu
  have hum : Measurable (u : X → ℝ) := (Lp.stronglyMeasurable u).measurable
  set E : Set X := {x | 0 ≤ u x ∧ ENNReal.ofReal |u x - 1| ≤ δ} with hE
  have hEm : MeasurableSet E :=
    (measurableSet_le measurable_const hum).inter
      (measurableSet_le (continuous_abs.measurable.comp (hum.sub_const 1)).ennreal_ofReal
        measurable_const)
  classical
  have hae : E.piecewise (u : X → ℝ) (fun _ => 1) =ᵐ[lam] u := by
    filter_upwards [h0, hd] with x a b
    exact Set.piecewise_eq_of_mem _ _ _ ⟨a, b⟩
  refine ⟨E.piecewise u fun _ => 1, hum.piecewise hEm measurable_const, fun x => ?_, fun x => ?_,
    (integral_congr_ae hae).trans h1, hae⟩
  · by_cases hx : x ∈ E
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]; exact hx.1
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]; exact zero_le_one
  · by_cases hx : x ∈ E
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]; exact hx.2
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]; simp

end Sources

/-! ## (1)–(3) The Baire argument -/

section Baire

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} [IsProbabilityMeasure lam]

/-- `J u = u − ∫ u dλ` almost everywhere. -/
theorem coeFn_topToL2Zero (u : Lp ℝ ⊤ lam) :
    (topToL2Zero lam u : X → ℝ) =ᵐ[lam] fun x => u x - ∫ y, u y ∂lam := by
  rw [coe_topToL2Zero, meanProj_apply, integral_topToTwo]
  set r := (∫ x, u x ∂lam) / (lam Set.univ).toReal with hr
  filter_upwards [Lp.coeFn_sub (topToTwo lam u) (r • Lp.const 2 lam (1 : ℝ)),
    Lp.coeFn_smul r (Lp.const 2 lam (1 : ℝ)), Lp.coeFn_const 2 lam (1 : ℝ), coeFn_topToTwo u]
    with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4]
  simp [hr]

/-- `φ = f_init − f_term` in `L²₀`, for a bounded source `u` and a target density `ψ + 1`. -/
theorem coeFn_topToL2Zero_sub {u : Lp ℝ ⊤ lam} (h0 : ∀ᵐ x ∂lam, 0 ≤ u x)
    (h1 : ∫ x, u x ∂lam = 1) {Fterm : Measure X} {ψ : L2Zero ℝ lam}
    (hψ : (ψ : X → ℝ) =ᵐ[lam] fun x => (Fterm.rnDeriv lam x).toReal - 1) :
    ((topToL2Zero lam u - ψ : L2Zero ℝ lam) : X → ℝ) =ᵐ[lam]
      densityDiff lam (sourceMeasure lam u) Fterm := by
  have hum : Measurable (u : X → ℝ) := (Lp.stronglyMeasurable u).measurable
  filter_upwards [Lp.coeFn_sub (topToL2Zero lam u : Lp ℝ 2 lam) (ψ : Lp ℝ 2 lam),
    coeFn_topToL2Zero u, hψ, h0, Measure.rnDeriv_withDensity lam
      (f := fun x => ENNReal.ofReal (u x)) hum.ennreal_ofReal] with x e1 e2 e3 e4 e5
  rw [Submodule.coe_sub, e1, Pi.sub_apply, e2, e3, h1, densityDiff, sourceMeasure, e5,
    ENNReal.toReal_ofReal e4]
  ring

/-- The centred density of a probability target with density in `L²(λ)`. -/
theorem exists_centred_target {Fterm : Measure X} [IsProbabilityMeasure Fterm] (hac : Fterm ≪ lam)
    (hL2 : MemLp (fun x => (Fterm.rnDeriv lam x).toReal) 2 lam) :
    ∃ ψ : L2Zero ℝ lam, (ψ : X → ℝ) =ᵐ[lam] fun x => (Fterm.rnDeriv lam x).toReal - 1 := by
  have h : MemLp (fun x => (Fterm.rnDeriv lam x).toReal - 1) 2 lam := hL2.sub (memLp_const 1)
  refine ⟨⟨h.toLp _, toLp_mem_L2Zero h ?_⟩, h.coeFn_toLp⟩
  rw [integral_sub Measure.integrable_toReal_rnDeriv (integrable_const _),
    Measure.integral_toReal_rnDeriv hac]
  simp

variable {π : Kernel X X} [IsMarkovKernel π] (hinv : lam.bind π = lam)

/-- **(2), the perturbation**: under a one-sided gap, if `π` has local slow functions, for every
`w ∈ L²₀(λ)`, `N` and `r > 0` some bounded mean-zero `v`, `‖v‖_∞ ≤ r`, has `w + Gv ≱ −N`. -/
theorem exists_perturbation {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (transferOp₀ π lam hinv) c)
    (hslow : HasLocalSlowFunctions π lam) (w : L2Zero ℝ lam) (N : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ v : Lp ℝ ⊤ lam, ∫ x, v x ∂lam = 0 ∧ ‖v‖ ≤ r ∧
      ¬ ∀ᵐ x ∂lam, -N ≤ ((w + greenSol hinv (topToL2Zero lam v) : L2Zero ℝ lam) : X → ℝ) x := by
  have hwm : Measurable (w : X → ℝ) := (Lp.stronglyMeasurable _).measurable
  -- a set of positive measure on which `w` is bounded above
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 0 < lam {x | (w : X → ℝ) x ≤ K} := by
    by_contra hcon
    simp only [not_exists, not_lt, nonpos_iff_eq_zero] at hcon
    have h1 : lam (⋃ K : ℕ, {x | (w : X → ℝ) x ≤ K}) = 0 := measure_iUnion_null hcon
    have h2 : (⋃ K : ℕ, {x | (w : X → ℝ) x ≤ K}) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (exists_nat_ge ((w : X → ℝ) x))
    rw [h2, measure_univ] at h1
    exact one_ne_zero h1
  obtain ⟨n, hn⟩ := exists_nat_gt ((K + N) / r)
  rw [div_lt_iff₀ hr] at hn
  obtain ⟨f, hfm, ⟨M, hM⟩, hf0, ⟨B, hBA, hB, hB0, hfB⟩, hf1⟩ :=
    hslow _ (measurableSet_le hwm measurable_const) hK n
  have hf2 : MemLp f 2 lam := MemLp.of_bound hfm.aestronglyMeasurable M (ae_of_all _ hM)
  set y : L2Zero ℝ lam := ⟨hf2.toLp f, toLp_mem_L2Zero hf2 hf0⟩ with hy
  have hyf : (y : X → ℝ) =ᵐ[lam] f := hf2.coeFn_toLp
  set g : X → ℝ := fun x => -r * (f x - transfer π lam 1 f x) with hg
  have hgr : ∀ᵐ x ∂lam, ‖g x‖ ≤ r := hf1.mono fun x hx => by
    rw [hg, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hx
  have hgm : MemLp g ⊤ lam := memLp_top_of_bound
    (measurable_const.mul (hfm.sub (measurable_transfer π lam 1 f))).aestronglyMeasurable r hgr
  have hgy : g =ᵐ[lam] (((-r) • (y - transferOp₀ π lam hinv y) : L2Zero ℝ lam) : X → ℝ) := by
    filter_upwards [Lp.coeFn_smul (-r) ((y - transferOp₀ π lam hinv y : L2Zero ℝ lam) : Lp ℝ 2 lam),
      Lp.coeFn_sub (y : Lp ℝ 2 lam) (transferOp₀ π lam hinv y : Lp ℝ 2 lam),
      coeFn_transferOp₀ hinv y, hyf] with x e1 e2 e3 e4
    rw [Submodule.coe_smul, e1, Pi.smul_apply, Submodule.coe_sub, e2, Pi.sub_apply, e3, e4,
      transfer_congr_ae π lam 1 hyf, smul_eq_mul]
  have hg0 : ∫ x, g x ∂lam = 0 := by
    rw [integral_congr_ae hgy]; exact mem_L2Zero_iff.1 (Subtype.mem _)
  have hv0 : ∫ x, (hgm.toLp g) x ∂lam = 0 := by rw [integral_congr_ae hgm.coeFn_toLp, hg0]
  have hJ : topToL2Zero lam (hgm.toLp g) = (-r) • (y - transferOp₀ π lam hinv y) := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [coeFn_topToL2Zero (hgm.toLp g), hgm.coeFn_toLp, hgy] with x e1 e2 e3
    rw [e1, hv0, e2, e3, sub_zero]
  have hG : greenSol hinv (topToL2Zero lam (hgm.toLp g)) = (-r) • y := by
    rw [hJ]
    refine (map_smul (Ring.inverse (1 - transferOp₀ π lam hinv)) (-r) _).trans ?_
    exact congrArg (fun z => (-r) • z) ((greenSol_eq_iff hinv hc hgap _ y).2 rfl)
  refine ⟨hgm.toLp g, hv0, ?_, fun hcon => ?_⟩
  · rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal hr.le ?_
    exact eLpNorm_top_le_ofReal hgr
  · rw [hG] at hcon
    refine hB0.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hcon, Lp.coeFn_add (w : Lp ℝ 2 lam) (((-r) • y : L2Zero ℝ lam) : Lp ℝ 2 lam),
      Lp.coeFn_smul (-r) (y : Lp ℝ 2 lam), hyf] with x e1 e2 e3 e4 hxB
    rw [Submodule.coe_add, e2, Pi.add_apply, Submodule.coe_smul, e3, Pi.smul_apply, e4,
      smul_eq_mul] at e1
    have h1 := hfB x hxB
    have h2 : (w : X → ℝ) x ≤ K := hBA hxB
    nlinarith

/-- **(1)–(3) One policy, one target: the sources with a finite exact outflow are meagre** in the
complete metric space `sourceDensities λ δ`, `δ ∈ (0, ∞]`. The policy has a one-sided gap and local
slow functions; the target is a probability `≪ λ` with density in `L²`. -/
theorem isMeagre_hasExactOutflow {c : ℝ} (hc : c < 1)
    (hgap : OneSidedGap (transferOp₀ π lam hinv) c) (hslow : HasLocalSlowFunctions π lam)
    {Fterm : Measure X} [IsProbabilityMeasure Fterm] (hac : Fterm ≪ lam)
    (hL2 : MemLp (fun x => (Fterm.rnDeriv lam x).toReal) 2 lam) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    IsMeagre {u : sourceDensities lam δ |
      HasExactOutflow π (sourceMeasure lam (u : Lp ℝ ⊤ lam)) Fterm} := by
  obtain ⟨ψ, hψ⟩ := exists_centred_target hac hL2
  set T : sourceDensities lam δ → L2Zero ℝ lam := fun u =>
    greenSol hinv (topToL2Zero lam (u : Lp ℝ ⊤ lam) - ψ) with hT
  have hTc : Continuous T := (continuous_greenSol hinv).comp
    (((topToL2Zero lam).continuous.comp continuous_subtype_val).sub continuous_const)
  have hset : {u : sourceDensities lam δ |
      HasExactOutflow π (sourceMeasure lam (u : Lp ℝ ⊤ lam)) Fterm}
      = ⋃ N : ℕ, T ⁻¹' {g : L2Zero ℝ lam | ∀ᵐ x ∂lam, -(N : ℝ) ≤ (g : X → ℝ) x} := by
    ext u
    haveI := isProbabilityMeasure_sourceMeasure (integrable_coeFn_top (u : Lp ℝ ⊤ lam)) u.2.1
      u.2.2.2
    haveI : IsFiniteMeasure (sourceMeasure lam (u : Lp ℝ ⊤ lam)) := inferInstance
    rw [Set.mem_iUnion]
    exact hasExactOutflow_iff hinv hc hgap (Finit := sourceMeasure lam (u : Lp ℝ ⊤ lam))
      (withDensity_absolutelyContinuous _ _) hac (coeFn_topToL2Zero_sub u.2.1 u.2.2.2 hψ)
  rw [hset]
  refine isMeagre_iUnion fun N => IsNowhereDense.isMeagre ?_
  refine ((isClosed_lowerBounded lam N).preimage hTc).isNowhereDense_iff.2 ?_
  refine Set.eq_empty_iff_forall_notMem.2 fun u hu => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior u hu
  obtain ⟨u', hu', hd, r, hr, hstay⟩ := exists_interior_source hδ u.2 (half_pos hε)
  obtain ⟨v, hv0, hvr, hv⟩ := exists_perturbation hinv hc hgap hslow (T ⟨u', hu'⟩) N
    (lt_min hr (half_pos hε))
  refine hv ?_
  have hmem : (⟨u' + v, hstay v hv0 (hvr.trans (min_le_left _ _))⟩ : sourceDensities lam δ)
      ∈ Metric.ball u ε := by
    rw [Metric.mem_ball, Subtype.dist_eq]
    calc dist (u' + v) (u : Lp ℝ ⊤ lam) ≤ dist (u' + v) u' + dist u' u := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add_of_le_of_lt ?_ hd
          rw [dist_eq_norm, add_sub_cancel_left]
          exact hvr.trans (min_le_right _ _)
      _ = ε := add_halves ε
  have h := interior_subset (hball hmem)
  have e : T ⟨u' + v, hstay v hv0 (hvr.trans (min_le_left _ _))⟩
      = T ⟨u', hu'⟩ + greenSol hinv (topToL2Zero lam v) := by
    simp only [hT]
    rw [map_add, add_sub_right_comm]
    exact map_add (Ring.inverse (1 - transferOp₀ π lam hinv)) _ _
  rw [← e]
  exact h

end Baire

/-! ## (4) Families of policies: the `G_δ` of parameters -/

section Parameter

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} [IsProbabilityMeasure lam]
  {Θ : Type*} [TopologicalSpace Θ] {π : Θ → Kernel X X} [∀ θ, IsMarkovKernel (π θ)]
  (hinv : ∀ θ, lam.bind (π θ) = lam)

/-- **(4) `θ ↦ G_θ φ` is continuous into `L²`** when `θ ↦ L_θ` is strongly continuous and the gap is
locally uniform: `G_θ φ − G_θ₀ φ = G_θ (L_θ − L_θ₀) G_θ₀ φ`. -/
theorem continuous_greenSol_param
    (hcont : ∀ y, Continuous fun θ => transferOp₀ (π θ) lam (hinv θ) y)
    (hgap : ∀ θ₀, ∃ c < 1, ∀ᶠ θ in 𝓝 θ₀, OneSidedGap (transferOp₀ (π θ) lam (hinv θ)) c)
    (φ : L2Zero ℝ lam) : Continuous fun θ => greenSol (hinv θ) φ := by
  refine continuous_iff_continuousAt.2 fun θ₀ => ?_
  obtain ⟨c, hc, hev⟩ := hgap θ₀
  have hc0 : 0 < 1 - c := by linarith
  set g₀ := greenSol (hinv θ₀) φ with hg₀
  have h0 : g₀ - transferOp₀ (π θ₀) lam (hinv θ₀) g₀ = φ :=
    (greenSol_eq_iff (hinv θ₀) hc hev.self_of_nhds φ g₀).1 rfl
  have hlim : Tendsto (fun θ => ‖transferOp₀ (π θ) lam (hinv θ) g₀
      - transferOp₀ (π θ₀) lam (hinv θ₀) g₀‖ / (1 - c)) (𝓝 θ₀) (𝓝 0) := by
    have h := (((hcont g₀).tendsto θ₀).sub_const
      (transferOp₀ (π θ₀) lam (hinv θ₀) g₀)).norm.div_const (1 - c)
    simpa using h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun θ =>
    norm_nonneg _) (hev.mono fun θ hθ => ?_) hlim)
  have e : greenSol (hinv θ) φ - g₀ = greenSol (hinv θ)
      (transferOp₀ (π θ) lam (hinv θ) g₀ - transferOp₀ (π θ₀) lam (hinv θ₀) g₀) := by
    symm
    rw [greenSol_eq_iff (hinv θ) hc hθ, map_sub]
    have h1 := (greenSol_eq_iff (hinv θ) hc hθ φ _).1 rfl
    calc greenSol (hinv θ) φ - g₀ - (transferOp₀ (π θ) lam (hinv θ) (greenSol (hinv θ) φ)
            - transferOp₀ (π θ) lam (hinv θ) g₀)
        = (greenSol (hinv θ) φ - transferOp₀ (π θ) lam (hinv θ) (greenSol (hinv θ) φ))
            - g₀ + transferOp₀ (π θ) lam (hinv θ) g₀ := by abel
      _ = (g₀ - transferOp₀ (π θ₀) lam (hinv θ₀) g₀) - g₀ + transferOp₀ (π θ) lam (hinv θ) g₀ := by
          rw [h1, h0]
      _ = _ := by abel
  rw [e]
  exact norm_greenSol_le (hinv θ) hc hθ _

/-- **(4) For every pair `F_init, F_term`, the parameters without a finite exact outflow form a
`G_δ`** (possibly empty), when `θ ↦ L_θ` is strongly continuous with a locally uniform
one-sided gap. `F_init, F_term ≪ λ` finite of equal mass, `f_init − f_term ∈ L²`. -/
theorem isGδ_not_hasExactOutflow
    (hcont : ∀ y, Continuous fun θ => transferOp₀ (π θ) lam (hinv θ) y)
    (hgap : ∀ θ₀, ∃ c < 1, ∀ᶠ θ in 𝓝 θ₀, OneSidedGap (transferOp₀ (π θ) lam (hinv θ)) c)
    {Finit Fterm : Measure X} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam)
    (hterm : Fterm ≪ lam) (hmass : Finit Set.univ = Fterm Set.univ)
    (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) :
    IsGδ {θ | ¬ HasExactOutflow (π θ) Finit Fterm} := by
  set φ := densityDiffL2 hinit hterm hmass hL2
  have hset : {θ | ¬ HasExactOutflow (π θ) Finit Fterm} = ⋂ N : ℕ,
      ((fun θ => greenSol (hinv θ) φ) ⁻¹'
        {g : L2Zero ℝ lam | ∀ᵐ x ∂lam, -(N : ℝ) ≤ (g : X → ℝ) x})ᶜ := by
    ext θ
    obtain ⟨c, hc, hev⟩ := hgap θ
    rw [Set.mem_setOf_eq, hasExactOutflow_iff (hinv θ) hc hev.self_of_nhds hinit hterm
      (coeFn_densityDiffL2 hinit hterm hmass hL2), not_exists, Set.mem_iInter]
    rfl
  rw [hset]
  exact IsGδ.iInter_of_isOpen fun N => ((isClosed_lowerBounded lam N).preimage
    (continuous_greenSol_param hinv hcont hgap φ)).isOpen_compl

/-- **(3)–(4) assembled: generic sources.** `Θ` separable, `θ ↦ L_θ` strongly continuous with a
locally uniform one-sided gap, each `π_θ` with local slow functions; `C ⊆ Θ` countable, countably
many targets `F_term ≪ λ`, probabilities with densities in `L²`. For all `u` outside a meagre subset
of `sourceDensities λ δ`, `δ ∈ (0, ∞]`, and every target `k`, the set of `θ` for which `π_θ` has no
finite exact outflow from `u λ` to `F_term k` contains `C` and is a dense `G_δ`. -/
theorem residual_sources_without_exact_outflow [TopologicalSpace.SeparableSpace Θ]
    (hcont : ∀ y, Continuous fun θ => transferOp₀ (π θ) lam (hinv θ) y)
    (hgap : ∀ θ₀, ∃ c < 1, ∀ᶠ θ in 𝓝 θ₀, OneSidedGap (transferOp₀ (π θ) lam (hinv θ)) c)
    (hslow : ∀ θ, HasLocalSlowFunctions (π θ) lam) {κ : Type*} [Countable κ] {Fterm : κ → Measure X}
    [∀ k, IsProbabilityMeasure (Fterm k)] (hac : ∀ k, Fterm k ≪ lam)
    (hL2 : ∀ k, MemLp (fun x => ((Fterm k).rnDeriv lam x).toReal) 2 lam) {C : Set Θ}
    (hC : C.Countable) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ u : sourceDensities lam δ in residual (sourceDensities lam δ), ∀ k,
      C ⊆ {θ | ¬ HasExactOutflow (π θ) (sourceMeasure lam (u : Lp ℝ ⊤ lam)) (Fterm k)} ∧
      IsGδ {θ | ¬ HasExactOutflow (π θ) (sourceMeasure lam (u : Lp ℝ ⊤ lam)) (Fterm k)} ∧
      Dense {θ | ¬ HasExactOutflow (π θ) (sourceMeasure lam (u : Lp ℝ ⊤ lam)) (Fterm k)} := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense Θ
  have h1 : ∀ᶠ u : sourceDensities lam δ in residual (sourceDensities lam δ), ∀ k, ∀ θ ∈ C ∪ D,
      ¬ HasExactOutflow (π θ) (sourceMeasure lam (u : Lp ℝ ⊤ lam)) (Fterm k) := by
    refine eventually_countable_forall.2 fun k => (eventually_countable_ball (hC.union hD)).2
      fun θ _ => ?_
    obtain ⟨c, hc, hev⟩ := hgap θ
    exact isMeagre_hasExactOutflow (hinv θ) hc hev.self_of_nhds (hslow θ) (hac k) (hL2 k) hδ
  refine h1.mono fun u hu k => ⟨fun θ hθ => hu k θ (Or.inl hθ), ?_,
    hDd.mono fun θ hθ => hu k θ (Or.inr hθ)⟩
  haveI := isProbabilityMeasure_sourceMeasure (integrable_coeFn_top (u : Lp ℝ ⊤ lam)) u.2.1
    u.2.2.2
  obtain ⟨ψ, hψ⟩ := exists_centred_target (hac k) (hL2 k)
  exact isGδ_not_hasExactOutflow hinv hcont hgap
    (Finit := sourceMeasure lam (u : Lp ℝ ⊤ lam)) (withDensity_absolutelyContinuous _ _) (hac k)
    (by rw [measure_univ, measure_univ])
    ((Lp.memLp _).ae_eq (coeFn_topToL2Zero_sub u.2.1 u.2.2.2 hψ))

/-- From a residual property of sources to one source function, bounds everywhere. -/
theorem exists_source_of_residual {δ : ℝ≥0∞} {P : Measure X → Prop}
    (h : ∀ᶠ u : sourceDensities lam δ in residual (sourceDensities lam δ),
      P (sourceMeasure lam (u : Lp ℝ ⊤ lam))) :
    ∃ finit : X → ℝ, Measurable finit ∧ (∀ x, 0 ≤ finit x) ∧
      (∀ x, ENNReal.ofReal |finit x - 1| ≤ δ) ∧ ∫ x, finit x ∂lam = 1 ∧
      P (lam.withDensity fun x => ENNReal.ofReal (finit x)) := by
  obtain ⟨u, hu⟩ := (dense_of_mem_residual h).nonempty
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_representative u.2
  refine ⟨f, h1, h2, h3, h4, ?_⟩
  have e : (lam.withDensity fun x => ENNReal.ofReal (f x)) = sourceMeasure lam (u : Lp ℝ ⊤ lam) :=
    withDensity_congr_ae (h5.mono fun x hx => by simp only [hx])
  rw [e]
  exact hu

end Parameter

/-! ## The torus: constant positive weights and translations -/

section Torus

variable {d p : ℕ}

/-- An average with weights `αᵢ ≥ m ≥ 0`, `∑ αᵢ = 1`, of `p` contractions keeps the part `pm` of the
one-sided gap `1 − c₀` of the uniform average. -/
theorem oneSidedGap_avgOp_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NeZero p] {U : Fin p → E →L[ℝ] E} (hU : ∀ i, ‖U i‖ ≤ 1) {c₀ : ℝ}
    (h : OneSidedGap (avgOp ℝ (fun _ : Fin p => 1 / (p : ℝ)) U) c₀) {α : Fin p → ℝ}
    (hα1 : ∑ i, α i = 1) {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ i, m ≤ α i) :
    OneSidedGap (avgOp ℝ α U) (1 - p * m * (1 - c₀)) := by
  intro x
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hexp : ∀ β : Fin p → ℝ, RCLike.re ⟪avgOp ℝ β U x, x⟫_ℝ = ∑ i, β i * ⟪U i x, x⟫_ℝ :=
    fun β => by
      rw [avgOp_apply, sum_inner]
      simp [inner_smul_left]
  have h1 := h x
  rw [hexp, ← Finset.mul_sum, one_div, inv_mul_le_iff₀ hp] at h1
  rw [hexp]
  have h2 : ∀ i, ⟪U i x, x⟫_ℝ ≤ ‖x‖ ^ 2 := fun i => by
    calc ⟪U i x, x⟫_ℝ ≤ ‖U i x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * ‖x‖ := by
          gcongr
          exact ((U i).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (hU i))
      _ = ‖x‖ ^ 2 := (sq _).symm
  have h3 : ∑ i, α i * ⟪U i x, x⟫_ℝ ≤
      ∑ i, (α i * ‖x‖ ^ 2 - m * ‖x‖ ^ 2 + m * ⟪U i x, x⟫_ℝ) :=
    Finset.sum_le_sum fun i _ => by nlinarith [hm i, h2 i]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hα1, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h3
  nlinarith [mul_le_mul_of_nonneg_left h1 hm0]

/-- The constant positive weight vectors: `αᵢ > 0`, `∑ αᵢ = 1` (a softmax head that ignores the
state). -/
def PosWeights (p : ℕ) : Set (Fin p → ℝ) := {α | (∀ i, 0 < α i) ∧ ∑ i, α i = 1}

/-- The uniform weights `1/p`. -/
def uniformWeights (p : ℕ) [NeZero p] : PosWeights p :=
  ⟨fun _ => 1 / (p : ℝ), fun _ => by have := NeZero.pos p; positivity,
    burgerTorus_sum_uniformWeight⟩

/-- **The EGF policy of the moves `x ↦ Aᵢx + bᵢ` with constant positive weights `α`**, as a function
of `θ = (α, b)`. -/
def torusWeightKernel {A : Fin p → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i, IsUnit (A i).det)
    (θ : PosWeights p × (Fin p → UnitAddTorus (Fin d))) :
    Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d)) :=
  egfKernelConst (θ.1 : Fin p → ℝ) (measurePreserving_torusAffineMEquiv hA θ.2)

variable {A : Fin p → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i, IsUnit (A i).det)

/-- At the uniform weights it is `torusUniformKernel`. -/
theorem torusWeightKernel_uniformWeights [NeZero p] (b : Fin p → UnitAddTorus (Fin d)) :
    torusWeightKernel hA (uniformWeights p, b) = torusUniformKernel A b := rfl

instance isMarkovKernel_torusWeightKernel (θ : PosWeights p × (Fin p → UnitAddTorus (Fin d))) :
    IsMarkovKernel (torusWeightKernel hA θ) :=
  isMarkovKernel_egfKernelConst _ (fun i => (θ.1.2.1 i).le) θ.1.2.2

theorem bind_torusWeightKernel (θ : PosWeights p × (Fin p → UnitAddTorus (Fin d))) :
    (volume : Measure (UnitAddTorus (Fin d))).bind (torusWeightKernel hA θ) = volume :=
  bind_egfKernelConst _ (fun i => (θ.1.2.1 i).le) θ.1.2.2

/-- `L_θ = ∑ᵢ αᵢ U_{Φᵢ⁻¹}` on `L²₀`. -/
theorem transferOp₀_torusWeightKernel (θ : PosWeights p × (Fin p → UnitAddTorus (Fin d))) :
    transferOp₀ (torusWeightKernel hA θ) volume (bind_torusWeightKernel hA θ) =
      avgOp ℝ (θ.1 : Fin p → ℝ) fun i => koopman₀ ℝ (MeasurePreserving.symm
        (torusAffineMEquiv (A i) (θ.2 i) (hA i)) (measurePreserving_torusAffineMEquiv hA θ.2 i)) :=
  (transferOp₀_egfKernelConst (measurePreserving_torusAffineMEquiv hA θ.2)
    (fun i => (θ.1.2.1 i).le) θ.1.2.2).trans (adjoint_markovOp₀ _ _ _)

/-- **Strong continuity**: `(α, b) ↦ L_{α,b} y` is continuous into `L²₀(𝕋^d)` for each `y`. (Not in
operator norm; see the module docstring.) -/
theorem continuous_transferOp₀_torusWeightKernel
    (y : L2Zero ℝ (volume : Measure (UnitAddTorus (Fin d)))) :
    Continuous fun θ => transferOp₀ (torusWeightKernel hA θ) volume (bind_torusWeightKernel hA θ) y
    := by
  simp_rw [transferOp₀_torusWeightKernel hA, avgOp_apply]
  refine continuous_finsetSum _ fun i _ => ?_
  refine Continuous.smul (by
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)) ?_
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  let g : PosWeights p × (Fin p → UnitAddTorus (Fin d)) →
      C(UnitAddTorus (Fin d), UnitAddTorus (Fin d)) := fun θ =>
    ⟨torusAffine (A i)⁻¹ (-torusLin (A i)⁻¹ (θ.2 i)), continuous_torusAffine _ _⟩
  have hg : Continuous g := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun q : (PosWeights p × (Fin p → UnitAddTorus (Fin d))) ×
      UnitAddTorus (Fin d) => torusLin (A i)⁻¹ q.2 + -torusLin (A i)⁻¹ (q.1.2 i)
    exact ((continuous_torusLin _).comp continuous_snd).add ((continuous_torusLin _).comp
      ((continuous_apply i).comp (continuous_snd.comp continuous_fst))).neg
  exact Continuous.compMeasurePreservingLp (continuous_const (y := (y : Lp ℝ 2 volume))) hg
    (fun θ => MeasurePreserving.symm (torusAffineMEquiv (A i) (θ.2 i) (hA i))
      (measurePreserving_torusAffineMEquiv hA θ.2 i)) (by simp)

variable [NeZero p]

/-- **The gap is locally uniform in `(α, b)`** when the uniform weights have a gap `c₀ < 1`
common to all translations. -/
theorem eventually_oneSidedGap_torusWeightKernel {c₀ : ℝ} (hc₀ : c₀ < 1)
    (hgap : ∀ b, OneSidedGap (transferOp₀ (torusWeightKernel hA (uniformWeights p, b)) volume
      (bind_torusWeightKernel hA (uniformWeights p, b))) c₀)
    (θ₀ : PosWeights p × (Fin p → UnitAddTorus (Fin d))) :
    ∃ c < 1, ∀ᶠ θ in 𝓝 θ₀, OneSidedGap (transferOp₀ (torusWeightKernel hA θ) volume
      (bind_torusWeightKernel hA θ)) c := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min (θ₀.1 : Fin p → ℝ)
  set m : ℝ := (θ₀.1 : Fin p → ℝ) i₀ / 2 with hm
  have hm0 : 0 < m := half_pos (θ₀.1.2.1 i₀)
  refine ⟨1 - p * m * (1 - c₀), ?_, ?_⟩
  · have : 0 < p * m * (1 - c₀) := by have := sub_pos.2 hc₀; positivity
    linarith
  · have hev : ∀ᶠ θ : PosWeights p × (Fin p → UnitAddTorus (Fin d)) in 𝓝 θ₀,
        ∀ i, m < (θ.1 : Fin p → ℝ) i := by
      refine eventually_all.2 fun i => ?_
      have hc : Continuous fun θ : PosWeights p × (Fin p → UnitAddTorus (Fin d)) =>
          (θ.1 : Fin p → ℝ) i :=
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
      exact (hc.tendsto θ₀).eventually (lt_mem_nhds
        (lt_of_lt_of_le (half_lt_self (θ₀.1.2.1 i₀)) (hi₀ i)))
    refine hev.mono fun θ hθ => ?_
    have h := hgap θ.2
    rw [transferOp₀_torusWeightKernel] at h ⊢
    exact oneSidedGap_avgOp_of_le (fun i => norm_koopman₀_le _) h θ.1.2.2 hm0.le fun i => (hθ i).le

/-- **Generic sources on `𝕋^d`, `d ≥ 1`.** Moves `x ↦ Aᵢx + bᵢ`, `det Aᵢ = ±1`, whose uniform policy
has a one-sided gap `c₀ < 1` common to all translations; `C` a countable set of pairs (constant
positive weights, translations); countably many targets `F_term ≪ λ`, probabilities with densities
in `L²`. For all `u` outside a meagre subset of `sourceDensities λ δ`, `δ ∈ (0, ∞]`, and every
target, the set of `(α, b)` without a finite exact outflow from `u λ` contains `C` and is a dense
`G_δ`. -/
theorem torus_residual_sources [NeZero d] {c₀ : ℝ} (hc₀ : c₀ < 1)
    (hgap : ∀ b, OneSidedGap (transferOp₀ (torusWeightKernel hA (uniformWeights p, b)) volume
      (bind_torusWeightKernel hA (uniformWeights p, b))) c₀)
    {κ : Type*} [Countable κ] {Fterm : κ → Measure (UnitAddTorus (Fin d))}
    [∀ k, IsProbabilityMeasure (Fterm k)] (hac : ∀ k, Fterm k ≪ volume)
    (hL2 : ∀ k, MemLp (fun x => ((Fterm k).rnDeriv volume x).toReal) 2 volume)
    {C : Set (PosWeights p × (Fin p → UnitAddTorus (Fin d)))} (hC : C.Countable) {δ : ℝ≥0∞}
    (hδ : 0 < δ) :
    ∀ᶠ u : sourceDensities volume δ in residual (sourceDensities volume δ), ∀ k,
      C ⊆ {θ | ¬ HasExactOutflow (torusWeightKernel hA θ)
        (sourceMeasure volume u.1) (Fterm k)} ∧
      IsGδ {θ | ¬ HasExactOutflow (torusWeightKernel hA θ)
        (sourceMeasure volume u.1) (Fterm k)} ∧
      Dense {θ | ¬ HasExactOutflow (torusWeightKernel hA θ)
        (sourceMeasure volume u.1) (Fterm k)} := by
  haveI := noAtoms_volume_unitAddTorus d
  exact residual_sources_without_exact_outflow (bind_torusWeightKernel hA)
    (continuous_transferOp₀_torusWeightKernel hA)
    (eventually_oneSidedGap_torusWeightKernel hA hc₀ hgap)
    (fun θ => hasLocalSlowFunctions_egfKernelConst _ (fun i => (θ.1.2.1 i).le) θ.1.2.2) hac hL2 hC
    hδ

/-- The same at the uniform weights: the set of translations is a dense `G_δ` of `(𝕋^d)^p`. -/
theorem torus_residual_sources_uniform [NeZero d] {c₀ : ℝ} (hc₀ : c₀ < 1)
    (hgap : ∀ b, OneSidedGap (transferOp₀ (torusWeightKernel hA (uniformWeights p, b)) volume
      (bind_torusWeightKernel hA (uniformWeights p, b))) c₀)
    {κ : Type*} [Countable κ] {Fterm : κ → Measure (UnitAddTorus (Fin d))}
    [∀ k, IsProbabilityMeasure (Fterm k)] (hac : ∀ k, Fterm k ≪ volume)
    (hL2 : ∀ k, MemLp (fun x => ((Fterm k).rnDeriv volume x).toReal) 2 volume)
    {C : Set (Fin p → UnitAddTorus (Fin d))} (hC : C.Countable) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ u : sourceDensities volume δ in residual (sourceDensities volume δ), ∀ k,
      C ⊆ {b | ¬ HasExactOutflow (torusUniformKernel A b)
        (sourceMeasure volume u.1) (Fterm k)} ∧
      IsGδ {b | ¬ HasExactOutflow (torusUniformKernel A b)
        (sourceMeasure volume u.1) (Fterm k)} ∧
      Dense {b | ¬ HasExactOutflow (torusUniformKernel A b)
        (sourceMeasure volume u.1) (Fterm k)} := by
  obtain ⟨D, hD, hDd⟩ :=
    TopologicalSpace.exists_countable_dense (Fin p → UnitAddTorus (Fin d))
  have hι : Continuous fun b : Fin p → UnitAddTorus (Fin d) => (uniformWeights p, b) :=
    continuous_const.prodMk continuous_id
  refine (torus_residual_sources hA hc₀ hgap hac hL2
    ((hC.union hD).image fun b => (uniformWeights p, b)) hδ).mono fun u hu k => ?_
  obtain ⟨h1, h2, -⟩ := hu k
  have hsub : ∀ b ∈ C ∪ D,
      ¬ HasExactOutflow (torusUniformKernel A b) (sourceMeasure volume u.1) (Fterm k) :=
    fun b hb => by
      rw [← torusWeightKernel_uniformWeights hA b]
      exact h1 (Set.mem_image_of_mem _ hb)
  have hset : {b | ¬ HasExactOutflow (torusUniformKernel A b) (sourceMeasure volume u.1) (Fterm k)}
      = (fun b => (uniformWeights p, b)) ⁻¹' {θ | ¬ HasExactOutflow (torusWeightKernel hA θ)
        (sourceMeasure volume u.1) (Fterm k)} := by
    ext b
    rw [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_setOf_eq, torusWeightKernel_uniformWeights]
  refine ⟨fun b hb => hsub b (Or.inl hb), ?_, hDd.mono fun b hb => hsub b (Or.inr hb)⟩
  rw [hset]
  exact h2.preimage hι

end Torus

/-! ## EGF's minimal four moves on `𝕋²` -/

section Minimal

/-- The uniform gap `c₀ = 1 − 23/2640`, every translation. -/
theorem minimalMoves_oneSidedGap_uniformWeights (b : Fin 4 → UnitAddTorus (Fin 2)) :
    OneSidedGap (transferOp₀ (torusWeightKernel isUnit_det_minimalMoves (uniformWeights 4, b))
      volume (bind_torusWeightKernel isUnit_det_minimalMoves (uniformWeights 4, b)))
      (1 - 23 / 2640) :=
  (minimalMoves_l2_inverse b).1

/-- The gap at constant weights `αᵢ ≥ m ≥ 0`: `c = 1 − 4m · 23/2640`, every translation. -/
theorem minimalMoves_oneSidedGap_weights (θ : PosWeights 4 × (Fin 4 → UnitAddTorus (Fin 2))) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ i, m ≤ (θ.1 : Fin 4 → ℝ) i) :
    OneSidedGap (transferOp₀ (torusWeightKernel isUnit_det_minimalMoves θ) volume
      (bind_torusWeightKernel isUnit_det_minimalMoves θ)) (1 - 4 * m * (23 / 2640)) := by
  have h := minimalMoves_oneSidedGap_uniformWeights θ.2
  rw [transferOp₀_torusWeightKernel] at h ⊢
  have h1 := oneSidedGap_avgOp_of_le (fun i => norm_koopman₀_le _) h θ.1.2.2 hm0 hm
  have e : (1 : ℝ) - 4 * m * (23 / 2640) = 1 - ((4 : ℕ) : ℝ) * m * (1 - (1 - 23 / 2640)) := by
    push_cast; ring
  rw [e]
  exact h1

/-- The uniform density is in `L²`. -/
theorem memLp_rnDeriv_self {X : Type*} [MeasurableSpace X] (lam : Measure X)
    [IsProbabilityMeasure lam] : MemLp (fun x => (lam.rnDeriv lam x).toReal) 2 lam :=
  (memLp_const (1 : ℝ)).ae_eq ((Measure.rnDeriv_self lam).mono fun x hx => by simp [hx])

/-- **The exceptional sources are meagre**: for countable `C` (constant positive weights,
translations) and countably many targets `F_term ≪ λ`, probabilities with densities in `L²`, the
`u ∈ sourceDensities λ δ` with a finite exact outflow from `u λ` to some target for some `θ ∈ C`
form a meagre subset of this non-empty complete metric space, for every `δ ∈ (0, ∞]`. -/
theorem minimalMoves_isMeagre_sources {κ : Type*} [Countable κ]
    {Fterm : κ → Measure (UnitAddTorus (Fin 2))} [∀ k, IsProbabilityMeasure (Fterm k)]
    (hac : ∀ k, Fterm k ≪ volume)
    (hL2 : ∀ k, MemLp (fun x => ((Fterm k).rnDeriv volume x).toReal) 2 volume)
    {C : Set (PosWeights 4 × (Fin 4 → UnitAddTorus (Fin 2)))} (hC : C.Countable) {δ : ℝ≥0∞}
    (hδ : 0 < δ) :
    IsMeagre {u : sourceDensities (volume : Measure (UnitAddTorus (Fin 2))) δ | ∃ k, ∃ θ ∈ C,
      HasExactOutflow (torusWeightKernel isUnit_det_minimalMoves θ) (sourceMeasure volume u.1)
        (Fterm k)} := by
  rw [IsMeagre]
  filter_upwards [torus_residual_sources isUnit_det_minimalMoves (by norm_num)
    minimalMoves_oneSidedGap_uniformWeights hac hL2 hC hδ] with u hu
  rintro ⟨k, θ, hθ, h⟩
  exact (hu k).1 hθ h

/-- **One source defeats a countable set of translations and a dense `G_δ` of them** (minimal four
moves on `𝕋²`, uniform weights). For every countable `C ⊆ (𝕋²)⁴` and `δ > 0` there is one measurable
`f_init ≥ 0`, `|f_init − 1| ≤ δ` everywhere, `∫ f_init = 1`, such that for every `b ∈ C` no finite
`F_out` (`≪ λ` or not) is flow matching from `f_init λ` to `λ` for the policy at translations `b`;
and the set of all `b` with that property is a dense `G_δ` of `(𝕋²)⁴`. `f_init` depends on `C` and
`δ`, the `G_δ` on `f_init`; nothing is said of its Haar measure. -/
theorem minimalMoves_one_source_countable_translations
    {C : Set (Fin 4 → UnitAddTorus (Fin 2))} (hC : C.Countable) {δ : ℝ} (hδ : 0 < δ) :
    ∃ finit : UnitAddTorus (Fin 2) → ℝ, Measurable finit ∧ (∀ x, 0 ≤ finit x) ∧
      (∀ x, |finit x - 1| ≤ δ) ∧ ∫ x, finit x = 1 ∧
      (∀ b ∈ C, ∀ Fout : Measure (UnitAddTorus (Fin 2)), IsFiniteMeasure Fout →
        ¬ IsFlowMatching (torusUniformKernel minimalMoves b) Fout
          (volume.withDensity fun x => ENNReal.ofReal (finit x)) volume) ∧
      IsGδ {b | ∀ Fout : Measure (UnitAddTorus (Fin 2)), IsFiniteMeasure Fout →
        ¬ IsFlowMatching (torusUniformKernel minimalMoves b) Fout
          (volume.withDensity fun x => ENNReal.ofReal (finit x)) volume} ∧
      Dense {b | ∀ Fout : Measure (UnitAddTorus (Fin 2)), IsFiniteMeasure Fout →
        ¬ IsFlowMatching (torusUniformKernel minimalMoves b) Fout
          (volume.withDensity fun x => ENNReal.ofReal (finit x)) volume} := by
  have h := torus_residual_sources_uniform isUnit_det_minimalMoves (by norm_num)
    minimalMoves_oneSidedGap_uniformWeights (κ := Unit) (Fterm := fun _ => volume) (fun _ => .rfl)
    (fun _ => memLp_rnDeriv_self _) hC (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨f, h1, h2, h3, h4, h5, h6, h7⟩ := exists_source_of_residual
    (P := fun m => C ⊆ {b | ¬ HasExactOutflow (torusUniformKernel minimalMoves b) m volume} ∧
      IsGδ {b | ¬ HasExactOutflow (torusUniformKernel minimalMoves b) m volume} ∧
      Dense {b | ¬ HasExactOutflow (torusUniformKernel minimalMoves b) m volume})
    (h.mono fun u hu => hu ())
  simp only [HasExactOutflow, not_exists, not_and] at h5 h6 h7
  exact ⟨f, h1, h2, fun x => (ENNReal.ofReal_le_ofReal_iff hδ.le).1 (h3 x), h4,
    fun b hb => h5 hb, h6, h7⟩

/-- **The same with constant positive weights** (5): for every countable set `C` of pairs (constant
positive weights, translations) and `δ > 0`, one `f_init` for all of `C`, and for a dense `G_δ` of
`{α > 0, ∑ αᵢ = 1} × (𝕋²)⁴`; uniform target. The gap at `α` is `minimalMoves_oneSidedGap_weights`.
Weights depending on the state are not covered. -/
theorem minimalMoves_one_source_countable_weights
    {C : Set (PosWeights 4 × (Fin 4 → UnitAddTorus (Fin 2)))} (hC : C.Countable) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ finit : UnitAddTorus (Fin 2) → ℝ, Measurable finit ∧ (∀ x, 0 ≤ finit x) ∧
      (∀ x, |finit x - 1| ≤ δ) ∧ ∫ x, finit x = 1 ∧
      (∀ θ ∈ C, ∀ Fout : Measure (UnitAddTorus (Fin 2)), IsFiniteMeasure Fout →
        ¬ IsFlowMatching (torusWeightKernel isUnit_det_minimalMoves θ) Fout
          (volume.withDensity fun x => ENNReal.ofReal (finit x)) volume) ∧
      IsGδ {θ | ∀ Fout : Measure (UnitAddTorus (Fin 2)), IsFiniteMeasure Fout →
        ¬ IsFlowMatching (torusWeightKernel isUnit_det_minimalMoves θ) Fout
          (volume.withDensity fun x => ENNReal.ofReal (finit x)) volume} ∧
      Dense {θ | ∀ Fout : Measure (UnitAddTorus (Fin 2)), IsFiniteMeasure Fout →
        ¬ IsFlowMatching (torusWeightKernel isUnit_det_minimalMoves θ) Fout
          (volume.withDensity fun x => ENNReal.ofReal (finit x)) volume} := by
  have h := torus_residual_sources isUnit_det_minimalMoves (by norm_num)
    minimalMoves_oneSidedGap_uniformWeights (κ := Unit) (Fterm := fun _ => volume) (fun _ => .rfl)
    (fun _ => memLp_rnDeriv_self _) hC (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨f, h1, h2, h3, h4, h5, h6, h7⟩ := exists_source_of_residual
    (P := fun m =>
      C ⊆ {θ | ¬ HasExactOutflow (torusWeightKernel isUnit_det_minimalMoves θ) m volume} ∧
      IsGδ {θ | ¬ HasExactOutflow (torusWeightKernel isUnit_det_minimalMoves θ) m volume} ∧
      Dense {θ | ¬ HasExactOutflow (torusWeightKernel isUnit_det_minimalMoves θ) m volume})
    (h.mono fun u hu => hu ())
  simp only [HasExactOutflow, not_exists, not_and] at h5 h6 h7
  exact ⟨f, h1, h2, fun x => (ENNReal.ofReal_le_ofReal_iff hδ.le).1 (h3 x), h4,
    fun θ hθ => h5 hθ, h6, h7⟩

/-- **A dense `G_δ` can be null** in the space `(𝕋²)⁴` of translations itself: so the dense `G_δ` of
`minimalMoves_one_source_countable_translations` gives nothing for almost every `b`. -/
theorem exists_dense_Gδ_null_translations :
    ∃ s : Set (Fin 4 → UnitAddTorus (Fin 2)), IsGδ s ∧ Dense s ∧ volume s = 0 := by
  haveI := noAtoms_volume_unitAddTorus 2
  haveI : NoAtoms (volume : Measure (Fin 4 → UnitAddTorus (Fin 2))) :=
    Measure.pi_noAtoms (μ := fun _ : Fin 4 => (volume : Measure (UnitAddTorus (Fin 2)))) 0
  haveI : (volume : Measure (Fin 4 → UnitAddTorus (Fin 2))).OuterRegular :=
    (Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure _).toOuterRegular
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (Fin 4 → UnitAddTorus (Fin 2))
  have h0 : (volume : Measure (Fin 4 → UnitAddTorus (Fin 2))) D = 0 := hD.measure_zero _
  have h : ∀ n : ℕ, ∃ U ⊇ D, IsOpen U ∧
      (volume : Measure (Fin 4 → UnitAddTorus (Fin 2))) U < ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    Set.exists_isOpen_lt_of_lt D _ (by rw [h0]; simp)
  choose U hUD hUo hU using h
  refine ⟨⋂ n, U n, IsGδ.iInter_of_isOpen hUo, hDd.mono (Set.subset_iInter hUD), ?_⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.2 hε).ne'
  rw [zero_add]
  exact (measure_mono (Set.iInter_subset _ n)).trans ((hU n).le.trans
    ((ENNReal.inv_le_inv.2 le_self_add).trans hn.le))

/-! ### Families (`def:universal_family` as printed) -/

/-- **A family whose policies all lack an exact outflow from one source `f_init λ` to `λ`,
`|f_init − 1| ≤ 1`, is not universal in the exact sense of Definition 3.2** (`main.tex:249–252`);
the policies may differ
(`EGF.not_isUniversalFamily_of_policy` is the case of one policy). -/
theorem not_isUniversalFamily_of_source {X : Type*} [MeasurableSpace X] {lam : Measure X}
    [IsProbabilityMeasure lam] {finit : X → ℝ} (hm : Measurable finit) (h0 : ∀ x, 0 ≤ finit x)
    (h1 : ∀ x, |finit x - 1| ≤ 1) (hint : ∫ x, finit x ∂lam = 1) {𝓕 : Set (GenerativeFlow X)}
    (hno : ∀ F ∈ 𝓕, ∀ Fout : Measure X, IsFiniteMeasure Fout →
      ¬ IsFlowMatching F.policy Fout (lam.withDensity fun x => ENNReal.ofReal (finit x)) lam) :
    ¬ IsUniversalFamily lam 𝓕 := by
  intro h
  have h2 : ∀ x, finit x ≤ 2 := fun x => by linarith [(abs_le.1 (h1 x)).2]
  have hi : Integrable finit lam := integrable_of_abs_le hm (M := 2) fun x => by
    rw [abs_of_nonneg (h0 x)]; exact h2 x
  have hprob := isProbabilityMeasure_sourceMeasure hi (ae_of_all _ h0) hint
  obtain ⟨F, hF, hFM⟩ := h lam (lam.withDensity fun x => ENNReal.ofReal (finit x)) inferInstance
    hprob .rfl (withDensity_absolutelyContinuous _ _)
    ⟨1, (Measure.rnDeriv_self lam).mono fun x hx => by rw [hx]; simp⟩
    ⟨2, by
      filter_upwards [Measure.rnDeriv_withDensity lam
        (f := fun x => ENNReal.ofReal (finit x)) hm.ennreal_ofReal] with x hx
      rw [hx]
      exact ENNReal.ofReal_le_of_le_toReal (by simpa using h2 x)⟩
  exact hno F hF F.outflow inferInstance hFM

/-- **No family with countably many policies of the minimal four moves is universal as printed**:
constant positive weights, any translations, any outflows. -/
theorem minimalMoves_not_isUniversalFamily_of_countable
    {C : Set (PosWeights 4 × (Fin 4 → UnitAddTorus (Fin 2)))} (hC : C.Countable)
    {𝓕 : Set (GenerativeFlow (UnitAddTorus (Fin 2)))}
    (hpol : ∀ F ∈ 𝓕, ∃ θ ∈ C, F.policy = torusWeightKernel isUnit_det_minimalMoves θ) :
    ¬ IsUniversalFamily volume 𝓕 := by
  obtain ⟨f, h1, h2, h3, h4, h5, -⟩ := minimalMoves_one_source_countable_weights hC one_pos
  refine not_isUniversalFamily_of_source h1 h2 h3 h4 fun F hF Fout hfin => ?_
  obtain ⟨θ, hθ, e⟩ := hpol F hF
  rw [e]
  exact h5 θ hθ Fout hfin

/-- **The `L²` model with (constant weights, translations) in a set `C`**: parameters
`C × {f ∈ L²(λ) | f ≥ 0}`. At uniform weights, `C` a point gives the flows of `EGF.l2ToroidalModel`,
and all translations those of `EGF.l2ToroidalModelFree`. -/
def l2ToroidalModelOn {d p : ℕ} {C : Set (PosWeights p × (Fin p → UnitAddTorus (Fin d)))}
    (hC : C.Nonempty) : AffineToroidalModel d p where
  Θ := C × {f : UnitAddTorus (Fin d) → ℝ // MemLp f 2 volume ∧ ∀ s, 0 ≤ f s}
  nonempty := ⟨(⟨_, hC.some_mem⟩, ⟨0, MemLp.zero, fun _ => le_rfl⟩)⟩
  b θ := θ.1.1.2
  α θ i _ := (θ.1.1.1 : Fin p → ℝ) i
  f θ := θ.2.1
  measurable_α _ _ := measurable_const
  α_pos θ i _ := θ.1.1.1.2.1 i
  α_sum θ _ := θ.1.1.1.2.2
  lintegral_f_ne_top θ := Markov.lintegral_ofReal_ne_top (θ.2.2.1.integrable one_le_two)

/-- **`ε`-universal, not exactly universal, with countably many translations and weights** (C-18):
the `L²` family of the minimal four moves with (constant positive weights, translations) in a
countable `C` that contains the uniform weights at some translations `b₀`. -/
theorem minimalMoves_countable_eps_universal_not_exact
    {C : Set (PosWeights 4 × (Fin 4 → UnitAddTorus (Fin 2)))} (hC : C.Countable)
    {b₀ : Fin 4 → UnitAddTorus (Fin 2)} (hb₀ : (uniformWeights 4, b₀) ∈ C) :
    IsUniversalFamilyEps volume
        (affineToroidalFamily minimalMoves (l2ToroidalModelOn ⟨_, hb₀⟩)) ∧
      ¬ IsUniversalFamily volume
        (affineToroidalFamily minimalMoves (l2ToroidalModelOn ⟨_, hb₀⟩)) := by
  constructor
  · refine universality_tori_minimal b₀ _ ⟨{f | MemLp f 2 volume ∧ ∀ s, 0 ≤ f s},
      fun g hg hgnn η hη => ⟨g, ⟨hg, hgnn⟩, hg.1, by simpa using hη⟩, fun f hf => ?_⟩
    exact ⟨_, ⟨(⟨_, hb₀⟩, ⟨f, hf⟩), rfl⟩, rfl, rfl⟩
  · refine minimalMoves_not_isUniversalFamily_of_countable hC ?_
    rintro F ⟨θ, rfl⟩
    exact ⟨θ.1.1, θ.1.2, rfl⟩

/-- The parameters with rational weights and rational translations (mod 1). -/
def rationalParameters (d p : ℕ) : Set (PosWeights p × (Fin p → UnitAddTorus (Fin d))) :=
  {θ | (∀ i, ∃ q : ℚ, (θ.1 : Fin p → ℝ) i = q) ∧
    ∀ i j, ∃ q : ℚ, θ.2 i j = ((q : ℝ) : UnitAddCircle)}

theorem countable_rationalParameters (d p : ℕ) : (rationalParameters d p).Countable := by
  let ι : PosWeights p × (Fin p → UnitAddTorus (Fin d)) →
    (Fin p → ℝ) × (Fin p → UnitAddTorus (Fin d)) := fun θ => (θ.1, θ.2)
  have hι : Function.Injective ι := fun θ θ' h =>
    Prod.ext (Subtype.ext (congrArg (fun q => q.1) h)) (congrArg (fun q => q.2) h)
  refine ((Set.countable_range fun q : (Fin p → ℚ) × (Fin p → Fin d → ℚ) =>
    ((fun i => (q.1 i : ℝ), fun i j => ((q.2 i j : ℝ) : UnitAddCircle)) :
      (Fin p → ℝ) × (Fin p → UnitAddTorus (Fin d)))).preimage hι).mono ?_
  rintro θ ⟨h1, h2⟩
  choose q hq using h1
  choose r hr using h2
  exact ⟨(q, r), Prod.ext (funext fun i => (hq i).symm) (funext fun i => funext fun j =>
    (hr i j).symm)⟩

/-- **An instance**: all rational constant positive weights and all rational translations at once
(finite-precision translations are rational). The family is `ε`-universal and not universal as
printed. -/
theorem minimalMoves_rational_eps_universal_not_exact :
    ∃ h : (uniformWeights 4, 0) ∈ rationalParameters 2 4,
      IsUniversalFamilyEps volume
        (affineToroidalFamily minimalMoves (l2ToroidalModelOn ⟨_, h⟩)) ∧
      ¬ IsUniversalFamily volume
        (affineToroidalFamily minimalMoves (l2ToroidalModelOn ⟨_, h⟩)) := by
  have h : (uniformWeights 4, 0) ∈ rationalParameters 2 4 :=
    ⟨fun i => ⟨1 / 4, by simp [uniformWeights]⟩, fun i j => ⟨0, by simp⟩⟩
  exact ⟨h, minimalMoves_countable_eps_universal_not_exact (countable_rationalParameters 2 4) h⟩

/-- **What is proved of the family with free translations and uniform weights**
(`EGF.l2ToroidalModelFree`): for one source `f_init`, `|f_init − 1| ≤ δ`, the set of translations at which some
flow of the family is flow matching from `f_init λ` to `λ` is meagre, and misses the prescribed
countable `C`. It is not proved empty: the exact form for this family is open. -/
theorem minimalMoves_free_translations_meagre {C : Set (Fin 4 → UnitAddTorus (Fin 2))}
    (hC : C.Countable) {δ : ℝ} (hδ : 0 < δ) :
    ∃ finit : UnitAddTorus (Fin 2) → ℝ, Measurable finit ∧ (∀ x, 0 ≤ finit x) ∧
      (∀ x, |finit x - 1| ≤ δ) ∧ ∫ x, finit x = 1 ∧
      IsMeagre {b | ∃ g, ((l2ToroidalModelFree (d := 2) (p := 4) (by norm_num)).flow minimalMoves
        (b, g)).IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (finit x)) volume} ∧
      Disjoint C {b | ∃ g, ((l2ToroidalModelFree (d := 2) (p := 4) (by norm_num)).flow minimalMoves
        (b, g)).IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (finit x)) volume} := by
  obtain ⟨f, h1, h2, h3, h4, h5, h6, h7⟩ :=
    minimalMoves_one_source_countable_translations hC hδ
  refine ⟨f, h1, h2, h3, h4, ?_, Set.disjoint_left.2 ?_⟩
  · rw [IsMeagre]
    refine mem_of_superset (residual_of_dense_Gδ h6 h7) fun b hb => ?_
    rintro ⟨g, hg⟩
    exact hb _ inferInstance hg
  · rintro b hb ⟨g, hg⟩
    exact h5 b hb _ inferInstance hg

end Minimal

end

end EGF
