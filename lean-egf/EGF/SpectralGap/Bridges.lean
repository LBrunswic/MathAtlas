import EGF.SpectralGap.Operators

/-!
# Spectral gaps, the bridges: the operator notions against the raw-function notions of the library and the paper's mixing coefficients

`def:summably_mixing` — `main.tex:262` (with the remark `main.tex:273–274` and `main.tex:702`).
Not marked here: the label is marked in `EGF/Defs.lean` (`EGF.IsSummablyL2Mixing`). This file
(target `T-egf-sg-bridges`, DEC-298 (3), DEC-299; SYNTHESIS "For the Lean plan" A2 and Q4 item 1)
connects the operator notions of `EGF.SpectralGap.Operators` to `EGF.HasBGSpectralGap`,
`EGF.HasSpectralGap`, `EGF.mixingCoeff` and the transfer's notions of `EGF/MixingCriteria.lean`,
proves C-30's criterion in operator form, and refutes C-79's real reading in the paper's setting.

> A Markov kernel $\pi$ on $(\Statespace,\lambda)$ is summably $L^2$-mixing if $\pi$ admits an
> invariant measure $\widehat \lambda$ equivalent to $\lambda$ and such that the $L^2$-mixing
> coefficients given by, $\gamma_n := \sup_{\varphi \in H} \int_{s\in \Statespace}
> \left(\varphi\pi^n(s)\right)^2 d\widehat \lambda(s)$, with $H = \{\varphi \in L^2(\lambda)~|~
> \|\varphi\|_2 = 1 \text{ and } \int_{s\in \Statespace} \varphi(s)=0\}$ are summable:
> $\sum_{n\geq 0} \gamma_n < +\infty$. (`main.tex:262–268`)

> This property is in particular satisfied if the policy $\pi$ induces a Koopman operator
> $\phi \mapsto \frac{d (\phi\lambda)\pi}{d\lambda}$ on $L^2(\Statespace)$, which has a so-called
> {\it spectral gap} \cite{conze2013ergodicity}. Informally the spectrum of the Koopman operator
> is bounded away from 1 on the subspace $\{\phi~|~\int \phi d\lambda =0\}$.
> In this case, the convergence of iterates by $\pi$ is exponential. (`main.tex:273–274`)

> There is extensive mathematical literature on the so-called spectral gap […], which is a
> sufficient condition for $L^2$-mixing summability […] (`main.tex:702`)

## What is proved (no `sorry`)

| | |
|---|---|
| `transferOp₀`, `coeFn_transferOp₀_pow`, `mixingCoeff_eq_norm_transferOp₀_pow` | any Markov `π`, `λπ = λ`, `λ` finite: the paper's operator on `L²₀`, `φπⁿ = Tⁿφ`, **`γₙ = ‖Tⁿ‖²`** (`λ̂ = λ`) |
| `isSummablyL2Mixing_of_spectralRadiusLt`, `tsum_mixingCoeff_ne_top_iff_spectralRadiusLt`, `hasExponentialL2Decay_iff_spectralRadiusLt` | C-79's corrected criterion for any kernel: Gelfand radius of `T` `< 1` ⇔ `∑ γₙ < ∞` ⇔ exponential decay |
| `hasOneSidedSpectralGap_iff_transferOp₀`, `hasNoAlmostInvariantVectors_iff_transferOp₀`, `isReversibleL2_iff_isSelfAdjoint`, `hasTwoSidedSpectralGap_iff_hasNormGap_transferOp₀`, `isSummablyL2Mixing_of_spectralRadius_real_lt` | the transfer's one-sided notions are N1 and N4 of `T`; reversibility is self-adjointness of the transfer on `L²(λ)`; for reversible `π` the two-sided gap is N2 of `T`, and the real reading of C-79 holds |
| `hasBGSpectralGap_iff`, `…_torusUniformKernel_iff`, `…_sphereUniformKernel_iff` | (2) `HasBGSpectralGap π μ ↔ ∃ c < 1, OneSidedGap (markovOp₀ ℝ α hΦ) c` |
| `hasSpectralGap_iff_hasKazhdanPair`, `hasSpectralGap_torusAffineGroup_iff`, `isGroupErgodic_of_hasKazhdanPair` | (3) Bekka–Guivarc'h's `HasSpectralGap` of `⟨Φᵢ⟩` ⇔ a Kazhdan pair of the `U_{Φᵢ}` |
| `adjoint_markovOp(₀)`, `transfer_one_egfKernelConst_ae`, `densityActionL2_egfKernelConst`, `transferOp₀_egfKernelConst`, `transfer_egfKernelConst_ae`, `mixingCoeff_egfKernelConst` | (4) invertible moves: `φπ = ∑ αᵢ φ ∘ Φᵢ⁻¹`, `T = P₀*`, **`γₙ = ‖P₀ⁿ‖²`** |
| `isSummablyL2Mixing_of_powContraction`, `tsum_mixingCoeff_egfKernelConst_ne_top_iff`, `hasExponentialL2Decay_egfKernelConst_iff` | (5) C-30 in operator form, and its converse with `λ̂ = λ` |
| `hasOneSidedSpectralGap_iff_hasBGSpectralGap`, `isReversibleL2_egfKernelConst`, `hasTwoSidedSpectralGap_iff_hasNormGap`, `hasNoAlmostInvariantVectors_iff(_of_symm)` | (6) the transfer's notions for EGF kernels; symmetric families |
| `Cycle3.*`, `SpectralRadiusRealCriterion`, `not_spectralRadiusRealCriterion` | (7) C-79: `x ↦ x + 1` on `ZMod 3`, an ergodic EGF policy with `λ` invariant: `T² + T + 1 = 0`, real spectral radius `0`, `γₙ = 1`, Gelfand radius `1` |
| `Cycle3.hasBGSpectralGap_policy`, `Cycle3.hasSpectralGap_movesGroup`, `SpectralGapSufficientPrinted`, `not_spectralGapSufficientPrinted` | v1 `:702` in one-sided readings (C-57's applied finding; against v2 it is C-79): the cycle has Bourgain–Gamburd's and Bekka–Guivarc'h's one-sided gaps (`⟪P₀f, f⟫ = −½‖f‖²`) and is not summably mixing |
| `norm_markovOp₀_pow_complex`, `oneSidedGap_markovOp₀_complex_iff`, `spectralRadiusLt_markovOp₀_complex_iff`, `spectralRadius_complex_markovOp₀_eq_gelfandRadius` | (1) the complex `P₀` is the complexification of the real one: same norms of powers, same N1, Gelfand radius = complex spectral radius |

## Hypothesis checklist

| paper | here |
|---|---|
| `π` a Markov kernel, `λ̂ ~ λ` invariant (`:262`) | general part: any Markov `π`; ⚠ strengthened: `λπ = λ`, `λ` finite, `λ̂ = λ` (C-30) |
| `π(s) = ∑ αⁱ(s) δ_{Φᵢ(s)}` (`:219`) | `egfKernelConst`: ⚠ restricted to constant weights `αᵢ ≥ 0`, `∑ αᵢ = 1`, `μ`-preserving moves; invertible moves (`X ≃ᵐ X`) for (3)–(7) |
| "Koopman operator `φ ↦ d((φλ)π)/dλ` on `L²`" (`:273`) | ✓ `transferOp₀` (on `L²₀`), `Markov.densityActionL2` (on `L²`); for EGF kernels the adjoint of `markovOp` |
| "spectral gap", "spectrum bounded away from 1" (`:273`, `:702`) | each reading as its notion: N1 (`HasBGSpectralGap`, `HasOneSidedSpectralGap`), Kazhdan (`HasSpectralGap`), N4, N2; the criterion is Gelfand's radius `< 1` (C-79) |
| `H`, `γₙ` (`:262–268`) | ✓ `unitMeanZero`, `mixingCoeff` of `EGF/Defs.lean`, with `λ̂ = λ` |

## SCOPE (disclosed)

No `sorry`. `def:summably_mixing` is not marked. The bridges take `λ̂ = λ`; summability for another invariant
`λ̂ ~ λ` is not related to the operator (`IsSummablyL2Mixing` is implied, not characterized;
`Cycle3.not_isSummablyL2Mixing` covers every `λ̂`). The EGF kernel has constant weights (a Koopman average);
`hasBGSpectralGap_iff` takes any measure-preserving moves and no singleton class
(`integral_egfKernelConst_ae`). (3) takes invertible moves (they generate a group), and so do (4)–(6), where
only the formula `φπ = ∑ αᵢ φ ∘ Φᵢ⁻¹` needs them: `T = P₀*` holds by duality for any `λ`-preserving moves (`∫
(φπ) g dλ = ∫ φ (∫ g dπ) dλ`), not formalized here; the paper's moves are diffeomorphisms. The Kazhdan bridge
takes `[Finite ι] [Nonempty ι]`. Finite: for `ι = ℤ` and the rotations `x ↦ x + nα` of the circle (`α`
irrational) the group is amenable, so it has no spectral gap, yet `(ℤ, κ = 1)` is a Kazhdan pair (ergodicity
and the `√2` lemma). Nonempty: with no move the trivial group has a gap on a zero `L²₀` and no Kazhdan pair.
`SpectralRadiusRealCriterion` reads "the spectral radius of the transfer on mean-zero functions" as
`spectralRadius ℝ (transferOp₀ π λ hinv)`; its refutation uses `Cycle3`. N4 is stated for `P₀*` (the transfer),
and for `P₀` when the family is symmetric; the two are qualitatively equivalent without symmetry too, `P₀`
being a contraction (`EGF.hasOneSidedGap_iff_hasSingularValueGap`, Relations). Nothing ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-sg-bridges` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate

noncomputable section

/-! ## The EGF kernel with constant weights -/

section Kernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- The EGF kernel with constant weights `π(x) = ∑ᵢ αᵢ δ_{Φᵢ x}` of `μ`-preserving moves. -/
def egfKernelConst (α : Fin p → ℝ) {Φ : Fin p → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) :
    Kernel X X :=
  egfKernel Φ (fun i _ => α i) (fun i => (hΦ i).measurable) fun _ => measurable_const

variable {α : Fin p → ℝ} {Φ : Fin p → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)

/-- `egfKernelConst` is the forward policy of an EGF (`IsEGFPolicy`, `main.tex:219`). -/
theorem isEGFPolicy_egfKernelConst (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    IsEGFPolicy (egfKernelConst α hΦ) Φ fun i _ => α i :=
  isEGFPolicy_egfKernel _ _ _ _ (fun i _ => hα0 i) fun _ => hα1

/-- With weights in the simplex the EGF kernel is Markov. -/
theorem isMarkovKernel_egfKernelConst (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    IsMarkovKernel (egfKernelConst α hΦ) :=
  (isEGFPolicy_egfKernelConst hΦ hα0 hα1).isMarkovKernel

/-- **`μ` is invariant**: `μπ = μ` for measure-preserving moves and weights summing to `1`. -/
theorem bind_egfKernelConst (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    μ.bind (egfKernelConst α hΦ) = μ := by
  rw [(isEGFPolicy_egfKernelConst hΦ hα0 hα1).bind_eq_sum_map μ]
  have hc : ∀ i, (μ.withDensity fun _ => ENNReal.ofReal (α i)).map (Φ i)
      = ENNReal.ofReal (α i) • μ := fun i => by
    rw [withDensity_const, Measure.map_smul, (hΦ i).map_eq]
  simp_rw [hc]
  rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hα0 i), hα1,
    ENNReal.ofReal_one, one_smul]

/-- `∫ f dπ(x) = ∑ᵢ αᵢ f(Φᵢ x)` (`integral_egfKernel`). -/
theorem integral_egfKernelConst [MeasurableSingletonClass X] (hα0 : ∀ i, 0 ≤ α i) (f : X → ℝ)
    (x : X) : ∫ y, f y ∂(egfKernelConst α hΦ x) = ∑ i, α i * f (Φ i x) :=
  integral_egfKernel _ _ _ _ (fun i _ => hα0 i) f x

/-- `∫ g dπ(x) = ∑ᵢ αᵢ g(Φᵢ x)` for a strongly measurable `g`, without a singleton class
(`integral_dirac'`). -/
theorem integral_egfKernelConst_of_stronglyMeasurable (hα0 : ∀ i, 0 ≤ α i) {g : X → ℝ}
    (hg : StronglyMeasurable g) (x : X) :
    ∫ y, g y ∂(egfKernelConst α hΦ x) = ∑ i, α i * g (Φ i x) := by
  change ∫ y, g y ∂(∑ i, ENNReal.ofReal (α i) • Measure.dirac (Φ i x)) = _
  rw [integral_finsetSum_measure fun i _ =>
    (integrable_dirac' hg enorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hg, ENNReal.toReal_ofReal (hα0 i), smul_eq_mul]

/-- **`∫ f dπ(x) = ∑ᵢ αᵢ f(Φᵢ x)` for `μ`-a.e. `x`**, for any a.e.-strongly measurable `f` and no
singleton class: `f` agrees with a strongly measurable `g` off a measurable `μ`-null `N`, and
`π(x)(N) = 0` for `μ`-a.e. `x` since the moves preserve `μ`. -/
theorem integral_egfKernelConst_ae (hα0 : ∀ i, 0 ≤ α i) {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    (fun x => ∫ y, f y ∂(egfKernelConst α hΦ x)) =ᵐ[μ] fun x => ∑ i, α i * f (Φ i x) := by
  have hfg : f =ᵐ[μ] hf.mk f := hf.ae_eq_mk
  set N := toMeasurable μ {y | f y ≠ hf.mk f y} with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 hfg
  have hsub : {y | f y ≠ hf.mk f y} ⊆ N := subset_toMeasurable _ _
  have hx : ∀ i, ∀ᵐ x ∂μ, Φ i x ∉ N := fun i => by
    have h0 : μ (Φ i ⁻¹' N) = 0 := by
      rw [(hΦ i).measure_preimage hNm.nullMeasurableSet, hN0]
    refine ae_iff.2 ?_
    simp only [not_not]
    exact h0
  have hcomp : ∀ i, (fun x => hf.mk f (Φ i x)) =ᵐ[μ] fun x => f (Φ i x) := fun i =>
    (hΦ i).quasiMeasurePreserving.ae_eq_comp hfg.symm
  filter_upwards [ae_all_iff.2 hx, ae_all_iff.2 hcomp] with x hx1 hx2
  have hπN : egfKernelConst α hΦ x N = 0 := by
    change (∑ i, ENNReal.ofReal (α i) • Measure.dirac (Φ i x)) N = 0
    simp [Measure.finsetSum_apply, Measure.dirac_apply' _ hNm, Set.indicator_of_notMem (hx1 _)]
  have hae : f =ᵐ[egfKernelConst α hΦ x] hf.mk f := ae_iff.2 (measure_mono_null hsub hπN)
  rw [integral_congr_ae hae,
    integral_egfKernelConst_of_stronglyMeasurable hΦ hα0 hf.stronglyMeasurable_mk x]
  exact Finset.sum_congr rfl fun i _ => by rw [hx2 i]

end Kernel

/-! ## (2) Bourgain–Gamburd's one-sided gap is `OneSidedGap` of `P₀` -/

section BG

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {p : ℕ}
variable {α : Fin p → ℝ} {Φ : Fin p → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)

omit [IsFiniteMeasure μ] in
/-- `‖[f]‖² = ∫ f² dμ` in the real `L²(μ)`. -/
theorem norm_toLp_sq_eq_integral {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, sq]

omit [IsFiniteMeasure μ] in
/-- `⟪P[f], [f]⟫ = ∫ (∑ᵢ αᵢ f(Φᵢ x)) f(x) dμ` in the real `L²(μ)`, for any weights. -/
theorem inner_markovOp_toLp {ι : Type*} [Fintype ι] (α : ι → ℝ) {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) {f : X → ℝ} (hf : MemLp f 2 μ) :
    ⟪markovOp ℝ α hΦ (hf.toLp f), hf.toLp f⟫_ℝ = ∫ x, (∑ i, α i * f (Φ i x)) * f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have h3 : ∀ i, (fun x => hf.toLp f (Φ i x)) =ᵐ[μ] fun x => f (Φ i x) := fun i =>
    (hΦ i).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  filter_upwards [coeFn_markovOp α hΦ (hf.toLp f), hf.coeFn_toLp, ae_all_iff.2 h3]
    with x hx1 hx2 hx3
  simp only [RCLike.inner_apply, conj_trivial, hx1, hx2, hx3, RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- `⟪P₀ x, x⟫ = ⟪P x, x⟫` for `x ∈ L²₀`. -/
theorem inner_markovOp₀_apply {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] (α : ι → ℝ)
    {Φ : ι → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (x : L2Zero 𝕜 μ) :
    ⟪markovOp₀ 𝕜 α hΦ x, x⟫_𝕜 = ⟪markovOp 𝕜 α hΦ (x : Lp 𝕜 2 μ), (x : Lp 𝕜 2 μ)⟫_𝕜 := by
  rw [Submodule.coe_inner, coe_markovOp₀_apply]

/-- The class of a mean-zero `f ∈ L²(μ)` lies in `L²₀`. -/
theorem toLp_mem_L2Zero {𝕜 : Type*} [RCLike 𝕜] {f : X → 𝕜} (hf : MemLp f 2 μ)
    (hf0 : ∫ x, f x ∂μ = 0) : hf.toLp f ∈ L2Zero 𝕜 μ := by
  rw [mem_L2Zero_iff, integral_congr_ae hf.coeFn_toLp, hf0]

/-- **Bourgain–Gamburd's bound with constant `c` is N1 with constant `c`**: the raw-function
quadratic form `∫ (∫ f dπ(x)) f(x) dμ` on mean-zero `f ∈ L²(μ)` is `⟪P₀[f], [f]⟫`. -/
theorem bgBound_iff_oneSidedGap (hα0 : ∀ i, 0 ≤ α i) (c : ℝ) :
    (∀ f : X → ℝ, MemLp f 2 μ → ∫ x, f x ∂μ = 0 →
      ∫ x, (∫ y, f y ∂(egfKernelConst α hΦ x)) * f x ∂μ ≤ c * ∫ x, f x ^ 2 ∂μ) ↔
    OneSidedGap (markovOp₀ ℝ α hΦ) c := by
  have key : ∀ f : X → ℝ, MemLp f 2 μ →
      ∫ x, (∫ y, f y ∂(egfKernelConst α hΦ x)) * f x ∂μ =
        ∫ x, (∑ i, α i * f (Φ i x)) * f x ∂μ := fun f hf =>
    integral_congr_ae ((integral_egfKernelConst_ae hΦ hα0 hf.1).mono fun x hx =>
      congrArg (· * f x) hx)
  constructor
  · intro h x
    have hf : MemLp (x : Lp ℝ 2 μ) 2 μ := Lp.memLp _
    have h1 := h _ hf (mem_L2Zero_iff.1 x.2)
    rw [key _ hf, ← inner_markovOp_toLp α hΦ hf, ← norm_toLp_sq_eq_integral hf,
      Lp.toLp_coeFn] at h1
    rw [inner_markovOp₀_apply, RCLike.re_to_real, Submodule.coe_norm]
    exact h1
  · intro h f hf hf0
    have h1 := h ⟨hf.toLp f, toLp_mem_L2Zero hf hf0⟩
    rw [inner_markovOp₀_apply, RCLike.re_to_real, Submodule.coe_norm] at h1
    rw [key f hf, ← inner_markovOp_toLp α hΦ hf, ← norm_toLp_sq_eq_integral hf]
    exact h1

/-- **(2) `HasBGSpectralGap π μ ↔ ∃ c < 1, OneSidedGap (markovOp₀ ℝ α hΦ) c`** for the EGF kernel
with constant weights `αᵢ ≥ 0` of `μ`-preserving moves (`μ` finite). -/
theorem hasBGSpectralGap_iff (hα0 : ∀ i, 0 ≤ α i) :
    HasBGSpectralGap (egfKernelConst α hΦ) μ ↔ HasOneSidedGap (markovOp₀ ℝ α hΦ) := by
  unfold HasBGSpectralGap HasOneSidedGap
  simp_rw [bgBound_iff_oneSidedGap hΦ hα0]

end BG

/-- (2) for the uniform kernel of affine moves of the torus (`EGF.torusUniformKernel`). -/
theorem hasBGSpectralGap_torusUniformKernel_iff {d p : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i, IsUnit (A i).det) (b : Fin p → UnitAddTorus (Fin d)) :
    HasBGSpectralGap (torusUniformKernel A b) MeasureTheory.volume ↔
      HasOneSidedGap (markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ))
        fun i => measurePreserving_torusAffine (hA i) (b i)) :=
  hasBGSpectralGap_iff (fun i => measurePreserving_torusAffine (hA i) (b i))
    fun _ => by positivity

/-- (2) for the uniform kernel of rotations of the sphere (`EGF.sphereUniformKernel`). -/
theorem hasBGSpectralGap_sphereUniformKernel_iff {n p : ℕ} (Φ : Fin p → SO n) :
    HasBGSpectralGap (sphereUniformKernel Φ) (sphereVolume n) ↔
      HasOneSidedGap (markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ))
        fun i => measurePreserving_rotSphere (Φ i)) :=
  hasBGSpectralGap_iff (fun i => measurePreserving_rotSphere (Φ i)) fun _ => by positivity

/-! ## (3) Bekka–Guivarc'h's spectral gap is a Kazhdan pair of the generators -/

section Kazhdan

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **The group generated by the moves**, as a subgroup of `Equiv.Perm X` (the `H` of
Bekka–Guivarc'h's `EGF.HasSpectralGap`). -/
def movesGroup {ι : Type*} (Φ : ι → X ≃ᵐ X) : Subgroup (Equiv.Perm X) :=
  Subgroup.closure (Set.range fun i => (Φ i).toEquiv)

/-- Every element of the group generated by `μ`-preserving invertible moves preserves `μ`, and so
does its inverse. -/
theorem measurePreserving_of_mem_movesGroup {ι : Type*} (Φ : ι → X ≃ᵐ X)
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) {h : Equiv.Perm X} (hh : h ∈ movesGroup Φ) :
    MeasurePreserving ⇑h μ μ ∧ MeasurePreserving ⇑h⁻¹ μ μ := by
  induction hh using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact ⟨hΦ i, MeasurePreserving.symm (Φ i) (hΦ i)⟩
  | one => exact ⟨MeasurePreserving.id μ, MeasurePreserving.id μ⟩
  | mul g k _ _ ihg ihk =>
    refine ⟨?_, ?_⟩
    · rw [Equiv.Perm.coe_mul]; exact ihg.1.comp ihk.1
    · rw [mul_inv_rev, Equiv.Perm.coe_mul]; exact ihk.2.comp ihg.2
  | inv g _ ih => exact ⟨ih.2, by rw [inv_inv]; exact ih.1⟩

/-- The triangle inequality for almost-invariance along a product:
`‖ξ ∘ (gk)⁻¹ − ξ‖ ≤ ‖ξ ∘ k⁻¹ − ξ‖ + ‖ξ ∘ g⁻¹ − ξ‖` (`g⁻¹` preserves `μ`). -/
theorem eLpNorm_comp_mul_inv_sub_le {ξ : X → ℂ} (hξ : AEStronglyMeasurable ξ μ)
    {g k : Equiv.Perm X} (hg : MeasurePreserving ⇑g⁻¹ μ μ) (hk : MeasurePreserving ⇑k⁻¹ μ μ) :
    eLpNorm (fun x => ξ ((g * k)⁻¹ x) - ξ x) 2 μ ≤
      eLpNorm (fun x => ξ (k⁻¹ x) - ξ x) 2 μ + eLpNorm (fun x => ξ (g⁻¹ x) - ξ x) 2 μ := by
  have e : (fun x => ξ ((g * k)⁻¹ x) - ξ x) =
      ((fun y => ξ (k⁻¹ y) - ξ y) ∘ ⇑g⁻¹) + fun x => ξ (g⁻¹ x) - ξ x := by
    funext x
    simp only [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply, Pi.add_apply]
    ring
  have h1 : AEStronglyMeasurable (fun y => ξ (k⁻¹ y) - ξ y) μ :=
    (hξ.comp_measurePreserving hk).sub hξ
  have h2 : AEStronglyMeasurable (fun x => ξ (g⁻¹ x) - ξ x) μ :=
    (hξ.comp_measurePreserving hg).sub hξ
  rw [e]
  refine (eLpNorm_add_le (h1.comp_measurePreserving hg) h2 (by norm_num)).trans ?_
  rw [eLpNorm_comp_measurePreserving h1 hg]

/-- Almost-invariance under `g` and under `g⁻¹` are measured by the same number:
`‖ξ ∘ g − ξ‖ = ‖ξ ∘ g⁻¹ − ξ‖` (`g` preserves `μ`). -/
theorem eLpNorm_comp_inv_inv_sub {ξ : X → ℂ} (hξ : AEStronglyMeasurable ξ μ) {g : Equiv.Perm X}
    (hg : MeasurePreserving ⇑g μ μ) (hg' : MeasurePreserving ⇑g⁻¹ μ μ) :
    eLpNorm (fun x => ξ (g⁻¹⁻¹ x) - ξ x) 2 μ = eLpNorm (fun x => ξ (g⁻¹ x) - ξ x) 2 μ := by
  have e : (fun x => ξ (g⁻¹⁻¹ x) - ξ x) = (fun y => ξ y - ξ (g⁻¹ y)) ∘ ⇑g := by
    funext x
    simp only [inv_inv, Function.comp_apply]
    rw [show g⁻¹ (g x) = x by simp]
  have hm : AEStronglyMeasurable (fun y => ξ y - ξ (g⁻¹ y)) μ :=
    hξ.sub (hξ.comp_measurePreserving hg')
  rw [e, eLpNorm_comp_measurePreserving hm hg]
  exact eLpNorm_sub_comm (fun y => ξ y) (fun y => ξ (g⁻¹ y)) 2 μ

variable [IsFiniteMeasure μ]

/-- `‖U_Φ y − y‖ = ‖y ∘ Φ − y‖₂` for `y ∈ L²₀`. -/
theorem ofReal_norm_koopman₀_sub {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) (y : L2Zero ℂ μ) :
    ENNReal.ofReal ‖koopman₀ ℂ hΦ y - y‖ =
      eLpNorm (fun x => (y : Lp ℂ 2 μ) (Φ x) - (y : Lp ℂ 2 μ) x) 2 μ := by
  rw [Submodule.coe_norm, Submodule.coe_sub, coe_koopman₀_apply, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  refine eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ?_)
  filter_upwards [coeFn_koopman hΦ (y : Lp ℂ 2 μ)] with x hx
  simp only [Pi.sub_apply, hx, Function.comp_apply]

/-- **(3) Bekka–Guivarc'h's spectral gap of the group generated by the moves is a Kazhdan pair
of the moves** (`bekka2016spectral` Definition 3.1, Remark 3.3): `HasSpectralGap μ H` (no
almost-invariant sequence of unit vectors of `L²₀(μ; ℂ)` for `H = ⟨Φᵢ⟩`) iff some `κ > 0` has
`max_i ‖U_{Φᵢ}x − x‖ ≥ κ‖x‖` on `L²₀`. Almost invariance under the generators passes to `H` by the
triangle inequality along words. -/
theorem hasSpectralGap_iff_hasKazhdanPair {ι : Type*} [Finite ι] [Nonempty ι] (Φ : ι → X ≃ᵐ X)
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) :
    HasSpectralGap μ (movesGroup Φ) ↔ HasKazhdanPair fun i => koopman₀ ℂ (hΦ i) := by
  constructor
  · intro hgap
    by_contra hK
    apply hgap
    have hx : ∀ n : ℕ, ∃ x : L2Zero ℂ μ,
        ∀ i, ‖koopman₀ ℂ (hΦ i) x - x‖ < 1 / ((n : ℝ) + 1) * ‖x‖ := by
      intro n
      by_contra hn
      simp only [not_exists, not_forall, not_lt] at hn
      exact hK ⟨1 / ((n : ℝ) + 1), by positivity, fun x => hn x⟩
    choose x hxn using hx
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hx0 : ∀ n, 0 < ‖x n‖ := fun n => by
      have h := (norm_nonneg _).trans_lt (hxn n i₀)
      exact pos_of_mul_pos_right h (by positivity)
    set y : ℕ → L2Zero ℂ μ := fun n => ((‖x n‖⁻¹ : ℝ) : ℂ) • x n with hy
    have hy1 : ∀ n, ‖y n‖ = 1 := fun n => by
      rw [hy, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hx0 n).le),
        inv_mul_cancel₀ (hx0 n).ne']
    have hyi : ∀ n i, ‖koopman₀ ℂ (hΦ i) (y n) - y n‖ < 1 / ((n : ℝ) + 1) := fun n i => by
      rw [hy, map_smul, ← smul_sub, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (hx0 n).le), inv_mul_lt_iff₀ (hx0 n)]
      linarith [hxn n i]
    set ξ : ℕ → X → ℂ := fun n => ((y n : Lp ℂ 2 μ) : X → ℂ) with hξ
    have hξm : ∀ n, AEStronglyMeasurable (ξ n) μ := fun n => Lp.aestronglyMeasurable _
    refine ⟨ξ, fun n => Lp.memLp _, fun n => mem_L2Zero_iff.1 (y n).2, fun n => ?_, ?_⟩
    · have h := hy1 n
      rw [Submodule.coe_norm, Lp.norm_def] at h
      rw [hξ, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), h, ENNReal.ofReal_one]
    -- the generators
    have hgen : ∀ i, Tendsto (fun n => eLpNorm (fun x => ξ n ((Φ i).toEquiv⁻¹⁻¹ x) - ξ n x) 2 μ)
        atTop (𝓝 0) := fun i => by
      have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun n => zero_le) fun n => ?_
      simp only [inv_inv]
      rw [show (fun x => ξ n ((Φ i).toEquiv x) - ξ n x)
          = fun x => ((y n : Lp ℂ 2 μ) : X → ℂ) (Φ i x) - ((y n : Lp ℂ 2 μ) : X → ℂ) x from rfl,
        ← ofReal_norm_koopman₀_sub (hΦ i)]
      exact ENNReal.ofReal_le_ofReal (hyi n i).le
    intro h hh
    induction hh using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      have hmp := measurePreserving_of_mem_movesGroup Φ hΦ
        (Subgroup.subset_closure (Set.mem_range_self i) : (Φ i).toEquiv ∈ movesGroup Φ)
      have e := fun n => eLpNorm_comp_inv_inv_sub (hξm n) hmp.1 hmp.2
      simp_rw [← e]
      exact hgen i
    | one =>
      simp only [inv_one, Equiv.Perm.coe_one, id_eq, sub_self]
      simp only [eLpNorm_zero', tendsto_const_nhds]
    | mul g k hg hk ihg ihk =>
      have hmg := measurePreserving_of_mem_movesGroup Φ hΦ hg
      have hmk := measurePreserving_of_mem_movesGroup Φ hΦ hk
      have h0 : Tendsto (fun n => eLpNorm (fun x => ξ n (k⁻¹ x) - ξ n x) 2 μ +
          eLpNorm (fun x => ξ n (g⁻¹ x) - ξ n x) 2 μ) atTop (𝓝 0) := by
        simpa using ihk.add ihg
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => zero_le)
        fun n => eLpNorm_comp_mul_inv_sub_le (hξm n) hmg.2 hmk.2
    | inv g hg ihg =>
      have hmg := measurePreserving_of_mem_movesGroup Φ hΦ hg
      simp_rw [eLpNorm_comp_inv_inv_sub (hξm _) hmg.1 hmg.2]
      exact ihg
  · rintro ⟨κ, hκ, hK⟩ ⟨ξ, hξL, hξ0, hξ1, hξt⟩
    have hgen : ∀ i, ∀ᶠ n in atTop,
        eLpNorm (fun x => ξ n (Φ i x) - ξ n x) 2 μ < ENNReal.ofReal κ := fun i => by
      have hmem : ((Φ i).toEquiv)⁻¹ ∈ movesGroup Φ :=
        Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_range_self i))
      have h := hξt _ hmem
      simp only [inv_inv] at h
      exact h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hκ))
    obtain ⟨n, hn⟩ := (eventually_all.2 hgen).exists
    set y : L2Zero ℂ μ := ⟨(hξL n).toLp (ξ n), toLp_mem_L2Zero (hξL n) (hξ0 n)⟩ with hy
    have hy1 : ‖y‖ = 1 := by
      rw [Submodule.coe_norm, Lp.norm_toLp, hξ1 n, ENNReal.toReal_one]
    obtain ⟨i, hi⟩ := hK y
    rw [hy1, mul_one] at hi
    have hae : ((y : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] ξ n := (hξL n).coeFn_toLp
    have h1 : ENNReal.ofReal ‖koopman₀ ℂ (hΦ i) y - y‖ =
        eLpNorm (fun x => ξ n (Φ i x) - ξ n x) 2 μ := by
      rw [ofReal_norm_koopman₀_sub (hΦ i)]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hae, (hΦ i).quasiMeasurePreserving.ae_eq_comp hae] with x hx1 hx2
      simp only [hx1]
      exact congrArg (· - ξ n x) hx2
    have h2 := ENNReal.ofReal_le_ofReal hi
    rw [h1] at h2
    exact absurd (h2.trans_lt (hn i)) (lt_irrefl _)

/-- **A Kazhdan pair of the moves makes the group they generate act ergodically** (through
`EGF.ergodic_of_hasSpectralGap`, C-28). -/
theorem isGroupErgodic_of_hasKazhdanPair [IsProbabilityMeasure μ] {ι : Type*} [Finite ι]
    [Nonempty ι] (Φ : ι → X ≃ᵐ X) (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (h : HasKazhdanPair fun i => koopman₀ ℂ (hΦ i)) : IsGroupErgodic μ (movesGroup Φ) :=
  ergodic_of_hasSpectralGap ((hasSpectralGap_iff_hasKazhdanPair Φ hΦ).2 h)

end Kazhdan

/-- `x ↦ Ax + b` as a measurable equivalence of the torus, for `det A = ±1`. -/
noncomputable def torusAffineMEquiv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (b : UnitAddTorus (Fin d)) (hA : IsUnit A.det) :
    UnitAddTorus (Fin d) ≃ᵐ UnitAddTorus (Fin d) where
  toEquiv := torusAffineEquiv A b hA
  measurable_toFun := measurable_torusAffine A b
  measurable_invFun := measurable_torusAffine A⁻¹ (-torusLin A⁻¹ b)

/-- The group generated by the affine moves is `torusAffineGroup`. -/
theorem movesGroup_torusAffineMEquiv {d p : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℤ)
    (b : Fin p → UnitAddTorus (Fin d)) (hA : ∀ i, IsUnit (A i).det) :
    movesGroup (fun i => torusAffineMEquiv (A i) (b i) (hA i)) = torusAffineGroup A b hA := rfl

/-- **(3) on the torus: Bekka–Guivarc'h's spectral gap of the affine group generated by the moves
(the notion of `EGF.BekkaGuivarchTheorem5` and `EGF.spectral_gap_tori`) is a Kazhdan pair of the
moves' Koopman operators on `L²₀(𝕋^d; ℂ)`.** -/
theorem hasSpectralGap_torusAffineGroup_iff {d p : ℕ} [NeZero p]
    (A : Fin p → Matrix (Fin d) (Fin d) ℤ) (b : Fin p → UnitAddTorus (Fin d))
    (hA : ∀ i, IsUnit (A i).det) :
    HasSpectralGap volume (torusAffineGroup A b hA) ↔
      HasKazhdanPair fun i => koopman₀ ℂ (measurePreserving_torusAffine (hA i) (b i)) := by
  rw [← movesGroup_torusAffineMEquiv]
  exact hasSpectralGap_iff_hasKazhdanPair (fun i => torusAffineMEquiv (A i) (b i) (hA i))
    fun i => measurePreserving_torusAffine (hA i) (b i)

section SingularValue

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **N4, the singular-value gap with constant `c`**: `‖Tx − x‖ ≥ c‖x‖`. -/
def SingularValueGap (T : E →L[𝕜] E) (c : ℝ) : Prop := ∀ x, c * ‖x‖ ≤ ‖T x - x‖

/-- **A singular-value gap** (N4 with some `c > 0`). -/
def HasSingularValueGap (T : E →L[𝕜] E) : Prop := ∃ c > 0, SingularValueGap T c

end SingularValue

/-! ## The transfer operator on `L²₀` of a kernel leaving `λ` invariant -/

section Transfer

variable {X : Type*} [MeasurableSpace X] (π : Kernel X X) [IsMarkovKernel π] (μ : Measure X)
  [IsFiniteMeasure μ] (hinv : μ.bind π = μ)

/-- The `L²` density action is the transfer `φ ↦ d((φλ)π)/dλ`, almost everywhere. -/
theorem coeFn_densityActionL2 (f : Lp ℝ 2 μ) :
    ⇑(Markov.densityActionL2 π μ hinv f) =ᵐ[μ] transfer π μ 1 ⇑f :=
  Markov.coeFn_densityActionCLM π μ 2 hinv (Markov.isBoundedDensityAction_two π hinv) f

/-- The transfer keeps the mean, so it maps `L²₀` into itself. -/
theorem densityActionL2_mapsTo_L2Zero {f : Lp ℝ 2 μ} (hf : f ∈ L2Zero ℝ μ) :
    Markov.densityActionL2 π μ hinv f ∈ L2Zero ℝ μ := by
  rw [mem_L2Zero_iff] at hf ⊢
  rw [integral_congr_ae (coeFn_densityActionL2 π μ hinv f), transfer_one_eq_densityAction,
    Markov.integral_densityAction π hinv (Markov.integrable_of_Lp f), hf]

/-- The transfer operator `φ ↦ d((φλ)π)/dλ` on `L²₀(λ)`. -/
def transferOp₀ : L2Zero ℝ μ →L[ℝ] L2Zero ℝ μ :=
  ((Markov.densityActionL2 π μ hinv).comp (L2Zero ℝ μ).subtypeL).codRestrict (L2Zero ℝ μ)
    fun f => densityActionL2_mapsTo_L2Zero π μ hinv f.2

variable {π μ}

/-- `T f = d((fλ)π)/dλ`, almost everywhere. -/
theorem coeFn_transferOp₀ (f : L2Zero ℝ μ) :
    ((transferOp₀ π μ hinv f : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] transfer π μ 1 (f : X → ℝ) :=
  coeFn_densityActionL2 π μ hinv f

/-- **`Tⁿ f = fπⁿ`**, almost everywhere: the powers of `T` are the paper's iterates. -/
theorem coeFn_transferOp₀_pow (n : ℕ) (f : L2Zero ℝ μ) :
    (((transferOp₀ π μ hinv ^ n) f : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] transfer π μ n (f : X → ℝ) := by
  induction n with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact (transfer_zero_ae π μ (Lp.aestronglyMeasurable _).aemeasurable).symm
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    refine (coeFn_transferOp₀ hinv _).trans ?_
    rw [transfer_congr_ae π μ 1 ih]
    exact (transfer_succ_ae π μ hinv n (Markov.integrable_of_Lp _)).symm

omit [IsMarkovKernel π] [IsFiniteMeasure μ] in
/-- `∫ G² dμ = ‖G‖²` in `ℝ≥0∞`, for `G ∈ L²(μ)`. -/
theorem lintegral_sq_eq_ofReal_norm_sq (G : Lp ℝ 2 μ) :
    ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ = ENNReal.ofReal (‖G‖ ^ 2) := by
  rw [← eLpNorm_two_sq_eq_lintegral, Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G)]

omit [IsMarkovKernel π] in
/-- A unit vector of `L²₀` is a function of `H`. -/
theorem coe_mem_unitMeanZero {x : L2Zero ℝ μ} (hx : ‖x‖ = 1) :
    ((x : Lp ℝ 2 μ) : X → ℝ) ∈ unitMeanZero μ := by
  refine ⟨Lp.memLp _, ?_, mem_L2Zero_iff.1 x.2⟩
  rw [Submodule.coe_norm, Lp.norm_def] at hx
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), hx, ENNReal.ofReal_one]

omit [IsMarkovKernel π] [IsFiniteMeasure μ] in
/-- A function of `H` has a unit class in `L²₀`. -/
theorem norm_toLp_of_mem_unitMeanZero {φ : X → ℝ} (hφ : φ ∈ unitMeanZero μ) :
    ‖hφ.1.toLp φ‖ = 1 := by
  rw [Lp.norm_toLp, hφ.2.1, ENNReal.toReal_one]

/-- **The supremum of `‖Tx‖²` over unit vectors is `‖T‖²`**, in `ℝ≥0∞` (`0` on the zero space). -/
theorem iSup_norm_eq_one_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) :
    (⨆ (x : E) (_ : ‖x‖ = 1), ENNReal.ofReal (‖T x‖ ^ 2)) = ENNReal.ofReal (‖T‖ ^ 2) := by
  have hle : (⨆ (x : E) (_ : ‖x‖ = 1), ENNReal.ofReal (‖T x‖ ^ 2)) ≤ ENNReal.ofReal (‖T‖ ^ 2) := by
    refine iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal ?_
    have h := T.le_opNorm x
    rw [hx, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  refine le_antisymm hle ?_
  set s := ⨆ (x : E) (_ : ‖x‖ = 1), ENNReal.ofReal (‖T x‖ ^ 2) with hs
  have hstop : s ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hs1 : ∀ x : E, ‖x‖ = 1 → ‖T x‖ ^ 2 ≤ s.toReal := fun x hx => by
    have h : ENNReal.ofReal (‖T x‖ ^ 2) ≤ s :=
      le_iSup₂ (f := fun (x : E) (_ : ‖x‖ = 1) => ENNReal.ofReal (‖T x‖ ^ 2)) x hx
    rwa [← ENNReal.ofReal_toReal hstop, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
  have hM : ‖T‖ ≤ Real.sqrt s.toReal := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h := hs1 (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'])
    rw [map_smul, norm_smul, norm_inv, norm_norm] at h
    have h2 : ‖x‖⁻¹ * ‖T x‖ ≤ Real.sqrt s.toReal := by
      rw [← Real.sqrt_sq (mul_nonneg (inv_nonneg.2 hxn.le) (norm_nonneg _))]
      exact Real.sqrt_le_sqrt h
    rw [inv_mul_le_iff₀ hxn] at h2
    linarith
  calc ENNReal.ofReal (‖T‖ ^ 2) ≤ ENNReal.ofReal s.toReal := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖T‖ ^ 2 ≤ Real.sqrt s.toReal ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
          _ = s.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    _ = s := ENNReal.ofReal_toReal hstop

/-- **The mixing coefficients are the squared norms of the powers of the transfer on `L²₀`**
(`λ̂ = λ`): `γₙ = ‖Tⁿ‖²`. -/
theorem mixingCoeff_eq_norm_transferOp₀_pow (n : ℕ) :
    mixingCoeff π μ μ n = ENNReal.ofReal (‖transferOp₀ π μ hinv ^ n‖ ^ 2) := by
  rw [← iSup_norm_eq_one_ofReal_norm_sq]
  have hval : ∀ x : L2Zero ℝ μ, ∫⁻ s, ENNReal.ofReal (transfer π μ n (x : X → ℝ) s ^ 2) ∂μ
      = ENNReal.ofReal (‖(transferOp₀ π μ hinv ^ n) x‖ ^ 2) := fun x => by
    rw [Submodule.coe_norm, ← lintegral_sq_eq_ofReal_norm_sq]
    exact lintegral_congr_ae ((coeFn_transferOp₀_pow hinv n x).mono fun s hs => by simp only [hs])
  apply le_antisymm
  · refine iSup₂_le fun φ hφ => ?_
    have hx : hφ.1.toLp φ ∈ L2Zero ℝ μ := toLp_mem_L2Zero hφ.1 hφ.2.2
    have hnorm : ‖(⟨hφ.1.toLp φ, hx⟩ : L2Zero ℝ μ)‖ = 1 := by
      rw [Submodule.coe_norm]; exact norm_toLp_of_mem_unitMeanZero hφ
    have hφ' : transfer π μ n φ = transfer π μ n ((⟨hφ.1.toLp φ, hx⟩ : L2Zero ℝ μ) : X → ℝ) :=
      transfer_congr_ae π μ n hφ.1.coeFn_toLp.symm
    rw [hφ', hval]
    exact le_iSup₂ (f := fun (x : L2Zero ℝ μ) (_ : ‖x‖ = 1) =>
      ENNReal.ofReal (‖(transferOp₀ π μ hinv ^ n) x‖ ^ 2)) _ hnorm
  · refine iSup₂_le fun x hx => ?_
    rw [← hval]
    exact le_iSup₂ (f := fun φ (_ : φ ∈ unitMeanZero μ) =>
      ∫⁻ s, ENNReal.ofReal (transfer π μ n φ s ^ 2) ∂μ) _ (coe_mem_unitMeanZero hx)

/-- `γ_N < 1` for some `N` iff the Gelfand radius of `T` is `< 1`. -/
theorem exists_mixingCoeff_lt_one_iff :
    (∃ N, mixingCoeff π μ μ N < 1) ↔ SpectralRadiusLt (transferOp₀ π μ hinv) 1 := by
  simp_rw [mixingCoeff_eq_norm_transferOp₀_pow hinv, ENNReal.ofReal_lt_one]
  have hsq : ∀ N, ‖transferOp₀ π μ hinv ^ N‖ ^ 2 < 1 ↔ ‖transferOp₀ π μ hinv ^ N‖ < 1 := fun N =>
    sq_lt_one_iff₀ (norm_nonneg (transferOp₀ π μ hinv ^ N))
  simp_rw [hsq]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨one_pos, ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · refine ⟨1, one_pos, ?_⟩
      rw [pow_zero] at hN
      have h1 : ‖transferOp₀ π μ hinv ^ 1‖ ≤ ‖transferOp₀ π μ hinv ^ 1‖ * ‖(1 : L2Zero ℝ μ →L[ℝ] L2Zero ℝ μ)‖ := by
        calc ‖transferOp₀ π μ hinv ^ 1‖ = ‖transferOp₀ π μ hinv ^ 1 * 1‖ := by rw [mul_one]
          _ ≤ _ := norm_mul_le _ _
      rw [one_pow]
      nlinarith [norm_nonneg (transferOp₀ π μ hinv ^ 1)]
    · exact ⟨N, hN0, by rwa [one_pow]⟩
  · rintro ⟨-, m, -, hm⟩
    exact ⟨m, by rwa [one_pow] at hm⟩

/-- **C-79's corrected criterion, necessary and sufficient** (`λ̂ = λ`): `∑ γₙ < ∞` iff the
Gelfand radius of the paper's operator on `L²₀` is `< 1`. -/
theorem tsum_mixingCoeff_ne_top_iff_spectralRadiusLt :
    (∑' n, mixingCoeff π μ μ n ≠ ∞) ↔ SpectralRadiusLt (transferOp₀ π μ hinv) 1 :=
  (tsum_mixingCoeff_self_ne_top_iff π μ hinv).trans (exists_mixingCoeff_lt_one_iff hinv)

/-- Exponential `L²` decay iff the Gelfand radius of the paper's operator on `L²₀` is `< 1`. -/
theorem hasExponentialL2Decay_iff_spectralRadiusLt :
    HasExponentialL2Decay π μ ↔ SpectralRadiusLt (transferOp₀ π μ hinv) 1 :=
  (hasExponentialL2Decay_iff π μ hinv).trans (exists_mixingCoeff_lt_one_iff hinv)

/-- **C-79's corrected criterion** (`conze2013ergodicity` (SG)): for any Markov kernel leaving a
finite `λ` invariant, a Gelfand radius `< 1` of the paper's operator on `L²₀` gives summable
`L²`-mixing and exponential decay (`main.tex:273–274`, corrected). -/
theorem isSummablyL2Mixing_of_spectralRadiusLt (h : SpectralRadiusLt (transferOp₀ π μ hinv) 1) :
    IsSummablyL2Mixing π μ ∧ HasExponentialL2Decay π μ := by
  obtain ⟨N, hN⟩ := (exists_mixingCoeff_lt_one_iff hinv).2 h
  exact ⟨isSummablyL2Mixing_of_mixingCoeff_lt_one π μ hinv hN,
    hasExponentialL2Decay_of_mixingCoeff_lt_one π μ hinv hN⟩

/-! ### The transfer's quadratic notions are operator notions -/

omit [IsMarkovKernel π] [IsFiniteMeasure μ] in
/-- `‖G‖² = ∫ G² dμ` in the real `L²(μ)`. -/
theorem norm_sq_eq_integral_sq (G : Lp ℝ 2 μ) : ‖G‖ ^ 2 = ∫ x, G x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, sq]

/-- The transfer on all of `L²(μ)` (`Markov.densityActionL2`) iterates as the transfer. -/
theorem coeFn_densityActionL2_pow (n : ℕ) (F : Lp ℝ 2 μ) :
    ⇑((Markov.densityActionL2 π μ hinv ^ n) F) =ᵐ[μ] transfer π μ n ⇑F := by
  induction n with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact (transfer_zero_ae π μ (Lp.aestronglyMeasurable _).aemeasurable).symm
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    refine (coeFn_densityActionL2 π μ hinv _).trans ?_
    rw [transfer_congr_ae π μ 1 ih]
    exact (transfer_succ_ae π μ hinv n (Markov.integrable_of_Lp _)).symm

/-- `∫ (Fπ) G dμ = ⟪DF, G⟫` for `F, G ∈ L²(μ)`, `D` the transfer on `L²(μ)`. -/
theorem integral_transfer_mul_eq_inner (F G : Lp ℝ 2 μ) :
    ∫ s, transfer π μ 1 ⇑F s * G s ∂μ = ⟪Markov.densityActionL2 π μ hinv F, G⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_densityActionL2 π μ hinv F] with s hs
  simp only [RCLike.inner_apply, conj_trivial, hs, mul_comm]

/-- `∫ (xπ) x dμ = ⟪Tx, x⟫` for `x ∈ L²₀`. -/
theorem integral_transfer_mul_self_coe (x : L2Zero ℝ μ) :
    ∫ s, transfer π μ 1 ((x : Lp ℝ 2 μ) : X → ℝ) s * ((x : Lp ℝ 2 μ) : X → ℝ) s ∂μ =
      ⟪transferOp₀ π μ hinv x, x⟫_ℝ := by
  rw [Submodule.coe_inner, integral_transfer_mul_eq_inner hinv]
  rfl

/-- `∫ (xπ − x)² dμ = ‖Tx − x‖²` for `x ∈ L²₀`. -/
theorem integral_transfer_sub_sq_coe (x : L2Zero ℝ μ) :
    ∫ s, (transfer π μ 1 ((x : Lp ℝ 2 μ) : X → ℝ) s - ((x : Lp ℝ 2 μ) : X → ℝ) s) ^ 2 ∂μ =
      ‖transferOp₀ π μ hinv x - x‖ ^ 2 := by
  rw [Submodule.coe_norm, Submodule.coe_sub, norm_sq_eq_integral_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_transferOp₀ hinv x,
    Lp.coeFn_sub (transferOp₀ π μ hinv x : Lp ℝ 2 μ) (x : Lp ℝ 2 μ)] with s hs1 hs2
  rw [hs2, Pi.sub_apply, hs1]

/-- **Mean-zero functions and `L²₀`**: a statement about `∫ (φπ) φ`, `∫ φ²` and `∫ (φπ − φ)²`
for every mean-zero `φ ∈ L²(λ)` is the same statement about `⟪Tx, x⟫`, `‖x‖²` and `‖Tx − x‖²`
for every `x ∈ L²₀`. -/
theorem forall_meanZero_iff (P : ℝ → ℝ → ℝ → Prop) :
    (∀ φ : X → ℝ, MemLp φ 2 μ → ∫ s, φ s ∂μ = 0 →
      P (∫ s, transfer π μ 1 φ s * φ s ∂μ) (∫ s, φ s ^ 2 ∂μ)
        (∫ s, (transfer π μ 1 φ s - φ s) ^ 2 ∂μ)) ↔
    ∀ x : L2Zero ℝ μ,
      P ⟪transferOp₀ π μ hinv x, x⟫_ℝ (‖x‖ ^ 2) (‖transferOp₀ π μ hinv x - x‖ ^ 2) := by
  constructor
  · intro h x
    have h1 := h _ (Lp.memLp _) (mem_L2Zero_iff.1 x.2)
    rwa [integral_transfer_mul_self_coe, ← norm_sq_eq_integral_sq, integral_transfer_sub_sq_coe,
      ← Submodule.coe_norm] at h1
  · intro h φ hφ hφ0
    set x : L2Zero ℝ μ := ⟨hφ.toLp φ, toLp_mem_L2Zero hφ hφ0⟩ with hx
    have hae : φ =ᵐ[μ] ((x : Lp ℝ 2 μ) : X → ℝ) := hφ.coeFn_toLp.symm
    have htr : transfer π μ 1 φ = transfer π μ 1 ((x : Lp ℝ 2 μ) : X → ℝ) :=
      transfer_congr_ae π μ 1 hae
    have e1 : ∫ s, transfer π μ 1 φ s * φ s ∂μ = ⟪transferOp₀ π μ hinv x, x⟫_ℝ := by
      rw [← integral_transfer_mul_self_coe, htr]
      exact integral_congr_ae (hae.mono fun s hs => by simp only [hs])
    have e2 : ∫ s, φ s ^ 2 ∂μ = ‖x‖ ^ 2 := by
      rw [Submodule.coe_norm, norm_sq_eq_integral_sq]
      exact integral_congr_ae (hae.mono fun s hs => by simp only [hs])
    have e3 : ∫ s, (transfer π μ 1 φ s - φ s) ^ 2 ∂μ = ‖transferOp₀ π μ hinv x - x‖ ^ 2 := by
      rw [← integral_transfer_sub_sq_coe, htr]
      exact integral_congr_ae (hae.mono fun s hs => by simp only [hs])
    rw [e1, e2, e3]
    exact h x

/-- **`HasOneSidedSpectralGap` is N1 of the transfer on `L²₀`** (any kernel leaving `λ`
invariant). -/
theorem hasOneSidedSpectralGap_iff_transferOp₀ :
    HasOneSidedSpectralGap π μ ↔ HasOneSidedGap (transferOp₀ π μ hinv) := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨1 - c, by linarith, fun x => ?_⟩
    rw [RCLike.re_to_real]
    exact (forall_meanZero_iff hinv (fun a b _ => a ≤ (1 - c) * b)).1 h x
  · rintro ⟨c, hc, h⟩
    refine ⟨1 - c, by linarith,
      (forall_meanZero_iff hinv (fun a b _ => a ≤ (1 - (1 - c)) * b)).2 fun x => ?_⟩
    have h1 := h x
    rw [RCLike.re_to_real] at h1
    simpa only [sub_sub_cancel] using h1

/-- **`HasNoAlmostInvariantVectors` is N4 of the transfer on `L²₀`** (any kernel leaving `λ`
invariant): `c ∫ φ² ≤ ∫ (φπ − φ)²` is `√c ‖x‖ ≤ ‖Tx − x‖`. -/
theorem hasNoAlmostInvariantVectors_iff_transferOp₀ :
    HasNoAlmostInvariantVectors π μ ↔ HasSingularValueGap (transferOp₀ π μ hinv) := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨Real.sqrt c, Real.sqrt_pos.2 hc, fun x => ?_⟩
    have h1 := (forall_meanZero_iff hinv (fun _ b d => c * b ≤ d)).1 h x
    have h2 : (Real.sqrt c * ‖x‖) ^ 2 ≤ ‖transferOp₀ π μ hinv x - x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le]; exact h1
    exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (norm_nonneg _) two_ne_zero).1 h2
  · rintro ⟨κ, hκ, h⟩
    refine ⟨κ ^ 2, pow_pos hκ 2,
      (forall_meanZero_iff hinv (fun _ b d => κ ^ 2 * b ≤ d)).2 fun x => ?_⟩
    have h1 := pow_le_pow_left₀ (mul_nonneg hκ.le (norm_nonneg _)) (h x) 2
    rwa [mul_pow] at h1

/-- **Reversibility is self-adjointness of the transfer on `L²(λ)`** (any kernel leaving `λ`
invariant). -/
theorem isReversibleL2_iff_isSelfAdjoint :
    IsReversibleL2 π μ ↔ IsSelfAdjoint (Markov.densityActionL2 π μ hinv) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  constructor
  · intro h F G
    simp only [ContinuousLinearMap.coe_coe]
    have h1 := h _ _ (Lp.memLp F) (Lp.memLp G)
    rw [integral_transfer_mul_eq_inner hinv] at h1
    rw [h1, ← real_inner_comm, ← integral_transfer_mul_eq_inner hinv]
    exact integral_congr_ae (Eventually.of_forall fun s => mul_comm _ _)
  · intro h φ ψ hφ hψ
    have hφe : φ =ᵐ[μ] ⇑(hφ.toLp φ) := hφ.coeFn_toLp.symm
    have hψe : ψ =ᵐ[μ] ⇑(hψ.toLp ψ) := hψ.coeFn_toLp.symm
    have h1 : ∫ s, transfer π μ 1 φ s * ψ s ∂μ =
        ⟪Markov.densityActionL2 π μ hinv (hφ.toLp φ), hψ.toLp ψ⟫_ℝ := by
      rw [← integral_transfer_mul_eq_inner hinv, transfer_congr_ae π μ 1 hφe]
      exact integral_congr_ae (hψe.mono fun s hs => by simp only [hs])
    have h2 : ∫ s, φ s * transfer π μ 1 ψ s ∂μ =
        ⟪Markov.densityActionL2 π μ hinv (hψ.toLp ψ), hφ.toLp φ⟫_ℝ := by
      rw [← integral_transfer_mul_eq_inner hinv, transfer_congr_ae π μ 1 hψe]
      exact integral_congr_ae (hφe.mono fun s hs => by simp only [hs, mul_comm])
    rw [h1, h2]
    exact (h _ _).trans (real_inner_comm _ _)

/-- The transfer on `L²₀` of a reversible kernel is self-adjoint. -/
theorem isSelfAdjoint_transferOp₀ (hrev : IsReversibleL2 π μ) :
    IsSelfAdjoint (transferOp₀ π μ hinv) := by
  have hD := ((isReversibleL2_iff_isSelfAdjoint hinv).1 hrev).isSymmetric
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [ContinuousLinearMap.coe_coe]
  rw [Submodule.coe_inner, Submodule.coe_inner]
  exact hD f g

/-- **C-79, the reversible case: the two readings agree.** For a reversible kernel leaving `λ`
invariant, a real spectral radius `< 1` of the transfer on `L²₀` gives summable `L²`-mixing and
exponential decay (a self-adjoint operator's real spectral radius is its norm). -/
theorem isSummablyL2Mixing_of_spectralRadius_real_lt (hrev : IsReversibleL2 π μ)
    (h : spectralRadius ℝ (transferOp₀ π μ hinv) < 1) :
    IsSummablyL2Mixing π μ ∧ HasExponentialL2Decay π μ := by
  have hT := isSelfAdjoint_transferOp₀ hinv hrev
  refine isSummablyL2Mixing_of_spectralRadiusLt hinv
    ((spectralRadiusLt_iff_spectralRadius_lt_of_isSelfAdjoint hT 1).2 ?_)
  rwa [ENNReal.ofReal_one]

omit [IsFiniteMeasure μ] in
/-- For a self-adjoint `T`: `‖T‖ ≤ c` iff `|⟪Tx, x⟫| ≤ c‖x‖²` for every `x`, `c ≥ 0`
(`ContinuousLinearMap.norm_eq_iSup_rayleighQuotient`). -/
theorem norm_le_iff_abs_inner_le_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) {c : ℝ}
    (hc : 0 ≤ c) : ‖T‖ ≤ c ↔ ∀ x, |⟪T x, x⟫_ℝ| ≤ c * ‖x‖ ^ 2 := by
  constructor
  · intro h x
    calc |⟪T x, x⟫_ℝ| ≤ ‖T x‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖T‖ * ‖x‖ * ‖x‖ := by gcongr; exact T.le_opNorm x
      _ ≤ c * ‖x‖ ^ 2 := by rw [mul_assoc, ← sq]; gcongr
  · intro h
    rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
    refine ciSup_le fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hc]
    have hxn : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real, abs_div, abs_of_pos hxn, div_le_iff₀ hxn]
    exact h x

/-- **For a reversible kernel, `HasTwoSidedSpectralGap` is N2 of the transfer on `L²₀`**: the
transfer is self-adjoint there, so its norm is the supremum of `|⟪Tx, x⟫|` on the unit sphere. -/
theorem hasTwoSidedSpectralGap_iff_hasNormGap_transferOp₀ (hrev : IsReversibleL2 π μ) :
    HasTwoSidedSpectralGap π μ ↔ HasNormGap (transferOp₀ π μ hinv) := by
  have hT := isSelfAdjoint_transferOp₀ hinv hrev
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 := (forall_meanZero_iff hinv (fun a b _ => |a| ≤ (1 - c) * b)).1 h
    by_cases hc1 : 1 - c < 0
    · -- then every `x` vanishes, and `‖T‖ = 0`
      refine ⟨0, zero_lt_one, ?_⟩
      refine (norm_le_iff_abs_inner_le_of_isSelfAdjoint hT le_rfl).2 fun x => ?_
      have h2 := h1 x
      have h3 : (1 - c) * ‖x‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc1.le (sq_nonneg _)
      have h4 := (abs_nonneg _).trans h2
      have h5 : ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖]
      simp only [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h5
      simp [h5]
    · refine ⟨1 - c, by linarith, ?_⟩
      exact (norm_le_iff_abs_inner_le_of_isSelfAdjoint hT (not_lt.1 hc1)).2 h1
  · rintro ⟨c, hc, h⟩
    have hc0 : 0 ≤ c := le_trans (norm_nonneg (transferOp₀ π μ hinv)) h
    refine ⟨1 - c, by linarith,
      (forall_meanZero_iff hinv (fun a b _ => |a| ≤ (1 - (1 - c)) * b)).2 fun x => ?_⟩
    simp only [sub_sub_cancel]
    exact (norm_le_iff_abs_inner_le_of_isSelfAdjoint hT hc0).1 h x

end Transfer

/-! ## (4) For invertible moves the transfer operator is the adjoint of the Markov operator -/

section Adjoint

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {𝕜 : Type*} [RCLike 𝕜]

/-- **The adjoint of the Markov operator of invertible moves** is the Markov operator of the
inverse moves, `P* = ∑ αᵢ U_{Φᵢ⁻¹}` (`adjoint_koopman`). -/
theorem adjoint_markovOp {ι : Type*} [Fintype ι] (α : ι → ℝ) (Φ : ι → X ≃ᵐ X)
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) :
    ContinuousLinearMap.adjoint (markovOp 𝕜 α hΦ) =
      markovOp 𝕜 α fun i => MeasurePreserving.symm (Φ i) (hΦ i) := by
  rw [markovOp, markovOp, avgOp, avgOp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, RCLike.conj_ofReal, adjoint_koopman]

/-- `adjoint_markovOp` on `L²₀`. -/
theorem adjoint_markovOp₀ [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] (α : ι → ℝ)
    (Φ : ι → X ≃ᵐ X) (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) :
    ContinuousLinearMap.adjoint (markovOp₀ 𝕜 α hΦ) =
      markovOp₀ 𝕜 α fun i => MeasurePreserving.symm (Φ i) (hΦ i) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_markovOp₀_apply, coe_markovOp₀_apply,
    ← adjoint_markovOp, ContinuousLinearMap.adjoint_inner_left]

/-- A finite sum of measures with densities is the measure with the summed density. -/
theorem sum_withDensity_eq {ι : Type*} (s : Finset ι) {f : ι → X → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∑ i ∈ s, μ.withDensity (f i) = μ.withDensity fun x => ∑ i ∈ s, f i x := by
  ext A hA
  rw [Measure.finsetSum_apply, withDensity_apply _ hA]
  simp_rw [withDensity_apply _ hA]
  rw [lintegral_finsetSum _ fun i _ => hf i]

/-- `(fμ)π⁰` is `fμ`, `(fμ)π¹` is `(fμ)π`. -/
theorem pushIter_one (π : Kernel X X) (ν : Measure X) : pushIter π 1 ν = ν.bind π := rfl

variable {p : ℕ} {α : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X}
  (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)

/-- **The push-forward of a density by the EGF kernel of invertible moves**:
`(gμ)π = (∑ᵢ αᵢ g ∘ Φᵢ⁻¹) μ`. -/
theorem bind_withDensity_egfKernelConst (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity g).bind (egfKernelConst α hΦ) =
      μ.withDensity fun x => ∑ i, ENNReal.ofReal (α i) * g ((Φ i).symm x) := by
  rw [(isEGFPolicy_egfKernelConst hΦ hα0 hα1).bind_eq_sum_map]
  have h : ∀ i, ((μ.withDensity g).withDensity fun _ => ENNReal.ofReal (α i)).map (Φ i)
      = μ.withDensity fun x => ENNReal.ofReal (α i) * g ((Φ i).symm x) := fun i => by
    rw [withDensity_const, Measure.map_smul, map_withDensity_measurableEquiv, (hΦ i).map_eq]
    exact (withDensity_smul _ (hg.comp (Φ i).symm.measurable)).symm
  simp_rw [h]
  exact sum_withDensity_eq _ fun i => measurable_const.mul (hg.comp (Φ i).symm.measurable)

variable [IsFiniteMeasure μ]

/-- **The paper's operator `φ ↦ d((φλ)π)/dλ` for an EGF kernel of invertible moves** is
`φ ↦ ∑ᵢ αᵢ φ ∘ Φᵢ⁻¹`, almost everywhere. -/
theorem transfer_one_egfKernelConst_ae (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) {φ : X → ℝ}
    (hφ : AEMeasurable φ μ) :
    transfer (egfKernelConst α hΦ) μ 1 φ =ᵐ[μ] fun x => ∑ i, α i * φ ((Φ i).symm x) := by
  have key : ∀ ψ : X → ℝ, Measurable ψ →
      transfer (egfKernelConst α hΦ) μ 1 ψ =ᵐ[μ] fun x => ∑ i, α i * ψ ((Φ i).symm x) := by
    intro ψ hψ
    have hm : ∀ g : X → ℝ, Measurable g → Measurable fun x =>
        ∑ i, ENNReal.ofReal (α i) * ENNReal.ofReal (g ((Φ i).symm x)) := fun g hg =>
      Finset.measurable_sum _ fun i _ =>
        measurable_const.mul (hg.comp (Φ i).symm.measurable).ennreal_ofReal
    have h1 := Measure.rnDeriv_withDensity μ (hm ψ hψ)
    have h2 := Measure.rnDeriv_withDensity μ (hm (fun x => -ψ x) hψ.neg)
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [transfer, pushIter_one]
    rw [bind_withDensity_egfKernelConst hΦ hα0 hα1 hψ.ennreal_ofReal,
      bind_withDensity_egfKernelConst hΦ hα0 hα1 hψ.neg.ennreal_ofReal, hx1, hx2,
      ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_mul (hα0 i), ← ENNReal.ofReal_mul (hα0 i), ENNReal.toReal_ofReal',
      ENNReal.toReal_ofReal', mul_neg, max_zero_sub_eq_self]
  rw [transfer_congr_ae _ μ 1 hφ.ae_eq_mk]
  refine (key _ hφ.measurable_mk).trans ?_
  have h2 : ∀ i, (fun x => hφ.mk φ ((Φ i).symm x)) =ᵐ[μ] fun x => φ ((Φ i).symm x) := fun i =>
    (MeasurePreserving.symm (Φ i) (hΦ i)).quasiMeasurePreserving.ae_eq_comp hφ.ae_eq_mk.symm
  filter_upwards [ae_all_iff.2 h2] with x hx
  simp only [hx]

/-- **For an EGF kernel of invertible moves, the transfer on `L²(λ)` is the adjoint of the Markov
operator**, `D = P*` (C-79's note: the paper's operator is the transfer). -/
theorem densityActionL2_egfKernelConst (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
    Markov.densityActionL2 (egfKernelConst α hΦ) μ (bind_egfKernelConst hΦ hα0 hα1) =
      ContinuousLinearMap.adjoint (markovOp ℝ α hΦ) := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  ext1 F
  refine Lp.ext ?_
  rw [adjoint_markovOp]
  refine (coeFn_densityActionL2 _ μ _ F).trans
    ((transfer_one_egfKernelConst_ae hΦ hα0 hα1 (Lp.aestronglyMeasurable F).aemeasurable).trans ?_)
  filter_upwards [coeFn_markovOp α (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) F] with x hx
  rw [hx]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- **`D = P*` on `L²₀`**: the transfer operator of an EGF kernel of invertible moves is the
adjoint of `markovOp₀`. -/
theorem transferOp₀_egfKernelConst (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
    transferOp₀ (egfKernelConst α hΦ) μ (bind_egfKernelConst hΦ hα0 hα1) =
      ContinuousLinearMap.adjoint (markovOp₀ ℝ α hΦ) := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  ext1 f
  refine Subtype.ext ?_
  rw [adjoint_markovOp₀, coe_markovOp₀_apply, ← adjoint_markovOp]
  exact congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => T (f : Lp ℝ 2 μ))
    (densityActionL2_egfKernelConst hΦ hα0 hα1)

/-- **(4) The paper's iterates are the powers of the adjoint**: `φπⁿ = (P*)ⁿ[φ]` a.e., for every
`φ ∈ L²(λ)`. -/
theorem transfer_egfKernelConst_ae (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) (n : ℕ) {φ : X → ℝ}
    (hφ : MemLp φ 2 μ) :
    transfer (egfKernelConst α hΦ) μ n φ =ᵐ[μ]
      ⇑((ContinuousLinearMap.adjoint (markovOp ℝ α hΦ) ^ n) (hφ.toLp φ)) := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  rw [transfer_congr_ae _ μ n hφ.coeFn_toLp.symm]
  have h := coeFn_densityActionL2_pow (bind_egfKernelConst hΦ hα0 hα1) n (hφ.toLp φ)
  rw [densityActionL2_egfKernelConst hΦ hα0 hα1] at h
  exact h.symm

/-- **(4) The mixing coefficients of an EGF kernel of invertible moves are the squared norms of
the powers of its Markov operator on `L²₀`** (`λ̂ = λ`): `γₙ = ‖P₀ⁿ‖²`. -/
theorem mixingCoeff_egfKernelConst (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) (n : ℕ) :
    mixingCoeff (egfKernelConst α hΦ) μ μ n = ENNReal.ofReal (‖markovOp₀ ℝ α hΦ ^ n‖ ^ 2) := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  rw [mixingCoeff_eq_norm_transferOp₀_pow (bind_egfKernelConst hΦ hα0 hα1),
    transferOp₀_egfKernelConst hΦ hα0 hα1, norm_adjoint_pow]

/-! ## (5) C-30 in operator form -/

/-- **C-30's criterion in operator form**: if some power of the Markov operator is a strict
contraction on `L²₀`, the EGF kernel is summably `L²`-mixing (with `λ̂ = λ`) and its iterates decay
exponentially. -/
theorem isSummablyL2Mixing_of_powContraction (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) {m : ℕ}
    {c : ℝ} (h : PowContraction (markovOp₀ ℝ α hΦ) m c) (hc : c < 1) :
    IsSummablyL2Mixing (egfKernelConst α hΦ) μ ∧ HasExponentialL2Decay (egfKernelConst α hΦ) μ := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  have hinv := bind_egfKernelConst hΦ hα0 hα1
  have hc0 : 0 ≤ c := le_trans (norm_nonneg (markovOp₀ ℝ α hΦ ^ m)) h
  have hm : mixingCoeff (egfKernelConst α hΦ) μ μ m < 1 := by
    rw [mixingCoeff_egfKernelConst hΦ hα0 hα1, ENNReal.ofReal_lt_one]
    have h2 : ‖markovOp₀ ℝ α hΦ ^ m‖ ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (markovOp₀ ℝ α hΦ ^ m)) h 2
    nlinarith
  exact ⟨isSummablyL2Mixing_of_mixingCoeff_lt_one _ μ hinv hm,
    hasExponentialL2Decay_of_mixingCoeff_lt_one _ μ hinv hm⟩

/-- **C-30/C-79, the converse with `λ̂ = λ`**: the mixing coefficients are summable iff the Gelfand
radius of `P₀` is `< 1`. -/
theorem tsum_mixingCoeff_egfKernelConst_ne_top_iff (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    (∑' n, mixingCoeff (egfKernelConst α hΦ) μ μ n ≠ ∞) ↔
      SpectralRadiusLt (markovOp₀ ℝ α hΦ) 1 := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  rw [tsum_mixingCoeff_ne_top_iff_spectralRadiusLt (bind_egfKernelConst hΦ hα0 hα1),
    transferOp₀_egfKernelConst hΦ hα0 hα1, spectralRadiusLt_adjoint_iff]

/-- **C-30/C-79**: exponential `L²` decay iff the Gelfand radius of `P₀` is `< 1`. -/
theorem hasExponentialL2Decay_egfKernelConst_iff (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    HasExponentialL2Decay (egfKernelConst α hΦ) μ ↔ SpectralRadiusLt (markovOp₀ ℝ α hΦ) 1 := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  rw [hasExponentialL2Decay_iff_spectralRadiusLt (bind_egfKernelConst hΦ hα0 hα1),
    transferOp₀_egfKernelConst hΦ hα0 hα1, spectralRadiusLt_adjoint_iff]

/-! ## (6) The transfer's notions for EGF kernels; symmetric families -/

/-- **`HasOneSidedSpectralGap` (the transfer's form) is N1 of `P₀`**: the adjoint has the same
quadratic form. -/
theorem hasOneSidedSpectralGap_iff_hasOneSidedGap (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    HasOneSidedSpectralGap (egfKernelConst α hΦ) μ ↔ HasOneSidedGap (markovOp₀ ℝ α hΦ) := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  rw [hasOneSidedSpectralGap_iff_transferOp₀ (bind_egfKernelConst hΦ hα0 hα1),
    transferOp₀_egfKernelConst hΦ hα0 hα1]
  simp only [HasOneSidedGap, oneSidedGap_adjoint_iff]

/-- **`HasOneSidedSpectralGap` is Bourgain–Gamburd's `HasBGSpectralGap`** for an EGF kernel of
invertible moves: the transfer's quadratic form is the Markov operator's (the statement the
docstring of `EGF.HasBGSpectralGap` refers to). -/
theorem hasOneSidedSpectralGap_iff_hasBGSpectralGap
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    HasOneSidedSpectralGap (egfKernelConst α hΦ) μ ↔ HasBGSpectralGap (egfKernelConst α hΦ) μ := by
  rw [hasOneSidedSpectralGap_iff_hasOneSidedGap hΦ hα0 hα1, hasBGSpectralGap_iff hΦ hα0]

/-- **`HasNoAlmostInvariantVectors` (the transfer's form) is N4 of `P₀*`.** -/
theorem hasNoAlmostInvariantVectors_iff (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    HasNoAlmostInvariantVectors (egfKernelConst α hΦ) μ ↔
      HasSingularValueGap (ContinuousLinearMap.adjoint (markovOp₀ ℝ α hΦ)) := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  rw [hasNoAlmostInvariantVectors_iff_transferOp₀ (bind_egfKernelConst hΦ hα0 hα1),
    transferOp₀_egfKernelConst hΦ hα0 hα1]

/-- **A symmetric family is reversible** (`IsReversibleL2`): a permutation `σ` of the indices
pairs each move with its inverse, with equal weights. -/
theorem isReversibleL2_egfKernelConst (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (σ : Equiv.Perm (Fin p)) (hσΦ : ∀ i x, Φ (σ i) x = (Φ i).symm x) (hσα : ∀ i, α (σ i) = α i) :
    IsReversibleL2 (egfKernelConst α hΦ) μ := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  rw [isReversibleL2_iff_isSelfAdjoint (bind_egfKernelConst hΦ hα0 hα1),
    densityActionL2_egfKernelConst hΦ hα0 hα1]
  have hsa := isSelfAdjoint_markovOp (𝕜 := ℝ) α Φ hΦ σ hσΦ hσα
  rw [hsa.adjoint_eq]
  exact hsa

/-- **For a symmetric family, `HasTwoSidedSpectralGap` is N2 of `P₀`**: `‖P₀‖ < 1`. -/
theorem hasTwoSidedSpectralGap_iff_hasNormGap (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (σ : Equiv.Perm (Fin p)) (hσΦ : ∀ i x, Φ (σ i) x = (Φ i).symm x) (hσα : ∀ i, α (σ i) = α i) :
    HasTwoSidedSpectralGap (egfKernelConst α hΦ) μ ↔ HasNormGap (markovOp₀ ℝ α hΦ) := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  rw [hasTwoSidedSpectralGap_iff_hasNormGap_transferOp₀ (bind_egfKernelConst hΦ hα0 hα1)
    (isReversibleL2_egfKernelConst hΦ hα0 hα1 σ hσΦ hσα), transferOp₀_egfKernelConst hΦ hα0 hα1]
  simp only [HasNormGap, normGap_adjoint_iff]

/-- **For a symmetric family, `HasNoAlmostInvariantVectors` is N4 of `P₀`.** -/
theorem hasNoAlmostInvariantVectors_iff_of_symm (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (σ : Equiv.Perm (Fin p)) (hσΦ : ∀ i x, Φ (σ i) x = (Φ i).symm x) (hσα : ∀ i, α (σ i) = α i) :
    HasNoAlmostInvariantVectors (egfKernelConst α hΦ) μ ↔
      HasSingularValueGap (markovOp₀ ℝ α hΦ) := by
  rw [hasNoAlmostInvariantVectors_iff hΦ hα0 hα1,
    (isSelfAdjoint_markovOp₀ α Φ hΦ σ hσΦ hσα).adjoint_eq]

end Adjoint

/-! ## (1) Real and complex -/

section Complex

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The real part of a complex `L²` class. -/
def reLp (F : Lp ℂ 2 μ) : Lp ℝ 2 μ := Complex.reCLM.compLp F

/-- The imaginary part of a complex `L²` class. -/
def imLp (F : Lp ℂ 2 μ) : Lp ℝ 2 μ := Complex.imCLM.compLp F

/-- A real `L²` class as a complex one. -/
def ofRealLp (u : Lp ℝ 2 μ) : Lp ℂ 2 μ := Complex.ofRealCLM.compLp u

/-- `Re F = Re ∘ F` a.e. -/
theorem coeFn_reLp (F : Lp ℂ 2 μ) : ⇑(reLp F) =ᵐ[μ] fun x => (F x).re :=
  Complex.reCLM.coeFn_compLp' F

/-- `Im F = Im ∘ F` a.e. -/
theorem coeFn_imLp (F : Lp ℂ 2 μ) : ⇑(imLp F) =ᵐ[μ] fun x => (F x).im :=
  Complex.imCLM.coeFn_compLp' F

/-- `ofReal u = ofReal ∘ u` a.e. -/
theorem coeFn_ofRealLp (u : Lp ℝ 2 μ) : ⇑(ofRealLp u) =ᵐ[μ] fun x => ((u x : ℝ) : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp' u

/-- **`Re⟪F, G⟫ = ⟪Re F, Re G⟫ + ⟪Im F, Im G⟫`** in `L²(μ)`: the complex `L²` is the
complexification of the real one. -/
theorem re_inner_eq_inner_reLp_add (F G : Lp ℂ 2 μ) :
    RCLike.re ⟪F, G⟫_ℂ = ⟪reLp F, reLp G⟫_ℝ + ⟪imLp F, imLp G⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner F G),
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_reLp F, coeFn_reLp G, coeFn_imLp F, coeFn_imLp G] with x h1 h2 h3 h4
  simp only [RCLike.inner_apply, conj_trivial, h1, h2, h3, h4, RCLike.re_to_complex,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `‖F‖² = ‖Re F‖² + ‖Im F‖²`. -/
theorem norm_sq_eq_reLp_add_imLp (F : Lp ℂ 2 μ) : ‖F‖ ^ 2 = ‖reLp F‖ ^ 2 + ‖imLp F‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), re_inner_eq_inner_reLp_add, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- `Re (ofReal u) = u`. -/
theorem reLp_ofRealLp (u : Lp ℝ 2 μ) : reLp (ofRealLp u) = u := by
  refine Lp.ext ((coeFn_reLp _).trans ?_)
  filter_upwards [coeFn_ofRealLp u] with x hx
  rw [hx, Complex.ofReal_re]

/-- `Im (ofReal u) = 0`. -/
theorem imLp_ofRealLp (u : Lp ℝ 2 μ) : imLp (ofRealLp u) = 0 := by
  refine Lp.ext ((coeFn_imLp _).trans ?_)
  filter_upwards [coeFn_ofRealLp u, Lp.coeFn_zero ℝ 2 μ] with x hx h0
  rw [hx, Complex.ofReal_im, h0, Pi.zero_apply]

/-- `‖u‖` is the same in the real and in the complex `L²`. -/
theorem norm_ofRealLp (u : Lp ℝ 2 μ) : ‖ofRealLp u‖ = ‖u‖ := by
  have h := norm_sq_eq_reLp_add_imLp (ofRealLp u)
  rw [reLp_ofRealLp, imLp_ofRealLp, norm_zero, zero_pow two_ne_zero, add_zero] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- `Re⟪ofReal u, ofReal v⟫ = ⟪u, v⟫`. -/
theorem re_inner_ofRealLp (u v : Lp ℝ 2 μ) :
    RCLike.re ⟪ofRealLp u, ofRealLp v⟫_ℂ = ⟪u, v⟫_ℝ := by
  rw [re_inner_eq_inner_reLp_add, reLp_ofRealLp, reLp_ofRealLp, imLp_ofRealLp, inner_zero_left,
    add_zero]

variable [IsFiniteMeasure μ]

/-- An `L²` class over a finite measure is integrable. -/
theorem integrable_of_Lp_two {𝕜 : Type*} [RCLike 𝕜] (F : Lp 𝕜 2 μ) : Integrable (⇑F) μ :=
  (Lp.memLp F).integrable (by norm_num)

/-- The real part of a mean-zero class has mean zero. -/
theorem reLp_mem_L2Zero {F : Lp ℂ 2 μ} (hF : F ∈ L2Zero ℂ μ) : reLp F ∈ L2Zero ℝ μ := by
  rw [mem_L2Zero_iff] at hF ⊢
  rw [integral_congr_ae (coeFn_reLp F)]
  have h := integral_re (𝕜 := ℂ) (integrable_of_Lp_two F)
  simp only [RCLike.re_to_complex] at h
  rw [h, hF, Complex.zero_re]

/-- The imaginary part of a mean-zero class has mean zero. -/
theorem imLp_mem_L2Zero {F : Lp ℂ 2 μ} (hF : F ∈ L2Zero ℂ μ) : imLp F ∈ L2Zero ℝ μ := by
  rw [mem_L2Zero_iff] at hF ⊢
  rw [integral_congr_ae (coeFn_imLp F)]
  have h := integral_im (𝕜 := ℂ) (integrable_of_Lp_two F)
  simp only [RCLike.im_to_complex] at h
  rw [h, hF, Complex.zero_im]

/-- A real mean-zero class has mean zero as a complex one. -/
theorem ofRealLp_mem_L2Zero {u : Lp ℝ 2 μ} (hu : u ∈ L2Zero ℝ μ) : ofRealLp u ∈ L2Zero ℂ μ := by
  rw [mem_L2Zero_iff] at hu ⊢
  rw [integral_congr_ae (coeFn_ofRealLp u), integral_complex_ofReal, hu, Complex.ofReal_zero]

variable {ι : Type*} [Fintype ι] (α : ι → ℝ) {Φ : ι → X → X}
  (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)

omit [IsFiniteMeasure μ] in
/-- The Markov operator commutes with the real part. -/
theorem reLp_markovOp (F : Lp ℂ 2 μ) : reLp (markovOp ℂ α hΦ F) = markovOp ℝ α hΦ (reLp F) := by
  refine Lp.ext ((coeFn_reLp _).trans ?_)
  have h3 : ∀ i, (fun x => reLp F (Φ i x)) =ᵐ[μ] fun x => (F (Φ i x)).re := fun i =>
    (hΦ i).quasiMeasurePreserving.ae_eq_comp (coeFn_reLp F)
  filter_upwards [coeFn_markovOp α hΦ F, coeFn_markovOp α hΦ (reLp F), ae_all_iff.2 h3]
    with x h1 h2 h4
  rw [h1, h2, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h4 i]
  simp

omit [IsFiniteMeasure μ] in
/-- The Markov operator commutes with the imaginary part. -/
theorem imLp_markovOp (F : Lp ℂ 2 μ) : imLp (markovOp ℂ α hΦ F) = markovOp ℝ α hΦ (imLp F) := by
  refine Lp.ext ((coeFn_imLp _).trans ?_)
  have h3 : ∀ i, (fun x => imLp F (Φ i x)) =ᵐ[μ] fun x => (F (Φ i x)).im := fun i =>
    (hΦ i).quasiMeasurePreserving.ae_eq_comp (coeFn_imLp F)
  filter_upwards [coeFn_markovOp α hΦ F, coeFn_markovOp α hΦ (imLp F), ae_all_iff.2 h3]
    with x h1 h2 h4
  rw [h1, h2, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h4 i]
  simp

omit [IsFiniteMeasure μ] in
/-- The Markov operator commutes with the inclusion of real classes. -/
theorem ofRealLp_markovOp (u : Lp ℝ 2 μ) :
    ofRealLp (markovOp ℝ α hΦ u) = markovOp ℂ α hΦ (ofRealLp u) := by
  refine Lp.ext ((coeFn_ofRealLp _).trans ?_)
  have h3 : ∀ i, (fun x => ofRealLp u (Φ i x)) =ᵐ[μ] fun x => ((u (Φ i x) : ℝ) : ℂ) := fun i =>
    (hΦ i).quasiMeasurePreserving.ae_eq_comp (coeFn_ofRealLp u)
  filter_upwards [coeFn_markovOp α hΦ u, coeFn_markovOp α hΦ (ofRealLp u), ae_all_iff.2 h3]
    with x h1 h2 h4
  rw [h1, h2]
  simp only [h4, RCLike.ofReal_real_eq_id, id_eq, Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

omit [IsFiniteMeasure μ] in
/-- `Re (Pⁿ F) = Pⁿ (Re F)`. -/
theorem reLp_markovOp_pow (n : ℕ) (F : Lp ℂ 2 μ) :
    reLp ((markovOp ℂ α hΦ ^ n) F) = (markovOp ℝ α hΦ ^ n) (reLp F) := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, reLp_markovOp, ih, pow_succ', mul_apply_eq_comp]

omit [IsFiniteMeasure μ] in
/-- `Im (Pⁿ F) = Pⁿ (Im F)`. -/
theorem imLp_markovOp_pow (n : ℕ) (F : Lp ℂ 2 μ) :
    imLp ((markovOp ℂ α hΦ ^ n) F) = (markovOp ℝ α hΦ ^ n) (imLp F) := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, imLp_markovOp, ih, pow_succ', mul_apply_eq_comp]

omit [IsFiniteMeasure μ] in
/-- `ofReal (Pⁿ u) = Pⁿ (ofReal u)`. -/
theorem ofRealLp_markovOp_pow (n : ℕ) (u : Lp ℝ 2 μ) :
    ofRealLp ((markovOp ℝ α hΦ ^ n) u) = (markovOp ℂ α hΦ ^ n) (ofRealLp u) := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ofRealLp_markovOp, ih, pow_succ', mul_apply_eq_comp]

/-- `P₀ⁿ` is `Pⁿ` on `L²₀`. -/
theorem coe_markovOp₀_pow_apply {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (f : L2Zero 𝕜 μ) :
    ((markovOp₀ 𝕜 α hΦ ^ n) f : Lp 𝕜 2 μ) = (markovOp 𝕜 α hΦ ^ n) (f : Lp 𝕜 2 μ) := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_markovOp₀_apply, ih, pow_succ', mul_apply_eq_comp]

/-- **(1) The complex Markov operator on `L²₀` has the norms of the real one, power by power**:
`‖(P₀^ℂ)ⁿ‖ = ‖(P₀^ℝ)ⁿ‖` (the complex `L²₀` is the complexification of the real one). -/
theorem norm_markovOp₀_pow_complex (n : ℕ) :
    ‖markovOp₀ ℂ α hΦ ^ n‖ = ‖markovOp₀ ℝ α hΦ ^ n‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (markovOp₀ ℝ α hΦ ^ n)) fun f => ?_
    set F : Lp ℂ 2 μ := (f : Lp ℂ 2 μ) with hF
    set a : L2Zero ℝ μ := ⟨reLp F, reLp_mem_L2Zero f.2⟩ with ha
    set b : L2Zero ℝ μ := ⟨imLp F, imLp_mem_L2Zero f.2⟩ with hb
    set M := ‖markovOp₀ ℝ α hΦ ^ n‖ with hM
    have e1 : ‖(markovOp₀ ℂ α hΦ ^ n) f‖ ^ 2 =
        ‖(markovOp₀ ℝ α hΦ ^ n) a‖ ^ 2 + ‖(markovOp₀ ℝ α hΦ ^ n) b‖ ^ 2 := by
      rw [Submodule.coe_norm, coe_markovOp₀_pow_apply, norm_sq_eq_reLp_add_imLp,
        reLp_markovOp_pow, imLp_markovOp_pow, Submodule.coe_norm, Submodule.coe_norm,
        coe_markovOp₀_pow_apply, coe_markovOp₀_pow_apply]
    have e2 : ‖f‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [Submodule.coe_norm, Submodule.coe_norm, Submodule.coe_norm, norm_sq_eq_reLp_add_imLp]
    have s1 := pow_le_pow_left₀ (norm_nonneg _) ((markovOp₀ ℝ α hΦ ^ n).le_opNorm a) 2
    have s2 := pow_le_pow_left₀ (norm_nonneg _) ((markovOp₀ ℝ α hΦ ^ n).le_opNorm b) 2
    have hsq : ‖(markovOp₀ ℂ α hΦ ^ n) f‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
      rw [e1, mul_pow, e2]
      calc _ ≤ (M * ‖a‖) ^ 2 + (M * ‖b‖) ^ 2 := add_le_add s1 s2
        _ = M ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg (markovOp₀ ℝ α hΦ ^ n)) (norm_nonneg _)) two_ne_zero).1 hsq
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (markovOp₀ ℂ α hΦ ^ n)) fun u => ?_
    set v : L2Zero ℂ μ := ⟨ofRealLp (u : Lp ℝ 2 μ), ofRealLp_mem_L2Zero u.2⟩ with hv
    calc ‖(markovOp₀ ℝ α hΦ ^ n) u‖ = ‖(markovOp₀ ℂ α hΦ ^ n) v‖ := by
          rw [Submodule.coe_norm, Submodule.coe_norm, coe_markovOp₀_pow_apply,
            coe_markovOp₀_pow_apply, ← norm_ofRealLp, ofRealLp_markovOp_pow]
      _ ≤ ‖markovOp₀ ℂ α hΦ ^ n‖ * ‖v‖ := (markovOp₀ ℂ α hΦ ^ n).le_opNorm v
      _ = ‖markovOp₀ ℂ α hΦ ^ n‖ * ‖u‖ := by
          rw [Submodule.coe_norm, Submodule.coe_norm, norm_ofRealLp]

/-- **(1) The one-sided gap is the same over `ℝ` and over `ℂ`**:
`Re⟪Pf, f⟫ = ⟪P Re f, Re f⟫ + ⟪P Im f, Im f⟫`. -/
theorem oneSidedGap_markovOp₀_complex_iff (c : ℝ) :
    OneSidedGap (markovOp₀ ℂ α hΦ) c ↔ OneSidedGap (markovOp₀ ℝ α hΦ) c := by
  constructor
  · intro h u
    have h1 := h ⟨ofRealLp (u : Lp ℝ 2 μ), ofRealLp_mem_L2Zero u.2⟩
    rw [inner_markovOp₀_apply, Submodule.coe_norm] at h1
    change RCLike.re ⟪markovOp ℂ α hΦ (ofRealLp (u : Lp ℝ 2 μ)), ofRealLp (u : Lp ℝ 2 μ)⟫_ℂ ≤
      c * ‖ofRealLp (u : Lp ℝ 2 μ)‖ ^ 2 at h1
    rw [← ofRealLp_markovOp, re_inner_ofRealLp, norm_ofRealLp] at h1
    rw [inner_markovOp₀_apply, RCLike.re_to_real, Submodule.coe_norm]
    exact h1
  · intro h f
    have h1 := h ⟨reLp (f : Lp ℂ 2 μ), reLp_mem_L2Zero f.2⟩
    have h2 := h ⟨imLp (f : Lp ℂ 2 μ), imLp_mem_L2Zero f.2⟩
    rw [inner_markovOp₀_apply, RCLike.re_to_real, Submodule.coe_norm] at h1 h2
    change ⟪markovOp ℝ α hΦ (reLp (f : Lp ℂ 2 μ)), reLp (f : Lp ℂ 2 μ)⟫_ℝ ≤
      c * ‖reLp (f : Lp ℂ 2 μ)‖ ^ 2 at h1
    change ⟪markovOp ℝ α hΦ (imLp (f : Lp ℂ 2 μ)), imLp (f : Lp ℂ 2 μ)⟫_ℝ ≤
      c * ‖imLp (f : Lp ℂ 2 μ)‖ ^ 2 at h2
    rw [inner_markovOp₀_apply, re_inner_eq_inner_reLp_add, reLp_markovOp, imLp_markovOp,
      Submodule.coe_norm, norm_sq_eq_reLp_add_imLp]
    linarith

/-- **(1) The Gelfand radius is the same over `ℝ` and over `ℂ`.** -/
theorem gelfandRadius_markovOp₀_complex :
    gelfandRadius (markovOp₀ ℂ α hΦ) = gelfandRadius (markovOp₀ ℝ α hΦ) := by
  have h : ∀ k, ‖markovOp₀ ℂ α hΦ ^ k‖₊ = ‖markovOp₀ ℝ α hΦ ^ k‖₊ := fun k =>
    NNReal.eq (norm_markovOp₀_pow_complex α hΦ k)
  simp only [gelfandRadius, h]

/-- **(1) `SpectralRadiusLt` is the same over `ℝ` and over `ℂ`.** -/
theorem spectralRadiusLt_markovOp₀_complex_iff (r : ℝ) :
    SpectralRadiusLt (markovOp₀ ℂ α hΦ) r ↔ SpectralRadiusLt (markovOp₀ ℝ α hΦ) r := by
  simp only [SpectralRadiusLt, norm_markovOp₀_pow_complex]

/-- **C-79's convention, proved**: the Gelfand radius of the real Markov operator on `L²₀` is the
spectral radius of its complexification (the complex Markov operator on the complex `L²₀`). -/
theorem spectralRadius_complex_markovOp₀_eq_gelfandRadius :
    spectralRadius ℂ (markovOp₀ ℂ α hΦ) = gelfandRadius (markovOp₀ ℝ α hΦ) := by
  rw [spectralRadius_complex_eq_gelfandRadius, gelfandRadius_markovOp₀_complex]

end Complex

/-! ## (7) C-79 in the paper's setting: the three-point cycle -/

/-- **C-30's criterion (v2 l.307 at 166f242) read with the real spectrum, as a `Prop`** (C-79):
"`λ` a probability, `λπ = λ`, `π` ergodic, and the paper's operator `φ ↦ d((φλ)π)/dλ` has spectral
radius `< 1` on `{φ | ∫ φ dλ = 0}` ⇒ `π` summably `L²`-mixing", with the spectral radius of the
real operator (`spectralRadius ℝ`, Mathlib's, over the real spectrum). False:
`not_spectralRadiusRealCriterion`. With Gelfand's radius it is true
(`isSummablyL2Mixing_of_spectralRadiusLt`). -/
def SpectralRadiusRealCriterion : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (lam : Measure X) [IsProbabilityMeasure lam]
    (π : Kernel X X) [IsMarkovKernel π] (hinv : lam.bind π = lam), IsKernelErgodic π lam →
    spectralRadius ℝ (transferOp₀ π lam hinv) < 1 → IsSummablyL2Mixing π lam

namespace Cycle3

/-- **The uniform probability on `ZMod 3`**, `λ{x} = 1/3`. -/
def lam : Measure (ZMod 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count

/-- `λ{x} = 1/3`. -/
theorem lam_singleton (x : ZMod 3) : lam {x} = 3⁻¹ := by
  simp [lam]

/-- `λ` is a probability. -/
instance : IsProbabilityMeasure lam := by
  constructor
  rw [lam, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  have h3 : (ENat.card (ZMod 3) : ℝ≥0∞) = 3 := by
    rw [ENat.card_eq_coe_fintype_card, ZMod.card]; rfl
  rw [h3, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Every point has positive mass: `λ`-a.e. is everywhere. -/
theorem ae_lam_iff {P : ZMod 3 → Prop} : (∀ᵐ x ∂lam, P x) ↔ ∀ x, P x := by
  refine ⟨fun h x => ?_, fun h => ae_of_all _ h⟩
  by_contra hx
  have h1 : lam {x} ≤ lam {y | ¬ P y} := measure_mono (Set.singleton_subset_iff.2 hx)
  rw [ae_iff.1 h, lam_singleton] at h1
  exact (ENNReal.inv_pos.2 (by norm_num)).ne' (le_antisymm h1 (zero_le))

/-- **The move `x ↦ x + 1`** of `ZMod 3`. -/
def shift : ZMod 3 ≃ᵐ ZMod 3 where
  toEquiv := Equiv.addRight 1
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

/-- `shift x = x + 1`. -/
theorem shift_apply (x : ZMod 3) : shift x = x + 1 := rfl

/-- `shift⁻¹ x = x − 1`. -/
theorem shift_symm_apply (x : ZMod 3) : shift.symm x = x - 1 := by
  apply shift.injective
  rw [MeasurableEquiv.apply_symm_apply, shift_apply, sub_add_cancel]

/-- `x ↦ x + 1` preserves the uniform probability. -/
theorem measurePreserving_shift : MeasurePreserving shift lam lam := by
  refine ⟨shift.measurable, Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply shift.measurable (measurableSet_singleton a), lam_singleton]
  have h : shift ⁻¹' {a} = {a - 1} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, shift_apply]
    constructor
    · intro h; rw [← h]; ring
    · intro h; rw [h]; ring
  rw [h, lam_singleton]

/-- **The EGF policy of the three-point cycle**: one move `x ↦ x + 1`, weight `1`
(`π(x) = δ_{x+1}`, `main.tex:219` with `p = 1`). -/
def policy : Kernel (ZMod 3) (ZMod 3) :=
  egfKernelConst (fun _ : Fin 1 => (1 : ℝ)) fun _ => measurePreserving_shift

/-- The weight `1` is nonnegative. -/
theorem weight_nonneg : ∀ _ : Fin 1, (0 : ℝ) ≤ 1 := fun _ => zero_le_one

/-- The single weight sums to `1`. -/
theorem weight_sum : ∑ _ : Fin 1, (1 : ℝ) = 1 := by simp

/-- **The cycle's policy is an EGF policy** (`main.tex:219`, `p = 1`, `α¹ ≡ 1`). -/
theorem isEGFPolicy_policy : IsEGFPolicy policy (fun _ : Fin 1 => (shift : ZMod 3 → ZMod 3))
    fun _ _ => 1 :=
  isEGFPolicy_egfKernelConst _ weight_nonneg weight_sum

/-- The cycle's policy is Markov. -/
instance : IsMarkovKernel policy :=
  isMarkovKernel_egfKernelConst _ weight_nonneg weight_sum

/-- `λ` is invariant: `λπ = λ`. -/
theorem bind_policy : lam.bind policy = lam :=
  bind_egfKernelConst _ weight_nonneg weight_sum

/-- The policy is the deterministic kernel of `x ↦ x + 1`. -/
theorem policy_eq_deterministic : policy = Kernel.deterministic shift shift.measurable := by
  ext1 x
  rw [Kernel.deterministic_apply]
  change (∑ i : Fin 1, ENNReal.ofReal 1 • Measure.dirac (shift x)) = _
  simp

/-- **The policy is ergodic** (`IsKernelErgodic`): a set invariant under `x ↦ x + 1` is empty or
everything. -/
theorem isKernelErgodic_policy : IsKernelErgodic policy lam := by
  refine isEGFPolicy_policy.isKernelErgodic (fun _ _ => one_pos) fun A _ hA => ?_
  have h1 : ∀ x, (x + 1 ∈ A ↔ x ∈ A) := fun x => Iff.of_eq (ae_lam_iff.1 (hA 0) x)
  have e1 : (1 : ZMod 3) ∈ A ↔ (0 : ZMod 3) ∈ A := h1 0
  have e2 : (2 : ZMod 3) ∈ A ↔ (1 : ZMod 3) ∈ A := h1 1
  have hy : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  have hall : ∀ x : ZMod 3, x ∈ A ↔ (0 : ZMod 3) ∈ A := by
    intro x
    rcases hy x with rfl | rfl | rfl
    · exact Iff.rfl
    · exact e1
    · exact e2.trans e1
  by_cases h0 : (0 : ZMod 3) ∈ A
  · right
    have : Aᶜ = ∅ := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact (hall x).2 h0
    rw [this, measure_empty]
  · left
    have : A = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hx => h0 ((hall x).1 hx)
    rw [this, measure_empty]

/-- **The Markov operator of the cycle on `L²₀(λ; 𝕜)`**, `P₀ f = f(· + 1)`. -/
abbrev P₀ (𝕜 : Type*) [RCLike 𝕜] : L2Zero 𝕜 lam →L[𝕜] L2Zero 𝕜 lam :=
  markovOp₀ 𝕜 (fun _ : Fin 1 => (1 : ℝ)) fun _ => measurePreserving_shift

/-- `P₀` is the Koopman operator of `x ↦ x + 1` on `L²₀`. -/
theorem P₀_eq (𝕜 : Type*) [RCLike 𝕜] : P₀ 𝕜 = koopman₀ 𝕜 measurePreserving_shift := by
  simp [P₀, markovOp₀, avgOp]

/-- The values of an `L²` class on the cycle are its values everywhere: `U f (x) = f (x + 1)`. -/
theorem koopman_apply {𝕜 : Type*} [RCLike 𝕜] (F : Lp 𝕜 2 lam) (x : ZMod 3) :
    koopman 𝕜 measurePreserving_shift F x = F (x + 1) :=
  ae_lam_iff.1 (coeFn_koopman measurePreserving_shift F) x

/-- `∫ f dλ = (f 0 + f 1 + f 2) / 3`. -/
theorem integral_lam {𝕜 : Type*} [RCLike 𝕜] (f : ZMod 3 → 𝕜) :
    ∫ x, f x ∂lam = (3 : 𝕜)⁻¹ * (f 0 + f 1 + f 2) := by
  have hf : Integrable f lam := (MemLp.of_discrete (p := 1)).integrable le_rfl
  rw [integral_fintype hf]
  have hr : ∀ x : ZMod 3, lam.real {x} = 3⁻¹ := fun x => by
    rw [measureReal_def, lam_singleton, ENNReal.toReal_inv]; norm_num
  simp only [hr]
  change ∑ x : Fin 3, ((3 : ℝ)⁻¹ : ℝ) • f x = _
  rw [Fin.sum_univ_three]
  simp only [RCLike.real_smul_eq_coe_mul]
  push_cast
  ring_nf
  rfl

/-- **`1 + U + U² = 3 × mean` on the cycle**: for a `λ`-preserving `e` whose orbits are all of
`ZMod 3`, the Koopman operator satisfies `U² + U + 1 = 0` on `L²₀` (over `ℝ` or `ℂ`). -/
theorem koopman₀_sq_add_self_add_one (𝕜 : Type*) [RCLike 𝕜] {e : ZMod 3 → ZMod 3}
    (he : MeasurePreserving e lam lam)
    (horb : ∀ F : ZMod 3 → 𝕜, F 0 + F 1 + F 2 = 0 → ∀ y, F y + F (e y) + F (e (e y)) = 0) :
    koopman₀ 𝕜 he ^ 2 + koopman₀ 𝕜 he + 1 = 0 := by
  ext1 f
  refine Subtype.ext (Lp.ext (ae_lam_iff.2 fun x => ?_))
  set F : Lp 𝕜 2 lam := (f : Lp 𝕜 2 lam) with hF
  have hmean : F 0 + F 1 + F 2 = 0 := by
    have h := mem_L2Zero_iff.1 f.2
    rw [integral_lam] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (inv_ne_zero (by norm_num))
    · exact h
  have hk : ∀ (G : Lp 𝕜 2 lam) y, koopman 𝕜 he G y = G (e y) := fun G y =>
    ae_lam_iff.1 (coeFn_koopman he G) y
  set U := koopman₀ 𝕜 he with hU
  have hadd := ae_lam_iff.1 (Lp.coeFn_add ((U (U f) : Lp 𝕜 2 lam) + (U f : Lp 𝕜 2 lam)) F) x
  have hadd2 := ae_lam_iff.1 (Lp.coeFn_add (U (U f) : Lp 𝕜 2 lam) (U f : Lp 𝕜 2 lam)) x
  have hzero := ae_lam_iff.1 (Lp.coeFn_zero 𝕜 2 lam) x
  have e : (((U ^ 2 + U + 1 : L2Zero 𝕜 lam →L[𝕜] L2Zero 𝕜 lam) f : L2Zero 𝕜 lam) : Lp 𝕜 2 lam) =
      (U (U f) : Lp 𝕜 2 lam) + (U f : Lp 𝕜 2 lam) + F := by
    simp only [sq, _root_.add_apply, mul_apply_eq_comp, one_apply_eq_self, Submodule.coe_add]
    rfl
  have hz : (((0 : L2Zero 𝕜 lam) : Lp 𝕜 2 lam) : ZMod 3 → 𝕜) x = 0 := hzero
  rw [_root_.zero_apply, hz, e, hadd, Pi.add_apply, hadd2, Pi.add_apply, hU]
  simp only [coe_koopman₀_apply, hk]
  rw [← horb F hmean x]
  ring

/-- The three points of `ZMod 3`. -/
theorem eq_zero_or_one_or_two : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide

/-- **`P₀² + P₀ + 1 = 0` on `L²₀`** (over `ℝ` or `ℂ`). -/
theorem P₀_sq_add_self_add_one' (𝕜 : Type*) [RCLike 𝕜] : P₀ 𝕜 ^ 2 + P₀ 𝕜 + 1 = 0 := by
  rw [P₀_eq]
  refine koopman₀_sq_add_self_add_one 𝕜 _ fun F hF y => ?_
  rcases eq_zero_or_one_or_two y with rfl | rfl | rfl
  · exact hF
  · change F 1 + F 2 + F 0 = 0; rw [← hF]; ring
  · change F 2 + F 0 + F 1 = 0; rw [← hF]; ring

/-- `P₀² + P₀ + 1 = 0` over `ℝ`. -/
theorem P₀_sq_add_self_add_one : P₀ ℝ ^ 2 + P₀ ℝ + 1 = 0 := P₀_sq_add_self_add_one' ℝ

/-- **C-79: the real spectrum of the Markov operator on `L²₀` is empty.** -/
theorem spectrum_real_P₀ : spectrum ℝ (P₀ ℝ) = ∅ :=
  spectrum_real_eq_empty_of_sq_add_self_add_one P₀_sq_add_self_add_one

/-- **C-79: the real spectral radius of the Markov operator on `L²₀` is `0`.** -/
theorem spectralRadius_real_P₀ : spectralRadius ℝ (P₀ ℝ) = 0 := by
  simp [spectralRadius, spectrum_real_P₀]

/-- The paper's operator (the transfer) on `L²₀` is `P₀*`. -/
theorem transferOp₀_eq : transferOp₀ policy lam bind_policy = ContinuousLinearMap.adjoint (P₀ ℝ) :=
  transferOp₀_egfKernelConst _ weight_nonneg weight_sum

/-- The transfer on `L²₀` is the Koopman operator of `x ↦ x − 1`. -/
theorem transferOp₀_eq_koopman₀ : transferOp₀ policy lam bind_policy =
    koopman₀ ℝ (MeasurePreserving.symm shift measurePreserving_shift) := by
  rw [transferOp₀_eq, P₀, adjoint_markovOp₀ (𝕜 := ℝ) _ (fun _ : Fin 1 => shift)]
  simp [markovOp₀, avgOp]

/-- **The transfer satisfies `T² + T + 1 = 0` on `L²₀`.** -/
theorem transferOp₀_sq_add_self_add_one :
    transferOp₀ policy lam bind_policy ^ 2 + transferOp₀ policy lam bind_policy + 1 = 0 := by
  rw [transferOp₀_eq_koopman₀]
  refine koopman₀_sq_add_self_add_one ℝ _ fun F hF y => ?_
  simp only [shift_symm_apply]
  rcases eq_zero_or_one_or_two y with rfl | rfl | rfl
  · change F 0 + F 2 + F 1 = 0; rw [← hF]; ring
  · change F 1 + F 0 + F 2 = 0; rw [← hF]; ring
  · change F 2 + F 1 + F 0 = 0; rw [← hF]; ring

/-- **C-79: the real spectrum of the paper's operator on mean-zero functions is empty.** -/
theorem spectrum_real_transferOp₀ : spectrum ℝ (transferOp₀ policy lam bind_policy) = ∅ :=
  spectrum_real_eq_empty_of_sq_add_self_add_one transferOp₀_sq_add_self_add_one

/-- **C-79: the real spectral radius of the paper's operator on mean-zero functions is `0`.** -/
theorem spectralRadius_real_transferOp₀ :
    spectralRadius ℝ (transferOp₀ policy lam bind_policy) = 0 := by
  simp [spectralRadius, spectrum_real_transferOp₀]

/-- `L²₀` of the cycle is not zero: `2·1_{0} − 1_{1,2}` has mean zero. -/
instance nontrivial_L2Zero (𝕜 : Type*) [RCLike 𝕜] : Nontrivial (L2Zero 𝕜 lam) := by
  set φ : ZMod 3 → 𝕜 := fun x => if x = 0 then 2 else -1 with hφ
  have hm : MemLp φ 2 lam := MemLp.of_discrete
  have h0 : ∫ x, φ x ∂lam = 0 := by
    rw [integral_lam]
    simp only [hφ, if_pos rfl]
    rw [if_neg (by decide), if_neg (by decide)]
    ring
  refine ⟨⟨⟨hm.toLp φ, toLp_mem_L2Zero hm h0⟩, 0, fun h => ?_⟩⟩
  have h1 : hm.toLp φ = 0 := congrArg Subtype.val h
  have h2 := ae_lam_iff.1 (hm.coeFn_toLp.symm.trans ((congrArg (fun F : Lp 𝕜 2 lam => (F : ZMod 3 → 𝕜)) h1).symm ▸ Lp.coeFn_zero 𝕜 2 lam)) 0
  simp [hφ] at h2

/-- `P₀` is an isometry of `L²₀`, and so are its powers. -/
theorem norm_P₀_pow_apply (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (f : L2Zero 𝕜 lam) :
    ‖(P₀ 𝕜 ^ n) f‖ = ‖f‖ := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, P₀_eq, norm_koopman₀_apply, ← P₀_eq, ih]

/-- **`‖P₀ⁿ‖ = 1` for every `n`**: the cycle's Markov operator never contracts. -/
theorem norm_P₀_pow (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : ‖P₀ 𝕜 ^ n‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [norm_P₀_pow_apply, one_mul]) ?_
  obtain ⟨f, hf⟩ := exists_ne (0 : L2Zero 𝕜 lam)
  have h := (P₀ 𝕜 ^ n).le_opNorm f
  rw [norm_P₀_pow_apply] at h
  have hfn : 0 < ‖f‖ := norm_pos_iff.2 hf
  nlinarith

/-- **C-79: the mixing coefficients of the cycle are all `1`** (`λ̂ = λ`). -/
theorem mixingCoeff_eq_one (n : ℕ) : mixingCoeff policy lam lam n = 1 := by
  rw [policy, mixingCoeff_egfKernelConst _ weight_nonneg weight_sum, norm_P₀_pow]
  simp

/-- **C-79: the cycle is not summably `L²`-mixing** (for any invariant `λ̂ ~ λ`). -/
theorem not_isSummablyL2Mixing : ¬ IsSummablyL2Mixing policy lam := by
  rw [policy_eq_deterministic]
  refine not_isSummablyL2Mixing_of_map_eq shift measurePreserving_shift.map_eq ?_
  refine unitMeanZero_nonempty (measurableSet_singleton (0 : ZMod 3)) ?_ ?_
  · rw [lam_singleton]; exact (ENNReal.inv_pos.2 (by norm_num)).ne'
  · intro h
    have h1 : lam {1} ≤ lam {(0 : ZMod 3)}ᶜ :=
      measure_mono (Set.singleton_subset_iff.2 (by decide))
    rw [h, lam_singleton] at h1
    exact (ENNReal.inv_pos.2 (by norm_num)).ne' (le_antisymm h1 zero_le)

/-- **C-79: the cycle's iterates do not decay** (no exponential `L²` decay). -/
theorem not_hasExponentialL2Decay : ¬ HasExponentialL2Decay policy lam := by
  rw [hasExponentialL2Decay_iff policy lam bind_policy]
  rintro ⟨N, hN⟩
  rw [mixingCoeff_eq_one] at hN
  exact lt_irrefl _ hN

/-- **C-79: Gelfand's radius of the cycle's Markov operator on `L²₀` is `1`** (over `ℝ` and `ℂ`). -/
theorem gelfandRadius_P₀ (𝕜 : Type*) [RCLike 𝕜] : gelfandRadius (P₀ 𝕜) = 1 := by
  have h : ∀ k, ‖P₀ 𝕜 ^ k‖₊ = 1 := fun k => NNReal.eq (norm_P₀_pow 𝕜 k)
  simp [gelfandRadius, h]

/-- **C-79, consistency: the complex spectral radius of the cycle's Markov operator on `L²₀` is
`1`** (Gelfand's formula), while the real one is `0` (`spectralRadius_real_P₀`). -/
theorem spectralRadius_complex_P₀ : spectralRadius ℂ (P₀ ℂ) = 1 := by
  rw [spectralRadius_complex_eq_gelfandRadius, gelfandRadius_P₀]

/-- **`⟪P₀f, f⟫ = −½‖f‖²` on the real `L²₀` of the cycle**: `f₀f₁ + f₁f₂ + f₂f₀ = −½∑ fᵢ²`
when `∑ fᵢ = 0`. -/
theorem inner_P₀_self (f : L2Zero ℝ lam) : ⟪P₀ ℝ f, f⟫_ℝ = -(1 / 2) * ‖f‖ ^ 2 := by
  set F : Lp ℝ 2 lam := (f : Lp ℝ 2 lam) with hF
  have hmean : F 0 + F 1 + F 2 = 0 := by
    have h := mem_L2Zero_iff.1 f.2
    rw [integral_lam] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (inv_ne_zero (by norm_num))
    · exact h
  rw [P₀_eq, Submodule.coe_inner, coe_koopman₀_apply, L2.inner_def, Submodule.coe_norm,
    norm_sq_eq_integral_sq]
  simp only [RCLike.inner_apply, conj_trivial, koopman_apply]
  rw [integral_lam, integral_lam]
  have e0 : (0 : ZMod 3) + 1 = 1 := rfl
  have e1 : (1 : ZMod 3) + 1 = 2 := rfl
  have e2 : (2 : ZMod 3) + 1 = 0 := rfl
  rw [e0, e1, e2]
  linear_combination (1 / 6 * (F 0 + F 1 + F 2)) * hmean

/-- The cycle's Markov operator has the one-sided gap `c = −½` (N1). -/
theorem oneSidedGap_P₀ : OneSidedGap (P₀ ℝ) (-(1 / 2)) := fun f => by
  rw [RCLike.re_to_real, inner_P₀_self]

/-- **The cycle has Bourgain–Gamburd's one-sided spectral gap** (`EGF.HasBGSpectralGap`). -/
theorem hasBGSpectralGap_policy : HasBGSpectralGap policy lam :=
  (hasBGSpectralGap_iff _ weight_nonneg).2 ⟨_, by norm_num, oneSidedGap_P₀⟩

/-- **The cycle has the transfer's one-sided spectral gap** (`EGF.HasOneSidedSpectralGap`). -/
theorem hasOneSidedSpectralGap_policy : HasOneSidedSpectralGap policy lam :=
  (hasOneSidedSpectralGap_iff_hasOneSidedGap _ weight_nonneg weight_sum).2
    ⟨_, by norm_num, oneSidedGap_P₀⟩

/-- The Koopman operator of `x ↦ x + 1` is a Kazhdan pair on the complex `L²₀` of the cycle. -/
theorem hasKazhdanPair_shift : HasKazhdanPair fun _ : Fin 1 => koopman₀ ℂ measurePreserving_shift :=
  (hasOneSidedGap_markovOp₀_iff (fun _ : Fin 1 => measurePreserving_shift) (fun _ => one_pos)
    weight_sum).1 ⟨_, by norm_num, (oneSidedGap_markovOp₀_complex_iff _ _ _).2 oneSidedGap_P₀⟩

/-- **The cycle has Bekka–Guivarc'h's spectral gap** (`EGF.HasSpectralGap`: no almost-invariant
vectors for the group generated by `x ↦ x + 1`). -/
theorem hasSpectralGap_movesGroup : HasSpectralGap lam (movesGroup fun _ : Fin 1 => shift) :=
  (hasSpectralGap_iff_hasKazhdanPair _ fun _ => measurePreserving_shift).2 hasKazhdanPair_shift

end Cycle3

/-- **C-79 refuted in the paper's setting**: the three-point cycle is an ergodic EGF policy with `λ`
invariant whose paper's operator has real spectral radius `0` on `L²₀`, and it is not summably
`L²`-mixing. -/
theorem not_spectralRadiusRealCriterion : ¬ SpectralRadiusRealCriterion := by
  intro h
  refine Cycle3.not_isSummablyL2Mixing (h (ZMod 3) Cycle3.lam Cycle3.policy Cycle3.bind_policy
    Cycle3.isKernelErgodic_policy ?_)
  rw [Cycle3.spectralRadius_real_transferOp₀]
  exact zero_lt_one

/-- **v1 `main.tex:702` read with the one-sided group-action notions, together with v2's
real-radius reading, as a `Prop`** (a hybrid; C-57's applied finding): an ergodic EGF policy of
invertible `λ`-preserving moves with constant positive weights, `λ` a probability, whose generated
group has no almost-invariant vectors (Bekka–Guivarc'h / Bekka–Francini, `EGF.HasSpectralGap`) and
whose kernel has Bourgain–Gamburd's `λ₁` bound (`EGF.HasBGSpectralGap`, the notion of
`main.tex:307`/`:833`, not among `:702`'s citations), with the real spectral radius of the transfer
on `L²₀` below `1`, is summably `L²`-mixing. False: `not_spectralGapSufficientPrinted` (the
three-point cycle). Extra hypotheses only strengthen the refutation. v2 (l.805 at 41372c8) restricts
`:702` to the two-sided form; against v2 this is C-79 (the real-radius reading), not a new
finding. -/
def SpectralGapSufficientPrinted : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (lam : Measure X) [IsProbabilityMeasure lam] (p : ℕ)
    (Φ : Fin p → X ≃ᵐ X) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (α : Fin p → ℝ)
    (hα0 : ∀ i, 0 < α i) (hα1 : ∑ i, α i = 1),
    IsKernelErgodic (egfKernelConst α hΦ) lam → HasSpectralGap lam (movesGroup Φ) →
    HasBGSpectralGap (egfKernelConst α hΦ) lam →
    (haveI := isMarkovKernel_egfKernelConst hΦ (fun i => (hα0 i).le) hα1;
      spectralRadius ℝ (transferOp₀ (egfKernelConst α hΦ) lam
        (bind_egfKernelConst hΦ (fun i => (hα0 i).le) hα1)) < 1) →
    IsSummablyL2Mixing (egfKernelConst α hΦ) lam

/-- **The one-sided readings of v1 `:702` refuted** (with v2's real-radius reading): the
three-point cycle has Bekka–Guivarc'h's and Bourgain–Gamburd's one-sided gaps and real spectral
radius `0`, and is not summably `L²`-mixing. -/
theorem not_spectralGapSufficientPrinted : ¬ SpectralGapSufficientPrinted := by
  intro h
  refine Cycle3.not_isSummablyL2Mixing (h (ZMod 3) Cycle3.lam 1 (fun _ => Cycle3.shift)
    (fun _ => Cycle3.measurePreserving_shift) (fun _ => 1) (fun _ => one_pos) Cycle3.weight_sum
    Cycle3.isKernelErgodic_policy Cycle3.hasSpectralGap_movesGroup Cycle3.hasBGSpectralGap_policy
    ?_)
  exact (le_of_eq Cycle3.spectralRadius_real_transferOp₀).trans_lt zero_lt_one


end

end EGF
