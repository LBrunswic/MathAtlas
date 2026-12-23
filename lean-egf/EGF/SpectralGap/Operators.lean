import EGF.MixingCriteria
import EGF.SphereFamilies
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Spectral gaps, the notions: `L²₀`, the Koopman and Markov operators of a family, five gap notions on an operator, and how they relate

`def:summably_mixing` — `main.tex:262` (the remark `main.tex:273–274` is part of its block). Not
marked here: the label is marked in `EGF/Defs.lean` (`EGF.IsSummablyL2Mixing`). This file states
the operator-level notions of the spectral-gap programme (DEC-298 (3), DEC-299; target
`T-egf-sg-operators`, SYNTHESIS "For the Lean plan" A1–A3, B1–B3, B6) and proves how they relate.
It proves no printed statement of the paper. It anchors at operator level corrections C-30, C-57
and C-79 on the sense of "spectral gap" and "spectral radius" in the remark.

> A Markov kernel $\pi$ on $(\Statespace,\lambda)$ is summably $L^2$-mixing if $\pi$ admits an
> invariant measure $\widehat \lambda$ equivalent to $\lambda$ and such that the $L^2$-mixing
> coefficients given by, […] with $H = \{\varphi \in L^2(\lambda)~|~\|\varphi\|_2 = 1 \text{ and }
> \int_{s\in \Statespace} \varphi(s)=0\}$ are summable: $\sum_{n\geq 0} \gamma_n < +\infty$.
> (`main.tex:262–268`)

> This property is in particular satisfied if the policy $\pi$ induces a Koopman operator
> $\phi \mapsto \frac{d (\phi\lambda)\pi}{d\lambda}$ on $L^2(\Statespace)$, which has a so-called
> {\it spectral gap} \cite{conze2013ergodicity}. Informally the spectrum of the Koopman operator
> is bounded away from 1 on the subspace $\{\phi~|~\int \phi d\lambda =0\}$.
> In this case, the convergence of iterates by $\pi$ is exponential. (`main.tex:273–274`)

> \ForwardPolicyStar(s) = \sum_{i=1}^p\forwardalpha^i(s) \delta_{\Phi_i(s)} (`main.tex:219`)

## What is proved (no `sorry`)

| | |
|---|---|
| `L2Zero`, `mem_L2Zero_iff`, `L2Zero_orthogonal` | `L²₀(μ; 𝕜)` (`𝕜 = ℝ` or `ℂ`), the orthogonal of the constants, is the mean-zero subspace; a Hilbert space |
| `koopman`, `koopman_comp`, `koopman_pow`, `koopman₀` | `U_Φ f = f ∘ Φ`, an isometry, `U_Φ U_Ψ = U_{Ψ∘Φ}`; it preserves `L²₀` |
| `adjoint_koopman`, `koopman_mem_unitary` | B2: for an invertible `Φ`, `U_Φ* = U_{Φ⁻¹}`; `U_Φ` is unitary |
| `markovOp`, `markovOp₀`, `coeFn_markovOp`, `markovOp_const_of_sum_eq_one`, `norm_markovOp_le_one`, `isSelfAdjoint_markovOp₀` | B1–B2: `Pf = ∑ αᵢ f ∘ Φᵢ` preserves `L²₀`; for `αᵢ ≥ 0`, `∑ αᵢ = 1` it fixes the constants and contracts; self-adjoint for a symmetric family |
| `OneSidedGap`, `NormGap`, `PowContraction`, `SpectralRadiusLt`, `IsKazhdanPair`, `gelfandRadius` | N1, N2, N3, the Gelfand radius `< r`, N5 |
| `NormGap.oneSidedGap`, `PowContraction.norm_pow_le`, `spectralRadiusLt_one_iff`, `spectralRadiusLt_one_iff_exists_norm_pow_le` | N2 ⇒ N1, N2 ⇒ N3; Gelfand radius `< 1` ⇔ some power contracts ⇔ `‖Tⁿ‖ ≤ Cρⁿ`, `ρ < 1` (B6) |
| `re_inner_avgOp_eq`, `hasOneSidedGap_avgOp_iff`, `IsKazhdanPair.of_words` | B3, isometries `Uᵢ`, `∑ αᵢ = 1`: `Re⟨Px, x⟩ = ‖x‖² − ½∑αᵢ‖Uᵢx − x‖²`, so N1 ⇔ N5 when every `αᵢ > 0`; word-length transfer `κ/L` |
| `spectralRadius_le_gelfandRadius`, `spectralRadius_complex_eq_gelfandRadius`, `spectralRadiusLt_iff_spectralRadius_lt_of_isSelfAdjoint`, `spectralRadiusLt_iff_of_isSelfAdjoint` | `E` complete: over any (nontrivially normed) field the spectral radius is at most the Gelfand radius; equal over `ℂ`, and for self-adjoint `T` over `ℝ` as over `ℂ` (where both are `‖T‖`) |
| `spectralRadius_real_rotThird`, `gelfandRadius_rotThird`, `not_realSpectralRadiusCriterion` | C-79: real spectral radius `0`, Gelfand radius `1` |
| `oneSidedGap_neg_one`, `not_oneSidedGapCriterion` | C-30 at operator level: a one-sided gap does not give a Gelfand radius `< 1` |
| `oneSidedGap_adjoint_iff`, `normGap_adjoint_iff`, `powContraction_adjoint_iff`, `spectralRadiusLt_adjoint_iff` | N1, N2, N3 and the Gelfand radius are the same for `T` and `T*` (the transfer operator of `:273` is the adjoint of `P`) |

## Hypothesis checklist

| paper (`main.tex:273–274`, `:219`) | here |
|---|---|
| `π` "induces a Koopman operator `φ ↦ d((φλ)π)/dλ` on `L²`" | `markovOp`: `Pf(x) = ∑ αᵢ f(Φᵢ x) = ∫ f dπ(x)`, the Markov operator of `π(x) = ∑ αᵢ δ_{Φᵢ x}`; ⚠ restricted: constant weights (as `:818`, `:833`), `μ`-preserving `Φᵢ`; the paper's operator is its `L²`-adjoint (bridge: `T-egf-sg-bridges`), and N1, N2, N3 and the Gelfand radius are adjoint-invariant (`spectralRadiusLt_adjoint_iff`, …) |
| "`L²(S)`", "`{φ ∣ ∫ φ dλ = 0}`" | ✓ `Lp 𝕜 2 μ`, `L2Zero 𝕜 μ`; `μ` finite (constants in `L²`), not a probability |
| "a so-called spectral gap", "the spectrum … bounded away from 1" | the paper does not fix the notion: five are stated, each with its side; N1/N5 is the gloss (one-sided), N3 ⇔ `SpectralRadiusLt T 1` the criterion of C-30/C-79 |
| "the spectrum" | Gelfand's radius `inf ‖Tᵐ‖^{1/m}`; = the spectral radius over `ℂ`; over `ℝ` the real spectrum can be empty (C-79) |
| "the convergence of iterates … is exponential" | ✓ at operator level: Gelfand radius `< 1` ⇔ `‖Tⁿ‖ ≤ Cρⁿ`, `ρ < 1` |

## SCOPE (disclosed)

No `sorry`. `def:summably_mixing` is not marked here. N1 (inner product space), N2, N3 and the
radius (normed space) live on an operator `T`, applied to `markovOp₀` on `L²₀`; N5 lives on a family
`Uᵢ`, applied to the moves' `koopman₀`. Sides: N1 (`OneSidedGap`) and N5 (`IsKazhdanPair`) are **one-sided** (they bound
`Re⟨Tx, x⟩` above); N2 and N3 are two-sided norm bounds; `SpectralRadiusLt` is Gelfand's radius,
which over `ℂ` is the spectral radius of the spectrum and over `ℝ` the spectral radius of the
complexified operator (proved for `markovOp₀`: `EGF.spectralRadius_complex_markovOp₀_eq_gelfandRadius`,
Bridges; not formalized in general, Mathlib having no complexification). Over `ℝ` it can exceed the real spectral radius (`rotThird`). The bridges to the raw-function notions
(`EGF.HasBGSpectralGap`, `EGF.HasSpectralGap`, `EGF.mixingCoeff`, `EGF.transfer`) are
`T-egf-sg-bridges`, not here. Weights are constant (the EGF kernel with `αⁱ(s)` depending on `s`
is not a Koopman average). The index set is any `Fintype ι` (the paper's `Fin p` is one). A
symmetric family is given by a permutation `σ` of the indices with `Φ_{σ i} = Φᵢ⁻¹` and
`α_{σ i} = αᵢ` (an involution is one, `isSelfAdjoint_markovOp₀_of_involutive`). This is stronger
than `main.tex:832`'s `∀ i ∃ j, Φᵢ⁻¹ = Φⱼ` when the list has repetitions (see the report's
questions). Words in `IsKazhdanPair.of_words` use the `Uᵢ` only; add the inverses to the family to
allow them. Nothing ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-sg-operators` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate

noncomputable section

/-! ## `L²₀` -/

section L2Zero

variable {X : Type*} [MeasurableSpace X]
variable (𝕜 : Type*) [RCLike 𝕜]

/-- **`L²₀(μ)`**, the orthogonal complement of the constants in `L²(μ; 𝕜)`: the mean-zero
functions (`mem_L2Zero_iff`), the subspace `{φ | ∫ φ dλ = 0}` of `main.tex:273` and of the set `H`
of `def:summably_mixing` (`main.tex:267`, with the measure `λ`, as `EGF.unitMeanZero` reads it).
A closed subspace, hence a Hilbert space (`instCompleteSpaceL2Zero`). `𝕜 = ℝ` for the paper's
densities, `𝕜 = ℂ` for Fourier analysis and Gelfand's formula. `μ` finite, so that the constants
are in `L²`. -/
def L2Zero (μ : Measure X) [IsFiniteMeasure μ] : Submodule 𝕜 (Lp 𝕜 2 μ) :=
  (𝕜 ∙ Lp.const 2 μ (1 : 𝕜))ᗮ

variable {𝕜} {μ : Measure X} [IsFiniteMeasure μ]

/-- `⟪1, f⟫ = ∫ f dμ` in `L²(μ; 𝕜)`. -/
theorem inner_const_one_left (f : Lp 𝕜 2 μ) :
    ⟪Lp.const 2 μ (1 : 𝕜), f⟫_𝕜 = ∫ x, f x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 μ (1 : 𝕜)] with x hx
  rw [hx]
  simp

/-- **`L²₀` is the mean-zero subspace**: `f ∈ L²₀ ↔ ∫ f dμ = 0`. -/
theorem mem_L2Zero_iff {f : Lp 𝕜 2 μ} : f ∈ L2Zero 𝕜 μ ↔ ∫ x, f x ∂μ = 0 := by
  rw [L2Zero, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_const_one_left]

/-- The orthogonal complement of `L²₀` is the line of constants. -/
theorem L2Zero_orthogonal : (L2Zero 𝕜 μ)ᗮ = 𝕜 ∙ Lp.const 2 μ (1 : 𝕜) := by
  rw [L2Zero, Submodule.orthogonal_orthogonal]

/-- `L²₀` is complete: a Hilbert space, so it carries adjoints and Mathlib's spectral theory. -/
instance instCompleteSpaceL2Zero : CompleteSpace (L2Zero 𝕜 μ) := by
  unfold L2Zero; infer_instance

end L2Zero

/-! ## The Koopman operator -/

section Koopman
variable {X : Type*} [MeasurableSpace X]
variable (𝕜 : Type*) [RCLike 𝕜]
variable {μ : Measure X}

/-- **The Koopman operator** `U_Φ f = f ∘ Φ` of a `μ`-preserving map on `L²(μ; 𝕜)`: Mathlib's
linear isometry `Lp.compMeasurePreservingₗᵢ`, as a continuous linear map. The convention is
`U_Φ U_Ψ = U_{Ψ ∘ Φ}` (`koopman_comp`), the order of the paper's right action
`x Φ_{i₁} ⋯ Φ_{iₜ}` (`main.tex:221`); every word family is composed in this order. The paper's
"Koopman operator" `φ ↦ d((φλ)π)/dλ` (`main.tex:273`) is the transfer operator, the
`L²(λ)`-adjoint of the Markov operator `markovOp` built from these (C-79, bridge:
`T-egf-sg-bridges`). -/
def koopman {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  (Lp.compMeasurePreservingₗᵢ 𝕜 Φ hΦ).toContinuousLinearMap

variable {𝕜}

/-- `U_Φ f = f ∘ Φ` almost everywhere. -/
theorem coeFn_koopman {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) (f : Lp 𝕜 2 μ) :
    koopman 𝕜 hΦ f =ᵐ[μ] f ∘ Φ :=
  Lp.coeFn_compMeasurePreserving f hΦ

/-- `U_Φ` is an isometry. -/
theorem norm_koopman_apply {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) (f : Lp 𝕜 2 μ) :
    ‖koopman 𝕜 hΦ f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f hΦ

/-- `‖U_Φ‖ ≤ 1`. -/
theorem norm_koopman_le {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) :
    ‖koopman 𝕜 hΦ‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

/-- **The composition convention**: `U_{Ψ ∘ Φ} = U_Φ U_Ψ`. -/
theorem koopman_comp {Φ Ψ : X → X} (hΦ : MeasurePreserving Φ μ μ) (hΨ : MeasurePreserving Ψ μ μ) :
    koopman 𝕜 (hΨ.comp hΦ) = koopman 𝕜 hΦ ∘L koopman 𝕜 hΨ := by
  ext1 f
  exact Lp.compMeasurePreserving_comp_apply f hΨ hΦ

/-- The Koopman operator of a map equal to the identity is `1`. -/
theorem koopman_eq_one {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) (h : ∀ x, Φ x = x) :
    koopman 𝕜 hΦ = 1 := by
  ext1 f
  refine Lp.ext ((coeFn_koopman hΦ f).trans (Eventually.of_forall fun x => ?_))
  simp [h]

/-- The Koopman operator depends on the map only (proof irrelevance), pointwise. -/
theorem koopman_congr {Φ Ψ : X → X} (hΦ : MeasurePreserving Φ μ μ) (hΨ : MeasurePreserving Ψ μ μ)
    (h : ∀ x, Φ x = Ψ x) : koopman 𝕜 hΦ = koopman 𝕜 hΨ := by
  obtain rfl : Φ = Ψ := funext h
  rfl

/-- `U_Φⁿ = U_{Φⁿ}`. -/
theorem koopman_pow {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) (n : ℕ) :
    koopman 𝕜 hΦ ^ n = koopman 𝕜 (hΦ.iterate n) := by
  induction n with
  | zero => exact (koopman_eq_one _ fun _ => rfl).symm
  | succ n ih =>
    rw [pow_succ', ih, ContinuousLinearMap.mul_def, ← koopman_comp]
    exact koopman_congr _ _ fun x => (Function.iterate_succ_apply Φ n x).symm

/-- `U_Φ` preserves the mean: `∫ f ∘ Φ dμ = ∫ f dμ` (`Φ` is not assumed injective). -/
theorem integral_koopman {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) (f : Lp 𝕜 2 μ) :
    ∫ x, koopman 𝕜 hΦ f x ∂μ = ∫ x, f x ∂μ := by
  rw [integral_congr_ae (coeFn_koopman hΦ f)]
  have hf : AEStronglyMeasurable (⇑f) (Measure.map Φ μ) := by
    rw [hΦ.map_eq]; exact Lp.aestronglyMeasurable f
  change ∫ x, f (Φ x) ∂μ = _
  rw [← integral_map hΦ.aemeasurable hf, hΦ.map_eq]

/-- `U_Φ` fixes the constants. -/
theorem koopman_const [IsFiniteMeasure μ] {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) (c : 𝕜) :
    koopman 𝕜 hΦ (Lp.const 2 μ c) = Lp.const 2 μ c := by
  refine Lp.ext ((coeFn_koopman hΦ _).trans ?_)
  have h := hΦ.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 μ c)
  exact h.trans (Lp.coeFn_const 2 μ c).symm

/-- `U_Φ` maps `L²₀` into itself. -/
theorem koopman_mapsTo_L2Zero [IsFiniteMeasure μ] {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ)
    {f : Lp 𝕜 2 μ} (hf : f ∈ L2Zero 𝕜 μ) : koopman 𝕜 hΦ f ∈ L2Zero 𝕜 μ := by
  rw [mem_L2Zero_iff] at hf ⊢
  rw [integral_koopman, hf]

variable (𝕜) in
/-- **The Koopman operator on `L²₀`**, the restriction of `koopman`. -/
def koopman₀ [IsFiniteMeasure μ] {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) :
    L2Zero 𝕜 μ →L[𝕜] L2Zero 𝕜 μ :=
  ((koopman 𝕜 hΦ).comp (L2Zero 𝕜 μ).subtypeL).codRestrict (L2Zero 𝕜 μ)
    fun f => koopman_mapsTo_L2Zero hΦ f.2

/-- `koopman₀` is `koopman` on `L²₀`. -/
theorem coe_koopman₀_apply [IsFiniteMeasure μ] {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ)
    (f : L2Zero 𝕜 μ) : (koopman₀ 𝕜 hΦ f : Lp 𝕜 2 μ) = koopman 𝕜 hΦ f := rfl

/-- `koopman₀` is an isometry of `L²₀`. -/
theorem norm_koopman₀_apply [IsFiniteMeasure μ] {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ)
    (f : L2Zero 𝕜 μ) : ‖koopman₀ 𝕜 hΦ f‖ = ‖f‖ := by
  rw [Submodule.coe_norm, Submodule.coe_norm, coe_koopman₀_apply, norm_koopman_apply]

/-- `‖U_Φ|L²₀‖ ≤ 1`. -/
theorem norm_koopman₀_le [IsFiniteMeasure μ] {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) :
    ‖koopman₀ 𝕜 hΦ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [norm_koopman₀_apply, one_mul]

/-- **B2: the adjoint of the Koopman operator of an invertible measure-preserving map is the
Koopman operator of its inverse**, `U_e* = U_{e⁻¹}`. From `U_e* U_e = 1` (an isometry,
`LinearIsometry.adjoint_comp_self`) and `U_e U_{e⁻¹} = U_{e⁻¹ ∘ e} = 1`. -/
theorem adjoint_koopman (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) :
    ContinuousLinearMap.adjoint (koopman 𝕜 he) = koopman 𝕜 (MeasurePreserving.symm e he) := by
  have h1 : koopman 𝕜 he ∘L koopman 𝕜 (MeasurePreserving.symm e he) = 1 := by
    rw [← koopman_comp]; exact koopman_eq_one _ fun x => e.symm_apply_apply x
  have h2 : ContinuousLinearMap.adjoint (koopman 𝕜 he) ∘L koopman 𝕜 he = 1 :=
    LinearIsometry.adjoint_comp_self _
  calc ContinuousLinearMap.adjoint (koopman 𝕜 he)
      = ContinuousLinearMap.adjoint (koopman 𝕜 he) ∘L
          (koopman 𝕜 he ∘L koopman 𝕜 (MeasurePreserving.symm e he)) := by
        rw [h1]; rfl
    _ = koopman 𝕜 (MeasurePreserving.symm e he) := by
        rw [← ContinuousLinearMap.comp_assoc, h2]; rfl

/-- **The Koopman operator of an invertible measure-preserving map is unitary.** -/
theorem koopman_mem_unitary (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) :
    koopman 𝕜 he ∈ unitary (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_koopman,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← koopman_comp, ← koopman_comp]
  exact ⟨koopman_eq_one _ fun x => e.apply_symm_apply x,
    koopman_eq_one _ fun x => e.symm_apply_apply x⟩

/-- B2 on `L²₀`: `(U_e|L²₀)* = U_{e⁻¹}|L²₀`. -/
theorem adjoint_koopman₀ [IsFiniteMeasure μ] (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) :
    ContinuousLinearMap.adjoint (koopman₀ 𝕜 he) = koopman₀ 𝕜 (MeasurePreserving.symm e he) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_koopman₀_apply, coe_koopman₀_apply,
    ← adjoint_koopman, ContinuousLinearMap.adjoint_inner_left]

end Koopman

/-! ## Weighted averages of operators; the Markov operator of a family -/

section Average

variable (𝕜 : Type*) [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **The weighted average** `∑ᵢ αᵢ Uᵢ` of finitely many operators, with real weights. The Markov
operator of a family is the average of its Koopman operators (`markovOp`); the Rayleigh–Kazhdan
identity (`re_inner_avgOp_eq`) holds at this generality. -/
def avgOp {ι : Type*} [Fintype ι] (α : ι → ℝ) (U : ι → E →L[𝕜] E) : E →L[𝕜] E :=
  ∑ i, ((α i : ℝ) : 𝕜) • U i

variable {𝕜}

/-- `(∑ αᵢ Uᵢ) x = ∑ αᵢ Uᵢ x`. -/
theorem avgOp_apply {ι : Type*} [Fintype ι] (α : ι → ℝ) (U : ι → E →L[𝕜] E) (x : E) :
    avgOp 𝕜 α U x = ∑ i, ((α i : ℝ) : 𝕜) • U i x := by
  simp only [avgOp, _root_.sum_apply, _root_.smul_apply]

/-- `‖∑ αᵢ Uᵢ‖ ≤ ∑ |αᵢ|` for contractions `Uᵢ`. -/
theorem norm_avgOp_le {ι : Type*} [Fintype ι] (α : ι → ℝ) (U : ι → E →L[𝕜] E)
    (hU : ∀ i, ‖U i‖ ≤ 1) : ‖avgOp 𝕜 α U‖ ≤ ∑ i, |α i| := by
  calc ‖avgOp 𝕜 α U‖ ≤ ∑ i, ‖((α i : ℝ) : 𝕜) • U i‖ := norm_sum_le _ _
    _ ≤ ∑ i, |α i| := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, RCLike.norm_ofReal]
        exact mul_le_of_le_one_right (abs_nonneg _) (hU i)

/-- An average of contractions with nonnegative weights summing to `1` is a contraction. -/
theorem norm_avgOp_le_one {ι : Type*} [Fintype ι] {α : ι → ℝ} (U : ι → E →L[𝕜] E)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) (hU : ∀ i, ‖U i‖ ≤ 1) : ‖avgOp 𝕜 α U‖ ≤ 1 := by
  refine (norm_avgOp_le α U hU).trans (le_of_eq ?_)
  rw [← hα1]
  exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hα0 i)

end Average

section Markov

variable {X : Type*} [MeasurableSpace X]
variable (𝕜 : Type*) [RCLike 𝕜]
variable {μ : Measure X} {ι : Type*} [Fintype ι]

/-- **The Markov operator of a family of measure-preserving maps with constant weights**,
`P f(x) = ∑ᵢ αᵢ f(Φᵢ x)` (`coeFn_markovOp`), on `L²(μ; 𝕜)`. It is `P f(x) = ∫ f dπ(x)` for the
EGF kernel `π(s) = ∑ αⁱ δ_{Φᵢ(s)}` of `equ:forward_policy` (`main.tex:219`) with constant weights,
the case `αⁱ = 1/p` of `main.tex:818` and `:833`. With `αᵢ ≥ 0`, `∑ αᵢ = 1` it fixes the
constants and is a contraction (B1: `markovOp_const_of_sum_eq_one`, `norm_markovOp_le_one`). -/
def markovOp (α : ι → ℝ) {Φ : ι → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) :
    Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  avgOp 𝕜 α fun i => koopman 𝕜 (hΦ i)

/-- **The Markov operator on `L²₀`** (`Π₀ = P|L²₀` of `conze2013ergodicity`), the average of the
`koopman₀`; it agrees with `markovOp` there (`coe_markovOp₀_apply`). Every gap notion of the
spectral-gap programme is applied to this operator. -/
def markovOp₀ [IsFiniteMeasure μ] (α : ι → ℝ) {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) : L2Zero 𝕜 μ →L[𝕜] L2Zero 𝕜 μ :=
  avgOp 𝕜 α fun i => koopman₀ 𝕜 (hΦ i)

variable {𝕜}

/-- **The formula of the Markov operator**: `P f(x) = ∑ᵢ αᵢ f(Φᵢ x)` almost everywhere. -/
theorem coeFn_markovOp (α : ι → ℝ) {Φ : ι → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (f : Lp 𝕜 2 μ) : markovOp 𝕜 α hΦ f =ᵐ[μ] fun x => ∑ i, ((α i : ℝ) : 𝕜) * f (Φ i x) := by
  rw [markovOp, avgOp_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h : ∀ i, ((((α i : ℝ) : 𝕜) • koopman 𝕜 (hΦ i) f : Lp 𝕜 2 μ) : X → 𝕜) =ᵐ[μ]
      fun x => ((α i : ℝ) : 𝕜) * f (Φ i x) := fun i =>
    (Lp.coeFn_smul _ _).trans ((coeFn_koopman (hΦ i) f).mono fun x hx => by simp [hx])
  filter_upwards [ae_all_iff.2 h] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

/-- `markovOp₀` is `markovOp` on `L²₀`. -/
theorem coe_markovOp₀_apply [IsFiniteMeasure μ] (α : ι → ℝ) {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (f : L2Zero 𝕜 μ) :
    (markovOp₀ 𝕜 α hΦ f : Lp 𝕜 2 μ) = markovOp 𝕜 α hΦ f := by
  simp [markovOp₀, markovOp, avgOp_apply, coe_koopman₀_apply]

/-- B1: the Markov operator maps `L²₀` into itself. -/
theorem markovOp_mapsTo_L2Zero [IsFiniteMeasure μ] (α : ι → ℝ) {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) {f : Lp 𝕜 2 μ} (hf : f ∈ L2Zero 𝕜 μ) :
    markovOp 𝕜 α hΦ f ∈ L2Zero 𝕜 μ := by
  have h := (markovOp₀ 𝕜 α hΦ ⟨f, hf⟩).2
  rwa [coe_markovOp₀_apply] at h

/-- The Markov operator multiplies a constant by `∑ αᵢ`. -/
theorem markovOp_const [IsFiniteMeasure μ] (α : ι → ℝ) {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (c : 𝕜) :
    markovOp 𝕜 α hΦ (Lp.const 2 μ c) = ((∑ i, α i : ℝ) : 𝕜) • Lp.const 2 μ c := by
  rw [markovOp, avgOp_apply]
  simp_rw [koopman_const]
  rw [← Finset.sum_smul, RCLike.ofReal_sum]

/-- B1: with `∑ αᵢ = 1` the Markov operator fixes the constants. -/
theorem markovOp_const_of_sum_eq_one [IsFiniteMeasure μ] {α : ι → ℝ} {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hα1 : ∑ i, α i = 1) (c : 𝕜) :
    markovOp 𝕜 α hΦ (Lp.const 2 μ c) = Lp.const 2 μ c := by
  rw [markovOp_const, hα1, RCLike.ofReal_one, one_smul]

/-- B1: with `αᵢ ≥ 0`, `∑ αᵢ = 1`, `‖P‖ ≤ 1` on `L²`. -/
theorem norm_markovOp_le_one {α : ι → ℝ} {Φ : ι → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) : ‖markovOp 𝕜 α hΦ‖ ≤ 1 :=
  norm_avgOp_le_one _ hα0 hα1 fun i => norm_koopman_le (hΦ i)

/-- B1: with `αᵢ ≥ 0`, `∑ αᵢ = 1`, `‖P₀‖ ≤ 1` on `L²₀`. -/
theorem norm_markovOp₀_le_one [IsFiniteMeasure μ] {α : ι → ℝ} {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    ‖markovOp₀ 𝕜 α hΦ‖ ≤ 1 :=
  norm_avgOp_le_one _ hα0 hα1 fun i => norm_koopman₀_le (hΦ i)

/-- **B2: the Markov operator of a symmetric family is self-adjoint** on `L²`: the moves are
invertible measure-preserving maps `eᵢ`, and a permutation `σ` of the indices pairs each move with
its inverse, `e_{σ i} = eᵢ⁻¹`, with equal weights, `α_{σ i} = αᵢ`. Then
`P* = ∑ αᵢ U_{eᵢ⁻¹} = ∑ α_{σ i} U_{e_{σ i}} = P`. The weights may have any sign. -/
theorem isSelfAdjoint_markovOp (α : ι → ℝ) (e : ι → X ≃ᵐ X) (he : ∀ i, MeasurePreserving (e i) μ μ)
    (σ : Equiv.Perm ι) (hσe : ∀ i x, e (σ i) x = (e i).symm x) (hσα : ∀ i, α (σ i) = α i) :
    IsSelfAdjoint (markovOp 𝕜 α he) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', markovOp, avgOp, map_sum]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, RCLike.conj_ofReal, adjoint_koopman, hσα]
  congr 1
  exact (koopman_congr _ _ (hσe i)).symm

/-- B2 on `L²₀`: for a symmetric family `P₀` is self-adjoint. -/
theorem isSelfAdjoint_markovOp₀ [IsFiniteMeasure μ] (α : ι → ℝ) (e : ι → X ≃ᵐ X)
    (he : ∀ i, MeasurePreserving (e i) μ μ)
    (σ : Equiv.Perm ι) (hσe : ∀ i x, e (σ i) x = (e i).symm x) (hσα : ∀ i, α (σ i) = α i) :
    IsSelfAdjoint (markovOp₀ 𝕜 α he) := by
  have hP := (isSelfAdjoint_markovOp (𝕜 := 𝕜) α e he σ hσe hσα).isSymmetric
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [ContinuousLinearMap.coe_coe]
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_markovOp₀_apply, coe_markovOp₀_apply]
  exact hP f g

/-- `isSelfAdjoint_markovOp₀` with the symmetry given by an involution `σ` of the indices, as in
`papers/egf/programme/roadmap.toml` (a permutation suffices). -/
theorem isSelfAdjoint_markovOp₀_of_involutive [IsFiniteMeasure μ] (α : ι → ℝ) (e : ι → X ≃ᵐ X)
    (he : ∀ i, MeasurePreserving (e i) μ μ) {σ : ι → ι} (hσ : Function.Involutive σ)
    (hσe : ∀ i x, e (σ i) x = (e i).symm x) (hσα : ∀ i, α (σ i) = α i) :
    IsSelfAdjoint (markovOp₀ 𝕜 α he) :=
  isSelfAdjoint_markovOp₀ α e he hσ.toPerm hσe hσα

end Markov

/-! ## The gap notions on an operator -/

section Notions

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **N1, the one-sided (quadratic-form) gap with constant `c`**: `Re⟨Tx, x⟩ ≤ c‖x‖²` for
every `x`. One-sided: it bounds the numerical range from above only (`−1` satisfies it with
`c = −1`, `oneSidedGap_neg_one`). For `T = P₀` and `c < 1` this is Bourgain–Gamburd's
`λ₁(z) < 2k` (`bourgain2012spectral` §0, `EGF.HasBGSpectralGap`), `wang2013criteria`'s Poincaré
form, and the gloss of `main.tex:273` ("the spectrum … bounded away from 1"). It is not a bound on
the spectral radius (C-30, `not_oneSidedGapCriterion`). -/
def OneSidedGap (T : E →L[𝕜] E) (c : ℝ) : Prop :=
  ∀ x, RCLike.re ⟪T x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2

/-- **N5, a Kazhdan pair with constant `κ`**: every `x` is moved by some `Uᵢ` by at least
`κ‖x‖`. On `L²₀` with the Koopman operators of the moves this is "no almost-invariant vectors" in
the quantitative form of `bekka2016spectral` Definition 3.1 and `pikhurko2026zero`
Definition 2.1 (`EGF.HasSpectralGap` of `EGF/TorusFamilies.lean` is the qualitative form for a
group). One-sided, like N1: for the average they are equivalent (`hasOneSidedGap_avgOp_iff`). -/
def IsKazhdanPair {ι : Type*} (U : ι → E →L[𝕜] E) (κ : ℝ) : Prop :=
  ∀ x, ∃ i, κ * ‖x‖ ≤ ‖U i x - x‖

/-- **A one-sided gap** (N1 with some `c < 1`). -/
def HasOneSidedGap (T : E →L[𝕜] E) : Prop := ∃ c < 1, OneSidedGap T c

/-- **A Kazhdan pair** (N5 with some `κ > 0`). -/
def HasKazhdanPair {ι : Type*} (U : ι → E →L[𝕜] E) : Prop := ∃ κ > 0, IsKazhdanPair U κ

end Notions

/-- In any ring, `a² + a + 1 = 0` gives `a³ = 1`. -/
theorem pow_three_eq_one_of_sq_add_self_add_one {A : Type*} [Ring A] {a : A}
    (h : a ^ 2 + a + 1 = 0) : a ^ 3 = 1 := by
  calc a ^ 3 = (a ^ 2 + a + 1) * (a - 1) + 1 := by noncomm_ring
    _ = 1 := by rw [h, zero_mul, zero_add]

section NormNotions

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **N2, the norm gap with constant `c`**: `‖T‖ ≤ c`. Two-sided: it bounds `|⟨Tx, x⟩|`
(`NormGap.oneSidedGap`) and every power. For a reversible chain on `L²₀` it is
`roberts1997geometric` Theorem 2(ii) (a one-step norm bound); `bekka2015spectral` §1 states it
equivalent to a gap for aperiodic `μ`. For the two moves `{S, T}` of `𝕋²`, positive weights,
`‖P₀‖ = 1` and the Gelfand radius is `< 1` (SYNTHESIS Q1): the mixing criterion does not need N2 (C-79). -/
def NormGap (T : E →L[𝕜] E) (c : ℝ) : Prop := ‖T‖ ≤ c

/-- **N3 in certifiable form, with power `m` and constant `c`**: `‖Tᵐ‖ ≤ c`. Two-sided. With
`0 < m` and `c < 1` it is C-30's corrected criterion (`EGF.isSummablyL2Mixing_of_pow_contraction`
asks `‖Tᴺ‖ < 1` on mean-zero functions), equivalent to a Gelfand radius `< 1`
(`spectralRadiusLt_one_iff`), Conze–Guivarc'h's (SG). -/
def PowContraction (T : E →L[𝕜] E) (m : ℕ) (c : ℝ) : Prop := ‖T ^ m‖ ≤ c

/-- **The Gelfand radius of `T` is below `r`**: `0 < r` and `‖Tᵐ‖ < rᵐ` for some `m ≥ 1`, that is
`gelfandRadius T = inf_{m ≥ 1} ‖Tᵐ‖^{1/m} < r` (`spectralRadiusLt_iff_gelfandRadius_lt`). This is
the spectral radius of `conze2013ergodicity` Definition 0.1 (`r(Π₀) = lim ‖Π₀ⁿ‖^{1/n}`) and of
`roberts1997geometric`, Remark 1 to Proposition 1 (`r(T) = inf ‖Tⁿ‖^{1/n}`, no self-adjointness):
the notion of C-79. For `E` complete: **over `ℂ`** it is the spectral radius of the spectrum
(`spectralRadiusLt_iff_complex`, Gelfand's formula). **Over `ℝ`** it is not the spectral radius of
the real spectrum, which is only a lower bound (`spectralRadius_le_gelfandRadius`) and can be `0`
when this radius is `1` (`spectralRadius_real_rotThird`, `gelfandRadius_rotThird`); for a
self-adjoint `T` the two agree (`spectralRadiusLt_iff_spectralRadius_lt_of_isSelfAdjoint`). The
conjunct `0 < r` makes the notion false for `r ≤ 0`, as `gelfandRadius T < r` is (`rᵐ` alone
would accept a negative `r` at even `m`). -/
def SpectralRadiusLt (T : E →L[𝕜] E) (r : ℝ) : Prop := 0 < r ∧ ∃ m, 0 < m ∧ ‖T ^ m‖ < r ^ m

/-- **A norm gap** (N2 with some `c < 1`): `‖T‖ < 1`. -/
def HasNormGap (T : E →L[𝕜] E) : Prop := ∃ c < 1, NormGap T c

/-- **Some power is a strict contraction** (N3 with some `m > 0`, `c < 1`): equivalently a
Gelfand radius `< 1` (`hasPowContraction_iff_spectralRadiusLt_one`). -/
def HasPowContraction (T : E →L[𝕜] E) : Prop := ∃ m c, 0 < m ∧ c < 1 ∧ PowContraction T m c

/-- N2 ⇒ N3 with `m = 1`. -/
theorem NormGap.powContraction_one {T : E →L[𝕜] E} {c : ℝ} (h : NormGap T c) :
    PowContraction T 1 c := by
  rw [PowContraction, pow_one]; exact h

/-- `‖Tⁿ‖ ≤ ‖T‖ⁿ` for every `n`, `n = 0` included (`‖1‖ ≤ 1` for operators). -/
theorem norm_opPow_le (T : E →L[𝕜] E) (n : ℕ) : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' T hn

/-- **N3 gives geometric decay of the powers** of a contraction: `‖Tⁿ‖ ≤ c^⌊n/m⌋` (B6). -/
theorem PowContraction.norm_pow_le {T : E →L[𝕜] E} {m : ℕ} {c : ℝ} (h : PowContraction T m c)
    (hT : ‖T‖ ≤ 1) (n : ℕ) : ‖T ^ n‖ ≤ c ^ (n / m) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans h
  have hle : ∀ k, ‖T ^ k‖ ≤ 1 := fun k =>
    (norm_opPow_le T k).trans (pow_le_one₀ (norm_nonneg _) hT)
  calc ‖T ^ n‖ = ‖(T ^ m) ^ (n / m) * T ^ (n % m)‖ := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≤ ‖(T ^ m) ^ (n / m)‖ * ‖T ^ (n % m)‖ := norm_mul_le _ _
    _ ≤ ‖T ^ m‖ ^ (n / m) * 1 := by
        gcongr
        · exact norm_opPow_le _ _
        · exact hle _
    _ ≤ c ^ (n / m) := by
        rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) h _

/-- **Gelfand radius `< 1` iff some power is a strict contraction** (`roberts1997geometric`
Remark 1 to Proposition 1; `conze2013ergodicity` (SG)). -/
theorem spectralRadiusLt_one_iff {T : E →L[𝕜] E} :
    SpectralRadiusLt T 1 ↔ ∃ m c, 0 < m ∧ c < 1 ∧ PowContraction T m c := by
  constructor
  · rintro ⟨-, m, hm, hlt⟩
    exact ⟨m, ‖T ^ m‖, hm, by simpa using hlt, le_rfl⟩
  · rintro ⟨m, c, hm, hc, hpow⟩
    exact ⟨one_pos, m, hm, by rw [one_pow]; exact lt_of_le_of_lt hpow hc⟩

/-- **B6: a Gelfand radius `< 1` gives exponential decay of the powers**, `‖Tⁿ‖ ≤ Cρⁿ` with
`0 < ρ < 1` (no contraction assumed: `C` absorbs the first `m` powers). The operator form of
`main.tex:274` ("the convergence of iterates … is exponential"). -/
theorem SpectralRadiusLt.exists_norm_pow_le {T : E →L[𝕜] E} (h : SpectralRadiusLt T 1) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n, ‖T ^ n‖ ≤ C * ρ ^ n := by
  obtain ⟨m, c, hm, hc1, hmc⟩ := spectralRadiusLt_one_iff.1 h
  set c' : ℝ := max c (1 / 2) with hc'
  have hc'0 : 0 < c' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc'1 : c' < 1 := max_lt hc1 (by norm_num)
  have hcc' : c ≤ c' := le_max_left _ _
  set ρ : ℝ := c' ^ (1 / (m : ℝ)) with hρ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hc'0 _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hc'0.le hc'1 (by positivity)
  have hρm : ρ ^ m = c' := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hc'0.le, one_div_mul_cancel hmR.ne',
      Real.rpow_one]
  set M : ℝ := ∑ k ∈ Finset.range m, ‖T ^ k‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨M / c', ρ, div_nonneg hM0 hc'0.le, hρ0, hρ1, fun n => ?_⟩
  have hr : n % m < m := Nat.mod_lt _ hm
  have hTr : ‖T ^ (n % m)‖ ≤ M :=
    Finset.single_le_sum (f := fun k => ‖T ^ k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 hr)
  have hq : ‖(T ^ m) ^ (n / m)‖ ≤ c' ^ (n / m) :=
    (norm_opPow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hmc.trans hcc') _)
  have hρn : c' ^ (n / m) * c' ≤ ρ ^ n := by
    calc c' ^ (n / m) * c' = ρ ^ (m * (n / m)) * ρ ^ m := by rw [pow_mul, hρm]
      _ ≤ ρ ^ (m * (n / m)) * ρ ^ (n % m) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1.le hr.le) (by positivity)
      _ = ρ ^ n := by rw [← pow_add, Nat.div_add_mod]
  calc ‖T ^ n‖ = ‖(T ^ m) ^ (n / m) * T ^ (n % m)‖ := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≤ ‖(T ^ m) ^ (n / m)‖ * ‖T ^ (n % m)‖ := norm_mul_le _ _
    _ ≤ c' ^ (n / m) * M := by gcongr
    _ = M / c' * (c' ^ (n / m) * c') := by field_simp
    _ ≤ M / c' * ρ ^ n := by gcongr

/-- The converse of B6: exponential decay of the powers gives a Gelfand radius `< 1`. -/
theorem spectralRadiusLt_one_of_norm_pow_le {T : E →L[𝕜] E} {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ n, ‖T ^ n‖ ≤ C * ρ ^ n) : SpectralRadiusLt T 1 := by
  have ht : Tendsto (fun n : ℕ => C * ρ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
  obtain ⟨n, hn1, hn0⟩ :=
    ((ht.eventually (gt_mem_nhds one_pos)).and (eventually_gt_atTop 0)).exists
  exact ⟨one_pos, n, hn0, by rw [one_pow]; exact (h n).trans_lt hn1⟩

/-- N2 ⇒ N3 (two-sided ⇒ two-sided). -/
theorem HasNormGap.hasPowContraction {T : E →L[𝕜] E} (h : HasNormGap T) : HasPowContraction T :=
  let ⟨c, hc, h⟩ := h
  ⟨1, c, one_pos, hc, h.powContraction_one⟩

/-- N3 ⇔ Gelfand radius `< 1`. -/
theorem hasPowContraction_iff_spectralRadiusLt_one {T : E →L[𝕜] E} :
    HasPowContraction T ↔ SpectralRadiusLt T 1 :=
  spectralRadiusLt_one_iff.symm

/-- **Gelfand radius `< 1` ⇔ exponential decay of the powers** (B6 and its converse). -/
theorem spectralRadiusLt_one_iff_exists_norm_pow_le {T : E →L[𝕜] E} :
    SpectralRadiusLt T 1 ↔ ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n, ‖T ^ n‖ ≤ C * ρ ^ n := by
  constructor
  · intro h
    obtain ⟨C, ρ, hC, hρ0, hρ1, hT⟩ := h.exists_norm_pow_le
    exact ⟨C, ρ, hC, hρ0.le, hρ1, hT⟩
  · rintro ⟨C, ρ, -, hρ0, hρ1, hT⟩
    exact spectralRadiusLt_one_of_norm_pow_le hρ0 hρ1 hT

/-- **C-79's warning, the norm side**: if `T² + T + 1 = 0` on a nontrivial space then
`‖T^{3n}‖ = 1` for every `n`, so no power of `T` is a strict contraction. -/
theorem norm_pow_three_mul_eq_one [Nontrivial E] {T : E →L[𝕜] E} (h : T ^ 2 + T + 1 = 0)
    (n : ℕ) : ‖T ^ (3 * n)‖ = 1 := by
  rw [pow_mul, pow_three_eq_one_of_sq_add_self_add_one h, one_pow, norm_one]

/-- **The Gelfand radius** `inf_{k ≥ 0} ‖T^{k+1}‖^{1/(k+1)}`, in `ℝ≥0∞`. Over `ℂ` and `E`
complete it equals `spectralRadius ℂ T` (`spectralRadius_complex_eq_gelfandRadius`: the infimum is
the limit of Gelfand's formula). For `E` complete it bounds `spectralRadius 𝕜 T` from above over any
field (`spectralRadius_le_gelfandRadius`). Over `ℝ` it is the spectral radius of the complexified
operator (proved for `markovOp₀`: `EGF.spectralRadius_complex_markovOp₀_eq_gelfandRadius`). -/
def gelfandRadius (T : E →L[𝕜] E) : ℝ≥0∞ :=
  ⨅ k : ℕ, (‖T ^ (k + 1)‖₊ : ℝ≥0∞) ^ (((k + 1 : ℕ) : ℝ)⁻¹)

/-- `‖Tᵐ‖^{1/m} < r` iff `0 < r` and `‖Tᵐ‖ < rᵐ`, for `m > 0`. -/
theorem nnnorm_pow_rpow_inv_lt_ofReal_iff (T : E →L[𝕜] E) {m : ℕ} (hm : 0 < m) (r : ℝ) :
    (‖T ^ m‖₊ : ℝ≥0∞) ^ ((m : ℝ)⁻¹) < ENNReal.ofReal r ↔ 0 < r ∧ ‖T ^ m‖ < r ^ m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have he : (‖T ^ m‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖T ^ m‖ := (ofReal_norm _).symm
  rw [ENNReal.rpow_inv_lt_iff hmR, ENNReal.rpow_natCast, he]
  constructor
  · intro h
    have hr : 0 < r := by
      by_contra hr
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 hr), zero_pow hm.ne'] at h
      exact ENNReal.not_lt_zero h
    refine ⟨hr, ?_⟩
    rw [← ENNReal.ofReal_pow hr.le] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).1 h
  · rintro ⟨hr, h⟩
    rw [← ENNReal.ofReal_pow hr.le]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).2 h

/-- **`SpectralRadiusLt` is "the Gelfand radius is below `r`"**, for every real `r`. -/
theorem spectralRadiusLt_iff_gelfandRadius_lt (T : E →L[𝕜] E) (r : ℝ) :
    SpectralRadiusLt T r ↔ gelfandRadius T < ENNReal.ofReal r := by
  rw [gelfandRadius, iInf_lt_iff]
  constructor
  · rintro ⟨hr, m, hm, hlt⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact ⟨k, (nnnorm_pow_rpow_inv_lt_ofReal_iff T (Nat.succ_pos k) r).2 ⟨hr, hlt⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨hr, hlt⟩ := (nnnorm_pow_rpow_inv_lt_ofReal_iff T (Nat.succ_pos k) r).1 hk
    exact ⟨hr, k + 1, Nat.succ_pos k, hlt⟩

/-- The Gelfand radius is at most the norm. -/
theorem gelfandRadius_le_nnnorm (T : E →L[𝕜] E) : gelfandRadius T ≤ ‖T‖₊ := by
  refine (iInf_le _ 0).trans ?_
  simp

end NormNotions

section GelfandBound

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **For `E` complete, over any field, the spectral radius is at most the Gelfand radius**
(`spectrum.spectralRadius_le_pow_nnnorm_pow_one_div`, the easy half of Gelfand's formula, which
holds over `ℝ`). -/
theorem spectralRadius_le_gelfandRadius (T : E →L[𝕜] E) : spectralRadius 𝕜 T ≤ gelfandRadius T := by
  refine le_iInf fun k => ?_
  have h1 := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div 𝕜 T k
  have hcast : (1 / ((k : ℝ) + 1)) = (((k + 1 : ℕ) : ℝ))⁻¹ := by push_cast; ring
  rw [hcast] at h1
  have hone : (‖(1 : E →L[𝕜] E)‖₊ : ℝ≥0∞) ^ (((k + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ (by positivity)
    exact_mod_cast (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id 𝕜 E‖ ≤ 1)
  calc spectralRadius 𝕜 T ≤ _ := h1
    _ ≤ (‖T ^ (k + 1)‖₊ : ℝ≥0∞) ^ (((k + 1 : ℕ) : ℝ))⁻¹ * 1 := by gcongr
    _ = _ := mul_one _

/-- A Gelfand radius `< r` bounds the spectral radius over any field, for `E` complete. -/
theorem spectralRadius_lt_of_spectralRadiusLt {T : E →L[𝕜] E} {r : ℝ} (h : SpectralRadiusLt T r) :
    spectralRadius 𝕜 T < ENNReal.ofReal r :=
  (spectralRadius_le_gelfandRadius T).trans_lt ((spectralRadiusLt_iff_gelfandRadius_lt T r).1 h)

end GelfandBound

section Relations

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **N2 ⇒ N1**: a norm bound is a two-sided, hence a one-sided, quadratic-form bound. -/
theorem NormGap.oneSidedGap {T : E →L[𝕜] E} {c : ℝ} (h : NormGap T c) : OneSidedGap T c := by
  intro x
  calc RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖⟪T x, x⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ ‖T‖ * ‖x‖ * ‖x‖ := by gcongr; exact T.le_opNorm x
    _ ≤ c * ‖x‖ ^ 2 := by rw [mul_assoc, ← sq]; gcongr; exact h

/-- A norm gap gives a one-sided gap. -/
theorem HasNormGap.hasOneSidedGap {T : E →L[𝕜] E} (h : HasNormGap T) : HasOneSidedGap T :=
  let ⟨c, hc, h⟩ := h
  ⟨c, hc, h.oneSidedGap⟩

/-! ## The Rayleigh–Kazhdan identity -/

/-- **B3, the Rayleigh–Kazhdan identity**: for weights summing to `1` (of any sign) and `Uᵢ`
isometric at `x`, `Re⟨(∑ αᵢ Uᵢ)x, x⟩ = ‖x‖² − ½ ∑ αᵢ ‖Uᵢx − x‖²` (the identity of the
`conze2013ergodicity` note, `[D]`, proved here; `anshu2026depth` Lemma 2.4 and `hoory2006expander`
§11.1.3 use it). -/
theorem re_inner_avgOp_eq {ι : Type*} [Fintype ι] {α : ι → ℝ} (U : ι → E →L[𝕜] E) (x : E)
    (hα1 : ∑ i, α i = 1) (hU : ∀ i, ‖U i x‖ = ‖x‖) :
    RCLike.re ⟪avgOp 𝕜 α U x, x⟫_𝕜 = ‖x‖ ^ 2 - (1 / 2) * ∑ i, α i * ‖U i x - x‖ ^ 2 := by
  have h : ∀ i, RCLike.re ⟪U i x, x⟫_𝕜 = ‖x‖ ^ 2 - (1 / 2) * ‖U i x - x‖ ^ 2 := fun i => by
    rw [@norm_sub_sq 𝕜, hU i]; ring
  rw [avgOp_apply, sum_inner, map_sum]
  simp_rw [inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, h]
  calc ∑ i, α i * (‖x‖ ^ 2 - 1 / 2 * ‖U i x - x‖ ^ 2)
      = (∑ i, α i) * ‖x‖ ^ 2 - 1 / 2 * ∑ i, α i * ‖U i x - x‖ ^ 2 := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hα1, one_mul]

/-- **B3, N5 ⇒ N1**: a Kazhdan pair with constant `κ ≥ 0` for isometries gives the average a
one-sided gap `1 − aκ²/2` for any lower bound `a ≥ 0` of the weights (`anshu2026depth` Lemma 2.4:
`λ_max ≤ 1 − K²/(2|S|)`; `hoory2006expander` §11.1.3). -/
theorem IsKazhdanPair.oneSidedGap_avgOp {ι : Type*} [Fintype ι] {α : ι → ℝ} {U : ι → E →L[𝕜] E}
    {κ a : ℝ} (h : IsKazhdanPair U κ) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (haα : ∀ i, a ≤ α i)
    (hα1 : ∑ i, α i = 1) (hU : ∀ i x, ‖U i x‖ = ‖x‖) :
    OneSidedGap (avgOp 𝕜 α U) (1 - a * κ ^ 2 / 2) := by
  intro x
  obtain ⟨j, hj⟩ := h x
  rw [re_inner_avgOp_eq U x hα1 fun i => hU i x]
  have hα0 : ∀ i, 0 ≤ α i := fun i => ha.trans (haα i)
  have h1 : α j * ‖U j x - x‖ ^ 2 ≤ ∑ i, α i * ‖U i x - x‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => α i * ‖U i x - x‖ ^ 2)
      (fun i _ => mul_nonneg (hα0 i) (sq_nonneg _)) (Finset.mem_univ j)
  have h2 : (κ * ‖x‖) ^ 2 ≤ ‖U j x - x‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hκ (norm_nonneg _)) hj 2
  have h3 : a * (κ * ‖x‖) ^ 2 ≤ α j * ‖U j x - x‖ ^ 2 :=
    mul_le_mul (haα j) h2 (sq_nonneg _) (hα0 j)
  nlinarith

/-- `IsKazhdanPair.oneSidedGap_avgOp` with `a = min α`, the form of the roadmap and of
`anshu2026depth` Lemma 2.4 (`α = 1/|S|`). -/
theorem IsKazhdanPair.oneSidedGap_avgOp_min {ι : Type*} [Fintype ι] {α : ι → ℝ}
    {U : ι → E →L[𝕜] E} {κ : ℝ} (h : IsKazhdanPair U κ) (hκ : 0 ≤ κ) (hα0 : ∀ i, 0 ≤ α i)
    (hα1 : ∑ i, α i = 1) (hU : ∀ i x, ‖U i x‖ = ‖x‖) (hne : (Finset.univ : Finset ι).Nonempty) :
    OneSidedGap (avgOp 𝕜 α U) (1 - Finset.univ.inf' hne α * κ ^ 2 / 2) := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne α
  exact h.oneSidedGap_avgOp hκ (hi₀ ▸ hα0 i₀) (fun i => Finset.inf'_le _ (Finset.mem_univ i))
    hα1 hU

/-- **B3, N1 ⇒ N5**: a one-sided gap `c` of the average of isometries, with nonnegative weights
summing to `1`, makes them a Kazhdan pair with constant `√(2(1 − c))`. Together with
`IsKazhdanPair.oneSidedGap_avgOp`: `½ (min α) κ² ≤ 1 − c ≤ ½ κ²`. -/
theorem OneSidedGap.isKazhdanPair {ι : Type*} [Fintype ι] {α : ι → ℝ} {U : ι → E →L[𝕜] E}
    {c : ℝ} (h : OneSidedGap (avgOp 𝕜 α U) c) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (hU : ∀ i x, ‖U i x‖ = ‖x‖) : IsKazhdanPair U (Real.sqrt (2 * (1 - c))) := by
  intro x
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hι
    rw [Finset.not_nonempty_iff_eq_empty] at hι
    rw [hι, Finset.sum_empty] at hα1
    exact zero_ne_one hα1
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖U i x - x‖) hne
  refine ⟨j, ?_⟩
  have hid := re_inner_avgOp_eq U x hα1 fun i => hU i x
  have hS : ∑ i, α i * ‖U i x - x‖ ^ 2 ≤ ‖U j x - x‖ ^ 2 := by
    calc ∑ i, α i * ‖U i x - x‖ ^ 2 ≤ ∑ i, α i * ‖U j x - x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hj i (Finset.mem_univ _)) 2) (hα0 i)
      _ = ‖U j x - x‖ ^ 2 := by rw [← Finset.sum_mul, hα1, one_mul]
  have hx := h x
  have key : 2 * (1 - c) * ‖x‖ ^ 2 ≤ ‖U j x - x‖ ^ 2 := by linarith
  have hsq : Real.sqrt (2 * (1 - c)) * ‖x‖ = Real.sqrt (2 * (1 - c) * ‖x‖ ^ 2) := by
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [hsq]
  exact (Real.sqrt_le_sqrt key).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- **A word moves a vector at most by the sum of the moves of its letters**: for isometries `Uᵢ`,
`‖U_{w₁} ⋯ U_{wₖ} x − x‖ ≤ ∑ⱼ ‖U_{wⱼ} x − x‖` (the inequality of the proof of
`pikhurko2026zero` Lemma 2.3, by the triangle inequality and `‖U_a y‖ = ‖y‖`). -/
theorem norm_list_prod_apply_sub_le {ι : Type*} {U : ι → E →L[𝕜] E}
    (hU : ∀ i y, ‖U i y‖ = ‖y‖) (w : List ι) (x : E) :
    ‖(w.map U).prod x - x‖ ≤ (w.map fun i => ‖U i x - x‖).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_apply_eq_comp]
    have h : U a ((w.map U).prod x) - x = U a ((w.map U).prod x - x) + (U a x - x) := by
      rw [map_sub]; abel
    rw [h]
    calc _ ≤ ‖U a ((w.map U).prod x - x)‖ + ‖U a x - x‖ := norm_add_le _ _
      _ = ‖(w.map U).prod x - x‖ + ‖U a x - x‖ := by rw [hU]
      _ ≤ _ := by linarith

/-- **The word-length transfer**: if each `Vⱼ` is a product of at most `L` of the isometries
`Uᵢ`, a Kazhdan constant `κ` for the `Vⱼ` gives `κ/L` for the `Uᵢ` (`pikhurko2026zero`
Lemma 2.3, `hoory2006expander` Claim 11.19, `anshu2026depth` Lemma 2.7). Words use the `Uᵢ`, not
their inverses: put the inverses in the family to allow them. -/
theorem IsKazhdanPair.of_words {ι ι' : Type*} [Nonempty ι] {U : ι → E →L[𝕜] E}
    {V : ι' → E →L[𝕜] E} {κ : ℝ} {L : ℕ} (h : IsKazhdanPair V κ)
    (hV : ∀ j, ∃ w : List ι, w.length ≤ L ∧ V j = (w.map U).prod)
    (hU : ∀ i x, ‖U i x‖ = ‖x‖) : IsKazhdanPair U (κ / L) := by
  classical
  intro x
  obtain ⟨j, hj⟩ := h x
  obtain ⟨w, hwL, hVw⟩ := hV j
  have hj' : κ * ‖x‖ ≤ (w.map fun i => ‖U i x - x‖).sum :=
    hj.trans (by rw [hVw]; exact norm_list_prod_apply_sub_le hU w x)
  rcases w.toFinset.eq_empty_or_nonempty with hw | hw
  · obtain rfl : w = [] := (List.toFinset_eq_empty_iff w).1 hw
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨i, ?_⟩
    simp only [List.map_nil, List.sum_nil] at hj'
    have h0 : κ / L * ‖x‖ ≤ 0 := by
      rw [div_mul_eq_mul_div]
      exact div_nonpos_of_nonpos_of_nonneg hj' (Nat.cast_nonneg _)
    exact h0.trans (norm_nonneg _)
  obtain ⟨i, -, hi⟩ := w.toFinset.exists_max_image (fun i => ‖U i x - x‖) hw
  refine ⟨i, ?_⟩
  have hsum : (w.map fun i => ‖U i x - x‖).sum ≤ (w.map fun i => ‖U i x - x‖).length •
      ‖U i x - x‖ := by
    apply List.sum_le_card_nsmul
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    exact hi k (List.mem_toFinset.2 hk)
  rw [List.length_map, nsmul_eq_mul] at hsum
  have h1 : κ * ‖x‖ ≤ L * ‖U i x - x‖ := by
    calc κ * ‖x‖ ≤ (w.map fun i => ‖U i x - x‖).sum := hj'
      _ ≤ (w.length : ℝ) * ‖U i x - x‖ := hsum
      _ ≤ L * ‖U i x - x‖ := by gcongr
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hL)]; linarith

/-- **B3, N1 ⇔ N5** for an average of isometries with positive weights summing to `1`. -/
theorem hasOneSidedGap_avgOp_iff {ι : Type*} [Fintype ι] {α : ι → ℝ} {U : ι → E →L[𝕜] E}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∑ i, α i = 1) (hU : ∀ i x, ‖U i x‖ = ‖x‖) :
    HasOneSidedGap (avgOp 𝕜 α U) ↔ HasKazhdanPair U := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨_, Real.sqrt_pos.2 (by linarith), h.isKazhdanPair (fun i => (hα0 i).le) hα1 hU⟩
  · rintro ⟨κ, hκ, h⟩
    have hne : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hα1
      exact zero_ne_one hα1
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min α
    refine ⟨1 - α i₀ * κ ^ 2 / 2, ?_, h.oneSidedGap_avgOp hκ.le (hα0 i₀).le hi₀ hα1 hU⟩
    have := mul_pos (hα0 i₀) (pow_pos hκ 2)
    linarith

/-- **The operator form of C-30's refutation**: `−1` has the one-sided gap `c = −1`
(`Re⟨−x, x⟩ = −‖x‖²`): its spectrum `{−1}` is far from `1`, its powers do not decay. -/
theorem oneSidedGap_neg_one : OneSidedGap (-1 : E →L[𝕜] E) (-1) := fun x => by
  simp only [_root_.neg_apply, one_apply_eq_self, inner_neg_left,
    map_neg, inner_self_eq_norm_sq, neg_mul, one_mul, le_refl]

/-- For a self-adjoint `T` of a Hilbert space, over `ℝ` or `ℂ`: the Gelfand radius is below `r`
iff `‖T‖ < r` (`ContinuousLinearMap.spectralRadius_eq_nnnorm`). -/
theorem spectralRadiusLt_iff_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) (r : ℝ) : SpectralRadiusLt T r ↔ 0 < r ∧ ‖T‖ < r := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    have h1 := spectralRadius_lt_of_spectralRadiusLt h
    rw [T.spectralRadius_eq_nnnorm hT] at h1
    have he : (‖T‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖T‖ := (ofReal_norm _).symm
    rw [he] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).1 h1
  · rintro ⟨hr, h⟩
    exact ⟨hr, 1, one_pos, by simpa using h⟩

/-- **The readings agree for a self-adjoint operator** (C-79, the reversible case), over `ℝ` as
over `ℂ`: the spectral radius of the spectrum over `𝕜` is the Gelfand radius. -/
theorem spectralRadiusLt_iff_spectralRadius_lt_of_isSelfAdjoint [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) (r : ℝ) :
    SpectralRadiusLt T r ↔ spectralRadius 𝕜 T < ENNReal.ofReal r := by
  refine ⟨spectralRadius_lt_of_spectralRadiusLt, fun h => ?_⟩
  have hr : 0 < r := by
    by_contra hr
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hr)] at h
    exact ENNReal.not_lt_zero h
  rw [T.spectralRadius_eq_nnnorm hT] at h
  have he : (‖T‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖T‖ := (ofReal_norm _).symm
  rw [he] at h
  exact (spectralRadiusLt_iff_of_isSelfAdjoint hT r).2
    ⟨hr, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).1 h⟩

/-! ### Every notion is invariant under the adjoint

The paper's operator `φ ↦ d((φλ)π)/dλ` (`main.tex:273`) is the transfer operator, the
`L²(λ)`-adjoint of the Markov operator when `λ` is invariant (C-79's note). At operator level the
choice does not matter: N1, N2, N3 and the Gelfand radius are the same for `T` and `T*`. -/

/-- `(T*)ᵐ = (Tᵐ)*`. -/
theorem adjoint_pow [CompleteSpace E] (T : E →L[𝕜] E) (m : ℕ) :
    ContinuousLinearMap.adjoint T ^ m = ContinuousLinearMap.adjoint (T ^ m) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]

/-- `‖(T*)ᵐ‖ = ‖Tᵐ‖`. -/
theorem norm_adjoint_pow [CompleteSpace E] (T : E →L[𝕜] E) (m : ℕ) :
    ‖ContinuousLinearMap.adjoint T ^ m‖ = ‖T ^ m‖ := by
  rw [adjoint_pow, ContinuousLinearMap.adjoint.norm_map]

/-- **N1 is invariant under the adjoint**: `Re⟨T*x, x⟩ = Re⟨Tx, x⟩`. -/
theorem oneSidedGap_adjoint_iff [CompleteSpace E] {T : E →L[𝕜] E} {c : ℝ} :
    OneSidedGap (ContinuousLinearMap.adjoint T) c ↔ OneSidedGap T c := by
  have h : ∀ x, RCLike.re ⟪ContinuousLinearMap.adjoint T x, x⟫_𝕜 = RCLike.re ⟪T x, x⟫_𝕜 :=
    fun x => by
      rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, RCLike.conj_re]
  simp only [OneSidedGap, h]

/-- **N3 is invariant under the adjoint** (N2 is its case `m = 1`). -/
theorem powContraction_adjoint_iff [CompleteSpace E] {T : E →L[𝕜] E} {m : ℕ} {c : ℝ} :
    PowContraction (ContinuousLinearMap.adjoint T) m c ↔ PowContraction T m c := by
  rw [PowContraction, PowContraction, norm_adjoint_pow]

/-- **N2 is invariant under the adjoint.** -/
theorem normGap_adjoint_iff [CompleteSpace E] {T : E →L[𝕜] E} {c : ℝ} :
    NormGap (ContinuousLinearMap.adjoint T) c ↔ NormGap T c := by
  rw [NormGap, NormGap, ContinuousLinearMap.adjoint.norm_map]

/-- **The Gelfand radius is invariant under the adjoint.** -/
theorem spectralRadiusLt_adjoint_iff [CompleteSpace E] {T : E →L[𝕜] E} {r : ℝ} :
    SpectralRadiusLt (ContinuousLinearMap.adjoint T) r ↔ SpectralRadiusLt T r := by
  simp only [SpectralRadiusLt, norm_adjoint_pow]

end Relations

/-! ## The spectral radius -/

section SpectralRadius

/-- **Gelfand's formula, as an infimum**: over `ℂ`, for `E` complete, the spectral radius is the
Gelfand radius. -/
theorem spectralRadius_complex_eq_gelfandRadius {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) : spectralRadius ℂ T = gelfandRadius T := by
  refine le_antisymm (spectralRadius_le_gelfandRadius T) ?_
  have hG := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius T
  refine ge_of_tendsto hG ((eventually_gt_atTop 0).mono fun n hn => ?_)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [one_div]
  exact iInf_le (fun k : ℕ => (‖T ^ (k + 1)‖₊ : ℝ≥0∞) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) k

/-- **Over `ℂ` the Gelfand radius is the spectral radius**: `SpectralRadiusLt T r` iff
`spectralRadius ℂ T < r`, for every real `r` (no `0 < r` needed: both sides fail for `r ≤ 0`). -/
theorem spectralRadiusLt_iff_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (r : ℝ) :
    SpectralRadiusLt T r ↔ spectralRadius ℂ T < ENNReal.ofReal r := by
  rw [spectralRadiusLt_iff_gelfandRadius_lt, spectralRadius_complex_eq_gelfandRadius]

/-- **C-79: the real spectrum can be empty.** In a real algebra, `a² + a + 1 = 0` gives
`spectrum ℝ a = ∅`: `t ∈ σ(a)` would give `t² + t + 1 ∈ σ(a² + a + 1) = σ(0) ⊆ {0}`
(`spectrum.subset_polynomial_aeval`), while `t² + t + 1 > 0`. -/
theorem spectrum_real_eq_empty_of_sq_add_self_add_one {A : Type*} [Ring A] [Algebra ℝ A] {a : A}
    (h : a ^ 2 + a + 1 = 0) : spectrum ℝ a = ∅ := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact spectrum.of_subsingleton a
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  have hp := spectrum.subset_polynomial_aeval a (Polynomial.X ^ 2 + Polynomial.X + 1)
    ⟨t, ht, rfl⟩
  have haeval : Polynomial.aeval a (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ) = 0 := by
    simpa using h
  rw [haeval, spectrum.zero_eq, Set.mem_singleton_iff] at hp
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hp
  nlinarith [sq_nonneg (t + 1 / 2)]

/-- **C-79**: `a² + a + 1 = 0` in a real normed algebra gives `spectralRadius ℝ a = 0`. -/
theorem spectralRadius_real_eq_zero_of_sq_add_self_add_one {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] {a : A} (h : a ^ 2 + a + 1 = 0) : spectralRadius ℝ a = 0 := by
  simp [spectralRadius, spectrum_real_eq_empty_of_sq_add_self_add_one h]

/-- **The Gelfand radius of a periodic operator is not `< 1`**: if `Tᵏ = 1` (`k > 0`) on a nontrivial space,
no power of `T` is a strict contraction. -/
theorem not_spectralRadiusLt_one_of_pow_eq_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    {T : E →L[𝕜] E} {k : ℕ} (hk : 0 < k) (h : T ^ k = 1) : ¬ SpectralRadiusLt T 1 := by
  rintro ⟨-, m, hm, hlt⟩
  rw [one_pow] at hlt
  have h1 : ‖T ^ (m * k)‖ < 1 := by
    rw [pow_mul]
    exact (norm_opPow_le _ _).trans_lt (pow_lt_one₀ (norm_nonneg _) hlt hk.ne')
  rw [mul_comm, pow_mul, h, one_pow, norm_one] at h1
  exact lt_irrefl _ h1

end SpectralRadius

/-! ## The warnings, as `Prop`s beside their refutations -/

section Warnings

/-- **A primitive cube root of unity**, `ω = e^{2πi/3}`. -/
def cubeRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))

/-- `ω` is a primitive cube root of unity. -/
theorem isPrimitiveRoot_cubeRoot : IsPrimitiveRoot cubeRoot 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- `ω² + ω + 1 = 0`. -/
theorem cubeRoot_sq_add_self_add_one : cubeRoot ^ 2 + cubeRoot + 1 = 0 := by
  have h := isPrimitiveRoot_cubeRoot.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one]
    at h
  linear_combination h

/-- `|ω| = 1`. -/
theorem norm_cubeRoot : ‖cubeRoot‖ = 1 := isPrimitiveRoot_cubeRoot.norm'_eq_one three_ne_zero

/-- **The rotation by `2π/3` of the real plane**, as multiplication by `ω` on `ℂ` seen as a real
Hilbert space: an isometry with `R² + R + 1 = 0`, the operator-level model of C-79's three-point
cycle (on the mean-zero functions of three points the cyclic shift is this rotation). -/
def rotThird : ℂ →L[ℝ] ℂ := cubeRoot • (1 : ℂ →L[ℝ] ℂ)

/-- `R z = ω z`. -/
theorem rotThird_apply (z : ℂ) : rotThird z = cubeRoot * z := rfl

/-- `R² + R + 1 = 0`. -/
theorem rotThird_sq_add_self_add_one : rotThird ^ 2 + rotThird + 1 = 0 := by
  refine ContinuousLinearMap.ext fun z => ?_
  simp only [sq, _root_.add_apply, mul_apply_eq_comp, one_apply_eq_self,
    rotThird_apply, _root_.zero_apply]
  linear_combination z * cubeRoot_sq_add_self_add_one

/-- `R` is an isometry. -/
theorem norm_rotThird_apply (z : ℂ) : ‖rotThird z‖ = ‖z‖ := by
  rw [rotThird_apply, norm_mul, norm_cubeRoot, one_mul]

/-- `‖R‖ ≤ 1`. -/
theorem norm_rotThird_le : ‖rotThird‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by rw [norm_rotThird_apply, one_mul]

/-- **C-79**: the real spectral radius of `R` is `0`. -/
theorem spectralRadius_real_rotThird : spectralRadius ℝ rotThird = 0 :=
  spectralRadius_real_eq_zero_of_sq_add_self_add_one rotThird_sq_add_self_add_one

/-- `Rᵏ z = ωᵏ z`. -/
theorem rotThird_pow_apply (k : ℕ) (z : ℂ) : (rotThird ^ k) z = cubeRoot ^ k * z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, rotThird_apply, pow_succ']; ring

/-- `‖Rᵏ‖ = 1` for every `k`. -/
theorem norm_rotThird_pow (k : ℕ) : ‖rotThird ^ k‖ = 1 := by
  have hk : ∀ z, ‖(rotThird ^ k) z‖ = ‖z‖ := fun z => by
    rw [rotThird_pow_apply, norm_mul, norm_pow, norm_cubeRoot, one_pow, one_mul]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [hk, one_mul]) ?_
  have h1 := (rotThird ^ k).le_opNorm 1
  rw [hk, norm_one, mul_one] at h1
  exact h1

/-- **C-79 in one line**: the rotation by `2π/3` of the real plane has Gelfand radius `1`
(`‖Rᵏ‖ = 1` for every `k`) and real spectral radius `0` (`spectralRadius_real_rotThird`). -/
theorem gelfandRadius_rotThird : gelfandRadius rotThird = 1 := by
  have h : ∀ k, ‖rotThird ^ k‖₊ = 1 := fun k => NNReal.eq (norm_rotThird_pow k)
  simp [gelfandRadius, h]

/-- No power of `R` is a strict contraction: its Gelfand radius is not `< 1`. -/
theorem not_spectralRadiusLt_rotThird : ¬ SpectralRadiusLt rotThird 1 :=
  not_spectralRadiusLt_one_of_pow_eq_one (by norm_num : 0 < 3)
    (pow_three_eq_one_of_sq_add_self_add_one rotThird_sq_add_self_add_one)

/-- **C-79's reading, as a `Prop`**: "the spectral radius of the spectrum over `ℝ` is `< 1`"
would make some power a strict contraction, for every contraction of a real Hilbert space. -/
def RealSpectralRadiusCriterion : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E), ‖T‖ ≤ 1 → spectralRadius ℝ T < 1 → SpectralRadiusLt T 1

/-- **C-79's reading refuted**: `R` is a contraction of the real Hilbert space `ℂ` with real
spectral radius `0 < 1` and Gelfand radius `1`. -/
theorem not_realSpectralRadiusCriterion : ¬ RealSpectralRadiusCriterion := by
  intro h
  refine not_spectralRadiusLt_rotThird (h ℂ rotThird norm_rotThird_le ?_)
  rw [spectralRadius_real_rotThird]
  exact zero_lt_one

/-- **C-30's gloss, at operator level, as a `Prop`**: a one-sided gap (`Re⟨Tx, x⟩ ≤ c‖x‖²`,
`c < 1`, "the spectrum bounded away from `1`") of a self-adjoint contraction of a real Hilbert
space would give a Gelfand radius `< 1`. -/
def OneSidedGapCriterion : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E), IsSelfAdjoint T → ‖T‖ ≤ 1 → HasOneSidedGap T → SpectralRadiusLt T 1

/-- **C-30's gloss refuted at operator level**: `−1` on `ℝ` is a self-adjoint contraction with a
one-sided gap and `(−1)² = 1`. -/
theorem not_oneSidedGapCriterion : ¬ OneSidedGapCriterion := by
  intro h
  have hsa : IsSelfAdjoint (-1 : ℝ →L[ℝ] ℝ) := (IsSelfAdjoint.one _).neg
  have hn : ‖(-1 : ℝ →L[ℝ] ℝ)‖ ≤ 1 := by rw [norm_neg, norm_one]
  have hgap : HasOneSidedGap (-1 : ℝ →L[ℝ] ℝ) := ⟨-1, by norm_num, oneSidedGap_neg_one⟩
  exact not_spectralRadiusLt_one_of_pow_eq_one (by norm_num : 0 < 2) (by rw [neg_one_sq])
    (h ℝ (-1) hsa hn hgap)

end Warnings

/-! ## The Koopman family: the Markov operator on `L²₀` -/

section KoopmanFamily

variable {X : Type*} [MeasurableSpace X] {𝕜 : Type*} [RCLike 𝕜]
variable {μ : Measure X} [IsFiniteMeasure μ] {ι : Type*} [Fintype ι]

/-- **The Rayleigh–Kazhdan identity for the Markov operator on `L²₀`** (B3): for weights summing
to `1`, `Re⟨P₀f, f⟩ = ‖f‖² − ½ ∑ αᵢ ‖f ∘ Φᵢ − f‖²`. -/
theorem re_inner_markovOp₀_eq {α : ι → ℝ} {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hα1 : ∑ i, α i = 1) (f : L2Zero 𝕜 μ) :
    RCLike.re ⟪markovOp₀ 𝕜 α hΦ f, f⟫_𝕜 =
      ‖f‖ ^ 2 - (1 / 2) * ∑ i, α i * ‖koopman₀ 𝕜 (hΦ i) f - f‖ ^ 2 :=
  re_inner_avgOp_eq _ f hα1 fun i => norm_koopman₀_apply (hΦ i) f

/-- **N1 ⇔ N5 for the Markov operator** (B3): with positive weights summing to `1`, the Markov
operator on `L²₀` has a one-sided gap iff the Koopman operators of the moves form a Kazhdan
pair on `L²₀`. -/
theorem hasOneSidedGap_markovOp₀_iff {α : ι → ℝ} {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hα0 : ∀ i, 0 < α i) (hα1 : ∑ i, α i = 1) :
    HasOneSidedGap (markovOp₀ 𝕜 α hΦ) ↔ HasKazhdanPair fun i => koopman₀ 𝕜 (hΦ i) :=
  hasOneSidedGap_avgOp_iff hα0 hα1 fun i x => norm_koopman₀_apply (hΦ i) x

/-- **Gelfand over `ℂ` for the Markov operator on the complex `L²₀`**. -/
theorem spectralRadiusLt_markovOp₀_iff_complex (α : ι → ℝ) {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (r : ℝ) :
    SpectralRadiusLt (markovOp₀ ℂ α hΦ) r ↔ spectralRadius ℂ (markovOp₀ ℂ α hΦ) < ENNReal.ofReal r :=
  spectralRadiusLt_iff_complex _ r

/-- **A symmetric family**: the Markov operator on `L²₀` is self-adjoint, so over `ℝ` as over `ℂ`
its Gelfand radius is its norm and its spectral radius. -/
theorem spectralRadiusLt_markovOp₀_iff_of_symm (α : ι → ℝ) (e : ι → X ≃ᵐ X)
    (he : ∀ i, MeasurePreserving (e i) μ μ) (σ : Equiv.Perm ι)
    (hσe : ∀ i x, e (σ i) x = (e i).symm x) (hσα : ∀ i, α (σ i) = α i) (r : ℝ) :
    (SpectralRadiusLt (markovOp₀ 𝕜 α he) r ↔ 0 < r ∧ ‖markovOp₀ 𝕜 α he‖ < r) ∧
      (SpectralRadiusLt (markovOp₀ 𝕜 α he) r ↔
        spectralRadius 𝕜 (markovOp₀ 𝕜 α he) < ENNReal.ofReal r) :=
  ⟨spectralRadiusLt_iff_of_isSelfAdjoint (isSelfAdjoint_markovOp₀ α e he σ hσe hσα) r,
    spectralRadiusLt_iff_spectralRadius_lt_of_isSelfAdjoint
      (isSelfAdjoint_markovOp₀ α e he σ hσe hσα) r⟩

end KoopmanFamily

end

end EGF
