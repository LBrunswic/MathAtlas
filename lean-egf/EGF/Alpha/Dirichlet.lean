import EGF.Alpha.Invariance
import EGF.SpectralGap.Relations
import EGF.LossLandscape

/-!
# Dirichlet forms relative to an invariant `λ̂`: the two identities, the comparison with constant weights (`c m/M`, `c² m/M`), and the bounded-density bridge to summable `L²`-mixing with `λ̂ ≠ λ`

`def:summably_mixing` — `main.tex:262` (not marked here: the definition is certified in
`EGF/Defs.lean`; this file proves sufficient conditions for it in which `λ` need not be
invariant, see SCOPE)

Target `T-egf-alpha-dirichlet` (DEC-305 (1); SYNTHESIS "Q5–Q8", Q6 "F4, the two identities" and
"F5, the comparison"; "For the α Lean plan" A5, B5–B6).

> A Markov kernel $\pi$ on $(\Statespace,\lambda)$ is summably $L^2$-mixing if $\pi$ admits an
> invariant measure $\widehat \lambda$ equivalent to $\lambda$ and such that the $L^2$-mixing
> coefficients given by, $\gamma_n := \sup_{\varphi \in H} \int_{s\in \Statespace}
> \left(\varphi\pi^n(s)\right)^2 d\widehat \lambda(s)$, with $H = \{\varphi \in L^2(\lambda)~|~
> \|\varphi\|_2 = 1 \text{ and } \int_{s\in \Statespace} \varphi(s)=0\}$ are summable:
> $\sum_{n\geq 0} \gamma_n < +\infty$. (`main.tex:262–269`)

> This property is in particular satisfied if the policy $\pi$ induces a Koopman operator
> $\phi \mapsto \frac{d (\phi\lambda)\pi}{d\lambda}$ on $L^2(\Statespace)$, which has a so-called
> {\it spectral gap} \cite{conze2013ergodicity}. (`main.tex:273`)

C-30 (v2 l.307) corrects the second sentence by asking `λ` invariant; its `added_hypotheses` record
that "an invariant lambda-hat ~ lambda with bounded density would also do". C-30 fixes the operator
as `φ ↦ d((φλ)π)/dλ`, relative to `λ`; for it the upper bound `λ̂ ≤ Mλ` suffices
(`isSummablyL2Mixing_of_invariant_density_le`, the anchor of the remark). For the transfer relative
to `λ̂`, `isSummablyL2Mixing_of_invariant_bounds` uses the lower bound `mλ ≤ λ̂` too, and the upper
bound alone does not suffice. That last claim is argued on paper only, **not in Lean**
(AUDIT-1): `o` stays with probability `1/2` and goes to `y_k` with probability `q_k ~ 2⁻ᵏ`,
`y_k → z_k → o`, `λ̂ = (1, q_k, q_k)`, `ρ = 1` except `ρ(y_k) = 1/k`: the transfer relative to `λ̂`
has Gelfand radius `< 1`, and `γ₁ = ∞`.

Notation: `λ̂` (`ν` in the code) invariant, `ρ = dλ̂/dλ`, `T = transferOp₀ π λ̂ _` the transfer
relative to `λ̂` on `L²₀(λ̂)`, `P = T*`, `P_w = markovOp₀ ℝ w hΦ` on `L²₀(λ)`.

## What is proved (no `sorry`)

| | |
|---|---|
| `coeFn_kernelOpL2`, `norm_kernelOpL2_le_one`, `integral_kernelOpL2`, `adjoint_transferOp₀`, `IsEGFPolicy.coeFn_kernelOpL2` | (0) for any Markov `π` with `λ̂π = λ̂`, the adjoint of the transfer is `f ↦ ∫ f dπ(·)`, a mean-preserving contraction; for an EGF policy `∑ᵢ αᵢ f∘Φᵢ` a.e. |
| `IsEGFPolicy.integral_sq_sub_eq_dirForm`, `IsEGFPolicy.norm_sq_sub_inner_transferOp₀` | (1) `∫ f² − ∫ f·Pf = ½∫∑ᵢ αᵢ(f∘Φᵢ − f)² dλ̂` |
| `IsEGFPolicy.integral_sq_sub_eq_varForm`, `IsEGFPolicy.norm_sq_sub_norm_adjoint_sq` | (2) Mihail: `∫ f² − ∫ (Pf)² = ½∫∑ᵢⱼ αᵢαⱼ(f∘Φᵢ − f∘Φⱼ)² dλ̂` |
| `IsEGFPolicy.oneSidedGap_transferOp₀_of_bounds`, `IsEGFPolicy.normGap_transferOp₀_of_bounds` | (3) `1 − (c m/M)(1 − g)`; `‖T‖² ≤ 1 − (c² m/M)(1 − r²)` |
| `…oneSidedGap_transferOp₀_of_rnDeriv`, `…normGap_transferOp₀_of_rnDeriv` | (3) sharp: `κ/M` with `κ wᵢ ≤ ρ αᵢ` a.e. (resp. `κ wᵢwⱼ ≤ ρ αᵢαⱼ`) |
| `mixingCoeff_le_of_norm_transferOp₀_pow_le`, `isSummablyL2Mixing_of_invariant_bounds`, `…_withDensity` | (4) operator relative to `λ̂`, both bounds: `γₙ ≤ (M²C²/m) r^{2n}`; summable mixing for any Markov `π` |
| `isSummablyL2Mixing_of_invariant_density_le`, `spectralRadiusLt_paperOp_iff` | (4) C-30's remark with the paper's operator relative to `λ`: only `λ̂ ≤ Mλ`, `λ ≪ λ̂`; the two radius conditions agree when also `λ̂ ≥ mλ` |
| `IsEGFPolicy.mixingCoeff_le_of_bounds`, `IsEGFPolicy.mixing_universal_of_bounds` | (5) `γₙ ≤ (M²/m)(1 − (c² m/M)(1 − r²))ⁿ`; mixing, universality, ergodicity |
| `DirichletZMod3.witness` | non-vacuity with `λ̂ ≠ λ`, `λ` not invariant: `ZMod 3`, `λ̂ = (5,7,6)/18`, `‖T‖² ≤ 97/112` |

## Hypothesis checklist

| paper | here |
|---|---|
| `π` Markov on `(𝒮, λ)` (`:262`) | (0), (4): ✓ any Markov kernel, `λ` finite (⚠ strengthened: `:155` and `:161` say "finite background measure", but `:225` takes Lebesgue measure on `ℝ^d`); (1)–(3), (5): an EGF policy (`IsEGFPolicy`, C-27) |
| `λ̂` invariant, `λ̂ ~ λ` (`:262`) | ⚠ strengthened in (3)–(5): assumed given, with `mλ ≤ λ̂ ≤ Mλ`, `m > 0`; (1)–(2): any finite invariant measure, no relation to `λ` |
| `Φᵢ` diffeomorphisms (`:217`) | (1)–(2): ⚠ weakened, any measurable maps; (3), (5): ⚠ strengthened, `λ`-preserving is an **added hypothesis** (`hΦ`); ⚠ weakened, measurable and not assumed invertible |
| a spectral gap (`:273`) | (3), (5): derived from a gap of the constant-weight `P_w` when `αᵢ ≥ c wᵢ`; (4): assumed, as a Gelfand radius `< 1` (C-30, C-79) |

## SCOPE (disclosed)

`def:summably_mixing` is not marked: these are sufficient conditions, not a printed statement. The
**existence** of an invariant `λ̂` with bounded density is a hypothesis, not proved for a general
`α`. (4) proves the remark in C-30's `added_hypotheses`; it refutes nothing and changes no
corrected text. The constants of (3) are SYNTHESIS `[D]` items, proved here; no literature item is
an input. The moves of (3) and (5) preserve `λ`, which the paper's diffeomorphisms need not do. A
one-sided gap alone does not give mixing (`Cycle3`), so (5) asks the norm gap. At
`m = M = 1` (3) one-sided is `LambdaPreserving`'s `c g + 1 − c`; its linear norm bound is not
recovered. Nothing is newly ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-alpha-dirichlet` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

/-! ## (0) The Markov operator of a kernel on `L²(λ̂)` -/

section KernelOp

variable {X : Type*} [MeasurableSpace X]

/-- **The integral against an image measure**: `∫ f d(μκ) = ∫ (∫ f dκ(x)) dμ(x)` for
`f ∈ L¹(μκ)`, with the integrability of `x ↦ ∫ f dκ(x)`. -/
theorem integrable_kernelIntegral_and_integral_bind (κ : Kernel X X) {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f (μ.bind κ)) :
    Integrable (kernelIntegral κ f) μ ∧
      ∫ x, f x ∂(μ.bind κ) = ∫ x, kernelIntegral κ f x ∂μ := by
  have e : μ.bind κ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  rw [e] at hf ⊢
  have h1 := hf.integral_comp
  have h2 := Kernel.integral_comp hf
  rw [Kernel.const_apply] at h1 h2
  exact ⟨h1, h2⟩

variable {π : Kernel X X} {ν : Measure X}

/-- An `ν`-a.e. property holds `π(x)`-a.e. for `ν`-a.e. `x` when `νπ = ν`. -/
theorem dirichlet_ae_ae_kernel_of_bind_eq (hinv : ν.bind π = ν) {P : X → Prop} (h : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂π x, P y :=
  Measure.ae_ae_of_ae_bind π.aemeasurable (by rwa [hinv])

/-- `x ↦ ∫ f dπ(x)` depends on `f` through its `ν`-a.e. class only, when `νπ = ν`. -/
theorem kernelIntegral_congr_ae (hinv : ν.bind π = ν) {f g : X → ℝ} (h : f =ᵐ[ν] g) :
    kernelIntegral π f =ᵐ[ν] kernelIntegral π g :=
  (dirichlet_ae_ae_kernel_of_bind_eq hinv h).mono fun _ hx => integral_congr_ae hx

/-- `x ↦ ∫ f dπ(x)` is `ν`-a.e. strongly measurable when `νπ = ν`. -/
theorem aestronglyMeasurable_kernelIntegral (hinv : ν.bind π = ν) {f : X → ℝ}
    (hf : AEStronglyMeasurable f ν) : AEStronglyMeasurable (kernelIntegral π f) ν :=
  ⟨kernelIntegral π (hf.mk f), hf.stronglyMeasurable_mk.integral_kernel,
    kernelIntegral_congr_ae hinv hf.ae_eq_mk⟩

variable [IsMarkovKernel π]

/-- **`P` maps `L²(ν)` into itself** (Jensen on each `π(x)`, and `νπ = ν` on `f²`). -/
theorem memLp_two_kernelIntegral [IsFiniteMeasure ν] (hinv : ν.bind π = ν) {f : X → ℝ}
    (hf : MemLp f 2 ν) : MemLp (kernelIntegral π f) 2 ν := by
  have hm := aestronglyMeasurable_kernelIntegral hinv hf.1
  rw [memLp_two_iff_integrable_sq hm]
  have hf2 : Integrable (fun x => f x ^ 2) (ν.bind π) := by rw [hinv]; exact hf.integrable_sq
  have hf1 : Integrable f (ν.bind π) := by rw [hinv]; exact hf.integrable (by norm_num)
  have e : ν.bind π = (π ∘ₖ Kernel.const Unit ν) () := Measure.comp_eq_comp_const_apply
  have h2 : ∀ᵐ x ∂ν, Integrable (fun y => f y ^ 2) (π x) := by
    rw [e] at hf2; simpa using hf2.ae_of_comp
  have h1 : ∀ᵐ x ∂ν, Integrable f (π x) := by
    rw [e] at hf1; simpa using hf1.ae_of_comp
  refine Integrable.mono' (integrable_kernelIntegral_and_integral_bind π hf2).1 (hm.pow 2) ?_
  filter_upwards [h1, h2] with x hx1 hx2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow 2).continuousOn
    isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hx1 hx2

/-- Duality on one sign: `∫ (Tu⁺) g dν = ∫ u⁺ (Pg) dν`, `T` the action on densities. -/
theorem integral_bindDensity_toReal_mul [IsFiniteMeasure ν] (hinv : ν.bind π = ν) {u g : X → ℝ}
    (hu : MemLp u 2 ν) (hg : MemLp g 2 ν) :
    Integrable
        (fun x => (Markov.bindDensity π ν (fun y => ENNReal.ofReal (u y)) x).toReal * g x) ν ∧
      ∫ x, (Markov.bindDensity π ν (fun y => ENNReal.ofReal (u y)) x).toReal * g x ∂ν
        = ∫ x, (ENNReal.ofReal (u x)).toReal * kernelIntegral π g x ∂ν := by
  have hu1 : Integrable u ν := hu.integrable (by norm_num)
  set b := Markov.bindDensity π ν (fun y => ENNReal.ofReal (u y)) with hb
  have hbm : Measurable b := Markov.measurable_bindDensity π ν _
  have hbt : ∀ᵐ x ∂ν, b x < ∞ := Markov.bindDensity_ofReal_lt_top π hinv hu1
  have hbL : MemLp (fun x => (b x).toReal) 2 ν := by
    refine ⟨hbm.ennreal_toReal.aestronglyMeasurable, ?_⟩
    have h1 : eLpNorm (fun x => (b x).toReal) 2 ν = eLpNorm b 2 ν := by
      refine eLpNorm_congr_enorm_ae (hbt.mono fun x hx => ?_)
      rw [enorm_eq_self, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
    rw [h1]
    refine lt_of_le_of_lt (Markov.eLpNorm_bindDensity_two_le π hinv
      (Markov.aemeasurable_ofReal hu1)) (lt_of_le_of_lt ?_ hu.2)
    refine eLpNorm_mono_enorm fun x => ?_
    rw [enorm_eq_self, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hbg : Integrable (fun x => (b x).toReal * g x) ν := hbL.integrable_mul hg
  refine ⟨hbg, ?_⟩
  have hgi : Integrable g ((ν.withDensity fun y => ENNReal.ofReal (u y)).bind π) := by
    rw [← Markov.withDensity_bindDensity π hinv]
    exact (integrable_withDensity_iff_integrable_smul' hbm hbt).2 hbg
  calc ∫ x, (b x).toReal * g x ∂ν = ∫ x, g x ∂(ν.withDensity b) :=
        (integral_withDensity_eq_integral_toReal_smul hbm hbt g).symm
    _ = ∫ x, g x ∂((ν.withDensity fun y => ENNReal.ofReal (u y)).bind π) := by
        rw [hb, Markov.withDensity_bindDensity π hinv]
    _ = ∫ x, kernelIntegral π g x ∂(ν.withDensity fun y => ENNReal.ofReal (u y)) :=
        (integrable_kernelIntegral_and_integral_bind π hgi).2
    _ = _ := integral_withDensity_eq_integral_toReal_smul₀ (Markov.aemeasurable_ofReal hu1)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _

/-- **The duality on `L²(ν)`**: `∫ (fπ) g dν = ∫ f (∫ g dπ(·)) dν` for `f, g ∈ L²(ν)` and any
Markov kernel leaving the finite `ν` invariant. (`integral_transfer_mul_eq_kernelIntegral`,
`EGF/LossLandscape.lean:1216`, is the case of bounded `f ≥ 0`, `g ≥ 0`, without invariance;
`Markov.lintegral_bindDensity_mul`, `EGF/UniversalityErgodic.lean:595`, the unsigned one.) -/
theorem integral_transfer_mul_eq_integral_mul_kernelIntegral [IsFiniteMeasure ν]
    (hinv : ν.bind π = ν) {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ x, transfer π ν 1 f x * g x ∂ν = ∫ x, f x * kernelIntegral π g x ∂ν := by
  have hK := memLp_two_kernelIntegral hinv hg
  obtain ⟨i1, e1⟩ := integral_bindDensity_toReal_mul hinv hf hg
  have hfn : MemLp (fun x => -f x) 2 ν := hf.neg
  obtain ⟨i2, e2⟩ := integral_bindDensity_toReal_mul hinv hfn hg
  have hpos : ∀ {u : X → ℝ}, MemLp u 2 ν →
      Integrable (fun x => (ENNReal.ofReal (u x)).toReal * kernelIntegral π g x) ν := by
    intro u hu
    refine MemLp.integrable_mul (hu.mono
      (hu.1.aemeasurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)) hK
    rw [ENNReal.toReal_ofReal', Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  calc ∫ x, transfer π ν 1 f x * g x ∂ν
      = (∫ x, (Markov.bindDensity π ν (fun y => ENNReal.ofReal (f y)) x).toReal * g x ∂ν)
        - ∫ x, (Markov.bindDensity π ν (fun y => ENNReal.ofReal (-f y)) x).toReal * g x ∂ν := by
        rw [← integral_sub i1 i2]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [transfer_one_eq_densityAction, Markov.densityAction]
        exact sub_mul _ _ _
    _ = (∫ x, (ENNReal.ofReal (f x)).toReal * kernelIntegral π g x ∂ν)
        - ∫ x, (ENNReal.ofReal (-f x)).toReal * kernelIntegral π g x ∂ν := by
        rw [e1, e2]
    _ = ∫ x, f x * kernelIntegral π g x ∂ν := by
        rw [← integral_sub (hpos hf) (hpos hfn)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        beta_reduce
        rw [← sub_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_eq_self]

variable (π ν) [IsFiniteMeasure ν]

/-- **The Markov operator `P f(x) = ∫ f dπ(x)` on `L²(ν)`** (`coeFn_kernelOpL2`), for any Markov
kernel leaving the finite `ν` invariant: the adjoint of the transfer `φ ↦ d((φν)π)/dν`. -/
def kernelOpL2 (hinv : ν.bind π = ν) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  ContinuousLinearMap.adjoint (Markov.densityActionL2 π ν hinv)

variable {π ν} (hinv : ν.bind π = ν)

/-- **(0) `P f(x) = ∫ f dπ(x)`**, `ν`-almost everywhere. -/
theorem coeFn_kernelOpL2 (F : Lp ℝ 2 ν) :
    ⇑(kernelOpL2 π ν hinv F) =ᵐ[ν] kernelIntegral π ⇑F := by
  have hK := memLp_two_kernelIntegral hinv (Lp.memLp F)
  have key : kernelOpL2 π ν hinv F = hK.toLp _ := by
    refine ext_inner_left ℝ fun G => ?_
    rw [kernelOpL2, ContinuousLinearMap.adjoint_inner_right, ← integral_transfer_mul_eq_inner hinv,
      integral_transfer_mul_eq_integral_mul_kernelIntegral hinv (Lp.memLp G) (Lp.memLp F),
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hK.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  rw [key]
  exact hK.coeFn_toLp

/-- (0) `‖P‖ ≤ 1` on `L²(ν)`. -/
theorem norm_kernelOpL2_le_one : ‖kernelOpL2 π ν hinv‖ ≤ 1 := by
  rw [kernelOpL2, ContinuousLinearMap.adjoint.norm_map]
  exact Markov.norm_densityActionL2_le π ν hinv

/-- (0) `P` preserves the `ν`-mean. -/
theorem integral_kernelOpL2 (F : Lp ℝ 2 ν) :
    ∫ x, kernelOpL2 π ν hinv F x ∂ν = ∫ x, F x ∂ν := by
  rw [integral_congr_ae (coeFn_kernelOpL2 hinv F),
    ← (integrable_kernelIntegral_and_integral_bind π
      (by rw [hinv]; exact Markov.integrable_of_Lp F)).2, hinv]

/-- (0) `P` maps `L²₀(ν)` into itself. -/
theorem kernelOpL2_mapsTo_L2Zero {F : Lp ℝ 2 ν} (hF : F ∈ L2Zero ℝ ν) :
    kernelOpL2 π ν hinv F ∈ L2Zero ℝ ν := by
  rw [mem_L2Zero_iff] at hF ⊢
  rw [integral_kernelOpL2, hF]

variable (π ν) in
/-- **The Markov operator on `L²₀(ν)`**, the restriction of `kernelOpL2`. -/
def kernelOp₀ : L2Zero ℝ ν →L[ℝ] L2Zero ℝ ν :=
  ((kernelOpL2 π ν hinv).comp (L2Zero ℝ ν).subtypeL).codRestrict (L2Zero ℝ ν)
    fun f => kernelOpL2_mapsTo_L2Zero hinv f.2

/-- `P f(x) = ∫ f dπ(x)` a.e., for `f ∈ L²₀(ν)`. -/
theorem coeFn_kernelOp₀ (f : L2Zero ℝ ν) :
    ((kernelOp₀ π ν hinv f : Lp ℝ 2 ν) : X → ℝ) =ᵐ[ν] kernelIntegral π (f : X → ℝ) :=
  coeFn_kernelOpL2 hinv f

/-- **(0) The adjoint of `transferOp₀` is the Markov operator on `L²₀(ν)`.** -/
theorem adjoint_transferOp₀ :
    ContinuousLinearMap.adjoint (transferOp₀ π ν hinv) = kernelOp₀ π ν hinv := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [Submodule.coe_inner, Submodule.coe_inner]
  change ⟪kernelOpL2 π ν hinv (f : Lp ℝ 2 ν), (g : Lp ℝ 2 ν)⟫_ℝ
    = ⟪(f : Lp ℝ 2 ν), Markov.densityActionL2 π ν hinv (g : Lp ℝ 2 ν)⟫_ℝ
  rw [kernelOpL2, ContinuousLinearMap.adjoint_inner_left]

/-- `⟪Tx, x⟫ = ∫ x (Px) dν` for `x ∈ L²₀(ν)`. -/
theorem inner_transferOp₀_self_eq (x : L2Zero ℝ ν) :
    ⟪transferOp₀ π ν hinv x, x⟫_ℝ =
      ∫ s, (x : X → ℝ) s * kernelIntegral π (x : X → ℝ) s ∂ν := by
  rw [← integral_transfer_mul_self_coe hinv x]
  exact integral_transfer_mul_eq_integral_mul_kernelIntegral hinv (Lp.memLp _) (Lp.memLp _)

/-- `‖Px‖² = ∫ (Px)² dν` for `x ∈ L²₀(ν)`. -/
theorem norm_adjoint_transferOp₀_sq (x : L2Zero ℝ ν) :
    ‖ContinuousLinearMap.adjoint (transferOp₀ π ν hinv) x‖ ^ 2 =
      ∫ s, kernelIntegral π (x : X → ℝ) s ^ 2 ∂ν := by
  rw [adjoint_transferOp₀, Submodule.coe_norm, norm_sq_eq_integral_sq]
  exact integral_congr_ae ((coeFn_kernelOp₀ hinv x).mono fun s hs => by simp only [hs])

end KernelOp

/-! ## (0) for an EGF policy: `P f = ∑ᵢ αᵢ f∘Φᵢ` -/

section Policy

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {π : Kernel X X} {ν : Measure X}
  {Φ : Fin p → X → X} {α : Fin p → X → ℝ}

/-- A `ν`-a.e. property holds at every `Φᵢ x` of positive weight, for `ν`-a.e. `x`, when
`νπ = ν`: no nonsingularity of the moves is needed. -/
theorem IsEGFPolicy.ae_forall_of_ae (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν) {P : X → Prop}
    (h : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂ν, ∀ i, α i x ≠ 0 → P (Φ i x) := by
  set N := toMeasurable ν {x | ¬ P x} with hN
  have hN0 : ν N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have h' : ∀ᵐ x ∂ν, x ∉ N := by
    refine ae_iff.2 ?_
    simp only [not_not]
    exact hN0
  filter_upwards [dirichlet_ae_ae_kernel_of_bind_eq hinv h'] with x hx i hi
  have hx0 : π x N = 0 := by
    have h0 := ae_iff.1 hx
    simp only [not_not] at h0
    exact h0
  rw [hπ.apply_set x hNm, Finset.sum_eq_zero_iff] at hx0
  have h1 := hx0 i (Finset.mem_univ i)
  by_contra hP
  have hmem : Φ i x ∈ N := subset_toMeasurable _ _ hP
  rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at h1
  exact hi (le_antisymm h1 (hπ.weight_nonneg i x))

/-- **(0) `∫ f dπ(x) = ∑ᵢ αᵢ(x) f(Φᵢ x)`** for `ν`-a.e. `x`, when `νπ = ν` (compare
`IsEGFPolicy.integral_ae_eq_sum`, `EGF/Alpha/Invariance.lean:535`, which asks every move to be
nonsingular for `ν` instead). -/
theorem IsEGFPolicy.kernelIntegral_ae_eq_sum (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν)
    {f : X → ℝ} (hf : AEStronglyMeasurable f ν) :
    kernelIntegral π f =ᵐ[ν] fun x => ∑ i, α i x * f (Φ i x) := by
  have hstrong : ∀ {g : X → ℝ}, StronglyMeasurable g → ∀ x,
      kernelIntegral π g x = ∑ i, α i x * g (Φ i x) := by
    intro g hg x
    rw [kernelIntegral, hπ.apply_eq x, integral_finsetSum_measure fun i _ =>
      (integrable_dirac' hg enorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac' _ _ hg, ENNReal.toReal_ofReal (hπ.weight_nonneg i x),
      smul_eq_mul]
  filter_upwards [kernelIntegral_congr_ae hinv hf.ae_eq_mk,
    hπ.ae_forall_of_ae hinv hf.ae_eq_mk] with x hx1 hx2
  rw [hx1, hstrong hf.stronglyMeasurable_mk x]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : α i x = 0
  · rw [hi, zero_mul, zero_mul]
  · rw [hx2 i hi]

/-- `∫ ∑ᵢ αᵢ f∘Φᵢ dν = ∫ f dν` for `f ∈ L¹(ν)`, `νπ = ν`, with integrability. -/
theorem IsEGFPolicy.integrable_sum_and_integral_eq (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) {f : X → ℝ} (hf : Integrable f ν) :
    Integrable (fun x => ∑ i, α i x * f (Φ i x)) ν ∧
      ∫ x, ∑ i, α i x * f (Φ i x) ∂ν = ∫ x, f x ∂ν := by
  have h := integrable_kernelIntegral_and_integral_bind π (μ := ν) (f := f) (by rwa [hinv])
  have e := hπ.kernelIntegral_ae_eq_sum hinv hf.1
  refine ⟨h.1.congr e, ?_⟩
  rw [← integral_congr_ae e, ← h.2, hinv]

/-- (0) `P f = ∑ᵢ αᵢ f∘Φᵢ` on `L²(ν)`, a.e. -/
theorem IsEGFPolicy.coeFn_kernelOpL2 [IsMarkovKernel π] [IsFiniteMeasure ν]
    (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν) (F : Lp ℝ 2 ν) :
    ⇑(kernelOpL2 π ν hinv F) =ᵐ[ν] fun x => ∑ i, α i x * F (Φ i x) :=
  (EGF.coeFn_kernelOpL2 hinv F).trans (hπ.kernelIntegral_ae_eq_sum hinv (Lp.aestronglyMeasurable F))

end Policy

/-! ## (1), (2) The Dirichlet form and Mihail's form -/

section Forms

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- **The Dirichlet form** `½ ∫ ∑ᵢ αᵢ (f∘Φᵢ − f)² dν` of an EGF policy. -/
def dirForm (Φ : Fin p → X → X) (α : Fin p → X → ℝ) (ν : Measure X) (f : X → ℝ) : ℝ :=
  (1 / 2) * ∫ x, ∑ i, α i x * (f (Φ i x) - f x) ^ 2 ∂ν

/-- **Mihail's form** `½ ∫ ∑ᵢⱼ αᵢαⱼ (f∘Φᵢ − f∘Φⱼ)² dν` of an EGF policy. -/
def varForm (Φ : Fin p → X → X) (α : Fin p → X → ℝ) (ν : Measure X) (f : X → ℝ) : ℝ :=
  (1 / 2) * ∫ x, ∑ i, ∑ j, α i x * α j x * (f (Φ i x) - f (Φ j x)) ^ 2 ∂ν

/-- The Dirichlet form ignores constants. -/
theorem dirForm_sub_const (Φ : Fin p → X → X) (α : Fin p → X → ℝ) (ν : Measure X) (f : X → ℝ)
    (a : ℝ) : dirForm Φ α ν (fun x => f x - a) = dirForm Φ α ν f := by
  simp only [dirForm, sub_sub_sub_cancel_right]

/-- Mihail's form ignores constants. -/
theorem varForm_sub_const (Φ : Fin p → X → X) (α : Fin p → X → ℝ) (ν : Measure X) (f : X → ℝ)
    (a : ℝ) : varForm Φ α ν (fun x => f x - a) = varForm Φ α ν f := by
  simp only [varForm, sub_sub_sub_cancel_right]

/-- The Dirichlet form depends on `f` through its class, for nonsingular moves. -/
theorem dirForm_congr_ae {Φ : Fin p → X → X} (α : Fin p → X → ℝ) {ν : Measure X}
    (hΦ : ∀ i, Measure.QuasiMeasurePreserving (Φ i) ν ν) {f g : X → ℝ} (h : f =ᵐ[ν] g) :
    dirForm Φ α ν f = dirForm Φ α ν g := by
  have h2 : ∀ i, (fun x => f (Φ i x)) =ᵐ[ν] fun x => g (Φ i x) := fun i => (hΦ i).ae_eq_comp h
  rw [dirForm, dirForm]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h, ae_all_iff.2 h2] with x hx1 hx2
  simp only [hx1, hx2]

/-- Mihail's form depends on `f` through its class, for nonsingular moves. -/
theorem varForm_congr_ae {Φ : Fin p → X → X} (α : Fin p → X → ℝ) {ν : Measure X}
    (hΦ : ∀ i, Measure.QuasiMeasurePreserving (Φ i) ν ν) {f g : X → ℝ} (h : f =ᵐ[ν] g) :
    varForm Φ α ν f = varForm Φ α ν g := by
  have h2 : ∀ i, (fun x => f (Φ i x)) =ᵐ[ν] fun x => g (Φ i x) := fun i => (hΦ i).ae_eq_comp h
  rw [varForm, varForm]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 h2] with x hx2
  simp only [hx2]

/-- `∑ᵢ aᵢ (uᵢ − t)² = ∑ᵢ aᵢuᵢ² − 2t ∑ᵢ aᵢuᵢ + t²` when `∑ᵢ aᵢ = 1`. -/
theorem dirichlet_sum_mul_sub_sq_eq {a u : Fin p → ℝ} (ha : ∑ i, a i = 1) (t : ℝ) :
    ∑ i, a i * (u i - t) ^ 2 = ∑ i, a i * u i ^ 2 - 2 * (t * ∑ i, a i * u i) + t ^ 2 := by
  have h : ∀ i, a i * (u i - t) ^ 2 = a i * u i ^ 2 - 2 * t * (a i * u i) + a i * t ^ 2 :=
    fun i => by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ha]
  ring

/-- `∑ᵢⱼ aᵢaⱼ (uᵢ − uⱼ)² = 2 ∑ᵢ aᵢuᵢ² − 2 (∑ᵢ aᵢuᵢ)²` when `∑ᵢ aᵢ = 1`. -/
theorem dirichlet_sum_sum_mul_sub_sq_eq {a u : Fin p → ℝ} (ha : ∑ i, a i = 1) :
    ∑ i, ∑ j, a i * a j * (u i - u j) ^ 2
      = 2 * ∑ i, a i * u i ^ 2 - 2 * (∑ i, a i * u i) ^ 2 := by
  rw [Finset.sum_comm]
  have h : ∀ j, ∑ i, a i * a j * (u i - u j) ^ 2
      = a j * ∑ i, a i * u i ^ 2 - 2 * (∑ i, a i * u i) * (a j * u j) + a j * u j ^ 2 := by
    intro j
    have e : ∀ i, a i * a j * (u i - u j) ^ 2 = a j * (a i * (u i - u j) ^ 2) := fun i => by ring
    simp_rw [e]
    rw [← Finset.mul_sum, dirichlet_sum_mul_sub_sq_eq ha]
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ha, ← Finset.mul_sum]
  ring

variable {π : Kernel X X} {ν : Measure X} {Φ : Fin p → X → X} {α : Fin p → X → ℝ}

/-- `P f ∈ L²(ν)` for `f ∈ L²(ν)`, in the formula `∑ᵢ αᵢ f∘Φᵢ`. -/
theorem IsEGFPolicy.memLp_two_sum [IsFiniteMeasure ν] (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) {f : X → ℝ} (hf : MemLp f 2 ν) :
    MemLp (fun x => ∑ i, α i x * f (Φ i x)) 2 ν := by
  haveI := hπ.isMarkovKernel
  exact (memLp_two_kernelIntegral hinv hf).ae_eq (hπ.kernelIntegral_ae_eq_sum hinv hf.1)

/-- The integrand of the Dirichlet form is integrable for `f ∈ L²(ν)`. -/
theorem IsEGFPolicy.integrable_dirForm [IsFiniteMeasure ν] (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) {f : X → ℝ} (hf : MemLp f 2 ν) :
    Integrable (fun x => ∑ i, α i x * (f (Φ i x) - f x) ^ 2) ν := by
  have h1 := (hπ.integrable_sum_and_integral_eq hinv hf.integrable_sq).1
  have h2 : Integrable (fun x => f x * ∑ i, α i x * f (Φ i x)) ν :=
    hf.integrable_mul (hπ.memLp_two_sum hinv hf)
  refine ((h1.sub (h2.const_mul 2)).add hf.integrable_sq).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  exact (dirichlet_sum_mul_sub_sq_eq (hπ.weight_sum x) (f x)).symm

/-- **(1) F4, the first identity**, for any EGF policy and any finite invariant `ν`:
`∫ f² dν − ∫ f · ∑ᵢ αᵢ f∘Φᵢ dν = ½ ∫ ∑ᵢ αᵢ (f∘Φᵢ − f)² dν` for `f ∈ L²(ν)`. No reversibility, no
invertibility nor nonsingularity of the moves, and no relation to `λ`. -/
theorem IsEGFPolicy.integral_sq_sub_eq_dirForm [IsFiniteMeasure ν] (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) {f : X → ℝ} (hf : MemLp f 2 ν) :
    ∫ x, f x ^ 2 ∂ν - ∫ x, f x * ∑ i, α i x * f (Φ i x) ∂ν = dirForm Φ α ν f := by
  obtain ⟨h1, e1⟩ := hπ.integrable_sum_and_integral_eq hinv hf.integrable_sq
  have h2 : Integrable (fun x => f x * ∑ i, α i x * f (Φ i x)) ν :=
    hf.integrable_mul (hπ.memLp_two_sum hinv hf)
  have h3 : Integrable (fun x => 2 * (f x * ∑ i, α i x * f (Φ i x))) ν := h2.const_mul 2
  have h4 : Integrable (fun x => ∑ i, α i x * f (Φ i x) ^ 2
      - 2 * (f x * ∑ i, α i x * f (Φ i x))) ν := h1.sub h3
  have e : ∫ x, ∑ i, α i x * (f (Φ i x) - f x) ^ 2 ∂ν
      = ∫ x, f x ^ 2 ∂ν - 2 * (∫ x, f x * ∑ i, α i x * f (Φ i x) ∂ν) + ∫ x, f x ^ 2 ∂ν := by
    simp_rw [fun x => dirichlet_sum_mul_sub_sq_eq (u := fun i => f (Φ i x)) (hπ.weight_sum x) (f x)]
    rw [integral_add h4 hf.integrable_sq, integral_sub h1 h3, e1, integral_const_mul]
  rw [dirForm, e]
  ring

/-- The integrand of Mihail's form is integrable for `f ∈ L²(ν)`. -/
theorem IsEGFPolicy.integrable_varForm [IsFiniteMeasure ν] (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) {f : X → ℝ} (hf : MemLp f 2 ν) :
    Integrable (fun x => ∑ i, ∑ j, α i x * α j x * (f (Φ i x) - f (Φ j x)) ^ 2) ν := by
  have h1 := (hπ.integrable_sum_and_integral_eq hinv hf.integrable_sq).1
  have h2 := (hπ.memLp_two_sum hinv hf).integrable_sq
  refine ((h1.const_mul 2).sub (h2.const_mul 2)).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply]
  exact (dirichlet_sum_sum_mul_sub_sq_eq (hπ.weight_sum x)).symm

/-- **(2) F4, the second identity (Mihail)**, for any EGF policy and any finite invariant `ν`:
`∫ f² dν − ∫ (∑ᵢ αᵢ f∘Φᵢ)² dν = ½ ∫ ∑ᵢⱼ αᵢαⱼ (f∘Φᵢ − f∘Φⱼ)² dν` for `f ∈ L²(ν)`. -/
theorem IsEGFPolicy.integral_sq_sub_eq_varForm [IsFiniteMeasure ν] (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) {f : X → ℝ} (hf : MemLp f 2 ν) :
    ∫ x, f x ^ 2 ∂ν - ∫ x, (∑ i, α i x * f (Φ i x)) ^ 2 ∂ν = varForm Φ α ν f := by
  obtain ⟨h1, e1⟩ := hπ.integrable_sum_and_integral_eq hinv hf.integrable_sq
  have h2 := (hπ.memLp_two_sum hinv hf).integrable_sq
  have e : ∫ x, ∑ i, ∑ j, α i x * α j x * (f (Φ i x) - f (Φ j x)) ^ 2 ∂ν
      = 2 * (∫ x, f x ^ 2 ∂ν) - 2 * ∫ x, (∑ i, α i x * f (Φ i x)) ^ 2 ∂ν := by
    simp_rw [fun x => dirichlet_sum_sum_mul_sub_sq_eq (u := fun i => f (Φ i x)) (hπ.weight_sum x)]
    rw [integral_sub (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul, e1]
  rw [varForm, e]
  ring

/-- **(1) in operator form** on `L²₀(ν)`: `‖x‖² − ⟪Tx, x⟫ = dirForm Φ α ν x`, `T` the paper's
transfer relative to `ν`. -/
theorem IsEGFPolicy.norm_sq_sub_inner_transferOp₀ [IsMarkovKernel π] [IsFiniteMeasure ν]
    (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν) (x : L2Zero ℝ ν) :
    ‖x‖ ^ 2 - ⟪transferOp₀ π ν hinv x, x⟫_ℝ = dirForm Φ α ν (x : X → ℝ) := by
  rw [← hπ.integral_sq_sub_eq_dirForm hinv (Lp.memLp _), inner_transferOp₀_self_eq,
    Submodule.coe_norm, norm_sq_eq_integral_sq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hπ.kernelIntegral_ae_eq_sum hinv
    (Lp.aestronglyMeasurable (x : Lp ℝ 2 ν))] with s hs
  simp only [hs]

/-- **(2) in operator form** on `L²₀(ν)`: `‖x‖² − ‖Px‖² = varForm Φ α ν x`, `P = T*`. -/
theorem IsEGFPolicy.norm_sq_sub_norm_adjoint_sq [IsMarkovKernel π] [IsFiniteMeasure ν]
    (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν) (x : L2Zero ℝ ν) :
    ‖x‖ ^ 2 - ‖ContinuousLinearMap.adjoint (transferOp₀ π ν hinv) x‖ ^ 2
      = varForm Φ α ν (x : X → ℝ) := by
  rw [← hπ.integral_sq_sub_eq_varForm hinv (Lp.memLp _), norm_adjoint_transferOp₀_sq,
    Submodule.coe_norm, norm_sq_eq_integral_sq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hπ.kernelIntegral_ae_eq_sum hinv
    (Lp.aestronglyMeasurable (x : Lp ℝ 2 ν))] with s hs
  simp only [hs]

/-- For constant weights and moves preserving `μ` (not assumed invertible), `P` is `markovOp₀`. -/
theorem kernelOp₀_egfKernelConst {μ : Measure X} [IsFiniteMeasure μ] {w : Fin p → ℝ}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    haveI := isMarkovKernel_egfKernelConst hΦ hw0 hw1
    kernelOp₀ (egfKernelConst w hΦ) μ (bind_egfKernelConst hΦ hw0 hw1) = markovOp₀ ℝ w hΦ := by
  haveI := isMarkovKernel_egfKernelConst hΦ hw0 hw1
  ext1 f
  refine Subtype.ext (Lp.ext ?_)
  rw [coe_markovOp₀_apply]
  refine ((isEGFPolicy_egfKernelConst hΦ hw0 hw1).coeFn_kernelOpL2
    (bind_egfKernelConst hΦ hw0 hw1) f).trans ?_
  filter_upwards [coeFn_markovOp w hΦ (f : Lp ℝ 2 μ)] with x hx
  rw [hx]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- (1) for `P_w` on `L²₀(λ)`: `‖y‖² − ⟪P_w y, y⟫ = dirForm Φ w λ y`. -/
theorem norm_sq_sub_inner_markovOp₀ {μ : Measure X} [IsFiniteMeasure μ] {w : Fin p → ℝ}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (y : L2Zero ℝ μ) :
    ‖y‖ ^ 2 - ⟪markovOp₀ ℝ w hΦ y, y⟫_ℝ = dirForm Φ (fun i _ => w i) μ (y : X → ℝ) := by
  haveI := isMarkovKernel_egfKernelConst hΦ hw0 hw1
  rw [← (isEGFPolicy_egfKernelConst hΦ hw0 hw1).norm_sq_sub_inner_transferOp₀
    (bind_egfKernelConst hΦ hw0 hw1) y, ← kernelOp₀_egfKernelConst hΦ hw0 hw1,
    ← adjoint_transferOp₀, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- (2) for `P_w` on `L²₀(λ)`: `‖y‖² − ‖P_w y‖² = varForm Φ w λ y`. -/
theorem norm_sq_sub_norm_markovOp₀_sq {μ : Measure X} [IsFiniteMeasure μ] {w : Fin p → ℝ}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (y : L2Zero ℝ μ) :
    ‖y‖ ^ 2 - ‖markovOp₀ ℝ w hΦ y‖ ^ 2 = varForm Φ (fun i _ => w i) μ (y : X → ℝ) := by
  haveI := isMarkovKernel_egfKernelConst hΦ hw0 hw1
  rw [← (isEGFPolicy_egfKernelConst hΦ hw0 hw1).norm_sq_sub_norm_adjoint_sq
    (bind_egfKernelConst hΦ hw0 hw1) y, ← kernelOp₀_egfKernelConst hΦ hw0 hw1,
    ← adjoint_transferOp₀]

end Forms

/-! ## Two-sided bounds of `λ̂` by `λ` -/

section Density

variable {X : Type*} [MeasurableSpace X] {lam ν : Measure X} [IsFiniteMeasure lam]
  [IsFiniteMeasure ν] {m M : ℝ}

omit [IsFiniteMeasure ν] in
/-- `ν ≤ Mλ` bounds the density of `ν` by `M`, `λ`-a.e. -/
theorem dirichlet_ae_rnDeriv_le (hup : ν ≤ ENNReal.ofReal M • lam) :
    ∀ᵐ x ∂lam, ν.rnDeriv lam x ≤ ENNReal.ofReal M := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν lam)
    fun s _ _ => ?_
  rw [setLIntegral_const]
  exact (Measure.setLIntegral_rnDeriv_le s).trans (hup s)

/-- `mλ ≤ ν ≪ λ` bounds the density of `ν` below by `m`, `λ`-a.e. -/
theorem dirichlet_ae_le_rnDeriv (hac : ν ≪ lam) (hlow : ENNReal.ofReal m • lam ≤ ν) :
    ∀ᵐ x ∂lam, ENNReal.ofReal m ≤ ν.rnDeriv lam x := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s _ _ => ?_
  rw [setLIntegral_const, Measure.setLIntegral_rnDeriv hac]
  exact hlow s

omit [IsFiniteMeasure lam] [IsFiniteMeasure ν] in
/-- `mλ ≤ ν`, `m > 0`: `λ ≪ ν`. -/
theorem dirichlet_lam_ac (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν) :
    lam ≪ ν := fun s hs => by
  have h := hlow s
  rw [hs, Measure.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.1 (le_antisymm h zero_le)).resolve_left (ENNReal.ofReal_pos.2 hm).ne'

/-- The real density `ρ = dν/dλ` lies in `[m, M]`, `λ`-a.e. (`m > 0`). -/
theorem dirichlet_ae_toReal_rnDeriv_mem (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) :
    ∀ᵐ x ∂lam, m ≤ (ν.rnDeriv lam x).toReal ∧ (ν.rnDeriv lam x).toReal ≤ M := by
  filter_upwards [dirichlet_ae_rnDeriv_le hup,
    dirichlet_ae_le_rnDeriv (Measure.absolutelyContinuous_of_le_smul hup) hlow] with x h1 h2
  have h3 : ν.rnDeriv lam x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have h4 : m ≤ (ν.rnDeriv lam x).toReal := (ENNReal.ofReal_le_iff_le_toReal h3).1 h2
  refine ⟨h4, ?_⟩
  have hM : 0 < M := by
    by_contra hM
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hM)] at h1
    rw [le_antisymm h1 zero_le, ENNReal.toReal_zero] at h4
    linarith
  exact ENNReal.toReal_le_of_le_ofReal hM.le h1

omit [IsFiniteMeasure lam] [IsFiniteMeasure ν] in
/-- `L²(ν) ⊆ L²(λ)` when `mλ ≤ ν`, `m > 0`. -/
theorem dirichlet_memLp_of_ofReal_smul_le (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    {f : X → ℝ} (hf : MemLp f 2 ν) : MemLp f 2 lam := by
  have h0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  refine hf.of_measure_le_smul (ENNReal.inv_ne_top.2 h0) ?_
  calc lam = (ENNReal.ofReal m)⁻¹ • (ENNReal.ofReal m • lam) := by
        rw [smul_smul, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_smul]
    _ ≤ (ENNReal.ofReal m)⁻¹ • ν := by gcongr

omit [IsFiniteMeasure lam] [IsFiniteMeasure ν] in
/-- `L²(λ) ⊆ L²(ν)` when `ν ≤ Mλ`. -/
theorem dirichlet_memLp_of_le_ofReal_smul (hup : ν ≤ ENNReal.ofReal M • lam) {f : X → ℝ}
    (hf : MemLp f 2 lam) : MemLp f 2 ν :=
  hf.of_measure_le_smul ENNReal.ofReal_ne_top hup

/-- **The variance comparison** `Var_ν x ≤ M Var_λ x`, on classes: every `x ∈ L²₀(ν)` is
`y + a` `λ`-a.e. with `y ∈ L²₀(λ)`, `a = ⨍ x dλ`, and `‖x‖²_ν ≤ M ‖y‖²_λ`
(`∫ x² dν ≤ ∫ (x − a)² dν`, `x` having `ν`-mean zero). -/
theorem exists_centered_of_bounds (hm : 0 < m) (hM : 0 ≤ M) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) (x : L2Zero ℝ ν) :
    ∃ (y : L2Zero ℝ lam) (a : ℝ), ((y : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] (fun s => (x : X → ℝ) s - a) ∧
      ‖x‖ ^ 2 ≤ M * ‖y‖ ^ 2 := by
  set f : X → ℝ := ((x : Lp ℝ 2 ν) : X → ℝ) with hf
  have hfν : MemLp f 2 ν := Lp.memLp _
  have hfl : MemLp f 2 lam := dirichlet_memLp_of_ofReal_smul_le hm hlow hfν
  set a : ℝ := ⨍ s, f s ∂lam with ha
  have hgl : MemLp (fun s => f s - a) 2 lam := hfl.sub (memLp_const a)
  have hgν : MemLp (fun s => f s - a) 2 ν := hfν.sub (memLp_const a)
  refine ⟨⟨hgl.toLp _, toLp_mem_L2Zero hgl (integral_sub_average lam f)⟩, a, hgl.coeFn_toLp, ?_⟩
  have h0 : ∫ s, f s ∂ν = 0 := mem_L2Zero_iff.1 x.2
  have hfi : Integrable f ν := hfν.integrable (by norm_num)
  have h1 : ‖x‖ ^ 2 = ∫ s, f s ^ 2 ∂ν := by rw [Submodule.coe_norm, norm_sq_eq_integral_sq]
  have h2 : ∫ s, (f s - a) ^ 2 ∂ν = ∫ s, f s ^ 2 ∂ν + a ^ 2 * ν.real Set.univ := by
    have e : ∀ s, (f s - a) ^ 2 = f s ^ 2 - 2 * a * f s + a ^ 2 := fun s => by ring
    have i1 : Integrable (fun s => 2 * a * f s) ν := hfi.const_mul _
    have i2 : Integrable (fun s => f s ^ 2 - 2 * a * f s) ν := hfν.integrable_sq.sub i1
    simp_rw [e]
    rw [integral_add i2 (integrable_const _), integral_sub hfν.integrable_sq i1,
      integral_const_mul, h0, integral_const, smul_eq_mul]
    ring
  have h3 : ∫ s, (f s - a) ^ 2 ∂ν ≤ M * ∫ s, (f s - a) ^ 2 ∂lam := by
    have h := integral_mono_measure hup (ae_of_all _ fun s => sq_nonneg (f s - a))
      (hgl.integrable_sq.smul_measure ENNReal.ofReal_ne_top)
    rwa [integral_smul_measure, ENNReal.toReal_ofReal hM, smul_eq_mul] at h
  have h4 : ‖(⟨hgl.toLp _, toLp_mem_L2Zero hgl (integral_sub_average lam f)⟩ : L2Zero ℝ lam)‖ ^ 2
      = ∫ s, (f s - a) ^ 2 ∂lam := by
    rw [Submodule.coe_norm, norm_sq_eq_integral_sq]
    exact integral_congr_ae (hgl.coeFn_toLp.mono fun s hs => by simp only [hs])
  rw [h4, h1]
  have h5 : 0 ≤ a ^ 2 * ν.real Set.univ := mul_nonneg (sq_nonneg _) measureReal_nonneg
  linarith

omit [IsFiniteMeasure lam] in
/-- `ν ≤ Mλ` with `M ≤ 0` forces `ν = 0`, so `L²₀(ν)` is trivial. -/
theorem dirichlet_norm_eq_zero_of_le_smul_nonpos (hM : M ≤ 0) (hup : ν ≤ ENNReal.ofReal M • lam)
    (x : L2Zero ℝ ν) : ‖x‖ = 0 := by
  have h0 : ν = 0 := by
    rw [ENNReal.ofReal_of_nonpos hM, zero_smul] at hup
    exact le_antisymm hup (Measure.zero_le ν)
  subst h0
  have h := norm_sq_eq_integral_sq (x : Lp ℝ 2 (0 : Measure X))
  rw [integral_zero_measure] at h
  exact pow_eq_zero_iff two_ne_zero |>.1 h

end Density

/-! ## (3) F5: comparison with constant weights -/

section Comparison

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {π : Kernel X X} {lam ν : Measure X}
  [IsFiniteMeasure lam] [IsFiniteMeasure ν] {Φ : Fin p → X → X} {α : Fin p → X → ℝ}
  {w : Fin p → ℝ} {m M c κ : ℝ}

omit [IsFiniteMeasure lam] [IsFiniteMeasure ν] in
/-- The Dirichlet form is non-negative. -/
theorem IsEGFPolicy.dirForm_nonneg (hπ : IsEGFPolicy π Φ α) (f : X → ℝ) : 0 ≤ dirForm Φ α ν f :=
  mul_nonneg (by norm_num) (integral_nonneg fun x => Finset.sum_nonneg fun i _ =>
    mul_nonneg (hπ.weight_nonneg i x) (sq_nonneg _))

omit [IsFiniteMeasure lam] [IsFiniteMeasure ν] in
/-- Mihail's form is non-negative. -/
theorem IsEGFPolicy.varForm_nonneg (hπ : IsEGFPolicy π Φ α) (f : X → ℝ) : 0 ≤ varForm Φ α ν f :=
  mul_nonneg (by norm_num) (integral_nonneg fun x => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hπ.weight_nonneg i x) (hπ.weight_nonneg j x)) (sq_nonneg _))

/-- **The comparison of Dirichlet forms, sharp constant**: `κ wᵢ ≤ ρ αᵢ` `λ`-a.e., `ρ = dν/dλ`,
gives `κ · dirForm Φ w λ f ≤ dirForm Φ α ν f` for `f ∈ L²(ν)`. -/
theorem IsEGFPolicy.mul_dirForm_le (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν)
    (hac : ν ≪ lam) (hκ0 : 0 ≤ κ) (hw0 : ∀ i, 0 ≤ w i)
    (hκ : ∀ᵐ x ∂lam, ∀ i, κ * w i ≤ (ν.rnDeriv lam x).toReal * α i x) {f : X → ℝ}
    (hf : MemLp f 2 ν) : κ * dirForm Φ (fun i _ => w i) lam f ≤ dirForm Φ α ν f := by
  have hG := hπ.integrable_dirForm hinv hf
  have hG' := (integrable_rnDeriv_smul_iff hac).2 hG
  have h : κ * ∫ x, ∑ i, w i * (f (Φ i x) - f x) ^ 2 ∂lam
      ≤ ∫ x, ∑ i, α i x * (f (Φ i x) - f x) ^ 2 ∂ν := by
    rw [← integral_rnDeriv_smul hac, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg hκ0
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _))) hG' ?_
    filter_upwards [hκ] with x hx
    simp only [smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx i) (sq_nonneg _)
  simp only [dirForm]
  linarith

/-- **The comparison of Mihail's forms, sharp constant**: `κ wᵢwⱼ ≤ ρ αᵢαⱼ` `λ`-a.e. gives
`κ · varForm Φ w λ f ≤ varForm Φ α ν f` for `f ∈ L²(ν)`. -/
theorem IsEGFPolicy.mul_varForm_le (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν)
    (hac : ν ≪ lam) (hκ0 : 0 ≤ κ) (hw0 : ∀ i, 0 ≤ w i)
    (hκ : ∀ᵐ x ∂lam, ∀ i j, κ * (w i * w j) ≤ (ν.rnDeriv lam x).toReal * (α i x * α j x))
    {f : X → ℝ} (hf : MemLp f 2 ν) :
    κ * varForm Φ (fun i _ => w i) lam f ≤ varForm Φ α ν f := by
  have hG := hπ.integrable_varForm hinv hf
  have hG' := (integrable_rnDeriv_smul_iff hac).2 hG
  have h : κ * ∫ x, ∑ i, ∑ j, w i * w j * (f (Φ i x) - f (Φ j x)) ^ 2 ∂lam
      ≤ ∫ x, ∑ i, ∑ j, α i x * α j x * (f (Φ i x) - f (Φ j x)) ^ 2 ∂ν := by
    rw [← integral_rnDeriv_smul hac, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg hκ0
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hw0 i) (hw0 j)) (sq_nonneg _))) hG' ?_
    filter_upwards [hκ] with x hx
    simp only [smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc κ, ← mul_assoc (ν.rnDeriv lam x).toReal]
    exact mul_le_mul_of_nonneg_right (hx i j) (sq_nonneg _)
  simp only [varForm]
  linarith

/-- `αᵢ ≥ c wᵢ` and `ρ ≥ m` give `ρ αᵢ ≥ (c m) wᵢ`. -/
theorem IsEGFPolicy.ae_mul_le_rnDeriv_mul (hπ : IsEGFPolicy π Φ α) (hm : 0 < m)
    (hlow : ENNReal.ofReal m • lam ≤ ν) (hup : ν ≤ ENNReal.ofReal M • lam)
    (hc : ∀ i x, c * w i ≤ α i x) :
    ∀ᵐ x ∂lam, ∀ i, c * m * w i ≤ (ν.rnDeriv lam x).toReal * α i x := by
  filter_upwards [dirichlet_ae_toReal_rnDeriv_mem hm hlow hup] with x hx i
  calc c * m * w i = m * (c * w i) := by ring
    _ ≤ m * α i x := mul_le_mul_of_nonneg_left (hc i x) hm.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hx.1 (hπ.weight_nonneg i x)

/-- `αᵢ ≥ c wᵢ ≥ 0` and `ρ ≥ m` give `ρ αᵢαⱼ ≥ (c² m) wᵢwⱼ`. -/
theorem IsEGFPolicy.ae_mul_le_rnDeriv_mul_mul (hπ : IsEGFPolicy π Φ α) (hm : 0 < m)
    (hlow : ENNReal.ofReal m • lam ≤ ν) (hup : ν ≤ ENNReal.ofReal M • lam) (hc0 : 0 ≤ c)
    (hw0 : ∀ i, 0 ≤ w i) (hc : ∀ i x, c * w i ≤ α i x) :
    ∀ᵐ x ∂lam, ∀ i j, c ^ 2 * m * (w i * w j) ≤ (ν.rnDeriv lam x).toReal * (α i x * α j x) := by
  filter_upwards [dirichlet_ae_toReal_rnDeriv_mem hm hlow hup] with x hx i j
  calc c ^ 2 * m * (w i * w j) = m * ((c * w i) * (c * w j)) := by ring
    _ ≤ m * (α i x * α j x) := mul_le_mul_of_nonneg_left (mul_le_mul (hc i x) (hc j x)
        (mul_nonneg hc0 (hw0 j)) (hπ.weight_nonneg i x)) hm.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hx.1
        (mul_nonneg (hπ.weight_nonneg i x) (hπ.weight_nonneg j x))

/-- **(3) F5, the comparison of Dirichlet forms**: `c m · dirForm Φ w λ ≤ dirForm Φ α λ̂`. -/
theorem IsEGFPolicy.mul_dirForm_le_of_bounds (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν)
    (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν) (hup : ν ≤ ENNReal.ofReal M • lam)
    (hc0 : 0 ≤ c) (hw0 : ∀ i, 0 ≤ w i) (hc : ∀ i x, c * w i ≤ α i x) {f : X → ℝ}
    (hf : MemLp f 2 ν) : c * m * dirForm Φ (fun i _ => w i) lam f ≤ dirForm Φ α ν f :=
  hπ.mul_dirForm_le hinv (Measure.absolutelyContinuous_of_le_smul hup) (mul_nonneg hc0 hm.le) hw0
    (hπ.ae_mul_le_rnDeriv_mul hm hlow hup hc) hf

/-- **(3) F5, the comparison of Mihail's forms**: `c² m · varForm Φ w λ ≤ varForm Φ α λ̂`. -/
theorem IsEGFPolicy.mul_varForm_le_of_bounds (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν)
    (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν) (hup : ν ≤ ENNReal.ofReal M • lam)
    (hc0 : 0 ≤ c) (hw0 : ∀ i, 0 ≤ w i) (hc : ∀ i x, c * w i ≤ α i x) {f : X → ℝ}
    (hf : MemLp f 2 ν) : c ^ 2 * m * varForm Φ (fun i _ => w i) lam f ≤ varForm Φ α ν f :=
  hπ.mul_varForm_le hinv (Measure.absolutelyContinuous_of_le_smul hup)
    (mul_nonneg (sq_nonneg c) hm.le) hw0 (hπ.ae_mul_le_rnDeriv_mul_mul hm hlow hup hc0 hw0 hc) hf

variable [IsMarkovKernel π]

/-- **(3) one-sided, sharp constant**: `κ wᵢ ≤ ρ αᵢ` a.e. and `ρ ≤ M` give
`1 − κ/M (1 − g)`: the gap is at least `κ/M` times `P_w`'s, `κ = inf ρ αᵢ/wᵢ`, `M = sup ρ`. -/
theorem IsEGFPolicy.oneSidedGap_transferOp₀_of_rnDeriv (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) (hκ0 : 0 ≤ κ)
    (hκ : ∀ᵐ x ∂lam, ∀ i, κ * w i ≤ (ν.rnDeriv lam x).toReal * α i x) {g : ℝ}
    (hg : OneSidedGap (markovOp₀ ℝ w hΦ) g) :
    OneSidedGap (transferOp₀ π ν hinv) (1 - κ / M * (1 - g)) := by
  intro x
  rw [RCLike.re_to_real]
  rcases le_or_gt M 0 with hM | hM
  · have h := dirichlet_norm_eq_zero_of_le_smul_nonpos hM hup x
    have h1 := real_inner_le_norm (transferOp₀ π ν hinv x) x
    rw [h, mul_zero] at h1
    rw [h]
    simpa using h1
  have hD := hπ.norm_sq_sub_inner_transferOp₀ hinv x
  obtain ⟨y, a, hy, hxy⟩ := exists_centered_of_bounds hm hM.le hlow hup x
  have h1 := hπ.mul_dirForm_le hinv (Measure.absolutelyContinuous_of_le_smul hup) hκ0 hw0 hκ
    (Lp.memLp (x : Lp ℝ 2 ν))
  have h2 : dirForm Φ (fun i _ => w i) lam (x : X → ℝ)
      = ‖y‖ ^ 2 - ⟪markovOp₀ ℝ w hΦ y, y⟫_ℝ := by
    rw [norm_sq_sub_inner_markovOp₀ hΦ hw0 hw1 y,
      dirForm_congr_ae _ (fun i => (hΦ i).quasiMeasurePreserving) hy, dirForm_sub_const]
  have h3 := hg y
  rw [RCLike.re_to_real] at h3
  have h4 : κ * ((1 - g) * ‖y‖ ^ 2) ≤ dirForm Φ α ν (x : X → ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ0) h1
    rw [h2]; linarith
  have h5 : κ / M * (1 - g) * ‖x‖ ^ 2 ≤ dirForm Φ α ν (x : X → ℝ) := by
    rcases le_or_gt g 1 with hg1 | hg1
    · refine le_trans ?_ h4
      calc κ / M * (1 - g) * ‖x‖ ^ 2 ≤ κ / M * (1 - g) * (M * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hxy
              (mul_nonneg (div_nonneg hκ0 hM.le) (sub_nonneg.2 hg1))
        _ = κ * ((1 - g) * ‖y‖ ^ 2) := by field_simp
    · refine le_trans ?_ (hπ.dirForm_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg hκ0 hM.le) (by linarith)) (sq_nonneg _)
  have e : (1 - κ / M * (1 - g)) * ‖x‖ ^ 2 = ‖x‖ ^ 2 - κ / M * (1 - g) * ‖x‖ ^ 2 := by ring
  rw [e]
  linarith

/-- **(3) squared norm, sharp constant**: `κ wᵢwⱼ ≤ ρ αᵢαⱼ` a.e. and `ρ ≤ M` give
`‖T‖² ≤ 1 − κ/M (1 − r²)` when `‖P_w‖ ≤ r`. -/
theorem IsEGFPolicy.normGap_transferOp₀_of_rnDeriv (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) (hκ0 : 0 ≤ κ)
    (hκ : ∀ᵐ x ∂lam, ∀ i j, κ * (w i * w j) ≤ (ν.rnDeriv lam x).toReal * (α i x * α j x))
    {r : ℝ} (hr : NormGap (markovOp₀ ℝ w hΦ) r) :
    NormGap (transferOp₀ π ν hinv) (Real.sqrt (1 - κ / M * (1 - r ^ 2))) := by
  rw [← normGap_adjoint_iff]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  set P := ContinuousLinearMap.adjoint (transferOp₀ π ν hinv) with hP
  rcases le_or_gt M 0 with hM | hM
  · have h := dirichlet_norm_eq_zero_of_le_smul_nonpos hM hup x
    rw [norm_eq_zero.1 h, map_zero, norm_zero, mul_zero]
  have hD := hπ.norm_sq_sub_norm_adjoint_sq hinv x
  obtain ⟨y, a, hy, hxy⟩ := exists_centered_of_bounds hm hM.le hlow hup x
  have h1 := hπ.mul_varForm_le hinv (Measure.absolutelyContinuous_of_le_smul hup) hκ0 hw0 hκ
    (Lp.memLp (x : Lp ℝ 2 ν))
  have h2 : varForm Φ (fun i _ => w i) lam (x : X → ℝ) = ‖y‖ ^ 2 - ‖markovOp₀ ℝ w hΦ y‖ ^ 2 := by
    rw [norm_sq_sub_norm_markovOp₀_sq hΦ hw0 hw1 y,
      varForm_congr_ae _ (fun i => (hΦ i).quasiMeasurePreserving) hy, varForm_sub_const]
  have h3 : ‖markovOp₀ ℝ w hΦ y‖ ^ 2 ≤ r ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_of_opNorm_le _ hr y) 2
  have h4 : κ * ((1 - r ^ 2) * ‖y‖ ^ 2) ≤ varForm Φ α ν (x : X → ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ0) h1
    rw [h2]; linarith
  have h5 : κ / M * (1 - r ^ 2) * ‖x‖ ^ 2 ≤ varForm Φ α ν (x : X → ℝ) := by
    rcases le_or_gt (r ^ 2) 1 with hr1 | hr1
    · refine le_trans ?_ h4
      calc κ / M * (1 - r ^ 2) * ‖x‖ ^ 2 ≤ κ / M * (1 - r ^ 2) * (M * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hxy
              (mul_nonneg (div_nonneg hκ0 hM.le) (sub_nonneg.2 hr1))
        _ = κ * ((1 - r ^ 2) * ‖y‖ ^ 2) := by field_simp
    · refine le_trans ?_ (hπ.varForm_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg hκ0 hM.le) (by linarith)) (sq_nonneg _)
  have h6 : ‖P x‖ ^ 2 ≤ (Real.sqrt (1 - κ / M * (1 - r ^ 2)) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt']
    calc ‖P x‖ ^ 2 ≤ (1 - κ / M * (1 - r ^ 2)) * ‖x‖ ^ 2 := by
          have e : (1 - κ / M * (1 - r ^ 2)) * ‖x‖ ^ 2
            = ‖x‖ ^ 2 - κ / M * (1 - r ^ 2) * ‖x‖ ^ 2 := by ring
          rw [e]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 h6

/-- **(3) F5, one-sided**: `mλ ≤ λ̂ ≤ Mλ`, `αᵢ ≥ c wᵢ` and `OneSidedGap P_w g` on `L²₀(λ)` give
`OneSidedGap T (1 − (c m/M)(1 − g))` on `L²₀(λ̂)`: the one-sided gap is at least `c m/M` times
that of the constant weights. -/
theorem IsEGFPolicy.oneSidedGap_transferOp₀_of_bounds (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) (hc0 : 0 ≤ c) (hc : ∀ i x, c * w i ≤ α i x) {g : ℝ}
    (hg : OneSidedGap (markovOp₀ ℝ w hΦ) g) :
    OneSidedGap (transferOp₀ π ν hinv) (1 - c * m / M * (1 - g)) :=
  hπ.oneSidedGap_transferOp₀_of_rnDeriv hinv hΦ hw0 hw1 hm hlow hup (mul_nonneg hc0 hm.le)
    (hπ.ae_mul_le_rnDeriv_mul hm hlow hup hc) hg

/-- **(3) F5, squared norm**: `mλ ≤ λ̂ ≤ Mλ`, `αᵢ ≥ c wᵢ` and `‖P_w‖ ≤ r` on `L²₀(λ)` give
`‖T‖² ≤ 1 − (c² m/M)(1 − r²)` on `L²₀(λ̂)`. -/
theorem IsEGFPolicy.normGap_transferOp₀_of_bounds (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) (hc0 : 0 ≤ c) (hc : ∀ i x, c * w i ≤ α i x) {r : ℝ}
    (hr : NormGap (markovOp₀ ℝ w hΦ) r) :
    NormGap (transferOp₀ π ν hinv) (Real.sqrt (1 - c ^ 2 * m / M * (1 - r ^ 2))) :=
  hπ.normGap_transferOp₀_of_rnDeriv hinv hΦ hw0 hw1 hm hlow hup (mul_nonneg (sq_nonneg c) hm.le)
    (hπ.ae_mul_le_rnDeriv_mul_mul hm hlow hup hc0 hw0 hc) hr

end Comparison

/-! ## (4) The bounded-density bridge -/

section Bridge

variable {X : Type*} [MeasurableSpace X] {π : Kernel X X} {lam ν : Measure X}
  [IsFiniteMeasure lam] [IsFiniteMeasure ν] {m M : ℝ}

/-- `(φ/ρ)⁺ ν = φ⁺ λ`, `ρ = dν/dλ`, `ν ~ λ`. -/
theorem withDensity_div_rnDeriv (hνl : ν ≪ lam) (hlν : lam ≪ ν) {φ : X → ℝ}
    (hφ : AEMeasurable φ lam) :
    ν.withDensity (fun x => ENNReal.ofReal (φ x / (ν.rnDeriv lam x).toReal))
      = lam.withDensity fun x => ENNReal.ofReal (φ x) := by
  have hg : AEMeasurable (fun x => ENNReal.ofReal (φ x / (ν.rnDeriv lam x).toReal)) lam :=
    (hφ.div (Measure.measurable_rnDeriv ν lam).ennreal_toReal.aemeasurable).ennreal_ofReal
  calc ν.withDensity (fun x => ENNReal.ofReal (φ x / (ν.rnDeriv lam x).toReal))
      = (lam.withDensity (ν.rnDeriv lam)).withDensity
          (fun x => ENNReal.ofReal (φ x / (ν.rnDeriv lam x).toReal)) := by
        rw [Measure.withDensity_rnDeriv_eq ν lam hνl]
    _ = lam.withDensity (ν.rnDeriv lam *
          fun x => ENNReal.ofReal (φ x / (ν.rnDeriv lam x).toReal)) :=
        (withDensity_mul₀ (Measure.measurable_rnDeriv ν lam).aemeasurable hg).symm
    _ = _ := by
        refine withDensity_congr_ae ?_
        filter_upwards [Measure.rnDeriv_pos' hlν, Measure.rnDeriv_ne_top ν lam] with x h0 h1
        have hr : 0 < (ν.rnDeriv lam x).toReal := ENNReal.toReal_pos h0.ne' h1
        rw [Pi.mul_apply]
        nth_rw 1 [← ENNReal.ofReal_toReal h1]
        rw [← ENNReal.ofReal_mul hr.le, mul_div_cancel₀ _ hr.ne']

/-- **The change of reference measure**: for `ν` invariant and equivalent to `λ`,
`ρ = dν/dλ`, the paper's iterates `φπⁿ` relative to `λ` are `ρ · (φ/ρ)πⁿ` relative to `ν`,
`λ`-a.e. (the measures `φ^±λ` are `(φ/ρ)^±ν`, then the chain rule). `λ` need not be invariant and
no bound on `ρ` is used. -/
theorem transfer_ae_eq_rnDeriv_mul [IsMarkovKernel π] (hinv : ν.bind π = ν) (hνl : ν ≪ lam)
    (hlν : lam ≪ ν) (n : ℕ) {φ : X → ℝ} (hφ : Integrable φ lam) :
    transfer π lam n φ =ᵐ[lam] fun x => (ν.rnDeriv lam x).toReal *
      transfer π ν n (fun y => φ y / (ν.rnDeriv lam y).toReal) x := by
  have e1 := withDensity_div_rnDeriv hνl hlν hφ.1.aemeasurable
  have e2 := withDensity_div_rnDeriv hνl hlν (φ := fun x => -φ x) hφ.1.aemeasurable.neg
  simp only [neg_div] at e2
  have hfin1 : IsFiniteMeasure (lam.withDensity fun x => ENNReal.ofReal (φ x)) :=
    isFiniteMeasure_withDensity_ofReal hφ.2
  have hfin2 : IsFiniteMeasure (lam.withDensity fun x => ENNReal.ofReal (-φ x)) :=
    isFiniteMeasure_withDensity_ofReal hφ.neg.2
  have h1 := Measure.rnDeriv_mul_rnDeriv (κ := lam) (pushIter_absolutelyContinuous π hinv
    ((withDensity_absolutelyContinuous lam fun x => ENNReal.ofReal (φ x)).trans hlν) n)
  have h2 := Measure.rnDeriv_mul_rnDeriv (κ := lam) (pushIter_absolutelyContinuous π hinv
    ((withDensity_absolutelyContinuous lam fun x => ENNReal.ofReal (-φ x)).trans hlν) n)
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [transfer]
  rw [e1, e2, ← hx1, ← hx2, Pi.mul_apply, Pi.mul_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
  ring

/-- `φ ∈ L²(λ)` gives `φ/ρ ∈ L²(ν)`, when `mλ ≤ ν ≤ Mλ`, `m > 0`. -/
theorem memLp_div_rnDeriv (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) {φ : X → ℝ} (hφ : MemLp φ 2 lam) :
    MemLp (fun x => φ x / (ν.rnDeriv lam x).toReal) 2 ν := by
  refine dirichlet_memLp_of_le_ofReal_smul hup (hφ.of_le_mul (c := m⁻¹)
    (hφ.1.aemeasurable.div
      (Measure.measurable_rnDeriv ν lam).ennreal_toReal.aemeasurable).aestronglyMeasurable ?_)
  filter_upwards [dirichlet_ae_toReal_rnDeriv_mem hm hlow hup] with x hx
  rw [norm_div, Real.norm_of_nonneg ENNReal.toReal_nonneg, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hm hx.1) (norm_nonneg _)

/-- `ψ ∈ L²(ν)` gives `ρψ ∈ L²(λ)`, when `mλ ≤ ν ≤ Mλ`, `m > 0`. -/
theorem memLp_rnDeriv_mul (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) {ψ : X → ℝ} (hψ : MemLp ψ 2 ν) :
    MemLp (fun x => (ν.rnDeriv lam x).toReal * ψ x) 2 lam := by
  have hψl := dirichlet_memLp_of_ofReal_smul_le hm hlow hψ
  refine hψl.of_le_mul (c := M) ((Measure.measurable_rnDeriv ν lam).ennreal_toReal.aemeasurable.mul
    hψl.1.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [dirichlet_ae_toReal_rnDeriv_mem hm hlow hup] with x hx
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)

/-- **`φ ↦ φ/ρ` maps `L²₀(λ)` to `L²₀(ν)` with norm at most `m^{-1/2}`**, `ρ = dν/dλ ≥ m`. -/
theorem exists_dirichletDivOp (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) :
    ∃ J : L2Zero ℝ lam →L[ℝ] L2Zero ℝ ν, ‖J‖ ≤ Real.sqrt m⁻¹ ∧ ∀ φ : L2Zero ℝ lam,
      ((J φ : Lp ℝ 2 ν) : X → ℝ) =ᵐ[ν]
        fun x => (φ : X → ℝ) x / (ν.rnDeriv lam x).toReal := by
  have hνl := Measure.absolutelyContinuous_of_le_smul hup
  have hL : ∀ φ : L2Zero ℝ lam,
      MemLp (fun x => (φ : X → ℝ) x / (ν.rnDeriv lam x).toReal) 2 ν := fun φ =>
    memLp_div_rnDeriv hm hlow hup (Lp.memLp _)
  have hmean : ∀ φ : L2Zero ℝ lam, ∫ x, (φ : X → ℝ) x / (ν.rnDeriv lam x).toReal ∂ν = 0 := by
    intro φ
    rw [← mem_L2Zero_iff.1 φ.2, ← integral_rnDeriv_smul hνl]
    refine integral_congr_ae ?_
    filter_upwards [dirichlet_ae_toReal_rnDeriv_mem hm hlow hup] with x hx
    rw [smul_eq_mul, mul_div_cancel₀ _ (hm.trans_le hx.1).ne']
  have hsq : ∀ φ : L2Zero ℝ lam, ∫ x, ((φ : X → ℝ) x / (ν.rnDeriv lam x).toReal) ^ 2 ∂ν
      ≤ m⁻¹ * ‖φ‖ ^ 2 := by
    intro φ
    rw [Submodule.coe_norm, norm_sq_eq_integral_sq, ← integral_rnDeriv_smul hνl,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x =>
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) ((Lp.memLp _).integrable_sq.const_mul _) ?_
    filter_upwards [dirichlet_ae_toReal_rnDeriv_mem hm hlow hup] with x hx
    have hr : 0 < (ν.rnDeriv lam x).toReal := hm.trans_le hx.1
    calc (ν.rnDeriv lam x).toReal • ((φ : X → ℝ) x / (ν.rnDeriv lam x).toReal) ^ 2
        = (ν.rnDeriv lam x).toReal⁻¹ * (φ : X → ℝ) x ^ 2 := by
          rw [smul_eq_mul]; field_simp
      _ ≤ m⁻¹ * (φ : X → ℝ) x ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hm hx.1) (sq_nonneg _)
  let J₀ : L2Zero ℝ lam →ₗ[ℝ] L2Zero ℝ ν :=
    { toFun := fun φ => ⟨(hL φ).toLp _, toLp_mem_L2Zero (hL φ) (hmean φ)⟩
      map_add' := fun φ ψ => by
        refine Subtype.ext ?_
        change (hL (φ + ψ)).toLp _ = (hL φ).toLp _ + (hL ψ).toLp _
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hνl.ae_le (Lp.coeFn_add (φ : Lp ℝ 2 lam) (ψ : Lp ℝ 2 lam))] with x hx
        rw [Submodule.coe_add, hx, Pi.add_apply, Pi.add_apply, add_div]
      map_smul' := fun c φ => by
        refine Subtype.ext ?_
        change (hL (c • φ)).toLp _ = c • (hL φ).toLp _
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hνl.ae_le (Lp.coeFn_smul c (φ : Lp ℝ 2 lam))] with x hx
        rw [Submodule.coe_smul, hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_div_assoc] }
  have hbound : ∀ φ, ‖J₀ φ‖ ≤ Real.sqrt m⁻¹ * ‖φ‖ := by
    intro φ
    refine (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hm.le), Submodule.coe_norm, norm_sq_eq_integral_sq]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hsq φ)
    exact (hL φ).coeFn_toLp.mono fun x hx => congrArg (· ^ 2) hx
  exact ⟨J₀.mkContinuous _ hbound, LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _,
    fun φ => (hL φ).coeFn_toLp⟩

/-- **`ψ ↦ ρψ` maps `L²₀(ν)` to `L²₀(λ)` with norm at most `M^{1/2}`**, `ρ = dν/dλ ≤ M`. -/
theorem exists_dirichletMulOp (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) :
    ∃ J : L2Zero ℝ ν →L[ℝ] L2Zero ℝ lam, ‖J‖ ≤ Real.sqrt M ∧ ∀ ψ : L2Zero ℝ ν,
      ((J ψ : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam]
        fun x => (ν.rnDeriv lam x).toReal * (ψ : X → ℝ) x := by
  have hνl := Measure.absolutelyContinuous_of_le_smul hup
  have hlν := dirichlet_lam_ac hm hlow
  have hL : ∀ ψ : L2Zero ℝ ν,
      MemLp (fun x => (ν.rnDeriv lam x).toReal * (ψ : X → ℝ) x) 2 lam := fun ψ =>
    memLp_rnDeriv_mul hm hlow hup (Lp.memLp _)
  have hmean : ∀ ψ : L2Zero ℝ ν, ∫ x, (ν.rnDeriv lam x).toReal * (ψ : X → ℝ) x ∂lam = 0 := by
    intro ψ
    rw [← mem_L2Zero_iff.1 ψ.2, ← integral_rnDeriv_smul hνl]
    rfl
  have hsq : ∀ ψ : L2Zero ℝ ν, ∫ x, ((ν.rnDeriv lam x).toReal * (ψ : X → ℝ) x) ^ 2 ∂lam
      ≤ M * ‖ψ‖ ^ 2 := by
    intro ψ
    have hi : Integrable (fun x => (ψ : X → ℝ) x ^ 2) ν := (Lp.memLp _).integrable_sq
    rw [Submodule.coe_norm, norm_sq_eq_integral_sq, ← integral_rnDeriv_smul hνl,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
      (((integrable_rnDeriv_smul_iff hνl).2 hi).const_mul _) ?_
    filter_upwards [dirichlet_ae_toReal_rnDeriv_mem hm hlow hup] with x hx
    calc ((ν.rnDeriv lam x).toReal * (ψ : X → ℝ) x) ^ 2
        = (ν.rnDeriv lam x).toReal * ((ν.rnDeriv lam x).toReal * (ψ : X → ℝ) x ^ 2) := by ring
      _ ≤ M * ((ν.rnDeriv lam x).toReal * (ψ : X → ℝ) x ^ 2) :=
          mul_le_mul_of_nonneg_right hx.2 (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  let J₀ : L2Zero ℝ ν →ₗ[ℝ] L2Zero ℝ lam :=
    { toFun := fun φ => ⟨(hL φ).toLp _, toLp_mem_L2Zero (hL φ) (hmean φ)⟩
      map_add' := fun φ ψ => by
        refine Subtype.ext ?_
        change (hL (φ + ψ)).toLp _ = (hL φ).toLp _ + (hL ψ).toLp _
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hlν.ae_le (Lp.coeFn_add (φ : Lp ℝ 2 ν) (ψ : Lp ℝ 2 ν))] with x hx
        rw [Submodule.coe_add, hx, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c φ => by
        refine Subtype.ext ?_
        change (hL (c • φ)).toLp _ = c • (hL φ).toLp _
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hlν.ae_le (Lp.coeFn_smul c (φ : Lp ℝ 2 ν))] with x hx
        rw [Submodule.coe_smul, hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm] }
  have hbound : ∀ φ, ‖J₀ φ‖ ≤ Real.sqrt M * ‖φ‖ := by
    intro φ
    refine (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt', Submodule.coe_norm, norm_sq_eq_integral_sq]
    refine le_trans (le_trans (le_of_eq (integral_congr_ae ?_)) (hsq φ))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    exact (hL φ).coeFn_toLp.mono fun x hx => congrArg (· ^ 2) hx
  exact ⟨J₀.mkContinuous _ hbound, LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _,
    fun φ => (hL φ).coeFn_toLp⟩

variable [IsMarkovKernel π]

/-- `γₙ` is a sum of a geometric bound: `γₙ ≤ K rⁿ` with `0 ≤ r < 1` is summable. -/
theorem dirichlet_tsum_ne_top_of_le_geometric {a : ℕ → ℝ≥0∞} {K r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n, a n ≤ ENNReal.ofReal (K * r ^ n)) : ∑' n, a n ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
  have e : ∀ n, ENNReal.ofReal (K * r ^ n) = ENNReal.ofReal K * ENNReal.ofReal r ^ n := fun n => by
    rw [ENNReal.ofReal_mul' (pow_nonneg hr0 n), ENNReal.ofReal_pow hr0]
  simp_rw [e]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (tsum_geometric_lt_top.2 (by rwa [ENNReal.ofReal_lt_one])).ne

/-- **(4) The bounded-density bridge, one coefficient**: for any Markov kernel `π` and an
invariant `λ̂` with `mλ ≤ λ̂ ≤ Mλ`, `m > 0`, the coefficients of `def:summably_mixing`
(`H ⊆ L²(λ)`, integral against `λ̂`) satisfy `γₙ ≤ (M²/m) ‖Tⁿ‖²`, `T` the transfer relative to
`λ̂` on `L²₀(λ̂)`. -/
theorem mixingCoeff_le_norm_transferOp₀_pow (hinv : ν.bind π = ν) (hm : 0 < m)
    (hlow : ENNReal.ofReal m • lam ≤ ν) (hup : ν ≤ ENNReal.ofReal M • lam) (n : ℕ) :
    mixingCoeff π lam ν n ≤ ENNReal.ofReal (M ^ 2 / m * ‖transferOp₀ π ν hinv ^ n‖ ^ 2) := by
  have hνl := Measure.absolutelyContinuous_of_le_smul hup
  have hlν := dirichlet_lam_ac hm hlow
  obtain ⟨J, hJ, hJae⟩ := exists_dirichletDivOp hm hlow hup
  refine iSup₂_le fun φ hφ => ?_
  set y : L2Zero ℝ lam := ⟨hφ.1.toLp φ, toLp_mem_L2Zero hφ.1 hφ.2.2⟩ with hy
  have hy1 : ‖y‖ = 1 := by rw [Submodule.coe_norm]; exact norm_toLp_of_mem_unitMeanZero hφ
  have hψ : (fun x => φ x / (ν.rnDeriv lam x).toReal) =ᵐ[ν] ((J y : Lp ℝ 2 ν) : X → ℝ) := by
    filter_upwards [hJae y, hνl.ae_le hφ.1.coeFn_toLp] with x h1 h2
    rw [h1]
    change _ = (hφ.1.toLp φ : X → ℝ) x / _
    rw [h2]
  have hT := coeFn_transferOp₀_pow hinv n (J y)
  have hae : ∀ᵐ s ∂ν, transfer π lam n φ s ^ 2
      ≤ M ^ 2 * (((transferOp₀ π ν hinv ^ n) (J y) : Lp ℝ 2 ν) : X → ℝ) s ^ 2 := by
    filter_upwards [hνl.ae_le (transfer_ae_eq_rnDeriv_mul hinv hνl hlν n
      (hφ.1.integrable (by norm_num))), hT, hνl.ae_le (dirichlet_ae_toReal_rnDeriv_mem hm hlow hup)]
      with s h1 h2 h3
    rw [h1, transfer_congr_ae π ν n hψ, ← h2, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ENNReal.toReal_nonneg h3.2 2) (sq_nonneg _)
  calc ∫⁻ s, ENNReal.ofReal (transfer π lam n φ s ^ 2) ∂ν
      ≤ ∫⁻ s, ENNReal.ofReal (M ^ 2) *
          ENNReal.ofReal ((((transferOp₀ π ν hinv ^ n) (J y) : Lp ℝ 2 ν) : X → ℝ) s ^ 2) ∂ν := by
        refine lintegral_mono_ae (hae.mono fun s hs => ?_)
        rw [← ENNReal.ofReal_mul (sq_nonneg M)]
        exact ENNReal.ofReal_le_ofReal hs
    _ = ENNReal.ofReal (M ^ 2 * ‖(transferOp₀ π ν hinv ^ n) (J y)‖ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sq_eq_ofReal_norm_sq,
          ← ENNReal.ofReal_mul (sq_nonneg M), Submodule.coe_norm]
    _ ≤ ENNReal.ofReal (M ^ 2 / m * ‖transferOp₀ π ν hinv ^ n‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖(transferOp₀ π ν hinv ^ n) (J y)‖
            ≤ ‖transferOp₀ π ν hinv ^ n‖ * Real.sqrt m⁻¹ := by
          refine ((transferOp₀ π ν hinv ^ n).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (transferOp₀ π ν hinv ^ n)))
          have h := J.le_of_opNorm_le hJ y
          rwa [hy1, mul_one] at h
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hm.le)] at h2
        calc M ^ 2 * ‖(transferOp₀ π ν hinv ^ n) (J y)‖ ^ 2
            ≤ M ^ 2 * (‖transferOp₀ π ν hinv ^ n‖ ^ 2 * m⁻¹) :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
          _ = _ := by ring

/-- **(4) with the constant**: `‖Tⁿ‖ ≤ C rⁿ` for every `n` gives `γₙ ≤ (M² C²/m) r^{2n}`. -/
theorem mixingCoeff_le_of_norm_transferOp₀_pow_le (hinv : ν.bind π = ν) (hm : 0 < m)
    (hlow : ENNReal.ofReal m • lam ≤ ν) (hup : ν ≤ ENNReal.ofReal M • lam) {C r : ℝ}
    (h : ∀ n, ‖transferOp₀ π ν hinv ^ n‖ ≤ C * r ^ n) (n : ℕ) :
    mixingCoeff π lam ν n ≤ ENNReal.ofReal (M ^ 2 * C ^ 2 / m * r ^ (2 * n)) := by
  refine (mixingCoeff_le_norm_transferOp₀_pow hinv hm hlow hup n).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 := pow_le_pow_left₀ (norm_nonneg (transferOp₀ π ν hinv ^ n)) (h n) 2
  calc M ^ 2 / m * ‖transferOp₀ π ν hinv ^ n‖ ^ 2 ≤ M ^ 2 / m * (C * r ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg M) hm.le)
    _ = _ := by ring

/-- **(4) The bounded-density bridge**: an invariant `λ̂` with `mλ ≤ λ̂ ≤ Mλ`, `m > 0`, and a
Gelfand radius `< 1` of the transfer relative to `λ̂` on `L²₀(λ̂)` make `π` summably `L²`-mixing
(`def:summably_mixing`) with this `λ̂`, and `γₙ` decays geometrically. `λ` need not be invariant. -/
theorem isSummablyL2Mixing_of_invariant_bounds (hinv : ν.bind π = ν) (hm : 0 < m)
    (hlow : ENNReal.ofReal m • lam ≤ ν) (hup : ν ≤ ENNReal.ofReal M • lam)
    (h : SpectralRadiusLt (transferOp₀ π ν hinv) 1) :
    IsSummablyL2Mixing π lam ∧ ∃ K r : ℝ, 0 ≤ K ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ n, mixingCoeff π lam ν n ≤ ENNReal.ofReal (K * r ^ n) := by
  obtain ⟨C, r, -, hr0, hr1, hC⟩ := spectralRadiusLt_one_iff_exists_norm_pow_le.1 h
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
  have hle : ∀ n, mixingCoeff π lam ν n ≤ ENNReal.ofReal (M ^ 2 * C ^ 2 / m * (r ^ 2) ^ n) :=
    fun n => by
      rw [← pow_mul]
      exact mixingCoeff_le_of_norm_transferOp₀_pow_le hinv hm hlow hup hC n
  exact ⟨⟨ν, hinv, Measure.absolutelyContinuous_of_le_smul hup,
    dirichlet_lam_ac hm hlow,
    dirichlet_tsum_ne_top_of_le_geometric (sq_nonneg r) hr2 hle⟩, _, _,
    by positivity, sq_nonneg r, hr2, hle⟩

omit [IsFiniteMeasure lam] in
/-- `m ≤ h ≤ M` `λ`-a.e. gives `mλ ≤ hλ ≤ Mλ`. -/
theorem dirichlet_withDensity_bounds {h : X → ℝ≥0∞}
    (hb : ∀ᵐ x ∂lam, ENNReal.ofReal m ≤ h x ∧ h x ≤ ENNReal.ofReal M) :
    ENNReal.ofReal m • lam ≤ lam.withDensity h ∧ lam.withDensity h ≤ ENNReal.ofReal M • lam := by
  rw [← withDensity_const, ← withDensity_const]
  exact ⟨withDensity_mono (hb.mono fun _ hx => hx.1), withDensity_mono (hb.mono fun _ hx => hx.2)⟩

/-- **(4) in the density form**: `λ̂ = hλ` invariant with `m ≤ h ≤ M` a.e., `m > 0`. -/
theorem isSummablyL2Mixing_of_invariant_withDensity {h : X → ℝ≥0∞}
    [IsFiniteMeasure (lam.withDensity h)] (hinv : (lam.withDensity h).bind π = lam.withDensity h)
    (hm : 0 < m) (hb : ∀ᵐ x ∂lam, ENNReal.ofReal m ≤ h x ∧ h x ≤ ENNReal.ofReal M)
    (hr : SpectralRadiusLt (transferOp₀ π (lam.withDensity h) hinv) 1) :
    IsSummablyL2Mixing π lam :=
  (isSummablyL2Mixing_of_invariant_bounds hinv hm (dirichlet_withDensity_bounds hb).1
    (dirichlet_withDensity_bounds hb).2 hr).1

/-! ### The same with the paper's operator, relative to `λ` -/

/-- The powers of a bounded operator `A` of `L²₀(λ)` acting as the paper's
`φ ↦ d((φλ)π)/dλ` (`main.tex:273`) act as its iterates, when `λπ ≪ λ`. -/
theorem coeFn_pow_of_ae_eq_transfer (hac : lam.bind π ≪ lam)
    {A : L2Zero ℝ lam →L[ℝ] L2Zero ℝ lam}
    (hA : ∀ φ : L2Zero ℝ lam, ((A φ : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] transfer π lam 1 (φ : X → ℝ))
    (n : ℕ) (φ : L2Zero ℝ lam) :
    (((A ^ n) φ : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] transfer π lam n (φ : X → ℝ) := by
  induction n with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact (transfer_zero_ae π lam (Lp.aestronglyMeasurable _).aemeasurable).symm
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    refine (hA _).trans ?_
    rw [transfer_congr_ae π lam 1 ih]
    exact (transfer_succ_ae_of_bind_ac π lam hac n (Markov.integrable_of_Lp _)).symm

omit [IsFiniteMeasure ν] in
/-- `γₙ ≤ M ‖Aⁿ‖²` for the paper's operator `A` relative to `λ`; only the **upper** bound of the
density is used. -/
theorem mixingCoeff_le_norm_paperOp_pow (hinv : ν.bind π = ν) (hlν : lam ≪ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) {A : L2Zero ℝ lam →L[ℝ] L2Zero ℝ lam}
    (hA : ∀ φ : L2Zero ℝ lam, ((A φ : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] transfer π lam 1 (φ : X → ℝ))
    (n : ℕ) : mixingCoeff π lam ν n ≤ ENNReal.ofReal (M * ‖A ^ n‖ ^ 2) := by
  have hνl := Measure.absolutelyContinuous_of_le_smul hup
  have hac : lam.bind π ≪ lam := by
    have h := Markov.bind_absolutelyContinuous_bind π hlν
    rw [hinv] at h
    exact h.trans hνl
  refine iSup₂_le fun φ hφ => ?_
  set y : L2Zero ℝ lam := ⟨hφ.1.toLp φ, toLp_mem_L2Zero hφ.1 hφ.2.2⟩ with hy
  have hy1 : ‖y‖ = 1 := by rw [Submodule.coe_norm]; exact norm_toLp_of_mem_unitMeanZero hφ
  have hae : (((A ^ n) y : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] transfer π lam n φ := by
    refine (coeFn_pow_of_ae_eq_transfer hac hA n y).trans ?_
    rw [transfer_congr_ae π lam n hφ.1.coeFn_toLp]
  calc ∫⁻ s, ENNReal.ofReal (transfer π lam n φ s ^ 2) ∂ν
      ≤ ∫⁻ s, ENNReal.ofReal (transfer π lam n φ s ^ 2) ∂(ENNReal.ofReal M • lam) :=
        lintegral_mono' hup le_rfl
    _ = ENNReal.ofReal M * ENNReal.ofReal (‖(A ^ n) y‖ ^ 2) := by
        rw [lintegral_smul_measure, smul_eq_mul, Submodule.coe_norm,
          ← lintegral_sq_eq_ofReal_norm_sq]
        congr 1
        exact lintegral_congr_ae (hae.mono fun s hs => by simp only [hs])
    _ ≤ ENNReal.ofReal (M * ‖A ^ n‖ ^ 2) := by
        rw [ENNReal.ofReal_mul' (sq_nonneg _)]
        gcongr
        have h := (A ^ n).le_opNorm y
        rwa [hy1, mul_one] at h

omit [IsFiniteMeasure ν] in
/-- **(4) The remark recorded with C-30, literally**: C-30's criterion with "`λ` invariant"
replaced by "an invariant `λ̂ ~ λ` with density bounded above". If the paper's operator
`φ ↦ d((φλ)π)/dλ` acts on `{φ ∈ L²(λ) | ∫ φ dλ = 0}` as a bounded operator `A` of Gelfand radius
`< 1`, and `π` has an invariant `λ̂ ≤ Mλ` with `λ ≪ λ̂`, then `π` is summably
`L²`-mixing with this `λ̂`, and `γₙ` decays geometrically. No lower bound on the density. -/
theorem isSummablyL2Mixing_of_invariant_density_le (hinv : ν.bind π = ν) (hlν : lam ≪ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) {A : L2Zero ℝ lam →L[ℝ] L2Zero ℝ lam}
    (hA : ∀ φ : L2Zero ℝ lam, ((A φ : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] transfer π lam 1 (φ : X → ℝ))
    (h : SpectralRadiusLt A 1) :
    IsSummablyL2Mixing π lam ∧ ∃ K r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ n, mixingCoeff π lam ν n ≤ ENNReal.ofReal (K * r ^ n) := by
  obtain ⟨C, r, -, hr0, hr1, hC⟩ := spectralRadiusLt_one_iff_exists_norm_pow_le.1 h
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
  have hle : ∀ n, mixingCoeff π lam ν n ≤ ENNReal.ofReal (max M 0 * C ^ 2 * (r ^ 2) ^ n) := by
    intro n
    refine (mixingCoeff_le_norm_paperOp_pow hinv hlν hup hA n).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc M * ‖A ^ n‖ ^ 2 ≤ max M 0 * ‖A ^ n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ max M 0 * (C * r ^ n) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg (A ^ n)) (hC n) 2) (le_max_right _ _)
      _ = _ := by ring
  exact ⟨⟨ν, hinv, Measure.absolutelyContinuous_of_le_smul hup, hlν,
    dirichlet_tsum_ne_top_of_le_geometric (sq_nonneg r) hr2 hle⟩, _, _, sq_nonneg r, hr2, hle⟩

/-- **The two transfers are conjugate**: for an invariant `λ̂` with `mλ ≤ λ̂ ≤ Mλ`, `m > 0`, the
paper's operator relative to `λ` is a bounded operator `A` of `L²₀(λ)`, conjugate to the transfer
`T` relative to `λ̂` by `φ ↦ φ/ρ`, and `‖Aⁿ‖`, `‖Tⁿ‖` agree up to the factor `√M · √(1/m)`. -/
theorem exists_paperOp_conj (hinv : ν.bind π = ν) (hm : 0 < m)
    (hlow : ENNReal.ofReal m • lam ≤ ν) (hup : ν ≤ ENNReal.ofReal M • lam) :
    ∃ A : L2Zero ℝ lam →L[ℝ] L2Zero ℝ lam,
      (∀ φ : L2Zero ℝ lam, ((A φ : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] transfer π lam 1 (φ : X → ℝ)) ∧
      ∀ n, ‖A ^ n‖ ≤ Real.sqrt M * Real.sqrt m⁻¹ * ‖transferOp₀ π ν hinv ^ n‖ ∧
        ‖transferOp₀ π ν hinv ^ n‖ ≤ Real.sqrt M * Real.sqrt m⁻¹ * ‖A ^ n‖ := by
  have hνl := Measure.absolutelyContinuous_of_le_smul hup
  have hlν := dirichlet_lam_ac hm hlow
  obtain ⟨J, hJ, hJae⟩ := exists_dirichletDivOp hm hlow hup
  obtain ⟨J', hJ', hJ'ae⟩ := exists_dirichletMulOp hm hlow hup
  set T := transferOp₀ π ν hinv with hT
  have hb := dirichlet_ae_toReal_rnDeriv_mem hm hlow hup
  have hJJ' : J ∘L J' = 1 := by
    ext1 ψ
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hJae (J' ψ), hνl.ae_le (hJ'ae ψ), hνl.ae_le hb] with x h1 h2 h3
    rw [ContinuousLinearMap.comp_apply, h1, h2, one_apply_eq_self,
      mul_div_cancel_left₀ _ (hm.trans_le h3.1).ne']
  have hJ'J : J' ∘L J = 1 := by
    ext1 φ
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hJ'ae (J φ), hlν.ae_le (hJae φ), hb] with x h1 h2 h3
    rw [ContinuousLinearMap.comp_apply, h1, h2, one_apply_eq_self,
      mul_div_cancel₀ _ (hm.trans_le h3.1).ne']
  have hpow : ∀ n, (J' ∘L T ∘L J) ^ n = J' ∘L (T ^ n) ∘L J := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, ← hJ'J]; rfl
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      ext1 φ
      have h := congrArg (fun S : L2Zero ℝ ν →L[ℝ] L2Zero ℝ ν => S (T (J φ))) hJJ'
      simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h]
  have hpow' : ∀ n, T ^ n = J ∘L ((J' ∘L T ∘L J) ^ n) ∘L J' := by
    intro n
    rw [hpow]
    ext1 ψ
    have h := fun z => congrArg (fun S : L2Zero ℝ ν →L[ℝ] L2Zero ℝ ν => S z) hJJ'
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h
    simp only [ContinuousLinearMap.comp_apply, h]
  have h0 : 0 ≤ Real.sqrt M * Real.sqrt m⁻¹ :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨J' ∘L T ∘L J, fun φ => ?_, fun n => ⟨?_, ?_⟩⟩
  · filter_upwards [hJ'ae (T (J φ)), hlν.ae_le (coeFn_transferOp₀ hinv (J φ)),
      transfer_ae_eq_rnDeriv_mul hinv hνl hlν 1 (Markov.integrable_of_Lp (φ : Lp ℝ 2 lam))]
      with x h1 h2 h3
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, h3,
      transfer_congr_ae π ν 1 (hJae φ)]
  · rw [hpow n]
    calc ‖J' ∘L (T ^ n) ∘L J‖ ≤ ‖J'‖ * (‖T ^ n‖ * ‖J‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg J'))
      _ ≤ Real.sqrt M * (‖T ^ n‖ * Real.sqrt m⁻¹) := by gcongr
      _ = _ := by ring
  · generalize (J' ∘L T ∘L J) = A at hpow'
    calc ‖T ^ n‖ = ‖J ∘L (A ^ n) ∘L J'‖ := by rw [← hpow' n]
      _ ≤ ‖J‖ * (‖A ^ n‖ * ‖J'‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg J))
      _ ≤ Real.sqrt m⁻¹ * (‖A ^ n‖ * Real.sqrt M) := by gcongr
      _ = _ := by ring

/-- **The two spectral criteria agree**: for an invariant `λ̂` with `mλ ≤ λ̂ ≤ Mλ`, `m > 0`, the
paper's operator on the `λ`-mean-zero functions has Gelfand radius `< 1` iff the transfer relative
to `λ̂` on `L²₀(λ̂)` does. -/
theorem spectralRadiusLt_paperOp_iff (hinv : ν.bind π = ν) (hm : 0 < m)
    (hlow : ENNReal.ofReal m • lam ≤ ν) (hup : ν ≤ ENNReal.ofReal M • lam)
    {A : L2Zero ℝ lam →L[ℝ] L2Zero ℝ lam}
    (hA : ∀ φ : L2Zero ℝ lam, ((A φ : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] transfer π lam 1 (φ : X → ℝ)) :
    SpectralRadiusLt A 1 ↔ SpectralRadiusLt (transferOp₀ π ν hinv) 1 := by
  obtain ⟨B, hB, hn⟩ := exists_paperOp_conj hinv hm hlow hup
  have hAB : A = B := by
    ext1 φ
    exact Subtype.ext (Lp.ext ((hA φ).trans (hB φ).symm))
  subst hAB
  set D := Real.sqrt M * Real.sqrt m⁻¹ with hD
  have hD0 : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  constructor
  · intro h
    obtain ⟨C, r, -, hr0, hr1, hC⟩ := spectralRadiusLt_one_iff_exists_norm_pow_le.1 h
    refine spectralRadiusLt_one_of_norm_pow_le (C := D * C) hr0 hr1 fun n => ?_
    rw [mul_assoc]
    exact (hn n).2.trans (mul_le_mul_of_nonneg_left (hC n) hD0)
  · intro h
    obtain ⟨C, r, -, hr0, hr1, hC⟩ := spectralRadiusLt_one_iff_exists_norm_pow_le.1 h
    refine spectralRadiusLt_one_of_norm_pow_le (C := D * C) hr0 hr1 fun n => ?_
    rw [mul_assoc]
    exact (hn n).1.trans (mul_le_mul_of_nonneg_left (hC n) hD0)

end Bridge

/-! ## (5) EGF policies with an invariant `λ̂` of bounded density -/

section Corollary

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {π : Kernel X X} [IsMarkovKernel π]
  {lam ν : Measure X} [IsFiniteMeasure lam] [IsFiniteMeasure ν] {Φ : Fin p → X → X}
  {α : Fin p → X → ℝ} {w : Fin p → ℝ} {m M c r : ℝ}

omit [IsMarkovKernel π] in
/-- `0 ≤ 1 − (c² m/M)(1 − r²)` when `λ ≠ 0`: `c ≤ 1` (both weights sum to `1`) and `m ≤ M`. -/
theorem IsEGFPolicy.zero_le_one_sub_of_bounds (hπ : IsEGFPolicy π Φ α) (hlam : lam ≠ 0)
    (hw1 : ∑ i, w i = 1) (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) (hc0 : 0 ≤ c) (hc : ∀ i x, c * w i ≤ α i x) :
    0 < M ∧ 0 ≤ 1 - c ^ 2 * m / M * (1 - r ^ 2) := by
  haveI : NeZero lam := ⟨hlam⟩
  obtain ⟨x, hx1, hx2⟩ := (dirichlet_ae_toReal_rnDeriv_mem hm hlow hup).exists
  have hmM : m ≤ M := hx1.trans hx2
  have hM : 0 < M := hm.trans_le hmM
  have hc1 : c ≤ 1 := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hc i x
    rwa [← Finset.mul_sum, hw1, mul_one, hπ.weight_sum x] at h
  refine ⟨hM, ?_⟩
  have h1 : c ^ 2 * m / M ≤ 1 := by
    rw [div_le_one hM]
    calc c ^ 2 * m ≤ 1 * M := mul_le_mul (pow_le_one₀ hc0 hc1) hmM hm.le zero_le_one
      _ = M := one_mul M
  have h0 : 0 ≤ c ^ 2 * m / M := by positivity
  nlinarith [sq_nonneg r]

/-- **(5) the explicit rate**: an invariant `λ̂` with `mλ ≤ λ̂ ≤ Mλ`, weights `αᵢ ≥ c wᵢ` and
`‖P_w‖ ≤ r` on `L²₀(λ)` give `γₙ ≤ (M²/m) (1 − (c² m/M)(1 − r²))ⁿ`. -/
theorem IsEGFPolicy.mixingCoeff_le_of_bounds (hπ : IsEGFPolicy π Φ α) (hinv : ν.bind π = ν)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν) (hup : ν ≤ ENNReal.ofReal M • lam)
    (hc0 : 0 ≤ c) (hc : ∀ i x, c * w i ≤ α i x) (hr : NormGap (markovOp₀ ℝ w hΦ) r) (n : ℕ) :
    mixingCoeff π lam ν n ≤
      ENNReal.ofReal (M ^ 2 / m * (1 - c ^ 2 * m / M * (1 - r ^ 2)) ^ n) := by
  rcases eq_or_ne lam 0 with hlam | hlam
  · have hν : ν = 0 := by
      rw [hlam, smul_zero] at hup
      exact le_antisymm hup (Measure.zero_le ν)
    simp [mixingCoeff, hν]
  obtain ⟨-, hK⟩ := hπ.zero_le_one_sub_of_bounds (r := r) hlam hw1 hm hlow hup hc0 hc
  have hT := hπ.normGap_transferOp₀_of_bounds hinv hΦ hw0 hw1 hm hlow hup hc0 hc hr
  set K := 1 - c ^ 2 * m / M * (1 - r ^ 2) with hKdef
  refine (mixingCoeff_le_norm_transferOp₀_pow hinv hm hlow hup n).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg M) hm.le)))
  have h1 : ‖transferOp₀ π ν hinv ^ n‖ ≤ Real.sqrt K ^ n :=
    (norm_opPow_le _ n).trans (pow_le_pow_left₀ (norm_nonneg (transferOp₀ π ν hinv)) hT n)
  calc ‖transferOp₀ π ν hinv ^ n‖ ^ 2 ≤ (Real.sqrt K ^ n) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg (transferOp₀ π ν hinv ^ n)) h1 2
    _ = (Real.sqrt K ^ 2) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ = K ^ n := by rw [Real.sq_sqrt hK]

/-- **(5) a norm gap**: `‖T‖ < 1` on `L²₀(λ̂)` when `c > 0` and `‖P_w‖ ≤ r < 1` on `L²₀(λ)`. -/
theorem IsEGFPolicy.hasNormGap_transferOp₀_of_bounds (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) (hc0 : 0 < c) (hc : ∀ i x, c * w i ≤ α i x)
    (hr1 : r < 1) (hr : NormGap (markovOp₀ ℝ w hΦ) r) : HasNormGap (transferOp₀ π ν hinv) := by
  rcases le_or_gt M 0 with hM | hM
  · refine ⟨0, one_pos, ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => ?_⟩
    rw [dirichlet_norm_eq_zero_of_le_smul_nonpos hM hup (transferOp₀ π ν hinv x), zero_mul]
  refine ⟨_, ?_, hπ.normGap_transferOp₀_of_bounds hinv hΦ hw0 hw1 hm hlow hup hc0.le hc hr⟩
  have hr0 : 0 ≤ r := (norm_nonneg (markovOp₀ ℝ w hΦ)).trans hr
  have h1 : 0 < c ^ 2 * m / M * (1 - r ^ 2) :=
    mul_pos (by positivity) (by linarith [pow_lt_one₀ hr0 hr1 two_ne_zero])
  rw [Real.sqrt_lt' one_pos]
  linarith

/-- **(5) `def:summably_mixing` for an EGF policy with state-dependent weights and `λ̂ ≠ λ`
allowed**: `λ`-preserving moves, weights `αᵢ ≥ c wᵢ` with `c > 0`, a norm gap `‖P_w‖ ≤ r < 1` of the
constant-weight operator on `L²₀(λ)`, and an invariant `λ̂` with `mλ ≤ λ̂ ≤ Mλ`, `m > 0`, make `π`
summably `L²`-mixing, universal for `λ` and ergodic. -/
theorem IsEGFPolicy.mixing_universal_of_bounds (hπ : IsEGFPolicy π Φ α)
    (hinv : ν.bind π = ν) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hm : 0 < m) (hlow : ENNReal.ofReal m • lam ≤ ν)
    (hup : ν ≤ ENNReal.ofReal M • lam) (hc0 : 0 < c) (hc : ∀ i x, c * w i ≤ α i x)
    (hr1 : r < 1) (hr : NormGap (markovOp₀ ℝ w hΦ) r) :
    IsSummablyL2Mixing π lam ∧ IsUniversalPolicy lam π ∧ IsKernelErgodic π lam := by
  have h := hπ.hasNormGap_transferOp₀_of_bounds hinv hΦ hw0 hw1 hm hlow hup hc0 hc hr1 hr
  have hmix := (isSummablyL2Mixing_of_invariant_bounds hinv hm hlow hup
    (hasPowContraction_iff_spectralRadiusLt_one.1 h.hasPowContraction)).1
  exact ⟨hmix, isUniversalPolicy_of_isSummablyL2Mixing lam π hmix,
    isKernelErgodic_of_isSummablyL2Mixing lam π hmix⟩

end Corollary

/-! ## An instance with `λ̂ ≠ λ` on `ZMod 3` (non-vacuity) -/

namespace DirichletZMod3

open AlphaCycle3 in
/-- The policy of `AlphaCycle3` is Markov. -/
instance isMarkovKernel_policy : IsMarkovKernel policy := isEGFPolicy_policy.isMarkovKernel

/-- The constant weights `w = (1/2, 1/2)` on the moves `x ↦ x ± 1`. -/
def w : Fin 2 → ℝ := fun _ => 1 / 2

/-- `w ≥ 0`. -/
theorem w_nonneg : ∀ i, 0 ≤ w i := fun _ => by norm_num [w]

/-- `∑ᵢ wᵢ = 1`. -/
theorem w_sum : ∑ i, w i = 1 := by simp [w]

/-- `αᵢ ≥ c wᵢ` with `c = 1/2`: the weights `p, 1 − p` are at least `1/4`. -/
theorem le_weights : ∀ i x, 1 / 2 * w i ≤ AlphaCycle3.weights AlphaCycle3.pw i x := by
  intro i x
  have h := AlphaCycle3.pw_mem x
  simp only [w]
  fin_cases i
  · change _ ≤ AlphaCycle3.pw x; linarith
  · change _ ≤ 1 - AlphaCycle3.pw x; linarith

/-- `5/6 ≤ dλ̂/dλ ≤ 7/6`. -/
theorem hR_mem (x : ZMod 3) : 5 / 6 ≤ AlphaCycle3.hR x ∧ AlphaCycle3.hR x ≤ 7 / 6 := by
  unfold AlphaCycle3.hR; split_ifs <;> norm_num

/-- `(5/6) λ ≤ λ̂ ≤ (7/6) λ`. -/
theorem lamHat_bounds : ENNReal.ofReal (5 / 6) • Cycle3.lam ≤ AlphaCycle3.lamHat ∧
    AlphaCycle3.lamHat ≤ ENNReal.ofReal (7 / 6) • Cycle3.lam :=
  dirichlet_withDensity_bounds (ae_of_all _ fun x => ⟨ENNReal.ofReal_le_ofReal (hR_mem x).1,
    ENNReal.ofReal_le_ofReal (hR_mem x).2⟩)

/-- **`P_w = −½` on `L²₀(λ)`**: `(f(x + 1) + f(x − 1))/2 = −f(x)/2` for a mean-zero `f`. -/
theorem markovOp₀_w (f : L2Zero ℝ Cycle3.lam) :
    markovOp₀ ℝ w AlphaCycle3.measurePreserving_moves f = (-(1 / 2) : ℝ) • f := by
  refine Subtype.ext (Lp.ext (Cycle3.ae_lam_iff.2 fun x => ?_))
  set F : Lp ℝ 2 Cycle3.lam := (f : Lp ℝ 2 Cycle3.lam) with hF
  have hmean : F 0 + F 1 + F 2 = 0 := by
    have h := mem_L2Zero_iff.1 f.2
    rw [Cycle3.integral_lam] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (inv_ne_zero (by norm_num))
    · exact h
  have h1 := Cycle3.ae_lam_iff.1 (coeFn_markovOp w AlphaCycle3.measurePreserving_moves F) x
  have h2 := Cycle3.ae_lam_iff.1 (Lp.coeFn_smul (-(1 / 2) : ℝ) F) x
  rw [coe_markovOp₀_apply, ← hF, h1, Submodule.coe_smul, ← hF, h2]
  beta_reduce
  rw [Fin.sum_univ_two, AlphaCycle3.moves_zero_apply, AlphaCycle3.moves_one_apply]
  simp only [w, RCLike.ofReal_real_eq_id, id_eq, Pi.smul_apply, smul_eq_mul]
  rcases Cycle3.eq_zero_or_one_or_two x with rfl | rfl | rfl
  · have e1 : (0 : ZMod 3) + 1 = 1 := rfl
    have e2 : (0 : ZMod 3) - 1 = 2 := by decide
    rw [e1, e2]; linear_combination (1 / 2 : ℝ) * hmean
  · have e1 : (1 : ZMod 3) + 1 = 2 := rfl
    have e2 : (1 : ZMod 3) - 1 = 0 := by decide
    rw [e1, e2]; linear_combination (1 / 2 : ℝ) * hmean
  · have e1 : (2 : ZMod 3) + 1 = 0 := rfl
    have e2 : (2 : ZMod 3) - 1 = 1 := by decide
    rw [e1, e2]; linear_combination (1 / 2 : ℝ) * hmean

/-- `‖P_w‖ ≤ 1/2` on `L²₀(λ)`. -/
theorem normGap_markovOp₀ :
    NormGap (markovOp₀ ℝ w AlphaCycle3.measurePreserving_moves) (1 / 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => ?_
  rw [markovOp₀_w, norm_smul]
  norm_num

/-- `⟨P_w f, f⟩ ≤ −½ ‖f‖²` on `L²₀(λ)`. -/
theorem oneSidedGap_markovOp₀ :
    OneSidedGap (markovOp₀ ℝ w AlphaCycle3.measurePreserving_moves) (-(1 / 2)) := by
  intro f
  rw [RCLike.re_to_real, markovOp₀_w, Submodule.coe_inner, Submodule.coe_smul,
    real_inner_smul_left, real_inner_self_eq_norm_sq, Submodule.coe_norm]

/-- **(3) one-sided on the instance**: `⟨Tφ, φ⟩ ≤ (13/28) ‖φ‖²` on `L²₀(λ̂)`:
`1 − (½ · (5/6)/(7/6)) · (3/2) = 13/28`. -/
theorem oneSidedGap_transferOp₀ : OneSidedGap
    (transferOp₀ AlphaCycle3.policy AlphaCycle3.lamHat AlphaCycle3.invariant_lamHat)
    (13 / 28) := by
  have h := AlphaCycle3.isEGFPolicy_policy.oneSidedGap_transferOp₀_of_bounds
    AlphaCycle3.invariant_lamHat AlphaCycle3.measurePreserving_moves w_nonneg w_sum
    (by norm_num : (0 : ℝ) < 5 / 6) lamHat_bounds.1 lamHat_bounds.2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) le_weights oneSidedGap_markovOp₀
  have e : (1 - 1 / 2 * (5 / 6) / (7 / 6) * (1 - -(1 / 2)) : ℝ) = 13 / 28 := by norm_num
  rwa [e] at h

/-- **(3) norm on the instance**: `‖T‖ ≤ √(97/112) < 1` on `L²₀(λ̂)`:
`1 − (¼ · (5/6)/(7/6)) · (3/4) = 97/112`. -/
theorem normGap_transferOp₀ : NormGap
    (transferOp₀ AlphaCycle3.policy AlphaCycle3.lamHat AlphaCycle3.invariant_lamHat)
    (Real.sqrt (97 / 112)) := by
  have h := AlphaCycle3.isEGFPolicy_policy.normGap_transferOp₀_of_bounds
    AlphaCycle3.invariant_lamHat AlphaCycle3.measurePreserving_moves w_nonneg w_sum
    (by norm_num : (0 : ℝ) < 5 / 6) lamHat_bounds.1 lamHat_bounds.2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) le_weights normGap_markovOp₀
  have e : (1 - (1 / 2) ^ 2 * (5 / 6) / (7 / 6) * (1 - (1 / 2) ^ 2) : ℝ) = 97 / 112 := by norm_num
  rwa [e] at h

/-- **(5) on the instance**: `γₙ ≤ (49/30) (97/112)ⁿ`. -/
theorem mixingCoeff_le (n : ℕ) :
    mixingCoeff AlphaCycle3.policy Cycle3.lam AlphaCycle3.lamHat n
      ≤ ENNReal.ofReal (49 / 30 * (97 / 112) ^ n) := by
  have h := AlphaCycle3.isEGFPolicy_policy.mixingCoeff_le_of_bounds
    AlphaCycle3.invariant_lamHat AlphaCycle3.measurePreserving_moves w_nonneg w_sum
    (by norm_num : (0 : ℝ) < 5 / 6) lamHat_bounds.1 lamHat_bounds.2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) le_weights normGap_markovOp₀ n
  have e : (1 - (1 / 2) ^ 2 * (5 / 6) / (7 / 6) * (1 - (1 / 2) ^ 2) : ℝ) = 97 / 112 := by norm_num
  have e' : ((7 / 6) ^ 2 / (5 / 6) : ℝ) = 49 / 30 := by norm_num
  rwa [e, e'] at h

/-- **(5) on the instance**: summably `L²`-mixing, universal, ergodic. -/
theorem mixing_universal : IsSummablyL2Mixing AlphaCycle3.policy Cycle3.lam ∧
    IsUniversalPolicy Cycle3.lam AlphaCycle3.policy ∧
      IsKernelErgodic AlphaCycle3.policy Cycle3.lam :=
  AlphaCycle3.isEGFPolicy_policy.mixing_universal_of_bounds
    AlphaCycle3.invariant_lamHat AlphaCycle3.measurePreserving_moves w_nonneg w_sum
    (by norm_num : (0 : ℝ) < 5 / 6) lamHat_bounds.1 lamHat_bounds.2
    (by norm_num : (0 : ℝ) < 1 / 2) le_weights (by norm_num : (1 / 2 : ℝ) < 1) normGap_markovOp₀

/-- (4) on the instance: the transfer relative to `λ̂` has Gelfand radius `< 1`. -/
theorem spectralRadiusLt_transferOp₀ : SpectralRadiusLt
    (transferOp₀ AlphaCycle3.policy AlphaCycle3.lamHat AlphaCycle3.invariant_lamHat) 1 := by
  refine hasPowContraction_iff_spectralRadiusLt_one.1 (HasNormGap.hasPowContraction
    ⟨_, ?_, normGap_transferOp₀⟩)
  rw [Real.sqrt_lt' one_pos]
  norm_num

/-- **(4) on the instance, with the paper's operator relative to the non-invariant `λ`**: it is a
bounded operator of `L²₀(λ)` of Gelfand radius `< 1`, the hypotheses of
`isSummablyL2Mixing_of_invariant_density_le`. -/
theorem exists_paperOp : ∃ A : L2Zero ℝ Cycle3.lam →L[ℝ] L2Zero ℝ Cycle3.lam,
    (∀ φ : L2Zero ℝ Cycle3.lam, ((A φ : Lp ℝ 2 Cycle3.lam) : ZMod 3 → ℝ) =ᵐ[Cycle3.lam]
      transfer AlphaCycle3.policy Cycle3.lam 1 (φ : ZMod 3 → ℝ)) ∧ SpectralRadiusLt A 1 := by
  obtain ⟨A, hA, -⟩ := exists_paperOp_conj AlphaCycle3.invariant_lamHat
    (by norm_num : (0 : ℝ) < 5 / 6) lamHat_bounds.1 lamHat_bounds.2
  exact ⟨A, hA, (spectralRadiusLt_paperOp_iff AlphaCycle3.invariant_lamHat
    (by norm_num : (0 : ℝ) < 5 / 6) lamHat_bounds.1 lamHat_bounds.2 hA).2
    spectralRadiusLt_transferOp₀⟩

/-- **The non-vacuity witness, bundled**: on `ZMod 3` with the moves `x ± 1` and the
state-dependent weights `p, 1 − p`, `p = (1/2, 1/2, 1/4)`, `λ` is **not** invariant,
`λ̂ = (5, 7, 6)/18 ≠ λ` is, and every hypothesis of (3)–(5) holds with `m = 5/6`, `M = 7/6`,
`c = 1/2`, `w = (1/2, 1/2)`, `g = −1/2`, `r = 1/2`, and the Gelfand radii of (4), relative to `λ̂`
and to `λ`, are `< 1`; the conclusions follow. -/
theorem witness :
    IsEGFPolicy AlphaCycle3.policy (fun i => ⇑(AlphaCycle3.moves i))
        (AlphaCycle3.weights AlphaCycle3.pw) ∧
      Cycle3.lam.bind AlphaCycle3.policy ≠ Cycle3.lam ∧
      AlphaCycle3.lamHat.bind AlphaCycle3.policy = AlphaCycle3.lamHat ∧
      AlphaCycle3.lamHat ≠ Cycle3.lam ∧
      ENNReal.ofReal (5 / 6) • Cycle3.lam ≤ AlphaCycle3.lamHat ∧
      AlphaCycle3.lamHat ≤ ENNReal.ofReal (7 / 6) • Cycle3.lam ∧
      (∀ i x, 1 / 2 * w i ≤ AlphaCycle3.weights AlphaCycle3.pw i x) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      OneSidedGap (markovOp₀ ℝ w AlphaCycle3.measurePreserving_moves) (-(1 / 2)) ∧
      NormGap (markovOp₀ ℝ w AlphaCycle3.measurePreserving_moves) (1 / 2) ∧
      OneSidedGap (transferOp₀ AlphaCycle3.policy AlphaCycle3.lamHat AlphaCycle3.invariant_lamHat)
        (13 / 28) ∧
      NormGap (transferOp₀ AlphaCycle3.policy AlphaCycle3.lamHat AlphaCycle3.invariant_lamHat)
        (Real.sqrt (97 / 112)) ∧
      SpectralRadiusLt (transferOp₀ AlphaCycle3.policy AlphaCycle3.lamHat
        AlphaCycle3.invariant_lamHat) 1 ∧
      (∃ A : L2Zero ℝ Cycle3.lam →L[ℝ] L2Zero ℝ Cycle3.lam,
        (∀ φ : L2Zero ℝ Cycle3.lam, ((A φ : Lp ℝ 2 Cycle3.lam) : ZMod 3 → ℝ) =ᵐ[Cycle3.lam]
          transfer AlphaCycle3.policy Cycle3.lam 1 (φ : ZMod 3 → ℝ)) ∧ SpectralRadiusLt A 1) ∧
      (∀ n, mixingCoeff AlphaCycle3.policy Cycle3.lam AlphaCycle3.lamHat n
        ≤ ENNReal.ofReal (49 / 30 * (97 / 112) ^ n)) ∧
      IsSummablyL2Mixing AlphaCycle3.policy Cycle3.lam ∧
      IsUniversalPolicy Cycle3.lam AlphaCycle3.policy ∧
      IsKernelErgodic AlphaCycle3.policy Cycle3.lam :=
  ⟨AlphaCycle3.isEGFPolicy_policy, AlphaCycle3.bind_policy_ne, AlphaCycle3.invariant_lamHat,
    AlphaCycle3.lamHat_ne_lam, lamHat_bounds.1, lamHat_bounds.2, le_weights, w_nonneg, w_sum,
    oneSidedGap_markovOp₀, normGap_markovOp₀, oneSidedGap_transferOp₀, normGap_transferOp₀,
    spectralRadiusLt_transferOp₀, exists_paperOp, mixingCoeff_le, mixing_universal⟩

end DirichletZMod3

end

end EGF
