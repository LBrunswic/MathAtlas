import EGF.UniversalFamily
import EGF.UniversalityErgodic
import EGF.Alpha.Limits
import EGF.Alpha.Torus
import EGF.SpectralGap.Bridges
import EGF.Quant.LInfty
import EGF.LossLandscape
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Function.Holder

/-!
# Universality without an invariant measure: a policy is ε-universal iff its bounded superharmonic functions are constant

`theo:universality_true` — `main.tex:775` (statement `main.tex:775–776`). Not marked: the label is
marked in `EGF/Universality.lean` (`EGF.main_universality`); this file characterizes the conclusion
of the theorem, see SCOPE.

> Assume that $\ForwardPolicyStar$ is ergodic on $(\Statespace,\lambda)$ with summable
> $L^2$-mixing coefficients, then for any probability distributions $\Finit,\Fterm \ll \lambda$ with density in
> $L^2(\lambda)$ and any $\varepsilon>0$, there exists $\foutstar\in L^2(\lambda)$ such that the
> generative flow $(\ForwardPolicyStar,\foutstar)$ from $\Finit$ to $\Fterm$ is such that
> $\delta\Finit(\Statespace)+\delta\Fterm(\Statespace)<\varepsilon$. (`main.tex:775–776`)

v2 (l.904 at `dd23fb9`, C-29) assumes « a finite invariant measure $\widehat\lambda$ equivalent to
$\lambda$ for which it is ergodic », and proves the converse under the same assumption.

`g` is superharmonic when it is measurable, bounded and `∫ g dπ(x) ≤ g(x)` for `λ`-a.e. `x`.

## What is proved (no `sorry`)

| | |
|---|---|
| `IsSuperharmonic`, `IsLiouvillePolicy` | the definitions; Liouville: every such `g` is `λ`-a.e. constant |
| `two_mul_integral_sub_le_errors`, `exists_blocking_pair`, `not_universal_of_superharmonic`, `isLiouvillePolicy_of_isUniversalPolicy` | (1) necessity, with `2(∫g dF_term − ∫g dF_init) ≤ osc(g)·(errors)` and bounded densities |
| `exists_bounded_of_dual_L1`, `isUniversalPolicy_of_isLiouvillePolicy` | (2) `(L¹(μ))* = L^∞(μ)` for `μ` finite; sufficiency by Hahn–Banach in `L¹(λ + λπ)`, without `λπ ≪ λ` |
| **`universal_iff_superharmonic_const`**, `isUniversalFamilyEps_fixedPolicyFamily_iff_superharmonic` | (3) the criterion: `λ` finite, `π` Markov, nothing else; the same for the family `{π} × L²₊(λ)` |
| `isLiouvillePolicy_iff_essBounded`, `two_sub_le_errors_of_not_universal`, `errors_zero_outflow_le_two` | under `λπ ≪ λ`: `g` bounded a.e. suffices; a non-universal policy has pairs with errors `≥ 2 − η`, every `η > 0` |
| `IsLiouvillePolicy.absorbing`, `.isKernelErgodic`, `.potential_eq_zero` | a universal policy has only trivial absorbing sets, is ergodic for `λ`, and has no non-zero bounded potential (`λπ ≪ λ`) |
| `isLiouvillePolicy_iff_isKernelErgodic`, `universal_iff_ergodic_of_criterion` | with a finite invariant `λ̂ ~ λ`, Liouville is ergodicity: `EGF.universal_iff_ergodic` recovered |
| `ae_eq_const_of_two_moves`, **`isUniversalPolicy_of_stepMoves`**, `isUniversalPolicy_stepKernel`, `isUniversalPolicy_softmaxStepKernel` | (4) moves `T, T⁻¹`, `T` ergodic for the finite `λ` it preserves, one weight `> 0` a.e. |
| `isUniversalPolicy_torus_automorphism`, `isUniversalPolicy_torus_translation`, `ae_isUniversalPolicy_torus_translation`, `isUniversalPolicy_catMat` | (5) one automorphism without periodic integer vector, or one ergodic translation, of `𝕋ᵈ` with its inverse, any measurable softmax head |
| `isUniversalPolicy_halfCirclePolicy`, **`halfCircle_universal_without_invariant`**, `halfCircle_universal_without_invariant_sqrt_two` | (5) the half-circle policy is universal for every irrational `θ`, with no finite invariant `λ̂ ~ λ` |
| `stepMoves_weights_pos_needed`, `absorbKernel_not_universal`, `not_universalityErgodicSigmaFinite` | counterexamples: weights both vanishing somewhere; ergodic for `λ` with constant harmonic functions; ergodic for a σ-finite invariant `λ̂ ~ λ` |

## Hypothesis checklist

| paper hypothesis (`main.tex:775`) | here (`universal_iff_superharmonic_const`) |
|---|---|
| `(𝒮, λ)` a measured Polish space, `λ` finite | ⚠ weakened: any `MeasurableSpace S`; `[IsFiniteMeasure lam]` kept |
| `π` a Markov kernel | ✓ `[IsMarkovKernel π]` |
| ergodic, summable `L²`-mixing, an invariant `λ̂ ~ λ` | ⚠ replaced by `IsLiouvillePolicy lam π`, which is also necessary |
| `F_init, F_term` probabilities `≪ λ`, densities in `L²(λ)` | ✓; ⚠ weakened: no `L²` densities (`IsUniversalPolicy`) |
| `f_out ∈ L²(λ)`, errors `< ε` | ✓ with `f_out ≥ 0` bounded (`IsUniversalPolicy`) |

## SCOPE (disclosed)

The label is not marked. No statement of the paper or of v2 is refuted: the invariant measure of v2's
Theorem B.1 is sufficient and not necessary, and its converse is the case `g = 𝟙_{Aᶜ}` of (1). The
hypothesis `λπ ≪ λ` is not needed in (2); it is assumed only where the `λ`-class of `g` must
determine `πg` a.e. `g` is bounded everywhere in `IsSuperharmonic` because, without `λπ ≪ λ`, its
values on `λ`-null sets matter. Superharmonic cannot be replaced by harmonic, nor by ergodicity for
`λ` (`absorbKernel_not_universal`). (4) treats two moves inverse to each other; three moves or more
with general weights are not covered, and for five `λ`-preserving moves with continuous weights bounded
below universality can fail (`EGF.weights_bounded_below_not_universal`,
`EGF/Alpha/NotUniversal.lean`), as for the minimal four moves of `𝕋²`, at translations with a common
fixed point, with measurable weights `≥ a`, any `a < 1/11`
(`EGF.torus_weights_bounded_below_not_universal`, `EGF/Alpha/TorusSink.lean`). The positivity
hypothesis of (4) (one of the two weights a.e. positive) is sufficient and cannot be dropped
altogether (`stepMoves_weights_pos_needed`); it is not
claimed necessary. No rate: the outflow comes from Hahn–Banach. `λ` infinite is not treated. The
truncation step of `isUniversalPolicy_of_finite_outflow` is copied from
`EGF.universality_of_ergodic` (`EGF/UniversalityErgodic.lean`), where it is not a separate lemma.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-alpha-universal-criterion` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

section Criterion

variable {S : Type*} [MeasurableSpace S]

/-! ## Superharmonic functions -/

/-- **A bounded superharmonic function** of the policy `π` on `(𝒮, λ)`: `g` measurable, bounded, and
`∫ g dπ(x) ≤ g(x)` for `λ`-a.e. `x`. -/
def IsSuperharmonic (lam : Measure S) (π : Kernel S S) (g : S → ℝ) : Prop :=
  Measurable g ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧ ∀ᵐ x ∂lam, ∫ y, g y ∂(π x) ≤ g x

/-- **The Liouville property for superharmonic functions**: every bounded superharmonic function of
`π` is `λ`-a.e. equal to a constant. -/
def IsLiouvillePolicy (lam : Measure S) (π : Kernel S S) : Prop :=
  ∀ g : S → ℝ, IsSuperharmonic lam π g → ∃ c : ℝ, ∀ᵐ x ∂lam, g x = c

/-- A bounded measurable function is integrable for a finite measure. -/
theorem integrable_of_measurable_of_abs_le {μ : Measure S} [IsFiniteMeasure μ] {g : S → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

/-- `x ↦ ∫ g dπ(x)` is measurable. -/
theorem measurable_integral_policy (π : Kernel S S) [IsMarkovKernel π] {g : S → ℝ}
    (hg : Measurable g) : Measurable fun x => ∫ y, g y ∂(π x) :=
  (hg.stronglyMeasurable.integral_kernel (κ := π)).measurable

/-- `|g| ≤ C` gives `|∫ g dπ(x)| ≤ C`. -/
theorem abs_integral_policy_le (π : Kernel S S) [IsMarkovKernel π] {g : S → ℝ} {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) (x : S) : |∫ y, g y ∂(π x)| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := π x) (f := g) (ae_of_all _ hC)

/-- `∫ g d(μπ) = ∫ (∫ g dπ(x)) dμ(x)` for `g` bounded measurable. -/
theorem integral_bind_policy (π : Kernel S S) [IsMarkovKernel π] (μ : Measure S)
    [IsFiniteMeasure μ] {g : S → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∫ y, g y ∂(μ.bind π) = ∫ x, ∫ y, g y ∂(π x) ∂μ := by
  haveI : IsFiniteMeasure (μ.bind π) := isFiniteMeasure_bind π μ
  exact (integrable_kernelIntegral_and_integral_bind π
    (integrable_of_measurable_of_abs_le hg hC)).2

/-! ## Necessity -/

/-- `∫ h dν − ∫ h dμ ≤ c (ν − μ)⁺(𝒮)` for `0 ≤ h ≤ c`. -/
theorem integral_sub_integral_le_sub_univ (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {h : S → ℝ} (hh : Measurable h) {c : ℝ} (h0 : ∀ x, 0 ≤ h x) (hc : ∀ x, h x ≤ c) :
    ∫ x, h x ∂ν - ∫ x, h x ∂μ ≤ c * ((ν - μ) Set.univ).toReal := by
  have hb : ∀ x, |h x| ≤ c := fun x => by rw [abs_of_nonneg (h0 x)]; exact hc x
  have hle : ν ≤ (ν - μ) + μ := Measure.sub_le_iff_le_add.mp le_rfl
  have h1 : ∫ x, h x ∂ν ≤ ∫ x, h x ∂((ν - μ) + μ) :=
    integral_mono_measure hle (ae_of_all _ h0) (integrable_of_measurable_of_abs_le hh hb)
  rw [integral_add_measure (integrable_of_measurable_of_abs_le hh hb)
    (integrable_of_measurable_of_abs_le hh hb)] at h1
  have h2 : ∫ x, h x ∂(ν - μ) ≤ ∫ _, c ∂(ν - μ) :=
    integral_mono (integrable_of_measurable_of_abs_le hh hb) (integrable_const c) hc
  rw [integral_const, smul_eq_mul, mul_comm] at h2
  change _ ≤ c * ((ν - μ) Set.univ).toReal at h2
  linarith

/-- **The obstruction**: a superharmonic `g` with values in `[a, b]` bounds the errors of every
finite outflow `F_out ≪ λ` from below:
`2 (∫ g dF_term − ∫ g dF_init) ≤ (b − a) (δF_init(𝒮) + δF_term(𝒮))`. -/
theorem two_mul_integral_sub_le_errors (lam : Measure S) (π : Kernel S S) [IsMarkovKernel π]
    {g : S → ℝ} (hg : Measurable g) {a b : ℝ} (ha : ∀ x, a ≤ g x) (hb : ∀ x, g x ≤ b)
    (hsup : ∀ᵐ x ∂lam, ∫ y, g y ∂(π x) ≤ g x)
    (Finit Fterm Fout : Measure S) [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm]
    [IsFiniteMeasure Fout] (hout : Fout ≪ lam) :
    2 * (∫ x, g x ∂Fterm - ∫ x, g x ∂Finit) ≤
      (b - a) * (initialError π Fout Finit Fterm Set.univ
        + terminalError π Fout Finit Fterm Set.univ).toReal := by
  have hC : ∀ x, |g x| ≤ max |a| |b| := fun x => abs_le_max_abs_abs (ha x) (hb x)
  have hI : ∀ (μ : Measure S) [IsFiniteMeasure μ], Integrable g μ := fun μ _ =>
    integrable_of_measurable_of_abs_le hg hC
  haveI : IsFiniteMeasure (inflow π Fout) := isFiniteMeasure_inflow π Fout
  set μ := Finit + inflow π Fout with hμ
  set ν := Fterm + Fout with hν
  have hmass : μ.real Set.univ = ν.real Set.univ := by
    simp only [Measure.real, hμ, hν, Measure.add_apply, measure_univ, inflow, bind_univ]
  have h1 := integral_sub_integral_le_sub_univ μ ν (hg.sub_const a)
    (fun x => sub_nonneg.2 (ha x)) (c := b - a) (fun x => by linarith [hb x])
  have h2 := integral_sub_integral_le_sub_univ ν μ (measurable_const.sub hg : Measurable (b - g ·))
    (fun x => sub_nonneg.2 (hb x)) (c := b - a) (fun x => by linarith [ha x])
  rw [integral_sub (hI ν) (integrable_const a), integral_sub (hI μ) (integrable_const a),
    integral_const, integral_const, hmass] at h1
  rw [integral_sub (integrable_const b) (hI ν), integral_sub (integrable_const b) (hI μ),
    integral_const, integral_const, hmass] at h2
  have h3 : ∫ x, g x ∂ν = ∫ x, g x ∂Fterm + ∫ x, g x ∂Fout := integral_add_measure (hI _) (hI _)
  have h4 : ∫ x, g x ∂μ = ∫ x, g x ∂Finit + ∫ x, ∫ y, g y ∂(π x) ∂Fout := by
    rw [hμ, integral_add_measure (hI _) (hI _), inflow, integral_bind_policy π Fout hg hC]
  have h5 : ∫ x, ∫ y, g y ∂(π x) ∂Fout ≤ ∫ x, g x ∂Fout :=
    integral_mono_ae (integrable_of_measurable_of_abs_le (measurable_integral_policy π hg)
      (abs_integral_policy_le π hC)) (hI _) (hout.ae_le hsup)
  have h6 : (initialError π Fout Finit Fterm Set.univ
      + terminalError π Fout Finit Fterm Set.univ).toReal =
      ((ν - μ) Set.univ).toReal + ((μ - ν) Set.univ).toReal :=
    ENNReal.toReal_add (measure_ne_top (ν - μ) _) (measure_ne_top (μ - ν) _)
  rw [h6, mul_add]
  linarith

/-- The normalized restriction of `λ` to a non-null set: a probability `≪ λ` with bounded density. -/
theorem exists_probability_on (lam : Measure S) [IsFiniteMeasure lam] {A : Set S}
    (hA : MeasurableSet A) (h0 : lam A ≠ 0) : ∃ P : Measure S, IsProbabilityMeasure P ∧ P ≪ lam ∧
      (∃ C : ℝ≥0, ∀ᵐ s ∂lam, P.rnDeriv lam s ≤ C) ∧ ∀ᵐ x ∂P, x ∈ A := by
  have hm : Measurable (A.indicator fun _ : S => (lam A)⁻¹) := measurable_const.indicator hA
  have hval : ∀ {B : Set S}, MeasurableSet B →
      lam.withDensity (A.indicator fun _ => (lam A)⁻¹) B = (lam A)⁻¹ * lam (A ∩ B) := by
    intro B hB
    rw [withDensity_apply _ hB, lintegral_indicator_const hA, Measure.restrict_apply hA]
  refine ⟨lam.withDensity (A.indicator fun _ => (lam A)⁻¹), ⟨?_⟩,
    withDensity_absolutelyContinuous _ _, ⟨((lam A)⁻¹).toNNReal, ?_⟩, ?_⟩
  · rw [hval MeasurableSet.univ, Set.inter_univ]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)
  · filter_upwards [Measure.rnDeriv_withDensity lam hm] with s hs
    rw [hs, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr h0)]
    exact Set.indicator_le_self' (fun _ _ => zero_le) s
  · rw [ae_iff]
    change lam.withDensity _ Aᶜ = 0
    rw [hval hA.compl, Set.inter_compl_self, measure_empty, mul_zero]

/-- **The blocking pair, with its constant**: `g` superharmonic with values in `[a, b]`, `g ≤ u` and
`v ≤ g` on two non-null sets. Then two probabilities `≪ λ` with bounded densities, `F_init` carried
by `{g ≤ u}` and `F_term` by `{v ≤ g}`, have
`2 (v − u) ≤ (b − a) (δF_init(𝒮) + δF_term(𝒮))` for every finite outflow `F_out ≪ λ`. -/
theorem exists_blocking_pair (lam : Measure S) [IsFiniteMeasure lam] (π : Kernel S S)
    [IsMarkovKernel π] {g : S → ℝ} (hg : Measurable g) {a b : ℝ} (ha : ∀ x, a ≤ g x)
    (hb : ∀ x, g x ≤ b) (hsup : ∀ᵐ x ∂lam, ∫ y, g y ∂(π x) ≤ g x) {u v : ℝ}
    (hu : lam {x | g x ≤ u} ≠ 0) (hv : lam {x | v ≤ g x} ≠ 0) :
    ∃ Finit Fterm : Measure S, IsProbabilityMeasure Finit ∧ IsProbabilityMeasure Fterm ∧
      Finit ≪ lam ∧ Fterm ≪ lam ∧
      (∃ C : ℝ≥0, ∀ᵐ s ∂lam, Finit.rnDeriv lam s ≤ C) ∧
      (∃ C : ℝ≥0, ∀ᵐ s ∂lam, Fterm.rnDeriv lam s ≤ C) ∧
      (∀ᵐ x ∂Finit, g x ≤ u) ∧ (∀ᵐ x ∂Fterm, v ≤ g x) ∧
      ∀ Fout : Measure S, IsFiniteMeasure Fout → Fout ≪ lam →
        2 * (v - u) ≤ (b - a) * (initialError π Fout Finit Fterm Set.univ
          + terminalError π Fout Finit Fterm Set.univ).toReal := by
  obtain ⟨P, hP, hPac, hPb, hPu⟩ :=
    exists_probability_on lam (measurableSet_le hg measurable_const) hu
  obtain ⟨Q, hQ, hQac, hQb, hQv⟩ :=
    exists_probability_on lam (measurableSet_le measurable_const hg) hv
  refine ⟨P, Q, hP, hQ, hPac, hQac, hPb, hQb, hPu, hQv, fun F hF hFac => ?_⟩
  have hC : ∀ x, |g x| ≤ max |a| |b| := fun x => abs_le_max_abs_abs (ha x) (hb x)
  have h1 : ∫ x, g x ∂P ≤ u := by
    have := integral_mono_ae (μ := P) (integrable_of_measurable_of_abs_le hg hC)
      (integrable_const u) hPu
    simpa using this
  have h2 : v ≤ ∫ x, g x ∂Q := by
    have := integral_mono_ae (μ := Q) (integrable_const v)
      (integrable_of_measurable_of_abs_le hg hC) hQv
    simpa using this
  have := two_mul_integral_sub_le_errors lam π hg ha hb hsup P Q F hFac
  linarith

/-- A bounded function which is not a.e. constant has essential bounds `m < M`: `m ≤ g ≤ M` a.e.,
and for every `η > 0` neither `{g ≤ m + η}` nor `{M − η ≤ g}` is null. -/
theorem exists_essential_bounds {lam : Measure S} {g : S → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    (hne : ¬ ∃ c : ℝ, ∀ᵐ x ∂lam, g x = c) :
    ∃ m M : ℝ, m < M ∧ (∀ᵐ x ∂lam, m ≤ g x ∧ g x ≤ M) ∧
      ∀ η : ℝ, 0 < η → lam {x | g x ≤ m + η} ≠ 0 ∧ lam {x | M - η ≤ g x} ≠ 0 := by
  have hlam : (ae lam).NeBot := by
    rw [ae_neBot]; rintro rfl; exact hne ⟨0, by simp⟩
  have hbu : IsBoundedUnder (· ≤ ·) (ae lam) g :=
    isBoundedUnder_of ⟨C, fun x => (abs_le.1 (hC x)).2⟩
  have hbl : IsBoundedUnder (· ≥ ·) (ae lam) g :=
    isBoundedUnder_of ⟨-C, fun x => (abs_le.1 (hC x)).1⟩
  have h1 : ∀ᵐ x ∂lam, g x ≤ essSup g lam := ae_le_essSup hbu
  have h2 : ∀ᵐ x ∂lam, essInf g lam ≤ g x := ae_essInf_le hbl
  have hlt : essInf g lam < essSup g lam := by
    by_contra h
    refine hne ⟨essSup g lam, ?_⟩
    filter_upwards [h1, h2] with x h3 h4
    linarith [not_lt.1 h]
  refine ⟨essInf g lam, essSup g lam, hlt, h2.and h1, fun η hη => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · have : essInf g lam + η ≤ essInf g lam := by
      refine le_essInf_of_ae_le (hfbdd := hbu.isCoboundedUnder_ge) _ ?_
      have h3 : ∀ᵐ x ∂lam, ¬ g x ≤ essInf g lam + η := measure_eq_zero_iff_ae_notMem.1 h0
      filter_upwards [h3] with x hx using (not_le.1 hx).le
    linarith
  · have : essSup g lam ≤ essSup g lam - η := by
      refine essSup_le_of_ae_le (hfbdd := hbl.isCoboundedUnder_le) _ ?_
      have h3 : ∀ᵐ x ∂lam, ¬ essSup g lam - η ≤ g x := measure_eq_zero_iff_ae_notMem.1 h0
      filter_upwards [h3] with x hx using (not_le.1 hx).le
    linarith

/-- **Necessity**: a bounded superharmonic function that is not a.e. constant gives probabilities
`F_init, F_term ≪ λ` with bounded densities and a `δ > 0` below the errors of every finite outflow
`F_out ≪ λ`. Any Markov `π`, any finite `λ`. -/
theorem not_universal_of_superharmonic (lam : Measure S) [IsFiniteMeasure lam] (π : Kernel S S)
    [IsMarkovKernel π] {g : S → ℝ} (hg : IsSuperharmonic lam π g)
    (hne : ¬ ∃ c : ℝ, ∀ᵐ x ∂lam, g x = c) :
    ∃ Finit Fterm : Measure S, IsProbabilityMeasure Finit ∧ IsProbabilityMeasure Fterm ∧
      Finit ≪ lam ∧ Fterm ≪ lam ∧
      (∃ C : ℝ≥0, ∀ᵐ s ∂lam, Finit.rnDeriv lam s ≤ C) ∧
      (∃ C : ℝ≥0, ∀ᵐ s ∂lam, Fterm.rnDeriv lam s ≤ C) ∧
      ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ Fout : Measure S, IsFiniteMeasure Fout → Fout ≪ lam →
        δ ≤ initialError π Fout Finit Fterm Set.univ
          + terminalError π Fout Finit Fterm Set.univ := by
  obtain ⟨hgm, ⟨C, hC⟩, hsup⟩ := hg
  obtain ⟨m, M, hmM, -, hη⟩ := exists_essential_bounds hC hne
  obtain ⟨h1, h2⟩ := hη ((M - m) / 4) (by linarith)
  obtain ⟨P, Q, hP, hQ, hPac, hQac, hPb, hQb, -, -, hall⟩ := exists_blocking_pair lam π hgm
    (fun x => (abs_le.1 (hC x)).1) (fun x => (abs_le.1 (hC x)).2) hsup h1 h2
  obtain ⟨x₀⟩ : Nonempty S := nonempty_of_isProbabilityMeasure P
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x₀)
  refine ⟨P, Q, hP, hQ, hPac, hQac, hPb, hQb, ENNReal.ofReal ((M - m) / (2 * C + 1)),
    ENNReal.ofReal_pos.2 (div_pos (by linarith) (by linarith)), fun F hF hFac => ?_⟩
  have h3 := hall F hF hFac
  set e := initialError π F P Q Set.univ + terminalError π F P Q Set.univ with he
  haveI : IsFiniteMeasure (inflow π F) := isFiniteMeasure_inflow π F
  have hetop : e ≠ ∞ := ENNReal.add_ne_top.2
    ⟨measure_ne_top ((Q + F) - (P + inflow π F)) _, measure_ne_top ((P + inflow π F) - (Q + F)) _⟩
  rw [← ENNReal.ofReal_toReal hetop]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ e.toReal := ENNReal.toReal_nonneg
  nlinarith

/-- **A universal policy has the Liouville property** (any Markov `π`, any finite `λ`). -/
theorem isLiouvillePolicy_of_isUniversalPolicy (lam : Measure S) [IsFiniteMeasure lam]
    (π : Kernel S S) [IsMarkovKernel π] (h : IsUniversalPolicy lam π) :
    IsLiouvillePolicy lam π := by
  intro g hg
  by_contra hne
  obtain ⟨Finit, Fterm, h1, h2, hi, ht, -, -, δ, hδ, hall⟩ :=
    not_universal_of_superharmonic lam π hg hne
  obtain ⟨fout, -, -, hL, hlt⟩ := h Finit Fterm h1 h2 hi ht δ hδ
  have hfin : IsFiniteMeasure (lam.withDensity fun s => ENNReal.ofReal (fout s)) :=
    isFiniteMeasure_withDensity_ofReal (hL.integrable one_le_two).hasFiniteIntegral
  exact absurd ((hall _ hfin (withDensity_absolutelyContinuous _ _)).trans_lt hlt) (lt_irrefl _)

/-! ## The dual of `L¹` of a finite measure -/

/-- **`(L¹(μ))* = L^∞(μ)`** for a finite `μ`: a continuous linear functional on `L¹(μ)` is the
integration against a measurable function bounded by its norm (Riesz on `L²(μ)`, then density). -/
theorem exists_bounded_of_dual_L1 (μ : Measure S) [IsFiniteMeasure μ]
    (ℓ : StrongDual ℝ (Lp ℝ 1 μ)) : ∃ g : S → ℝ, Measurable g ∧ (∀ x, |g x| ≤ ‖ℓ‖) ∧
      ∀ u : Lp ℝ 1 μ, ℓ u = ∫ x, g x * u x ∂μ := by
  classical
  -- the inclusion `L² → L¹`
  let one : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) 1
  let J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1 one
  have hone : ∀ᵐ x ∂μ, one x = 1 := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with x hx
    rw [hx]; simp
  have hJ : ∀ f : Lp ℝ 2 μ, J f =ᵐ[μ] f := by
    intro f
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) one f, hone] with x h1 h2
    change ((ContinuousLinearMap.mul ℝ ℝ).holder 1 one f) x = f x
    rw [h1, h2]; simp
  have hJi : ∀ {A : Set S} (hA : MeasurableSet A) (c : ℝ),
      J (indicatorConstLp 2 hA (measure_ne_top μ _) c)
        = indicatorConstLp 1 hA (measure_ne_top μ _) c := by
    intro A hA c
    refine Lp.ext ((hJ _).trans ?_)
    exact (indicatorConstLp_coeFn).trans (indicatorConstLp_coeFn).symm
  let w : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (ℓ.comp J)
  have hw : ∀ f : Lp ℝ 2 μ, inner ℝ w f = ℓ (J f) := fun f => by
    simp only [w, InnerProductSpace.toDual_symm_apply]; rfl
  have hwi : Integrable w μ := (Lp.memLp w).integrable one_le_two
  have hset : ∀ {A : Set S} (hA : MeasurableSet A),
      ∫ x in A, w x ∂μ = ℓ (indicatorConstLp 1 hA (measure_ne_top μ _) 1) := by
    intro A hA
    rw [← hJi hA, ← hw, real_inner_comm]
    exact (L2.inner_indicatorConstLp_one hA (measure_ne_top μ _) w).symm
  have habs : ∀ {A : Set S}, MeasurableSet A → |∫ x in A, w x ∂μ| ≤ ‖ℓ‖ * μ.real A := by
    intro A hA
    rw [hset hA]
    refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
    simp
  have hle : ∀ᵐ x ∂μ, w x ≤ ‖ℓ‖ := by
    refine ae_le_of_forall_setIntegral_le hwi (integrable_const _) fun A hA _ => ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact (le_abs_self _).trans (habs hA)
  have hge : ∀ᵐ x ∂μ, -‖ℓ‖ ≤ w x := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hwi fun A hA _ => ?_
    rw [setIntegral_const, smul_eq_mul]
    have := (neg_abs_le _).trans' (neg_le_neg (habs hA))
    linarith
  have hwm : AEStronglyMeasurable w μ := (Lp.memLp w).1
  set g : S → ℝ := fun x => max (-‖ℓ‖) (min (hwm.mk w x) ‖ℓ‖) with hgdef
  have hgm : Measurable g :=
    measurable_const.max (hwm.stronglyMeasurable_mk.measurable.min measurable_const)
  have hgb : ∀ x, |g x| ≤ ‖ℓ‖ := fun x => abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith [norm_nonneg ℓ]) (min_le_right _ _)⟩
  have hgw : ∀ᵐ x ∂μ, g x = w x := by
    filter_upwards [hle, hge, hwm.ae_eq_mk] with x h1 h2 h3
    simp only [hgdef, ← h3, min_eq_left h1, max_eq_right h2]
  refine ⟨g, hgm, hgb, ?_⟩
  -- the integration against `g` as a functional on `L¹`
  let g' : Lp ℝ ∞ μ := (memLp_top_of_bound hgm.aestronglyMeasurable ‖ℓ‖ (ae_of_all _ hgb)).toLp g
  let G : StrongDual ℝ (Lp ℝ 1 μ) := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 g'
  have hG : ∀ u : Lp ℝ 1 μ, G u = ∫ x, g x * u x ∂μ := by
    intro u
    change (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 g' u = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_top_of_bound hgm.aestronglyMeasurable ‖ℓ‖
      (ae_of_all _ hgb))] with x hx
    simp only [g', hx, ContinuousLinearMap.mul_apply']
  suffices h : ∀ u : Lp ℝ 1 μ, ℓ u = G u from fun u => (h u).trans (hG u)
  intro u
  induction u using Lp.induction (hp_ne_top := ENNReal.one_ne_top) with
  | @indicatorConst c A hA hμA =>
    rw [Lp.simpleFunc.coe_indicatorConst, hG, ← hJi hA c, ← hw, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgw, hJ (indicatorConstLp 2 hA (measure_ne_top μ _) c)] with x h1 h2
    rw [h1, h2]; simp [mul_comm]
  | @add f₁ f₂ hf₁ hf₂ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | isClosed => exact isClosed_eq ℓ.continuous G.continuous

/-! ## Sufficiency -/

/-- **Bounded outflows are enough**: if every pair of probabilities `≪ λ` is reached within every
`ε` by some finite outflow `F ≪ λ`, then `π` is universal (truncate the density of `F`; the step is
that of `EGF.universality_of_ergodic`). -/
theorem isUniversalPolicy_of_finite_outflow (lam : Measure S) [IsFiniteMeasure lam]
    (π : Kernel S S) [IsMarkovKernel π]
    (h : ∀ Finit Fterm : Measure S, IsProbabilityMeasure Finit → IsProbabilityMeasure Fterm →
      Finit ≪ lam → Fterm ≪ lam → ∀ ε : ℝ≥0∞, 0 < ε → ∃ F : Measure S, IsFiniteMeasure F ∧
        F ≪ lam ∧ tvMass (Finit + F.bind π) (Fterm + F) < ε) : IsUniversalPolicy lam π := by
  intro Finit Fterm hP hQ hi ht ε hε
  haveI := hP
  haveI := hQ
  have hδpos : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  set δ := ε / 3 with hδ
  have h3δ : δ + (δ + δ) ≤ ε := by
    have : δ + (δ + δ) = 3 * (ε / 3) := by rw [hδ]; ring
    rw [this]; exact ENNReal.mul_div_le
  obtain ⟨F, hF, hFac, hFε⟩ := h Finit Fterm hP hQ hi ht δ hδpos
  set f := F.rnDeriv lam with hf
  have hFf : lam.withDensity f = F := Measure.withDensity_rnDeriv_eq F lam hFac
  have hfm : Measurable f := Measure.measurable_rnDeriv _ _
  have hFuniv : ∫⁻ s, f s ∂lam = F Set.univ := by
    rw [← hFf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hconv : Tendsto (fun M : ℕ => ∫⁻ s, min (f s) M ∂lam) atTop (𝓝 (∫⁻ s, f s ∂lam)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun M => (hfm.min measurable_const).aemeasurable) ?_ ?_
    · exact ae_of_all _ fun s M N hMN => min_le_min le_rfl (by exact_mod_cast hMN)
    · filter_upwards [Measure.rnDeriv_lt_top F lam] with s hs
      have : Tendsto (fun M : ℕ => ((M : ℝ≥0∞))) atTop (𝓝 ∞) := ENNReal.tendsto_nat_nhds_top
      have h2 := (tendsto_const_nhds (x := f s)).min this
      simpa using h2
  have hconv' : Tendsto (fun M : ℕ => ∫⁻ s, f s ∂lam - ∫⁻ s, min (f s) M ∂lam) atTop
      (𝓝 0) := by
    have hfin : ∫⁻ s, f s ∂lam ≠ ∞ := by rw [hFuniv]; exact measure_ne_top _ _
    have := ENNReal.Tendsto.sub tendsto_const_nhds hconv (Or.inl hfin)
    simpa using this
  obtain ⟨M, hM⟩ := (hconv'.eventually (gt_mem_nhds hδpos)).exists
  set FM := lam.withDensity fun s => min (f s) (M : ℝ≥0∞) with hFMdef
  have hFMle : FM ≤ F := hFf ▸ withDensity_mono (ae_of_all _ fun s => min_le_left _ _)
  haveI : IsFiniteMeasure FM := isFiniteMeasure_of_le F hFMle
  haveI : IsFiniteMeasure (F.bind π) := isFiniteMeasure_bind π F
  haveI : IsFiniteMeasure (FM.bind π) := isFiniteMeasure_bind π FM
  have htvF : tvMass FM F < δ := by
    rw [tvMass_of_le hFMle, ← hFuniv, hFMdef, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact hM
  refine ⟨fun s => (min (f s) (M : ℝ≥0∞)).toReal, fun s => ENNReal.toReal_nonneg,
    ⟨M, fun s => ?_⟩, ?_, ?_⟩
  · exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg M) (by simp)
  · refine MemLp.of_bound ((hfm.min measurable_const).ennreal_toReal.aestronglyMeasurable) M
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg M) (by simp)
  · have hFM : (lam.withDensity fun s => ENNReal.ofReal ((min (f s) (M : ℝ≥0∞)).toReal)) = FM := by
      rw [hFMdef]; congr 1; funext s
      exact ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top M)).ne
    rw [hFM, errors_eq_tvMass, inflow]
    have e1 : tvMass (Finit + FM.bind π) (Finit + F.bind π) < δ :=
      ((tvMass_add_left_le _ _ _).trans (tvMass_bind_le π _ _)).trans_lt htvF
    have e3 : tvMass (Fterm + F) (Fterm + FM) < δ :=
      (tvMass_add_left_le _ _ _).trans_lt (by rw [tvMass_comm]; exact htvF)
    calc tvMass (Finit + FM.bind π) (Fterm + FM)
        ≤ tvMass (Finit + FM.bind π) (Finit + F.bind π)
          + (tvMass (Finit + F.bind π) (Fterm + F) + tvMass (Fterm + F) (Fterm + FM)) :=
          (tvMass_triangle _ (Finit + F.bind π) _).trans
            (add_le_add le_rfl (tvMass_triangle _ (Fterm + F) _))
      _ < δ + (δ + δ) := ENNReal.add_lt_add e1 (ENNReal.add_lt_add hFε e3)
      _ ≤ ε := h3δ

/-- The density `dF/dμ` of a finite measure, as an element of `L¹(μ)`. -/
noncomputable def densityL1 (μ F : Measure S) [IsFiniteMeasure F] : Lp ℝ 1 μ :=
  (memLp_one_iff_integrable.2 (Measure.integrable_toReal_rnDeriv (μ := F) (ν := μ))).toLp _

/-- `densityL1 μ F` is `dF/dμ` a.e. -/
theorem coeFn_densityL1 (μ F : Measure S) [IsFiniteMeasure F] :
    densityL1 μ F =ᵐ[μ] fun x => (F.rnDeriv μ x).toReal := MemLp.coeFn_toLp _

/-- The density is additive. -/
theorem densityL1_add (μ F G : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure F]
    [IsFiniteMeasure G] : densityL1 μ (F + G) = densityL1 μ F + densityL1 μ G := by
  refine Lp.ext ?_
  filter_upwards [coeFn_densityL1 μ (F + G), coeFn_densityL1 μ F, coeFn_densityL1 μ G,
    Lp.coeFn_add (densityL1 μ F) (densityL1 μ G), Measure.rnDeriv_add' F G μ,
    Measure.rnDeriv_lt_top F μ, Measure.rnDeriv_lt_top G μ] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, ENNReal.toReal_add h6.ne h7.ne]

/-- The density is positively homogeneous. -/
theorem densityL1_smul (μ F : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure F] (c : ℝ≥0) :
    densityL1 μ (c • F) = (c : ℝ) • densityL1 μ F := by
  refine Lp.ext ?_
  filter_upwards [coeFn_densityL1 μ (c • F), coeFn_densityL1 μ F,
    Lp.coeFn_smul (c : ℝ) (densityL1 μ F), Measure.rnDeriv_smul_left F μ c] with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.toReal_mul, smul_eq_mul, ENNReal.coe_toReal]

/-- `∫ g (dF/dμ) dμ = ∫ g dF` for `F ≪ μ`. -/
theorem integral_mul_densityL1 (μ F : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure F]
    (hac : F ≪ μ) (g : S → ℝ) : ∫ x, g x * densityL1 μ F x ∂μ = ∫ x, g x ∂F := by
  rw [← integral_rnDeriv_smul hac]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_densityL1 μ F] with x h1
  rw [h1, smul_eq_mul, mul_comm]

/-- The total variation of `F − G` is at most the `L¹(μ)` distance of the densities. -/
theorem tvMass_le_norm_densityL1_sub (μ F G : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure F]
    [IsFiniteMeasure G] (hF : F ≪ μ) (hG : G ≪ μ) :
    tvMass F G ≤ ENNReal.ofReal ‖densityL1 μ F - densityL1 μ G‖ := by
  have h := tvMass_withDensity_le μ (Measure.measurable_rnDeriv F μ) (Measure.measurable_rnDeriv G μ)
  rw [Measure.withDensity_rnDeriv_eq F μ hF, Measure.withDensity_rnDeriv_eq G μ hG] at h
  refine h.trans_eq ?_
  rw [ofReal_norm, Lp.enorm_def, eLpNorm_one_eq_lintegral_enorm]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_densityL1 μ F, coeFn_densityL1 μ G,
    Lp.coeFn_sub (densityL1 μ F) (densityL1 μ G),
    Measure.rnDeriv_lt_top F μ, Measure.rnDeriv_lt_top G μ] with x h1 h2 h3 h4 h5
  rw [h3, Pi.sub_apply, h1, h2, tsub_add_tsub_eq_ofReal_abs h4.ne h5.ne, Real.enorm_eq_ofReal_abs]

/-- **Sufficiency** (Hahn–Banach): if every bounded superharmonic function of `π` is `λ`-a.e.
constant, `π` is universal. Any Markov `π`, any finite `λ`; `λπ ≪ λ` is not needed, the separation
being done in `L¹(λ + λπ)`. -/
theorem isUniversalPolicy_of_isLiouvillePolicy (lam : Measure S) [IsFiniteMeasure lam]
    (π : Kernel S S) [IsMarkovKernel π] (h : IsLiouvillePolicy lam π) :
    IsUniversalPolicy lam π := by
  refine isUniversalPolicy_of_finite_outflow lam π fun Finit Fterm hP hQ hi ht ε hε => ?_
  haveI : IsFiniteMeasure (lam.bind π) := isFiniteMeasure_bind π lam
  set μ : Measure S := lam + lam.bind π with hμ
  have hlμ : lam ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hpμ : ∀ {F : Measure S}, F ≪ lam → F.bind π ≪ μ := fun hF =>
    (Markov.bind_absolutelyContinuous_bind π hF).trans
      (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  haveI hfb : ∀ (F : Measure S) [IsFiniteMeasure F], IsFiniteMeasure (F.bind π) := fun F _ =>
    isFiniteMeasure_bind π F
  -- the cone of the defects `F − Fπ`
  let 𝒞 : Set (Lp ℝ 1 μ) := {u | ∃ (F : Measure S) (_ : IsFiniteMeasure F), F ≪ lam ∧
    u = densityL1 μ F - densityL1 μ (F.bind π)}
  have hsmul : ∀ u ∈ 𝒞, ∀ c : ℝ≥0, (c : ℝ) • u ∈ 𝒞 := by
    rintro u ⟨F, hF, hFac, rfl⟩ c
    refine ⟨c • F, inferInstance, hFac.smul_left c, ?_⟩
    have e : (c • F).bind π = c • F.bind π := Measure.bind_smul (c : ℝ≥0) F π
    have e' : densityL1 μ ((c • F).bind π) = densityL1 μ (c • F.bind π) := by simp only [e]
    rw [e', densityL1_smul, densityL1_smul, smul_sub]
  have hadd : ∀ u ∈ 𝒞, ∀ v ∈ 𝒞, u + v ∈ 𝒞 := by
    rintro u ⟨F, hF, hFac, rfl⟩ v ⟨G, hG, hGac, rfl⟩
    refine ⟨F + G, inferInstance, Measure.AbsolutelyContinuous.add_left hFac hGac, ?_⟩
    have e : (F + G).bind π = F.bind π + G.bind π := bind_add_measure π F G
    have e' : densityL1 μ ((F + G).bind π) = densityL1 μ (F.bind π + G.bind π) := by simp only [e]
    rw [e', densityL1_add, densityL1_add]
    abel
  have hconv : Convex ℝ 𝒞 := by
    intro u hu v hv a b ha hb _
    exact hadd _ (hsmul u hu ⟨a, ha⟩) _ (hsmul v hv ⟨b, hb⟩)
  have h0 : (0 : Lp ℝ 1 μ) ∈ 𝒞 := by
    have hz : (0 : Measure S).bind π = 0 := Measure.bind_zero_left _
    have hz' : densityL1 μ ((0 : Measure S).bind π) = densityL1 μ (0 : Measure S) := by simp only [hz]
    exact ⟨0, inferInstance, Measure.AbsolutelyContinuous.zero lam, by rw [hz', sub_self]⟩
  -- `F_init − F_term` is in its closure
  have hmem : densityL1 μ Finit - densityL1 μ Fterm ∈ closure 𝒞 := by
    by_contra hx
    obtain ⟨ℓ, r, hℓ, hr⟩ := geometric_hahn_banach_closed_point hconv.closure isClosed_closure hx
    have hr0 : 0 < r := by simpa using hℓ 0 (subset_closure h0)
    have hneg : ∀ u ∈ 𝒞, ℓ u ≤ 0 := by
      intro u hu
      by_contra hpos
      push Not at hpos
      have h1 := hℓ _ (subset_closure (hsmul u hu ⟨r / ℓ u, (div_pos hr0 hpos).le⟩))
      rw [map_smul, smul_eq_mul] at h1
      change r / ℓ u * ℓ u < r at h1
      rw [div_mul_cancel₀ _ hpos.ne'] at h1
      exact lt_irrefl _ h1
    obtain ⟨g, hgm, hgb, hg⟩ := exists_bounded_of_dual_L1 μ ℓ
    have hgi : ∀ (F : Measure S) [IsFiniteMeasure F], Integrable g F := fun F _ =>
      integrable_of_measurable_of_abs_le hgm hgb
    have hℓd : ∀ (F : Measure S) [IsFiniteMeasure F], F ≪ μ →
        ℓ (densityL1 μ F) = ∫ x, g x ∂F := fun F _ hF => by
      rw [hg, integral_mul_densityL1 μ F hF]
    -- `−g` is superharmonic
    have hsub : ∀ᵐ x ∂lam, g x ≤ ∫ y, g y ∂(π x) := by
      refine ae_le_of_forall_setIntegral_le (hgi lam) (integrable_of_measurable_of_abs_le
        (measurable_integral_policy π hgm) (abs_integral_policy_le π hgb)) fun A hA _ => ?_
      have hAac : lam.restrict A ≪ lam := Measure.restrict_le_self.absolutelyContinuous
      have h1 := hneg _ ⟨lam.restrict A, inferInstance, hAac, rfl⟩
      rw [map_sub, hℓd _ (hAac.trans hlμ), hℓd _ (hpμ hAac),
        integral_bind_policy π _ hgm hgb] at h1
      linarith
    obtain ⟨c, hc⟩ := h (fun x => -g x) ⟨hgm.neg, ⟨‖ℓ‖, fun x => by rw [abs_neg]; exact hgb x⟩, by
      filter_upwards [hsub] with x hx
      rw [integral_neg]; linarith⟩
    have hconst : ∀ (P : Measure S) [IsProbabilityMeasure P], P ≪ lam → ∫ x, g x ∂P = -c := by
      intro P _ hPac
      have : ∫ x, g x ∂P = ∫ _, -c ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hPac.ae_le hc] with x hx
        linarith
      rw [this]; simp
    rw [map_sub, hℓd _ (hi.trans hlμ), hℓd _ (ht.trans hlμ), hconst Finit hi, hconst Fterm ht,
      sub_self] at hr
    linarith
  -- hence an outflow with a small defect
  obtain ⟨η, hη0, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | hεt
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hεt, ENNReal.ofReal_toReal_le⟩
  obtain ⟨u, ⟨F, hF, hFac, rfl⟩, hu⟩ := Metric.mem_closure_iff.1 hmem η hη0
  refine ⟨F, hF, hFac, ?_⟩
  refine (tvMass_le_norm_densityL1_sub μ _ _
    (Measure.AbsolutelyContinuous.add_left (hi.trans hlμ) (hpμ hFac))
    (Measure.AbsolutelyContinuous.add_left (ht.trans hlμ) (hFac.trans hlμ))).trans_lt ?_
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hη0).2 ?_) hηε
  rw [dist_eq_norm] at hu
  rw [densityL1_add, densityL1_add, add_sub_add_comm, ← neg_sub (densityL1 μ F), ← sub_eq_add_neg]
  exact hu

/-- **The criterion**: on a finite `(𝒮, λ)`, a Markov kernel `π` is universal
(`EGF.IsUniversalPolicy`, the conclusion of Theorem B.1) iff every bounded superharmonic function
of `π` is `λ`-a.e. constant. No invariant measure, no ergodicity, no `λπ ≪ λ`. -/
theorem universal_iff_superharmonic_const (lam : Measure S) [IsFiniteMeasure lam] (π : Kernel S S)
    [IsMarkovKernel π] : IsUniversalPolicy lam π ↔ IsLiouvillePolicy lam π :=
  ⟨isLiouvillePolicy_of_isUniversalPolicy lam π, isUniversalPolicy_of_isLiouvillePolicy lam π⟩

/-- **The criterion for the family `{π} × L²₊(λ)`** (`def:universal_family`, ε-form of record). -/
theorem isUniversalFamilyEps_fixedPolicyFamily_iff_superharmonic (lam : Measure S)
    [IsFiniteMeasure lam] (π : Kernel S S) [IsMarkovKernel π] :
    IsUniversalFamilyEps lam (fixedPolicyFamily lam π) ↔ IsLiouvillePolicy lam π := by
  constructor
  · intro hU g hg
    by_contra hne
    obtain ⟨P, Q, h1, h2, hi, ht, hbi, hbt, δ, hδ, hall⟩ :=
      not_universal_of_superharmonic lam π hg hne
    obtain ⟨F, ⟨hFπ, f, -, -, hf⟩, hlt⟩ := hU Q P h2 h1 ht hi hbt hbi δ hδ
    have := hall F.outflow inferInstance (hf ▸ withDensity_absolutelyContinuous _ _)
    rw [hFπ] at hlt
    exact absurd (this.trans_lt hlt) (lt_irrefl _)
  · intro h
    refine isUniversalFamilyEps_of_policy_of_isDenseNonnegConeL2 lam _ π
      (isUniversalPolicy_of_isLiouvillePolicy lam π h) {f | MemLp f 2 lam ∧ ∀ s, 0 ≤ f s}
      (fun f hf => ?_) (fun g hg hgnn η hη => ⟨g, ⟨hg, hgnn⟩, hg.1, by simpa using hη⟩)
    haveI : IsFiniteMeasure (lam.withDensity fun s => ENNReal.ofReal (f s)) :=
      isFiniteMeasure_withDensity_ofReal (hf.1.integrable one_le_two).hasFiniteIntegral
    exact ⟨⟨π, lam.withDensity (fun s => ENNReal.ofReal (f s)), inferInstance, inferInstance⟩,
      ⟨rfl, f, hf.1, hf.2, rfl⟩, rfl, rfl⟩

/-! ## Under `λπ ≪ λ`: a.e. classes, and the constant `2` -/

/-- Under `λπ ≪ λ` superharmonicity only sees the `λ`-class of `g`. -/
theorem ae_integral_policy_congr {lam : Measure S} {π : Kernel S S} [IsMarkovKernel π]
    (hns : lam.bind π ≪ lam) {g g' : S → ℝ} (h : ∀ᵐ x ∂lam, g x = g' x) :
    ∀ᵐ x ∂lam, ∫ y, g y ∂(π x) = ∫ y, g' y ∂(π x) := by
  have h1 : ∀ᵐ x ∂lam, ∀ᵐ y ∂(π x), g y = g' y :=
    Measure.ae_ae_of_ae_bind π.aemeasurable (hns.ae_le h)
  filter_upwards [h1] with x hx using integral_congr_ae hx

/-- **The essentially bounded form** under `λπ ≪ λ`: the Liouville property is equivalent to the
same statement for measurable `g` bounded and superharmonic `λ`-a.e. only. -/
theorem isLiouvillePolicy_iff_essBounded {lam : Measure S} {π : Kernel S S} [IsMarkovKernel π]
    (hns : lam.bind π ≪ lam) : IsLiouvillePolicy lam π ↔
      ∀ g : S → ℝ, AEMeasurable g lam → (∃ C : ℝ, ∀ᵐ x ∂lam, |g x| ≤ C) →
        (∀ᵐ x ∂lam, ∫ y, g y ∂(π x) ≤ g x) → ∃ c : ℝ, ∀ᵐ x ∂lam, g x = c := by
  refine ⟨fun h g hg ⟨C, hC⟩ hsup => ?_, fun h g ⟨hg, ⟨C, hC⟩, hsup⟩ =>
    h g hg.aemeasurable ⟨C, ae_of_all _ hC⟩ hsup⟩
  set g' : S → ℝ := fun x => max (-|C|) (min (hg.mk g x) |C|) with hg'
  have he : ∀ᵐ x ∂lam, g x = g' x := by
    filter_upwards [hC, hg.ae_eq_mk] with x h1 h2
    have h3 := abs_le.1 (h1.trans (le_abs_self C))
    simp only [hg', ← h2, min_eq_left h3.2, max_eq_right h3.1]
  obtain ⟨c, hc⟩ := h g' ⟨measurable_const.max (hg.measurable_mk.min measurable_const),
    ⟨|C|, fun x => abs_le.2 ⟨le_max_left _ _,
      max_le (by linarith [abs_nonneg C]) (min_le_right _ _)⟩⟩, by
    filter_upwards [he, hsup, ae_integral_policy_congr hns he] with x h1 h2 h3
    rw [← h3, ← h1]; exact h2⟩
  exact ⟨c, by filter_upwards [he, hc] with x h1 h2; rw [h1, h2]⟩

/-- **The gap is all or nothing** under `λπ ≪ λ`: a policy that is not universal has, for every
`η > 0`, probabilities with bounded densities and errors `≥ 2 − η` for every finite outflow
`≪ λ` (the zero outflow has errors at most `2`, `errors_zero_outflow_le_two`). -/
theorem two_sub_le_errors_of_not_universal (lam : Measure S) [IsFiniteMeasure lam]
    (π : Kernel S S) [IsMarkovKernel π] (hns : lam.bind π ≪ lam)
    (hU : ¬ IsUniversalPolicy lam π) {η : ℝ} (hη : 0 < η) :
    ∃ Finit Fterm : Measure S, IsProbabilityMeasure Finit ∧ IsProbabilityMeasure Fterm ∧
      Finit ≪ lam ∧ Fterm ≪ lam ∧
      (∃ C : ℝ≥0, ∀ᵐ s ∂lam, Finit.rnDeriv lam s ≤ C) ∧
      (∃ C : ℝ≥0, ∀ᵐ s ∂lam, Fterm.rnDeriv lam s ≤ C) ∧
      ∀ Fout : Measure S, IsFiniteMeasure Fout → Fout ≪ lam →
        2 - η ≤ (initialError π Fout Finit Fterm Set.univ
          + terminalError π Fout Finit Fterm Set.univ).toReal := by
  rw [universal_iff_superharmonic_const] at hU
  simp only [IsLiouvillePolicy, not_forall] at hU
  obtain ⟨g, ⟨hgm, ⟨C, hC⟩, hsup⟩, hne⟩ := hU
  obtain ⟨m, M, hmM, hbd, hlev⟩ := exists_essential_bounds hC hne
  set g' : S → ℝ := fun x => max m (min (g x) M) with hg'
  have he : ∀ᵐ x ∂lam, g x = g' x := by
    filter_upwards [hbd] with x h1
    simp only [hg', min_eq_left h1.2, max_eq_right h1.1]
  have hsup' : ∀ᵐ x ∂lam, ∫ y, g' y ∂(π x) ≤ g' x := by
    filter_upwards [he, hsup, ae_integral_policy_congr hns he] with x h1 h2 h3
    rw [← h3, ← h1]; exact h2
  set κ : ℝ := η * (M - m) / 4 with hκ
  have hd : 0 < M - m := sub_pos.2 hmM
  obtain ⟨h1, h2⟩ := hlev κ (by positivity)
  have h1' : lam {x | g' x ≤ m + κ} ≠ 0 := by
    rwa [measure_congr (t := {x | g x ≤ m + κ})]
    filter_upwards [he] with x hx
    exact propext (by change g' x ≤ _ ↔ g x ≤ _; rw [hx])
  have h2' : lam {x | M - κ ≤ g' x} ≠ 0 := by
    rwa [measure_congr (t := {x | M - κ ≤ g x})]
    filter_upwards [he] with x hx
    exact propext (by change _ ≤ g' x ↔ _ ≤ g x; rw [hx])
  obtain ⟨P, Q, hP, hQ, hPac, hQac, hPb, hQb, -, -, hall⟩ := exists_blocking_pair lam π
    (measurable_const.max (hgm.min measurable_const)) (fun x => le_max_left _ _)
    (fun x => max_le hmM.le (min_le_right _ _)) hsup' h1' h2'
  refine ⟨P, Q, hP, hQ, hPac, hQac, hPb, hQb, fun F hF hFac => ?_⟩
  have h3 := hall F hF hFac
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h3) hd
  rw [hκ]; ring

/-- The zero outflow has errors at most `2`. -/
theorem errors_zero_outflow_le_two (π : Kernel S S) (Finit Fterm : Measure S)
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] :
    initialError π 0 Finit Fterm Set.univ + terminalError π 0 Finit Fterm Set.univ ≤ 2 := by
  have h0 : inflow π 0 = 0 := Measure.bind_zero_left _
  rw [initialError, terminalError, h0, add_zero, add_zero, ← one_add_one_eq_two]
  exact add_le_add ((Measure.sub_le _).trans_eq measure_univ)
    ((Measure.sub_le _).trans_eq measure_univ)

/-! ## What the Liouville property excludes: absorbing sets and transience -/

/-- **Absorbing sets are null or conull** for a universal policy: `π(x, A) = 1` for `λ`-a.e.
`x ∈ A` suffices (`IsKernelErgodic` asks this only of the sets with `π(x, A) = 0` off `A` too). -/
theorem IsLiouvillePolicy.absorbing {lam : Measure S} {π : Kernel S S} [IsMarkovKernel π]
    (h : IsLiouvillePolicy lam π) {A : Set S} (hA : MeasurableSet A)
    (habs : ∀ᵐ x ∂lam, x ∈ A → π x A = 1) : lam A = 0 ∨ lam Aᶜ = 0 := by
  classical
  have hm : Measurable (Aᶜ.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA.compl
  obtain ⟨c, hc⟩ := h (Aᶜ.indicator fun _ => (1 : ℝ)) ⟨hm, ⟨1, fun x => by
    by_cases hx : x ∈ A <;> simp [hx]⟩, by
    filter_upwards [habs] with x hx
    rw [integral_indicator_const _ hA.compl, smul_eq_mul, mul_one]
    by_cases hxA : x ∈ A
    · have : π x Aᶜ = 0 := (prob_compl_eq_zero_iff hA).2 (hx hxA)
      simp [Measure.real, this, hxA]
    · simp [hxA]⟩
  by_cases hc0 : c = 0
  · right
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hc] with x hx hxA
    rw [Set.indicator_of_mem hxA, hc0] at hx
    exact one_ne_zero hx
  · left
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hc] with x hx hxA
    rw [Set.indicator_of_notMem (by simpa using hxA)] at hx
    exact hc0 hx.symm

/-- The Liouville property implies ergodicity for `λ`. -/
theorem IsLiouvillePolicy.isKernelErgodic {lam : Measure S} {π : Kernel S S} [IsMarkovKernel π]
    (h : IsLiouvillePolicy lam π) : IsKernelErgodic π lam := fun A hA hinv =>
  h.absorbing hA (by filter_upwards [hinv] with x hx hxA; rw [hx, Set.indicator_of_mem hxA]; rfl)

/-- **Transience is excluded** (`λπ ≪ λ`): a universal policy has no bounded potential. If `u` is
bounded measurable and `f = u − πu ≥ 0` a.e., then `f = 0` a.e. (`u = ∑ₙ πⁿf` is the potential of
`f` when the series is bounded). -/
theorem IsLiouvillePolicy.potential_eq_zero {lam : Measure S} {π : Kernel S S} [IsMarkovKernel π]
    (h : IsLiouvillePolicy lam π) (hns : lam.bind π ≪ lam) {u : S → ℝ}
    (hu : IsSuperharmonic lam π u) : ∀ᵐ x ∂lam, u x - ∫ y, u y ∂(π x) = 0 := by
  obtain ⟨c, hc⟩ := h u hu
  filter_upwards [hc, ae_integral_policy_congr hns hc] with x h1 h2
  rw [h1, h2]; simp

/-! ## Theorem B.1 under ergodicity, recovered -/

/-- **Under a finite invariant `λ̂ ~ λ`, ergodicity gives the Liouville property**:
`EGF.ae_eq_const_of_kernelIntegral_le` applied to `g + C ≥ 0`. -/
theorem isLiouvillePolicy_of_isKernelErgodic (lam : Measure S) (π : Kernel S S)
    [IsMarkovKernel π] (lamHat : Measure S) [IsFiniteMeasure lamHat]
    (hinv : lamHat.bind π = lamHat) (hac : lamHat ≪ lam) (hac' : lam ≪ lamHat)
    (herg : IsKernelErgodic π lamHat) : IsLiouvillePolicy lam π := by
  rintro g ⟨hg, ⟨C, hC⟩, hsup⟩
  have hi : ∀ (μ : Measure S) [IsFiniteMeasure μ], Integrable g μ := fun μ _ =>
    integrable_of_measurable_of_abs_le hg hC
  obtain ⟨a, ha⟩ := ae_eq_const_of_kernelIntegral_le π lamHat hinv herg (h := fun x => g x + C)
    (hg.add_const C) (fun x => by have := (abs_le.1 (hC x)).1; simp only [Pi.zero_apply]; linarith)
    ((hi lamHat).add (integrable_const C)) (by
      filter_upwards [hac.ae_le hsup] with x hx
      rw [kernelIntegral, integral_add (hi _) (integrable_const C)]
      simpa using hx)
  exact ⟨a - C, by filter_upwards [hac'.ae_le ha] with x hx; linarith⟩

/-- **Under a finite invariant `λ̂ ~ λ` the Liouville property is ergodicity.** -/
theorem isLiouvillePolicy_iff_isKernelErgodic (lam : Measure S) (π : Kernel S S)
    [IsMarkovKernel π] (lamHat : Measure S) [IsFiniteMeasure lamHat]
    (hinv : lamHat.bind π = lamHat) (hac : lamHat ≪ lam) (hac' : lam ≪ lamHat) :
    IsLiouvillePolicy lam π ↔ IsKernelErgodic π lamHat :=
  ⟨fun h => (isKernelErgodic_congr hac' hac).1 h.isKernelErgodic,
    isLiouvillePolicy_of_isKernelErgodic lam π lamHat hinv hac hac'⟩

/-- **Theorem B.1 under ergodicity, by the criterion** (`EGF.universal_iff_ergodic`, a second
proof: Hahn–Banach instead of von Neumann's mean ergodic theorem). -/
theorem universal_iff_ergodic_of_criterion (lam : Measure S) [IsFiniteMeasure lam] (π : Kernel S S)
    [IsMarkovKernel π] (lamHat : Measure S) [IsFiniteMeasure lamHat]
    (hinv : lamHat.bind π = lamHat) (hac : lamHat ≪ lam) (hac' : lam ≪ lamHat) :
    IsUniversalPolicy lam π ↔ IsKernelErgodic π lamHat :=
  (universal_iff_superharmonic_const lam π).trans
    (isLiouvillePolicy_iff_isKernelErgodic lam π lamHat hinv hac hac')

/-! ## Two moves inverse to each other -/

/-- **The two-move argument**: `T` ergodic for a finite `λ`, `a > 0` and `b ≥ 0` a.e., and
`a (g∘T − g) + b (g∘T⁻¹ − g) ≤ 0` a.e. for a bounded measurable `g`. Then `g` is a.e. constant:
`{g∘T ≤ g}` is mapped into itself by `T`, hence null or conull, and `∫ (g∘T − g) dλ = 0`. -/
theorem ae_eq_const_of_two_moves {lam : Measure S} [IsFiniteMeasure lam] {T : S ≃ᵐ S}
    (hT : Ergodic T lam) {a b g : S → ℝ} (ha : ∀ᵐ x ∂lam, 0 < a x) (hb : ∀ᵐ x ∂lam, 0 ≤ b x)
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    (h : ∀ᵐ x ∂lam, a x * (g (T x) - g x) + b x * (g (T.symm x) - g x) ≤ 0) :
    ∃ c : ℝ, ∀ᵐ x ∂lam, g x = c := by
  have hgi : Integrable g lam := integrable_of_measurable_of_abs_le hg hC
  have hgT : Integrable (fun x => g (T x)) lam :=
    integrable_of_measurable_of_abs_le (hg.comp T.measurable) fun x => hC _
  have h0 : ∫ x, (g (T x) - g x) ∂lam = 0 := by
    rw [integral_sub hgT hgi, hT.toMeasurePreserving.integral_comp T.measurableEmbedding g, sub_self]
  have hA : MeasurableSet {x | g (T x) - g x ≤ 0} :=
    measurableSet_le ((hg.comp T.measurable).sub hg) measurable_const
  have hstep : ∀ᵐ x ∂lam, g (T x) - g x ≤ 0 → g (T (T x)) - g (T x) ≤ 0 := by
    have hq := hT.quasiMeasurePreserving
    filter_upwards [hq.ae h, hq.ae ha, hq.ae hb] with x h1 h2 h3 h4
    rw [T.symm_apply_apply] at h1
    have h5 : 0 ≤ b (T x) * (g x - g (T x)) := mul_nonneg h3 (by linarith)
    by_contra h6
    have := mul_pos h2 (not_le.1 h6)
    linarith
  have hd : ∀ᵐ x ∂lam, g (T x) - g x = 0 := by
    rcases hT.ae_empty_or_univ_of_ae_le_preimage hA.nullMeasurableSet hstep with h1 | h1
    · have h2 : ∀ᵐ x ∂lam, 0 ≤ g (T x) - g x := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (ae_eq_empty.1 h1)] with x hx
        exact (not_le.1 hx).le
      exact (integral_eq_zero_iff_of_nonneg_ae h2 (hgT.sub hgi)).1 h0
    · have h2 : ∀ᵐ x ∂lam, 0 ≤ -(g (T x) - g x) := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (ae_eq_univ.1 h1)] with x hx
        exact neg_nonneg.2 (not_not.1 hx)
      have h3 := (integral_eq_zero_iff_of_nonneg_ae h2 (hgT.sub hgi).neg).1
        (by rw [integral_neg, h0, neg_zero])
      filter_upwards [h3] with x hx
      exact neg_eq_zero.1 hx
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp₀ hg.nullMeasurable
    (by filter_upwards [hd] with x hx using sub_eq_zero.1 hx)
  exact ⟨c, hc⟩

/-- **Two moves inverse to each other are universal**: `T` ergodic for the finite `λ` it preserves,
`π` an EGF policy with moves `T, T⁻¹` and any measurable weights, one of the two being `> 0` a.e.
No invariant measure of `π`, no drift condition, no integrability, no continuity. -/
theorem isUniversalPolicy_of_stepMoves {lam : Measure S} [IsFiniteMeasure lam] {T : S ≃ᵐ S}
    (hT : Ergodic T lam) {π : Kernel S S} {α : Fin 2 → S → ℝ}
    (hπ : IsEGFPolicy π (fun i => ⇑(stepMoves T i)) α)
    (hpos : (∀ᵐ x ∂lam, 0 < α 0 x) ∨ ∀ᵐ x ∂lam, 0 < α 1 x) : IsUniversalPolicy lam π := by
  haveI := hπ.isMarkovKernel
  refine isUniversalPolicy_of_isLiouvillePolicy lam π ?_
  rintro g ⟨hg, ⟨C, hC⟩, hsup⟩
  have key : ∀ᵐ x ∂lam, α 0 x * (g (T x) - g x) + α 1 x * (g (T.symm x) - g x) ≤ 0 := by
    filter_upwards [hsup] with x hx
    rw [hπ.integral_eq_sum_of_measurable hg, Fin.sum_univ_two] at hx
    have hs := hπ.weight_sum x
    rw [Fin.sum_univ_two] at hs
    change α 0 x * g (T x) + α 1 x * g (T.symm x) ≤ g x at hx
    have : g x = (α 0 x + α 1 x) * g x := by rw [hs, one_mul]
    linarith
  rcases hpos with h | h
  · exact ae_eq_const_of_two_moves hT h (ae_of_all _ (hπ.weight_nonneg 1)) hg hC key
  · refine ae_eq_const_of_two_moves hT.symm h (ae_of_all _ (hπ.weight_nonneg 0)) hg hC ?_
    filter_upwards [key] with x hx
    rw [T.symm_symm, add_comm]; exact hx

/-- **The walk `p δ_{Tx} + (1 − p) δ_{T⁻¹x}` is universal** for every ergodic `T` preserving the
finite `λ` and every measurable `p` with `0 < p < 1`. -/
theorem isUniversalPolicy_stepKernel {lam : Measure S} [IsFiniteMeasure lam] {T : S ≃ᵐ S}
    (hT : Ergodic T lam) {p : S → ℝ} (hp : Measurable p) (hp0 : ∀ x, 0 < p x)
    (hp1 : ∀ x, p x < 1) : IsUniversalPolicy lam (stepKernel T p hp) :=
  isUniversalPolicy_of_stepMoves hT (isEGFPolicy_stepKernel T hp hp0 hp1)
    (Or.inl (ae_of_all _ hp0))

/-- **The softmax policy on the moves `T, T⁻¹`**, with logits `s`. -/
noncomputable def softmaxStepKernel (T : S ≃ᵐ S) (s : Fin 2 → S → ℝ) (hs : ∀ i, Measurable (s i)) :
    Kernel S S :=
  egfKernel (fun i => ⇑(stepMoves T i)) (softmaxWeights s) (fun i => (stepMoves T i).measurable)
    (measurable_softmaxWeights hs)

/-- `softmaxStepKernel T s` is an EGF policy with moves `T, T⁻¹` and weights `softmaxWeights s`. -/
theorem isEGFPolicy_softmaxStepKernel (T : S ≃ᵐ S) (s : Fin 2 → S → ℝ)
    (hs : ∀ i, Measurable (s i)) :
    IsEGFPolicy (softmaxStepKernel T s hs) (fun i => ⇑(stepMoves T i)) (softmaxWeights s) :=
  isEGFPolicy_egfKernel _ _ _ _ (fun i x => (softmaxWeights_pos s i x).le) (sum_softmaxWeights s)

/-- **Every softmax head on `T, T⁻¹` is universal**, `T` ergodic, the logits only measurable. -/
theorem isUniversalPolicy_softmaxStepKernel {lam : Measure S} [IsFiniteMeasure lam] {T : S ≃ᵐ S}
    (hT : Ergodic T lam) (s : Fin 2 → S → ℝ) (hs : ∀ i, Measurable (s i)) :
    IsUniversalPolicy lam (softmaxStepKernel T s hs) :=
  isUniversalPolicy_of_stepMoves hT (isEGFPolicy_softmaxStepKernel T s hs)
    (Or.inl (ae_of_all _ (softmaxWeights_pos s 0)))

end Criterion

/-! ## Tori -/

section Torus

variable {d : ℕ}

/-- **One automorphism of `𝕋^d` without periodic integer vector, any translation part, and its
inverse, under any softmax head.** -/
theorem isUniversalPolicy_torus_automorphism {A : Matrix (Fin d) (Fin d) ℤ} (hA : IsUnit A.det)
    (hper : NoPeriodicVector A) (b : UnitAddTorus (Fin d)) (s : Fin 2 → UnitAddTorus (Fin d) → ℝ)
    (hs : ∀ i, Measurable (s i)) :
    IsUniversalPolicy volume (softmaxStepKernel (torusAffineMEquiv A b hA) s hs) :=
  isUniversalPolicy_softmaxStepKernel (ergodic_torusAffine_of_noPeriodic hA hper b) s hs

/-- **One ergodic translation of `𝕋^d` and its inverse, under any softmax head**: `x ↦ x ± b` with
`e_k(b) ≠ 1` for every `k ≠ 0`. -/
theorem isUniversalPolicy_torus_translation {b : UnitAddTorus (Fin d)}
    (hb : ∀ k : Fin d → ℤ, k ≠ 0 → UnitAddTorus.mFourier k b ≠ 1)
    (s : Fin 2 → UnitAddTorus (Fin d) → ℝ) (hs : ∀ i, Measurable (s i)) :
    IsUniversalPolicy volume (softmaxStepKernel (torusAffineMEquiv 1 b (by simp)) s hs) :=
  isUniversalPolicy_softmaxStepKernel (ergodic_torusAffine_one_of_mFourier_ne_one hb) s hs

/-- **Almost every translation will do**, for all softmax heads at once. -/
theorem ae_isUniversalPolicy_torus_translation : ∀ᵐ b : UnitAddTorus (Fin d),
    ∀ (s : Fin 2 → UnitAddTorus (Fin d) → ℝ) (hs : ∀ i, Measurable (s i)),
      IsUniversalPolicy volume (softmaxStepKernel (torusAffineMEquiv 1 b (by simp)) s hs) := by
  filter_upwards [ae_ergodic_torusAffine_one] with b hb s hs
  exact isUniversalPolicy_softmaxStepKernel hb s hs

/-- The cat map `[[2, 1], [1, 1]]` of `𝕋²` and its inverse, any translation, any softmax head. -/
theorem isUniversalPolicy_catMat (b : UnitAddTorus (Fin 2)) (s : Fin 2 → UnitAddTorus (Fin 2) → ℝ)
    (hs : ∀ i, Measurable (s i)) :
    IsUniversalPolicy volume
      (softmaxStepKernel (torusAffineMEquiv catMat b (by simp [det_catMat])) s hs) :=
  isUniversalPolicy_torus_automorphism _ noPeriodicVector_catMat b s hs

end Torus

/-! ## The half-circle policy -/

/-- **The half-circle policy is universal**, for every irrational `θ`. -/
theorem isUniversalPolicy_halfCirclePolicy {θ : ℝ} (hθ : Irrational θ) :
    IsUniversalPolicy volume (halfCirclePolicy θ) :=
  isUniversalPolicy_stepKernel (ergodic_circleRot hθ) measurable_halfP halfP_pos halfP_lt_one

/-- **Universality without an invariant measure**: for every irrational `θ` the half-circle policy
is an EGF of record with weights in `[1/3, 2/3]`; it is universal, and so is its family
`{π} × L²₊(λ)`; its only finite (and only σ-finite) invariant measure `≪ λ` is `0`; no finite
invariant measure is equivalent to `λ`, so the hypothesis of Theorem B.1 fails; and it is not
summably `L²`-mixing. -/
theorem halfCircle_universal_without_invariant {θ : ℝ} (hθ : Irrational θ) :
    IsEGFErgodic volume (halfCircleFlow θ) (stepMoves (circleRot θ)) (stepWeights halfP) ∧
      (∀ i x, 1 / 3 ≤ stepWeights halfP i x ∧ stepWeights halfP i x ≤ 2 / 3) ∧
      IsUniversalPolicy volume (halfCircleFlow θ).policy ∧
      IsUniversalFamilyEps volume (fixedPolicyFamily volume (halfCircleFlow θ).policy) ∧
      (∀ ν : Measure UnitAddCircle, SigmaFinite ν → ν.bind (halfCircleFlow θ).policy = ν →
        ν ≪ volume → ν = 0) ∧
      (¬ ∃ lamHat : Measure UnitAddCircle, IsFiniteMeasure lamHat ∧
        lamHat.bind (halfCircleFlow θ).policy = lamHat ∧ lamHat ≪ volume ∧ volume ≪ lamHat) ∧
      ¬ IsSummablyL2Mixing (halfCircleFlow θ).policy volume := by
  obtain ⟨h1, h2, -, -, -, h6, h7, h8⟩ := halfCircle_limits hθ
  have hU : IsUniversalPolicy volume (halfCircleFlow θ).policy :=
    isUniversalPolicy_halfCirclePolicy hθ
  exact ⟨h1, h2, hU, (isUniversalFamilyEps_fixedPolicyFamily_iff_superharmonic volume _).2
    ((universal_iff_superharmonic_const volume _).1 hU), h6, h7, h8⟩

/-- The instance `θ = √2`. -/
theorem halfCircle_universal_without_invariant_sqrt_two : Irrational (√2) ∧
    IsUniversalPolicy volume (halfCirclePolicy (√2)) ∧
      ¬ ∃ lamHat : Measure UnitAddCircle, IsFiniteMeasure lamHat ∧
        lamHat.bind (halfCirclePolicy (√2)) = lamHat ∧ lamHat ≪ volume ∧ volume ≪ lamHat :=
  ⟨irrational_sqrt_two, isUniversalPolicy_halfCirclePolicy irrational_sqrt_two,
    halfCircle_limits_sqrt_two⟩

/-! ## A positive weight is not a removable hypothesis -/

/-- `x ↦ x + 1` on `ZMod 3` is ergodic for the uniform probability. -/
theorem ergodic_cycle3_shift : Ergodic Cycle3.shift Cycle3.lam := by
  refine ⟨Cycle3.measurePreserving_shift, ⟨fun A _ hinv => ?_⟩⟩
  have hstep : ∀ x : ZMod 3, x + 1 ∈ A ↔ x ∈ A := fun x => by
    conv_rhs => rw [← hinv]
    rfl
  have h1 : (1 : ZMod 3) ∈ A ↔ (0 : ZMod 3) ∈ A := by simpa using hstep 0
  have h2 : (2 : ZMod 3) ∈ A ↔ (1 : ZMod 3) ∈ A := hstep 1
  by_cases h0 : (0 : ZMod 3) ∈ A
  · have : A = Set.univ := Set.eq_univ_of_forall fun x => by
      rcases AlphaCycle3.zmod3_cases x with rfl | rfl | rfl
      exacts [h0, h1.2 h0, h2.2 (h1.2 h0)]
    rw [this]; exact eventuallyConst_set.2 (Or.inl (by simp))
  · have : A = ∅ := Set.eq_empty_of_forall_notMem fun x => by
      rcases AlphaCycle3.zmod3_cases x with rfl | rfl | rfl
      exacts [h0, mt h1.1 h0, fun h => h0 (h1.1 (h2.1 h))]
    rw [this]; exact eventuallyConst_set.2 (Or.inr (by simp))

/-- **The positivity hypothesis of `isUniversalPolicy_of_stepMoves` cannot be dropped**: some
EGF policy with moves `T, T⁻¹`, `T` the ergodic shift of `ZMod 3`, is not universal. Witness (in
the proof): `p = 0` at `1` and `1` elsewhere, `{0, 1}` absorbing. -/
theorem stepMoves_weights_pos_needed : Ergodic Cycle3.shift Cycle3.lam ∧
    ∃ (π : Kernel (ZMod 3) (ZMod 3)) (α : Fin 2 → ZMod 3 → ℝ),
      IsEGFPolicy π (fun i => ⇑(stepMoves Cycle3.shift i)) α ∧ ¬ IsUniversalPolicy Cycle3.lam π := by
  refine ⟨ergodic_cycle3_shift, ?_⟩
  set p : ZMod 3 → ℝ := fun x => if x = 1 then 0 else 1 with hp
  have hπ : IsEGFPolicy (stepKernel Cycle3.shift p (measurable_of_countable _))
      (fun i => ⇑(stepMoves Cycle3.shift i)) (stepWeights p) := by
    refine isEGFPolicy_egfKernel _ _ _ _ (fun i x => ?_)
      fun x => by simp [Fin.sum_univ_two, stepWeights]
    fin_cases i
    · change 0 ≤ p x
      simp only [hp]; split_ifs <;> norm_num
    · change 0 ≤ 1 - p x
      simp only [hp]; split_ifs <;> norm_num
  refine ⟨_, _, hπ, fun hU => ?_⟩
  haveI := hπ.isMarkovKernel
  have hA : MeasurableSet ({0, 1} : Set (ZMod 3)) := MeasurableSet.of_discrete
  have h3 : ∀ x : ZMod 3, Cycle3.lam {x} ≠ 0 := fun x => by rw [Cycle3.lam_singleton]; norm_num
  rcases (isLiouvillePolicy_of_isUniversalPolicy _ _ hU).absorbing hA
    (ae_of_all _ fun x hx => by
      rw [hπ.apply_set x hA, Fin.sum_univ_two]
      rcases hx with rfl | rfl
      · have e : stepMoves Cycle3.shift 0 (0 : ZMod 3) = 1 := by
          change (0 : ZMod 3) + 1 = 1; decide
        have e0 : stepWeights p 0 (0 : ZMod 3) = 1 := by
          change p 0 = 1; simp [hp]
        have e1 : stepWeights p 1 (0 : ZMod 3) = 0 := by
          change 1 - p 0 = 0; simp [hp]
        rw [e, e0, e1]; simp
      · have e : stepMoves Cycle3.shift 1 (1 : ZMod 3) = 0 := by
          change Cycle3.shift.symm 1 = 0
          rw [Cycle3.shift_symm_apply, sub_self]
        have e0 : stepWeights p 0 (1 : ZMod 3) = 0 := by
          change p 1 = 0; simp [hp]
        have e1 : stepWeights p 1 (1 : ZMod 3) = 1 := by
          change 1 - p 1 = 1; simp [hp]
        rw [e, e0, e1]; simp) with h | h
  · exact h3 0 (measure_mono_null (by simp) h)
  · refine h3 2 (measure_mono_null (Set.singleton_subset_iff.2 ?_) h)
    change (2 : ZMod 3) ∉ ({0, 1} : Set (ZMod 3))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

/-! ## Ergodicity and harmonic functions are not enough -/

/-- The chain on two points that jumps to `true` and stays there. -/
noncomputable def absorbKernel : Kernel Bool Bool := Kernel.const Bool (Measure.dirac true)

instance : IsMarkovKernel absorbKernel := by unfold absorbKernel; infer_instance

/-- **A reducible chain on two points, uniform `λ`**: the chain is nonsingular, ergodic for `λ` in
the sense of invariant sets, and all its harmonic functions are constant; it is not universal,
`true` being absorbing. Neither ergodicity for `λ` nor the Liouville property for harmonic
functions can replace the superharmonic criterion. -/
theorem absorbKernel_not_universal :
    Coin.lam.bind absorbKernel ≪ Coin.lam ∧ IsKernelErgodic absorbKernel Coin.lam ∧
      (∀ g : Bool → ℝ, (∀ᵐ x ∂Coin.lam, ∫ y, g y ∂(absorbKernel x) = g x) →
        ∃ c : ℝ, ∀ x, g x = c) ∧
      ¬ IsUniversalPolicy Coin.lam absorbKernel := by
  have hall : ∀ {P : Bool → Prop}, (∀ᵐ x ∂Coin.lam, P x) → ∀ x, P x := by
    intro P hP x
    by_contra hx
    have h0 : Coin.lam {x | ¬ P x} = 0 := ae_iff.mp hP
    have hle : Coin.lam {x} ≤ Coin.lam {x | ¬ P x} :=
      measure_mono (Set.singleton_subset_iff.mpr hx)
    rw [h0, Coin.lam_singleton] at hle
    exact absurd hle (by norm_num)
  have hne : ∀ x, Coin.lam {x} ≠ 0 := fun x => by rw [Coin.lam_singleton]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
    have : A = ∅ := by
      by_contra h
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 h
      exact hne x (measure_mono_null (Set.singleton_subset_iff.2 hx) hA)
    rw [this, measure_empty]
  · intro A hA hinv
    have h1 := hall hinv false
    have h2 : absorbKernel false A = A.indicator 1 true := Measure.dirac_apply' _ hA
    rw [h2] at h1
    by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
    · right
      have : Aᶜ = ∅ := by ext b; cases b <;> simp [ht, hf]
      rw [this, measure_empty]
    · simp [ht, hf] at h1
    · simp [ht, hf] at h1
    · left
      have : A = ∅ := by ext b; cases b <;> simp [ht, hf]
      rw [this, measure_empty]
  · intro g hg
    refine ⟨g true, fun x => ?_⟩
    rw [← hall hg x]
    exact integral_dirac _ _
  · intro hU
    have hA : MeasurableSet ({true} : Set Bool) := MeasurableSet.of_discrete
    rcases (isLiouvillePolicy_of_isUniversalPolicy _ _ hU).absorbing hA
      (ae_of_all _ fun x _ => by
        change Measure.dirac true {true} = 1
        simp) with h | h
    · exact hne true h
    · exact hne false (measure_mono_null (by simp) h)

/-- **Theorem B.1 with `λ̂` only σ-finite**: « a Markov kernel ergodic for a σ-finite invariant
`λ̂ ~ λ` is universal ». False: `not_universalityErgodicSigmaFinite`. -/
def UniversalityErgodicSigmaFinite : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (lam : Measure S) [IsFiniteMeasure lam] (π : Kernel S S)
    [IsMarkovKernel π] (lamHat : Measure S) [SigmaFinite lamHat], lamHat.bind π = lamHat →
    lamHat ≪ lam → lam ≪ lamHat → IsKernelErgodic π lamHat → IsUniversalPolicy lam π

/-- **The shift of `ℤ` refutes it**: `n ↦ n + 1`, `λ̂` the counting measure, `λ` a finite measure
equivalent to it. The half-lines `{n ≥ 0}` are absorbing. So « finite » is needed in Theorem B.1. -/
theorem not_universalityErgodicSigmaFinite : ¬ UniversalityErgodicSigmaFinite := by
  intro h
  have hm : Measurable fun n : ℤ => n + 1 := measurable_of_countable _
  have hcount : ∀ {A : Set ℤ} (n : ℤ), n ∈ A → (Measure.count A : ℝ≥0∞) ≠ 0 := by
    intro A n hn h0
    rw [Measure.count_eq_zero_iff] at h0
    exact (h0 ▸ hn : n ∈ (∅ : Set ℤ))
  have hU := h ℤ Measure.count.toFinite (Kernel.deterministic _ hm) Measure.count ?_
    (absolutelyContinuous_toFinite _) (toFinite_absolutelyContinuous _) ?_
  · have hA : MeasurableSet (Set.Ici (0 : ℤ)) := MeasurableSet.of_discrete
    rcases (isLiouvillePolicy_of_isUniversalPolicy _ _ hU).absorbing hA
      (ae_of_all _ fun n hn => by
        rw [Kernel.deterministic_apply' hm _ hA, Set.indicator_of_mem]
        change (0 : ℤ) ≤ n + 1
        have : (0 : ℤ) ≤ n := hn
        omega) with h0 | h0
    · exact hcount 0 (by simp) (absolutelyContinuous_toFinite _ h0)
    · exact hcount (-1) (by simp) (absolutelyContinuous_toFinite _ h0)
  · change Measure.count.bind (fun n : ℤ => Measure.dirac (n + 1)) = Measure.count
    rw [Measure.bind_dirac_eq_map _ hm]
    exact (measurePreserving_add_right (Measure.count : Measure ℤ) 1).map_eq
  · intro A hA hinv
    have hstep : ∀ n : ℤ, n + 1 ∈ A ↔ n ∈ A := by
      intro n
      by_contra hn
      refine hcount (A := {x | ¬ Kernel.deterministic _ hm x A = A.indicator 1 x}) n ?_
        (ae_iff.1 hinv)
      intro he
      rw [Kernel.deterministic_apply' hm _ hA] at he
      by_cases h1 : n + 1 ∈ A <;> by_cases h2 : n ∈ A <;> simp_all
    have hz : ∀ n : ℤ, n ∈ A ↔ (0 : ℤ) ∈ A := by
      intro n
      induction n using Int.induction_on with
      | zero => rfl
      | succ k ih => rw [hstep]; exact ih
      | pred k ih => rw [← hstep, sub_add_cancel]; exact ih
    by_cases h0 : (0 : ℤ) ∈ A
    · right
      have : Aᶜ = ∅ := by ext n; simp [(hz n).2 h0]
      rw [this, measure_empty]
    · left
      have : A = ∅ := by ext n; simp [mt (hz n).1 h0]
      rw [this, measure_empty]

end EGF
