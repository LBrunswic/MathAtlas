import EGF.Quant.Stopping
import EGF.Quant.LInfty
import EGF.SpectralGap.Relations
import EGF.SpectralGap.BurgerTorus
import EGF.ToriMinimal
import EGF.DefEGF
import EGF.Alpha.Dirichlet

/-!
# Exact outflows: density `Gφ + F_out(𝒮)`, existence iff `ess inf Gφ > −∞`, least `𝔼(τ) = 1 + ‖(Gφ)⁻‖_∞`; and on `𝕋²` sources arbitrarily close to uniform that have none

`def:universal_family` — `main.tex:249` (statement `main.tex:249–252`; v2 at `c48e1dd`, l.277–281)

Target `T-egf-quant-exact` (DEC-305 (2); SYNTHESIS "Q9–Q11", Q9 "EGF transcription" and "For EGF the
`L^∞` side fails"; "For the quantitative Lean plan" B6, B7 (c)). The label is not marked: see SCOPE.

> On a state space $(\Statespace,\lambda)$, a family of generative flow family is universal if for
> any two distributions $\mu,\nu\ll \lambda$ with bounded density there is a flow
> $(\foutstar,\ForwardPolicyStar)$ in the family that is flow matching for $\Finit=\nu$ and
> $\Fterm=\mu$. (`main.tex:250–251`)

Notation: `λ` a probability, `π` Markov, `λπ = λ`; `Lf = d((fλ)π)/dλ` the paper's **transfer**
(`EGF.transfer`; not the Markov operator `Pf(x) = ∫ f dπ(x)`, its adjoint), `L₀` its restriction to
`L²₀(λ)` (`transferOp₀`); `φ = f_init − f_term` (`densityDiff`); `G = (I − L₀)⁻¹` (`greenSol`);
`m* = ‖(Gφ)⁻‖_∞ ∈ [0, ∞]` (`leastMass`); a one-sided gap is `⟪L₀x, x⟫ ≤ c‖x‖²`, `c < 1`.
Flow matching is `F_init + F_out π = F_term + F_out`, i.e. `f_out − L f_out = φ`.

## What is proved (no `sorry`)

| | |
|---|---|
| `isKernelErgodic_of_oneSidedGap` | (1) a one-sided gap makes `π` ergodic for `λ` |
| `greenSol`, `greenSol_eq_iff`, `norm_greenSol_le`, `greenSol_sub_transfer` | `Gφ` is the unique solution of `g − L₀g = φ` in `L²₀`; `‖Gφ‖₂ ≤ ‖φ‖₂/(1 − c)` |
| `outflow_density_eq` | (2) every exact outflow `≪ λ` has density `Gφ + F_out(𝒮)` |
| `isFlowMatching_ac_part` | the singular part of an exact outflow is a closed circulation: its part `≪ λ` is already exact |
| `isFlowMatching_greenSol_add`, `leastMass_ne_top_iff`, `leastMass_le_outflow` | (3) `(Gφ + a)λ` is exact when `≥ 0`; `m* < ∞` iff `ess inf Gφ > −∞`; every exact outflow has mass `≥ m*` |
| `ac_part_div_add_one_le_expectedTau`, `iInf_lintegral_stopTime_eq`, `exists_lintegral_stopTime_eq_leastMass` | (3) the infimum of `𝔼(τ)` over all exact samplers with policy `π` is `1 + m*/F_init(𝒮)`, attained when `m* < ∞` |
| **`exact_outflow_theory`** | (1)–(3) assembled |
| `leastMass_restrict`, `minimalMoves_exact_instance` | instances: the exact outflow `λ|_B`, `m* = λ(B)`; on `𝕋²`, `0 < m* < 1` and least `𝔼(τ) = 1 + λ(B)` |
| `exists_source_without_exact_outflow` | (4) the closed-graph step, any `π` with a gap and no bounded inverse of `I − L` on `L^∞₀` |
| `egfKernelConst_exists_source_without_exact_outflow`, **`minimalMoves_exists_source_without_exact_outflow`**, `minimalMoves_iInf_stopTime_eq_top` | (4) for EGF policies with constant weights and a gap; for the minimal four moves on `𝕋²`, every translation: for every `δ > 0` a source `f_init ≥ 0`, `|f_init − 1| ≤ δ`, `∫ f_init = 1`, with no finite exact outflow to `λ` |
| `minimalMoves_series_not_liftable` | on `𝕋²` the series `∑ₙ L₀ⁿφ` converges in `L²` to `Gφ`, and for such sources no finite multiple of `λ` lifts it to an outflow |
| `not_isUniversalFamily_of_policy`, **`minimalMoves_eps_universal_not_exact`** | the `L²` model's EGF family on `𝕋²`, translations fixed, is `ε`-universal and not universal in the sense of Definition 3.2 as printed |
| `MinimalMovesUniversalityExact`, `not_minimalMovesUniversalityExact`, `not_universalityExactCone_torus` | the exact statements as Props, refuted on `𝕋²` by a family at fixed translations |

## Hypothesis checklist

| roadmap | here |
|---|---|
| `λ` a probability, `π` Markov, `λπ = λ`, one-sided gap `c < 1` | ✓ carried |
| `F_init, F_term` probabilities with densities in `L²(λ)` | ⚠ weakened: finite, `≪ λ`, equal mass, `φ ∈ L²(λ)` |
| (3) outflows `≪ λ` | ⚠ weakened: any finite outflow, singular part allowed |
| (4) `f_init` bounded, `≥ 0`, `∫ f_init = 1`, uniform target | ✓, and `|f_init − 1| ≤ δ`, any `δ > 0` |
| (4) "no finite outflow `≪ volume`" | ⚠ strengthened conclusion: no finite measure at all |
| (4) any translations | ✓ `f_init` depends on the translations |

## SCOPE (disclosed)

The label is not marked: it is certified in `EGF/UniversalFamily.lean` in its corrected form of
record (C-18, `ε`-universality), which this file confirms: with uniform weights the exact form fails
on `𝕋²`, for bounded densities, the uniform target and an explicit `L²` gap
(`EGF.exact_universality_fails` is the witness on `Bool`). With all measurable state-dependent
weights it holds for these moves, at paired translations by `EGF/Quant/ExactSteering.lean` and at
every translation by `EGF/Quant/TwoHeads.lean`. (4) is non-constructive: no `f_init` is exhibited.
The refuted families use one policy
(uniform weights, fixed translations), since `f_init` depends on the policy. Families with countably
many constant positive weights and translations are refuted, with one `f_init`, in
`EGF/Quant/ExactGeneric.lean`; the family with free translations is not. An
exact stopping *rule* always exists between
two laws `≪ λ` of a chain ergodic for the invariant `λ` (Rost's filling scheme, rost1971markoff
Satz 2, 2a, cited as a remark and not used); (4) says that none is the stopping rule of a finite
outflow. Outflows are finite by definition ("a finite non-negative measure", `main.tex:161`):
`∞ · λ` satisfies the constraint trivially for all `F_init, F_term ≪ λ`. Infinite outflows are not
treated in Lean; that the `σ`-finite ones add no exact outflow in (4) is argued by hand only
(`campaign/T-egf-quant-exact/AUDIT-1.json`, `checks.infinite_outflows`). v2's l.279 (Definition 3.2,
`ε` form) is untouched; l.805 and l.906 ("the outflow is", "the outflow as", "a convergent series")
hold for the `ε`-exact lifted partial sums, not for the sum (`minimalMoves_series_not_liftable`).
The spectral gap itself is
`EGF.minimalMoves_gaps`; the failure of the `L^∞` theory is `EGF.not_exists_transfer_linfty_inverse`.
Nothing is ported from GFNBounds in this file.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-exact` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-! ## Outflows with a singular part -/

section Singular

variable {X : Type*} [MeasurableSpace X]

/-- **The singular part of an outflow is a closed circulation**: for `π` Markov with `λπ = λ` and
`F_init, F_term ≪ λ`, if a finite `F_out` (not assumed `≪ λ`) is flow matching, then so is its part
`≪ λ`, and its singular part is `π`-invariant. For invariant measures (`F_init = F_term = 0`) of EGF
policies, with `λ`-nonsingular moves instead of `λπ = λ`: `EGF.IsEGFPolicy.bind_lebesgue_parts`
(`EGF/Alpha/Kozlov.lean`). -/
theorem isFlowMatching_ac_part (π : Kernel X X) [IsMarkovKernel π] {lam : Measure X}
    [IsFiniteMeasure lam] (hinv : lam.bind π = lam) {Fout Finit Fterm : Measure X}
    [IsFiniteMeasure Fout] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (h : IsFlowMatching π Fout Finit Fterm) :
    IsFlowMatching π (lam.withDensity (Fout.rnDeriv lam)) Finit Fterm ∧
      (Fout.singularPart lam).bind π = Fout.singularPart lam := by
  set Fs := Fout.singularPart lam with hFs
  set Fa := lam.withDensity (Fout.rnDeriv lam) with hFa
  have hdec : Fout = Fs + Fa := Measure.haveLebesgueDecomposition_add Fout lam
  haveI : IsFiniteMeasure Fa := isFiniteMeasure_of_le Fout (by
    conv_rhs => rw [hdec]
    exact Measure.le_add_left le_rfl)
  have hFaac : Fa ≪ lam := withDensity_absolutelyContinuous _ _
  have hFaπ : Fa.bind π ≪ lam := by
    have := pushIter_ac_of_bind_ac π (Measure.absolutelyContinuous_of_le hinv.le) hFaac 1
    simpa [pushIter] using this
  have hbind : Fout.bind π = Fs.bind π + Fa.bind π := by
    conv_lhs => rw [hdec]
    exact bind_add_measure π _ _
  have h1 : Finit + (Fs.bind π + Fa.bind π) = Fterm + (Fs + Fa) := by
    rw [← hbind, ← hdec]; exact h
  have hs : (Fs.bind π).singularPart lam = Fs := by
    have h2 := congrArg (fun m : Measure X => m.singularPart lam) h1
    simp only [Measure.singularPart_add, Measure.singularPart_eq_zero_of_ac hinit,
      Measure.singularPart_eq_zero_of_ac hterm, Measure.singularPart_eq_zero_of_ac hFaac,
      Measure.singularPart_eq_zero_of_ac hFaπ, zero_add, add_zero] at h2
    rw [h2, hFs, Measure.singularPart_singularPart]
  have hFsπ : Fs.bind π = Fs := by
    refine (Measure.eq_of_le_of_measure_univ_eq ?_ (bind_univ π Fs).symm).symm
    calc Fs = (Fs.bind π).singularPart lam := hs.symm
      _ ≤ _ := Measure.singularPart_le _ _
  refine ⟨?_, hFsπ⟩
  change Finit + Fa.bind π = Fterm + Fa
  rw [hFsπ] at h1
  ext A hA
  have h3 := congrArg (fun m : Measure X => m A) h1
  simp only [Measure.add_apply] at h3 ⊢
  refine (ENNReal.add_right_inj (measure_ne_top Fs A)).1 ?_
  calc Fs A + (Finit A + Fa.bind π A) = Finit A + (Fs A + Fa.bind π A) := by ring
    _ = Fs A + (Fterm A + Fa A) := by rw [h3]; ring

end Singular

section Exact

variable {X : Type*} [MeasurableSpace X] {π : Kernel X X} [IsMarkovKernel π] {lam : Measure X}
  [IsProbabilityMeasure lam] (hinv : lam.bind π = lam)

/-! ## (1) A one-sided gap makes the policy ergodic -/

include hinv in
/-- The transfer fixes constants: `L(f + c) = Lf + c`. -/
theorem transfer_add_const {f : X → ℝ} (hf : Integrable f lam) (c : ℝ) :
    transfer π lam 1 (fun x => f x + c) =ᵐ[lam] fun x => transfer π lam 1 f x + c := by
  simp only [transfer_one_eq_densityAction]
  have e : (fun _ : X => c) = fun x => c * (1 : X → ℝ) x := by funext x; simp
  have hc : Markov.densityAction π lam (fun _ : X => c) =ᵐ[lam] fun _ => c := by
    rw [e]
    filter_upwards [Markov.densityAction_smul π c (ν := lam) (f := 1) (integrable_const (1 : ℝ)),
      Markov.densityAction_one π hinv] with x h1 h2
    rw [h1, h2]
  filter_upwards [Markov.densityAction_add π hinv hf (integrable_const c), hc] with x h1 h2
  rw [h1, h2]

include hinv in
/-- An invariant set carries an invariant measure: if `π(x, A) = 𝟙_A(x)` a.e. then
`λ|_A π = λ|_A`. -/
theorem bind_restrict_of_invariant {A : Set X} (hA : MeasurableSet A)
    (h : ∀ᵐ x ∂lam, π x A = A.indicator 1 x) : (lam.restrict A).bind π = lam.restrict A := by
  refine Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.2 fun B hB => ?_) (bind_univ π _)
  rw [Measure.bind_apply hB π.aemeasurable, Measure.restrict_apply hB]
  calc ∫⁻ x in A, π x B ∂lam ≤ ∫⁻ x in A, π x (B ∩ A) ∂lam := by
        refine lintegral_mono_ae ((ae_restrict_iff' hA).2 (h.mono fun x hx hxA => ?_))
        rw [Set.indicator_of_mem hxA, Pi.one_apply] at hx
        have h0 : π x Aᶜ = 0 := (prob_compl_eq_zero_iff hA).2 hx
        calc π x B ≤ π x (B ∩ A) + π x (B \ A) := measure_le_inter_add_sdiff _ _ _
          _ ≤ π x (B ∩ A) + 0 := by
              gcongr; exact (measure_mono fun y hy => hy.2).trans h0.le
          _ = _ := add_zero _
    _ ≤ ∫⁻ x, π x (B ∩ A) ∂lam := setLIntegral_le_lintegral _ _
    _ = lam (B ∩ A) := by
        rw [← Measure.bind_apply (hB.inter hA) π.aemeasurable, hinv]

include hinv in
/-- **(1) A one-sided gap of the transfer on `L²₀` makes `π` ergodic for `λ`**: an invariant `A`
gives `𝟙_A − λ(A) ∈ L²₀`, fixed by the transfer. -/
theorem isKernelErgodic_of_oneSidedGap {c : ℝ} (hc : c < 1)
    (hgap : OneSidedGap (transferOp₀ π lam hinv) c) : IsKernelErgodic π lam := by
  intro A hA h
  set a : ℝ := lam.real A with ha
  set ψ : X → ℝ := fun x => A.indicator (fun _ => (1 : ℝ)) x + -a with hψ
  have h1i : Integrable (A.indicator fun _ => (1 : ℝ)) lam := (integrable_const 1).indicator hA
  have hψm : MemLp ψ 2 lam :=
    ((memLp_const (1 : ℝ)).indicator hA).add (memLp_const (-a))
  have hψ0 : ∫ x, ψ x ∂lam = 0 := by
    rw [hψ, integral_add h1i (integrable_const _), integral_indicator_const _ hA]
    simp [ha]
  set y : L2Zero ℝ lam := ⟨hψm.toLp ψ, toLp_mem_L2Zero hψm hψ0⟩ with hy
  have hyae : ((y : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] ψ := hψm.coeFn_toLp
  have hr : (fun x => ((lam.restrict A).rnDeriv lam x).toReal)
      =ᵐ[lam] A.indicator fun _ => (1 : ℝ) := by
    filter_upwards [Measure.rnDeriv_restrict_self lam hA] with x hx
    rw [hx]
    by_cases hxA : x ∈ A <;> simp [hxA]
  have hfix1 : transfer π lam 1 (A.indicator fun _ => (1 : ℝ))
      =ᵐ[lam] A.indicator fun _ => (1 : ℝ) := by
    have h2 := Markov.densityAction_toReal_rnDeriv π lam (lam.restrict A)
      Measure.restrict_le_self.absolutelyContinuous
    rw [bind_restrict_of_invariant hinv hA h, Markov.densityAction_congr π lam hr] at h2
    exact h2.trans hr
  have hT : transferOp₀ π lam hinv y = y := by
    refine Subtype.ext (Lp.ext ?_)
    refine (coeFn_transferOp₀ hinv y).trans ?_
    rw [transfer_congr_ae π lam 1 hyae]
    filter_upwards [transfer_add_const hinv h1i (-a), hfix1, hyae] with x h1 h2 h3
    rw [h1, h2, h3]
  have hy0 : y = 0 := by
    have h3 := hgap.singularValueGap y
    rw [hT, sub_self, norm_zero] at h3
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h3 (by linarith))
  have h0 : ∀ᵐ x ∂lam, ψ x = 0 := by
    have h4 : ((y : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] 0 := by
      rw [hy0]; exact Lp.coeFn_zero _ _ _
    filter_upwards [hyae, h4] with x h5 h6
    rw [← h5, h6]; rfl
  by_cases ha0 : a = 0
  · left
    refine measure_eq_zero_iff_ae_notMem.2 (h0.mono fun x hx hxA => ?_)
    simp [hψ, hxA, ha0] at hx
  · right
    refine measure_eq_zero_iff_ae_notMem.2 (h0.mono fun x hx hxA => ?_)
    have hxA' : x ∉ A := hxA
    simp [hψ, hxA', ha0] at hx

/-! ## The Green operator -/

/-- **The Green solution** `Gφ = (I − L₀)⁻¹ φ` of the Poisson equation `g − L₀ g = φ` in `L²₀(λ)`,
`L₀` the paper's transfer (`Ring.inverse`; `0` when `I − L₀` is not invertible, which a one-sided
gap excludes: `greenSol_eq_iff`). -/
def greenSol (φ : L2Zero ℝ lam) : L2Zero ℝ lam := Ring.inverse (1 - transferOp₀ π lam hinv) φ

/-- **`Gφ` is the unique `g ∈ L²₀` with `g − L₀ g = φ`**, under a one-sided gap. -/
theorem greenSol_eq_iff {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (transferOp₀ π lam hinv) c)
    (φ g : L2Zero ℝ lam) : greenSol hinv φ = g ↔ g - transferOp₀ π lam hinv g = φ := by
  obtain ⟨R, h1, h2, -⟩ := hgap.exists_inverse_one_sub hc
  have hu : IsUnit (1 - transferOp₀ π lam hinv) := isUnit_iff_exists.2 ⟨R, h1, h2⟩
  constructor
  · rintro rfl
    exact congrArg (fun T : L2Zero ℝ lam →L[ℝ] L2Zero ℝ lam => T φ) (Ring.mul_inverse_cancel _ hu)
  · rintro rfl
    exact congrArg (fun T : L2Zero ℝ lam →L[ℝ] L2Zero ℝ lam => T g) (Ring.inverse_mul_cancel _ hu)

/-- `‖Gφ‖₂ ≤ ‖φ‖₂/(1 − c)`: the `L²` bound, which does not bound `ess inf Gφ`. -/
theorem norm_greenSol_le {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (transferOp₀ π lam hinv) c)
    (φ : L2Zero ℝ lam) : ‖greenSol hinv φ‖ ≤ ‖φ‖ / (1 - c) := by
  obtain ⟨g, ⟨hg, hgn⟩, -⟩ := exists_poisson_transferOp₀ hinv hgap hc φ
  rwa [(greenSol_eq_iff hinv hc hgap φ g).2 hg]

/-- The Poisson equation, pointwise: `Gφ − L(Gφ) = φ` a.e. -/
theorem greenSol_sub_transfer {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (transferOp₀ π lam hinv) c)
    (φ : L2Zero ℝ lam) :
    ∀ᵐ x ∂lam, (greenSol hinv φ : X → ℝ) x - transfer π lam 1 (greenSol hinv φ : X → ℝ) x
      = (φ : X → ℝ) x := by
  have h := (greenSol_eq_iff hinv hc hgap φ _).1 rfl
  have h' : ((greenSol hinv φ : Lp ℝ 2 lam) - (transferOp₀ π lam hinv (greenSol hinv φ) : Lp ℝ 2 lam))
      = (φ : Lp ℝ 2 lam) := congrArg Subtype.val h
  filter_upwards [Lp.coeFn_sub (greenSol hinv φ : Lp ℝ 2 lam)
    (transferOp₀ π lam hinv (greenSol hinv φ) : Lp ℝ 2 lam), coeFn_transferOp₀ hinv (greenSol hinv φ)]
    with x h1 h2
  rw [← h', h1, Pi.sub_apply, h2]

/-- **The least mass** `m* = ‖(Gφ)⁻‖_∞ = ess sup (−Gφ)⁺`, in `[0, ∞]`. -/
def leastMass (φ : L2Zero ℝ lam) : ℝ≥0∞ :=
  eLpNorm (fun x => max (-(greenSol hinv φ : X → ℝ) x) 0) ⊤ lam

/-- If `m* < ∞` then `Gφ + m* ≥ 0` a.e. -/
theorem greenSol_add_leastMass_nonneg {φ : L2Zero ℝ lam} (h : leastMass hinv φ ≠ ∞) :
    ∀ᵐ x ∂lam, 0 ≤ (greenSol hinv φ : X → ℝ) x + (leastMass hinv φ).toReal := by
  have h1 := ae_le_eLpNormEssSup (μ := lam)
    (f := fun x => max (-(greenSol hinv φ : X → ℝ) x) 0)
  rw [← eLpNorm_exponent_top] at h1
  filter_upwards [h1] with x hx
  have h2 := ENNReal.toReal_mono h hx
  rw [toReal_enorm, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)] at h2
  have h3 : max (-(greenSol hinv φ : X → ℝ) x) 0 ≤ (leastMass hinv φ).toReal := h2
  linarith [le_max_left (-(greenSol hinv φ : X → ℝ) x) 0]

/-- If `Gφ ≥ −C` a.e. with `C ≥ 0` then `m* ≤ C`. -/
theorem leastMass_le {φ : L2Zero ℝ lam} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂lam, -C ≤ (greenSol hinv φ : X → ℝ) x) : leastMass hinv φ ≤ ENNReal.ofReal C := by
  refine eLpNorm_top_le_ofReal (h.mono fun x hx => ?_)
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) hC

/-- **`m* < ∞` iff `ess inf Gφ > −∞`.** -/
theorem leastMass_ne_top_iff (φ : L2Zero ℝ lam) :
    leastMass hinv φ ≠ ∞ ↔ ∃ C : ℝ, ∀ᵐ x ∂lam, -C ≤ (greenSol hinv φ : X → ℝ) x := by
  constructor
  · intro h
    exact ⟨(leastMass hinv φ).toReal, (greenSol_add_leastMass_nonneg hinv h).mono fun x hx => by
      linarith⟩
  · rintro ⟨C, hC⟩
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (leastMass_le hinv (le_max_right C 0) (hC.mono fun x hx => ?_))
    linarith [le_max_left C 0]

/-! ## (2) Every exact outflow is `Gφ` plus its mass -/

/-- **(2)** Every finite outflow `F_out ≪ λ` with `(π, F_out)` flow matching from `F_init` to
`F_term` has density `Gφ + F_out(𝒮)` a.e., `φ = f_init − f_term ∈ L²₀(λ)`. -/
theorem outflow_density_eq {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (transferOp₀ π lam hinv) c)
    {Finit Fterm Fout : Measure X} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm]
    [IsFiniteMeasure Fout] (hac : Fout ≪ lam) (hFM : IsFlowMatching π Fout Finit Fterm)
    {φ : L2Zero ℝ lam} (hφ : (φ : X → ℝ) =ᵐ[lam] densityDiff lam Finit Fterm) :
    (fun x => (Fout.rnDeriv lam x).toReal)
      =ᵐ[lam] fun x => (greenSol hinv φ : X → ℝ) x + Fout.real Set.univ := by
  set f : X → ℝ := fun x => (Fout.rnDeriv lam x).toReal with hf
  set g : X → ℝ := (greenSol hinv φ : X → ℝ) with hg
  have hfm : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hfi : Integrable f lam := Measure.integrable_toReal_rnDeriv
  have hgm : Measurable g := (Lp.stronglyMeasurable _).measurable
  have hgi : Integrable g lam := Markov.integrable_of_Lp _
  have hg0 : ∫ x, g x ∂lam = 0 := mem_L2Zero_iff.1 (greenSol hinv φ).2
  have hPf : Markov.densityAction π lam f =ᵐ[lam] fun x => ((Fout.bind π).rnDeriv lam x).toReal :=
    Markov.densityAction_toReal_rnDeriv π lam Fout hac
  have hfe : ∀ᵐ x ∂lam, f x - Markov.densityAction π lam f x = (φ : X → ℝ) x := by
    have h1 := Measure.rnDeriv_add Finit (Fout.bind π) lam
    have h2 := Measure.rnDeriv_add Fterm Fout lam
    have e : Finit + Fout.bind π = Fterm + Fout := hFM
    rw [e] at h1
    filter_upwards [h1, h2, hPf, hφ, Measure.rnDeriv_lt_top Finit lam,
      Measure.rnDeriv_lt_top Fterm lam, Measure.rnDeriv_lt_top Fout lam,
      Measure.rnDeriv_lt_top (Fout.bind π) lam] with x h1 h2 h3 h4 t1 t2 t3 t4
    have h5 := congrArg ENNReal.toReal (h1.symm.trans h2)
    simp only [Pi.add_apply] at h5
    rw [ENNReal.toReal_add t1.ne t4.ne, ENNReal.toReal_add t2.ne t3.ne] at h5
    rw [h3, h4, densityDiff]
    simp only [hf]
    linarith
  have hge := greenSol_sub_transfer hinv hc hgap φ
  have hfix : Markov.densityAction π lam (fun x => f x + -g x) =ᵐ[lam] fun x => f x + -g x := by
    filter_upwards [Markov.densityAction_add π hinv hfi hgi.neg, hfe, hge] with x h1 h2 h3
    have h4 : Markov.densityAction π lam (fun x => -g x) x = -Markov.densityAction π lam g x := by
      rw [Markov.densityAction_neg]
    rw [transfer_one_eq_densityAction] at h3
    have h1' : Markov.densityAction π lam (fun x => f x + -g x) x
      = Markov.densityAction π lam f x + Markov.densityAction π lam (fun x => -g x) x := h1
    rw [h1', h4]
    linarith
  obtain ⟨a, ha⟩ := Markov.ae_eq_const_of_densityAction_eq π lam hinv
    (isKernelErgodic_of_oneSidedGap hinv hc hgap) (hfm.add hgm.neg) (hfi.add hgi.neg) hfix
  have hae : f =ᵐ[lam] fun x => g x + a := ha.mono fun x hx => by linarith
  have hmass : ∫ x, f x ∂lam = Fout.real Set.univ := Measure.integral_toReal_rnDeriv hac
  have hval : a = Fout.real Set.univ := by
    rw [← hmass, integral_congr_ae hae, integral_add hgi (integrable_const a), hg0]
    simp
  rw [← hval]
  exact hae

/-! ## (3) Existence and the least mass -/

/-- **(3), existence**: if `Gφ + a ≥ 0` a.e., then `(Gφ + a) λ` is a finite outflow of mass `a`,
flow matching from `F_init` to `F_term`. -/
theorem isFlowMatching_greenSol_add {c : ℝ} (hc : c < 1)
    (hgap : OneSidedGap (transferOp₀ π lam hinv) c) {Finit Fterm : Measure X}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    {φ : L2Zero ℝ lam} (hφ : (φ : X → ℝ) =ᵐ[lam] densityDiff lam Finit Fterm) {a : ℝ}
    (ha : ∀ᵐ x ∂lam, 0 ≤ (greenSol hinv φ : X → ℝ) x + a) :
    IsFiniteMeasure (lam.withDensity fun x => ENNReal.ofReal ((greenSol hinv φ : X → ℝ) x + a)) ∧
    (lam.withDensity fun x => ENNReal.ofReal ((greenSol hinv φ : X → ℝ) x + a)) Set.univ
      = ENNReal.ofReal a ∧
    IsFlowMatching π (lam.withDensity fun x => ENNReal.ofReal ((greenSol hinv φ : X → ℝ) x + a))
      Finit Fterm := by
  set g : X → ℝ := (greenSol hinv φ : X → ℝ) with hg
  set Fout := lam.withDensity fun x => ENNReal.ofReal (g x + a) with hFout
  have hgm : Measurable g := (Lp.stronglyMeasurable _).measurable
  have hgi : Integrable g lam := Markov.integrable_of_Lp _
  have hg0 : ∫ x, g x ∂lam = 0 := mem_L2Zero_iff.1 (greenSol hinv φ).2
  have hgai : Integrable (fun x => g x + a) lam := hgi.add (integrable_const a)
  haveI hfin : IsFiniteMeasure Fout := isFiniteMeasure_withDensity_ofReal hgai.2
  have hac : Fout ≪ lam := withDensity_absolutelyContinuous _ _
  have hacπ : Fout.bind π ≪ lam := by
    have := pushIter_ac_of_bind_ac π (Measure.absolutelyContinuous_of_le hinv.le) hac 1
    simpa [pushIter] using this
  refine ⟨hfin, ?_, ?_⟩
  · rw [hFout, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgai ha, integral_add hgi (integrable_const a), hg0]
    simp
  · have hr : (fun x => (Fout.rnDeriv lam x).toReal) =ᵐ[lam] fun x => g x + a := by
      filter_upwards [Measure.rnDeriv_withDensity lam
        (f := fun x => ENNReal.ofReal (g x + a)) (hgm.add_const a).ennreal_ofReal, ha] with x h1 h2
      rw [hFout, h1, ENNReal.toReal_ofReal h2]
    have hP : (fun x => ((Fout.bind π).rnDeriv lam x).toReal)
        =ᵐ[lam] fun x => transfer π lam 1 g x + a := by
      refine (Markov.densityAction_toReal_rnDeriv π lam Fout hac).symm.trans ?_
      rw [Markov.densityAction_congr π lam hr]
      exact transfer_add_const hinv hgi a
    change Finit + Fout.bind π = Fterm + Fout
    rw [← Measure.withDensity_rnDeriv_eq (Finit + Fout.bind π) lam (hinit.add_left hacπ),
      ← Measure.withDensity_rnDeriv_eq (Fterm + Fout) lam (hterm.add_left hac)]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_add Finit (Fout.bind π) lam,
      Measure.rnDeriv_add Fterm Fout lam, hr, hP, hφ, greenSol_sub_transfer hinv hc hgap φ,
      Measure.rnDeriv_lt_top Finit lam, Measure.rnDeriv_lt_top Fterm lam,
      Measure.rnDeriv_lt_top Fout lam, Measure.rnDeriv_lt_top (Fout.bind π) lam]
      with x h1 h2 h3 h4 h5 h6 t1 t2 t3 t4
    rw [h1, h2]
    simp only [Pi.add_apply]
    refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨t1.ne, t4.ne⟩)
      (ENNReal.add_ne_top.2 ⟨t2.ne, t3.ne⟩)).1 ?_
    rw [ENNReal.toReal_add t1.ne t4.ne, ENNReal.toReal_add t2.ne t3.ne, h3, h4]
    rw [h5, densityDiff] at h6
    simp only [← hg] at h6
    linarith

/-- **(3), the lower bound**: every finite flow-matching outflow, `≪ λ` or not, has mass at least
`m* = ‖(Gφ)⁻‖_∞`. -/
theorem leastMass_le_outflow {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (transferOp₀ π lam hinv) c)
    {Finit Fterm Fout : Measure X} [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm]
    [IsFiniteMeasure Fout] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    (hFM : IsFlowMatching π Fout Finit Fterm)
    {φ : L2Zero ℝ lam} (hφ : (φ : X → ℝ) =ᵐ[lam] densityDiff lam Finit Fterm) :
    leastMass hinv φ ≤ (lam.withDensity (Fout.rnDeriv lam)) Set.univ ∧
      leastMass hinv φ ≤ Fout Set.univ := by
  have hle : lam.withDensity (Fout.rnDeriv lam) ≤ Fout := Measure.withDensity_rnDeriv_le _ _
  haveI := isFiniteMeasure_of_le _ hle
  have h := outflow_density_eq hinv hc hgap (withDensity_absolutelyContinuous _ _)
    (isFlowMatching_ac_part π hinv hinit hterm hFM).1 hφ
  have h1 : leastMass hinv φ ≤ (lam.withDensity (Fout.rnDeriv lam)) Set.univ := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine leastMass_le hinv measureReal_nonneg (h.mono fun x hx => ?_)
    have := ENNReal.toReal_nonneg (a := (lam.withDensity (Fout.rnDeriv lam)).rnDeriv lam x)
    simp only at hx
    linarith
  exact ⟨h1, h1.trans (Measure.le_iff'.1 hle _)⟩

/-! ## (3) The least expected sampling time -/

/-- `φ = f_init − f_term` has mean zero when the masses agree. -/
theorem integral_densityDiff {Finit Fterm : Measure X} [IsFiniteMeasure Finit]
    [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    (hmass : Finit Set.univ = Fterm Set.univ) : ∫ s, densityDiff lam Finit Fterm s ∂lam = 0 := by
  unfold densityDiff
  rw [integral_sub Measure.integrable_toReal_rnDeriv Measure.integrable_toReal_rnDeriv,
    Measure.integral_toReal_rnDeriv hinit, Measure.integral_toReal_rnDeriv hterm]
  simp [measureReal_def, hmass]

/-- **`φ = f_init − f_term` as an element of `L²₀(λ)`.** -/
def densityDiffL2 {Finit Fterm : Measure X} [IsFiniteMeasure Finit]
    [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    (hmass : Finit Set.univ = Fterm Set.univ) (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) :
    L2Zero ℝ lam :=
  ⟨hL2.toLp _, toLp_mem_L2Zero hL2 (integral_densityDiff hinit hterm hmass)⟩

theorem coeFn_densityDiffL2 {Finit Fterm : Measure X} [IsFiniteMeasure Finit]
    [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    (hmass : Finit Set.univ = Fterm Set.univ) (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) :
    (densityDiffL2 hinit hterm hmass hL2 : X → ℝ) =ᵐ[lam] densityDiff lam Finit Fterm :=
  hL2.coeFn_toLp

omit [IsMarkovKernel π] in
include hinv in
/-- **The sampler does not see the singular part of the outflow**: `λ` a probability, invariant and
ergodic, `F_term ≪ λ`; a flow-matching flow, `F_out ≪ λ` or not, has
`𝔼(τ) ≥ F_out^{ac}(𝒮)/F_init(𝒮) + 1`, `F_out^{ac}` its part `≪ λ`. -/
theorem ac_part_div_add_one_le_expectedTau (F : GenerativeFlow X) (hpol : F.policy = π)
    (herg : IsKernelErgodic π lam) {Finit Fterm : Measure X} [IsFiniteMeasure Finit]
    [IsFiniteMeasure Fterm] (hterm0 : Fterm ≠ 0) (hterm : Fterm ≪ lam)
    (hFM : F.IsFlowMatching Finit Fterm) :
    (lam.withDensity (F.outflow.rnDeriv lam)) Set.univ / Finit Set.univ + 1
      ≤ F.expectedTau Finit Fterm := by
  subst hpol
  have hZ := F.finit_univ_ne_zero Finit Fterm hterm0 hFM
  haveI := F.isFiniteMeasure_untraversed Finit Fterm hterm0 hFM
  set D := F.untraversed Finit Fterm with hD
  set Fs := F.outflow.singularPart lam with hFs
  set Fa := lam.withDensity (F.outflow.rnDeriv lam) with hFa
  have hdec : F.outflow = Fs + Fa := Measure.haveLebesgueDecomposition_add _ _
  have hDdec : D = D.singularPart lam + lam.withDensity (D.rnDeriv lam) :=
    Measure.haveLebesgueDecomposition_add _ _
  -- the part `≪ λ` of the untraversed flow is a multiple of `λ`, on which the sampler never stops
  have hD0 : IsFlowMatching F.policy D 0 0 := by
    change 0 + D.bind F.policy = 0 + D
    rw [zero_add, zero_add]; exact F.bind_untraversed Finit Fterm hterm0 hFM
  have hDa := (isFlowMatching_ac_part F.policy hinv (Measure.AbsolutelyContinuous.zero _)
    (Measure.AbsolutelyContinuous.zero _) hD0).1
  have hle : lam.withDensity (D.rnDeriv lam) ≤ D := Measure.withDensity_rnDeriv_le _ _
  haveI := isFiniteMeasure_of_le _ hle
  have hDa' : (lam.withDensity (D.rnDeriv lam)).bind F.policy = lam.withDensity (D.rnDeriv lam) := by
    have h : 0 + (lam.withDensity (D.rnDeriv lam)).bind F.policy
        = 0 + lam.withDensity (D.rnDeriv lam) := hDa
    rwa [zero_add, zero_add] at h
  obtain ⟨c, hc⟩ := exists_eq_smul_of_bind_eq_of_isKernelErgodic F.policy hinv herg
    (withDensity_absolutelyContinuous _ _) hDa'
  have hc0 : (c : ℝ≥0∞) = 0 := by
    by_contra hc0
    have hlD : lam ≪ D := by
      refine (Measure.absolutelyContinuous_smul hc0).trans ?_
      rw [← hc]; exact Measure.absolutelyContinuous_of_le hle
    have hstop : ∀ᵐ x ∂lam, F.stop Fterm x = 0 :=
      hlD.ae_le (F.ae_stop_untraversed Finit Fterm hterm0 hFM)
    refine hterm0 (Measure.measure_univ_eq_zero.1 ?_)
    have hms : MeasurableSet {x | F.stop Fterm x = 0} :=
      F.measurable_stop Fterm (measurableSet_singleton 0)
    have hz : Fterm {x | F.stop Fterm x = 0}ᶜ = 0 := hterm (ae_iff.1 hstop)
    rw [← measure_add_measure_compl hms, hz,
      add_zero]
    have hw := congrArg (fun m : Measure X => m {x | F.stop Fterm x = 0}) (F.withDensity_stop Fterm)
    rw [← hw, withDensity_apply _ hms]
    exact (setLIntegral_congr_fun hms fun x hx => hx).trans lintegral_zero
  rw [hc0, zero_smul] at hc
  rw [hc, add_zero] at hDdec
  -- so the untraversed flow is carried by the singular part
  have hDle : D Set.univ ≤ Fs Set.univ / Finit Set.univ := by
    obtain ⟨s, hs, hs1, hs2⟩ : D ⟂ₘ lam := hDdec ▸ Measure.mutuallySingular_singularPart D lam
    have hH : D ≤ (Finit Set.univ)⁻¹ • F.stopBase Fterm := Measure.sub_le
    calc D Set.univ = D sᶜ := by rw [← measure_add_measure_compl hs, hs1, zero_add]
      _ ≤ (Finit Set.univ)⁻¹ * (Fterm sᶜ + (Fs sᶜ + Fa sᶜ)) := by
          refine (Measure.le_iff'.1 hH _).trans (le_of_eq ?_)
          rw [Measure.smul_apply, smul_eq_mul, GenerativeFlow.stopBase, Measure.add_apply]
          conv_lhs => rw [hdec]
          rw [Measure.add_apply]
      _ = (Finit Set.univ)⁻¹ * Fs sᶜ := by
          rw [hterm hs2, withDensity_absolutelyContinuous _ _ hs2, zero_add, add_zero]
      _ ≤ (Finit Set.univ)⁻¹ * Fs Set.univ := by gcongr; exact Set.subset_univ _
      _ = _ := by rw [div_eq_mul_inv, mul_comm]
  have hfin : Fs Set.univ / Finit Set.univ ≠ ∞ :=
    ENNReal.div_ne_top (measure_ne_top _ _) hZ
  have hid := F.expectedTau_add_untraversed Finit Fterm hterm0 hFM
  have hu : F.outflow Set.univ = Fs Set.univ + Fa Set.univ := by
    conv_lhs => rw [hdec]
    rw [Measure.add_apply]
  rw [hu, ENNReal.add_div, add_assoc] at hid
  refine (ENNReal.add_le_add_iff_left hfin).1 ?_
  rw [← hid, add_comm]
  gcongr

/-- **(3), attainment**: if `m* < ∞`, some exact sampler with policy `π` (outflow `(Gφ + m*) λ`)
has `𝔼(τ) = 1 + m*/F_init(𝒮)`, the infimum of `iInf_lintegral_stopTime_eq`. -/
theorem exists_lintegral_stopTime_eq_leastMass {c : ℝ} (hc : c < 1)
    (hgap : OneSidedGap (transferOp₀ π lam hinv) c) {Finit Fterm : Measure X}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    (hterm0 : Fterm ≠ 0)
    {φ : L2Zero ℝ lam} (hφ : (φ : X → ℝ) =ᵐ[lam] densityDiff lam Finit Fterm)
    (hm : leastMass hinv φ ≠ ∞) :
    ∃ F : GenerativeFlow X, F.policy = π ∧ F.IsFlowMatching Finit Fterm ∧
      ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)
        = leastMass hinv φ / Finit Set.univ + 1 := by
  obtain ⟨h1, h2, h3⟩ := isFlowMatching_greenSol_add hinv hc hgap hinit hterm hφ
    (greenSol_add_leastMass_nonneg hinv hm)
  let F : GenerativeFlow X := ⟨π, _, inferInstance, h1⟩
  refine ⟨F, rfl, h3, ?_⟩
  rw [F.lintegral_stopTime_eq_of_isKernelErgodic Finit Fterm hterm0 h3 hinv
    (isKernelErgodic_of_oneSidedGap hinv hc hgap) hterm (withDensity_absolutelyContinuous _ _)]
  change (lam.withDensity _) Set.univ / _ + 1 = _
  rw [h2, ENNReal.ofReal_toReal hm]

/-- **(3), the least expected sampling time over all exact samplers with policy `π`** (outflow
`≪ λ` or not) is `1 + m*/F_init(𝒮)`, in `[1, ∞]`; `∞` iff there is none. Stated as an infimum;
attained when `m* < ∞` by `exists_lintegral_stopTime_eq_leastMass`. -/
theorem iInf_lintegral_stopTime_eq {c : ℝ} (hc : c < 1)
    (hgap : OneSidedGap (transferOp₀ π lam hinv) c) {Finit Fterm : Measure X}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    (hmass : Finit Set.univ = Fterm Set.univ) (hterm0 : Fterm ≠ 0)
    {φ : L2Zero ℝ lam} (hφ : (φ : X → ℝ) =ᵐ[lam] densityDiff lam Finit Fterm) :
    ⨅ (F : GenerativeFlow X) (_ : F.policy = π) (_ : F.IsFlowMatching Finit Fterm),
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)
      = leastMass hinv φ / Finit Set.univ + 1 := by
  have herg := isKernelErgodic_of_oneSidedGap hinv hc hgap
  have hinit0 : Finit ≠ 0 := fun h => hterm0 (Measure.measure_univ_eq_zero.1 (by
    rw [← hmass, h]; rfl))
  refine le_antisymm ?_ (le_iInf fun F => le_iInf fun hpol => le_iInf fun hFM => ?_)
  · by_cases htop : leastMass hinv φ = ∞
    · rw [htop, ENNReal.top_div_of_ne_top (measure_ne_top _ _), top_add]
      exact le_top
    · obtain ⟨F, hpol, hFM, hF⟩ :=
        exists_lintegral_stopTime_eq_leastMass hinv hc hgap hinit hterm hterm0 hφ htop
      exact (iInf_le _ F).trans ((iInf_le _ hpol).trans ((iInf_le _ hFM).trans hF.le))
  · rw [F.lintegral_stopTime Finit Fterm hinit0]
    refine le_trans ?_ (ac_part_div_add_one_le_expectedTau hinv F hpol herg hterm0 hterm hFM)
    gcongr
    exact (leastMass_le_outflow hinv hc hgap hinit hterm (hpol ▸ hFM) hφ).1

/-- **(1)–(3) assembled: exact outflows under a one-sided gap.** `λ` a probability, `λπ = λ`,
`⟪L₀x, x⟫ ≤ c‖x‖²` on `L²₀(λ)` with `c < 1`; `F_init, F_term ≪ λ` finite, of equal mass (which flow
matching forces), `φ = f_init − f_term ∈ L²(λ)`; `G = (I − L₀)⁻¹`, `m* = ‖(Gφ)⁻‖_∞ ∈ [0, ∞]`.
(i) `π` is ergodic for `λ`; (ii) every exact outflow `≪ λ` has density `Gφ + F_out(𝒮)`;
(iii) a finite exact outflow (`≪ λ` or not) exists iff `ess inf Gφ > −∞`, (iv) iff `m* < ∞`;
(v) every one has mass at least `m*`; (vi) `(Gφ + m*) λ` is one, of mass `m*`, when `m* < ∞`;
(vii) the infimum of `𝔼(τ)` over the exact samplers with policy `π` is `1 + m*/F_init(𝒮)`, attained
when `m* < ∞` (`exists_lintegral_stopTime_eq_leastMass`). -/
theorem exact_outflow_theory {c : ℝ} (hc : c < 1)
    (hgap : OneSidedGap (transferOp₀ π lam hinv) c) {Finit Fterm : Measure X}
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] (hinit : Finit ≪ lam) (hterm : Fterm ≪ lam)
    (hmass : Finit Set.univ = Fterm Set.univ) (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) :
    IsKernelErgodic π lam ∧
    (∀ Fout : Measure X, IsFiniteMeasure Fout → Fout ≪ lam → IsFlowMatching π Fout Finit Fterm →
      (fun x => (Fout.rnDeriv lam x).toReal) =ᵐ[lam] fun x =>
        (greenSol hinv (densityDiffL2 hinit hterm hmass hL2) : X → ℝ) x + Fout.real Set.univ) ∧
    ((∃ Fout : Measure X, IsFiniteMeasure Fout ∧ IsFlowMatching π Fout Finit Fterm) ↔
      ∃ C : ℝ, ∀ᵐ x ∂lam,
        -C ≤ (greenSol hinv (densityDiffL2 hinit hterm hmass hL2) : X → ℝ) x) ∧
    ((∃ Fout : Measure X, IsFiniteMeasure Fout ∧ IsFlowMatching π Fout Finit Fterm) ↔
      leastMass hinv (densityDiffL2 hinit hterm hmass hL2) ≠ ∞) ∧
    (∀ Fout : Measure X, IsFiniteMeasure Fout → IsFlowMatching π Fout Finit Fterm →
      leastMass hinv (densityDiffL2 hinit hterm hmass hL2) ≤ Fout Set.univ) ∧
    (leastMass hinv (densityDiffL2 hinit hterm hmass hL2) ≠ ∞ →
      ∃ Fout : Measure X, Fout = lam.withDensity (fun x => ENNReal.ofReal
          ((greenSol hinv (densityDiffL2 hinit hterm hmass hL2) : X → ℝ) x
            + (leastMass hinv (densityDiffL2 hinit hterm hmass hL2)).toReal)) ∧
        IsFlowMatching π Fout Finit Fterm ∧
        Fout Set.univ = leastMass hinv (densityDiffL2 hinit hterm hmass hL2)) ∧
    (Fterm ≠ 0 →
      ⨅ (F : GenerativeFlow X) (_ : F.policy = π) (_ : F.IsFlowMatching Finit Fterm),
          ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit Fterm)
        = leastMass hinv (densityDiffL2 hinit hterm hmass hL2) / Finit Set.univ + 1) := by
  have hφ := coeFn_densityDiffL2 hinit hterm hmass hL2
  set φ := densityDiffL2 hinit hterm hmass hL2
  have h6 : leastMass hinv φ ≠ ∞ → ∃ Fout : Measure X, Fout = lam.withDensity (fun x =>
      ENNReal.ofReal ((greenSol hinv φ : X → ℝ) x + (leastMass hinv φ).toReal)) ∧
      IsFlowMatching π Fout Finit Fterm ∧ Fout Set.univ = leastMass hinv φ := fun h => by
    obtain ⟨-, h2, h3⟩ := isFlowMatching_greenSol_add hinv hc hgap hinit hterm hφ
      (greenSol_add_leastMass_nonneg hinv h)
    exact ⟨_, rfl, h3, h2.trans (ENNReal.ofReal_toReal h)⟩
  have h4 : (∃ Fout : Measure X, IsFiniteMeasure Fout ∧ IsFlowMatching π Fout Finit Fterm) ↔
      leastMass hinv φ ≠ ∞ := by
    constructor
    · rintro ⟨Fout, hfin, hFM⟩
      exact ne_top_of_le_ne_top (measure_ne_top Fout Set.univ)
        (leastMass_le_outflow hinv hc hgap hinit hterm hFM hφ).2
    · intro h
      obtain ⟨Fout, -, h3, h2⟩ := h6 h
      exact ⟨Fout, ⟨by rw [h2]; exact h.lt_top⟩, h3⟩
  exact ⟨isKernelErgodic_of_oneSidedGap hinv hc hgap,
    fun Fout hfin hac hFM => outflow_density_eq hinv hc hgap hac hFM hφ,
    h4.trans (leastMass_ne_top_iff hinv φ), h4,
    fun Fout hfin hFM => (leastMass_le_outflow hinv hc hgap hinit hterm hFM hφ).2, h6,
    fun h0 => iInf_lintegral_stopTime_eq hinv hc hgap hinit hterm hmass h0 hφ⟩

/-! ## An exact outflow with `m* > 0` -/

include hinv in
/-- **An instance with an exact outflow and `m* = λ(B)`**: for `B` measurable, `λ(B) < 1`, the
source `F_init = λ + λ|_B − λ|_B π` (a probability `≤ 2λ`) and the target `λ` have the exact outflow
`λ|_B`, and it is the least one. -/
theorem leastMass_restrict {c : ℝ} (hc : c < 1) (hgap : OneSidedGap (transferOp₀ π lam hinv) c)
    {B : Set X} (hB : MeasurableSet B) (hB1 : lam B < 1) :
    ∃ Finit : Measure X, IsProbabilityMeasure Finit ∧ Finit ≤ (2 : ℝ≥0) • lam ∧
      IsFlowMatching π (lam.restrict B) Finit lam ∧
      ∀ φ : L2Zero ℝ lam, (φ : X → ℝ) =ᵐ[lam] densityDiff lam Finit lam →
        leastMass hinv φ = lam B := by
  have hπle : (lam.restrict B).bind π ≤ lam := by
    refine Measure.le_iff.2 fun s hs => ?_
    conv_rhs => rw [← hinv]
    rw [Measure.bind_apply hs π.aemeasurable, Measure.bind_apply hs π.aemeasurable]
    exact setLIntegral_le_lintegral _ _
  set Finit := lam + lam.restrict B - (lam.restrict B).bind π with hF
  have hadd : Finit + (lam.restrict B).bind π = lam + lam.restrict B :=
    Measure.sub_add_cancel_of_le (hπle.trans (Measure.le_add_right le_rfl))
  have hle : Finit ≤ (2 : ℝ≥0) • lam := by
    refine Measure.sub_le.trans ?_
    rw [two_smul]
    exact add_le_add le_rfl Measure.restrict_le_self
  have hprob : IsProbabilityMeasure Finit := by
    constructor
    have h := congrArg (fun m : Measure X => m Set.univ) hadd
    simp only [Measure.add_apply, bind_univ, measure_univ] at h
    exact (ENNReal.add_left_inj (measure_ne_top (lam.restrict B) _)).1 h
  have hac : Finit ≪ lam := Measure.absolutelyContinuous_of_le_smul (c := ((2 : ℝ≥0) : ℝ≥0∞)) hle
  refine ⟨Finit, hprob, hle, hadd, fun φ hφ => ?_⟩
  have hFM : IsFlowMatching π (lam.restrict B) Finit lam := hadd
  refine le_antisymm ?_ ?_
  · have h := (leastMass_le_outflow hinv hc hgap hac .rfl hFM hφ).2
    rwa [Measure.restrict_apply_univ] at h
  · have h := outflow_density_eq hinv hc hgap Measure.restrict_le_self.absolutelyContinuous hFM hφ
    have hBc : 0 < lam Bᶜ := by
      rw [prob_compl_eq_one_sub hB]; exact tsub_pos_of_lt hB1
    have hae : ∀ᵐ x ∂lam, x ∈ Bᶜ → (greenSol hinv φ : X → ℝ) x = -lam.real B := by
      filter_upwards [h, Measure.rnDeriv_restrict_self lam hB] with x h1 h2 hx
      have hx' : x ∉ B := hx
      simp only [h2, Set.indicator_of_notMem hx', ENNReal.toReal_zero, measureReal_def,
        Measure.restrict_apply_univ] at h1
      rw [measureReal_def]; linarith
    have hE : 0 < lam (Bᶜ ∩ {x | (greenSol hinv φ : X → ℝ) x = -lam.real B}) := by
      refine hBc.trans_le (measure_mono_ae (hae.mono fun x hx hxB => ⟨hxB, hx hxB⟩))
    rw [← ofReal_measureReal (measure_ne_top lam B)]
    refine ofReal_le_eLpNorm_top hE fun x hx => ?_
    have hx2 : (greenSol hinv φ : X → ℝ) x = -lam.real B := hx.2
    rw [hx2, neg_neg]
    exact (le_max_left _ _).trans (le_abs_self _)

/-- A finite measure `≤ K λ` has density at most `K` (`EGF.dirichlet_ae_rnDeriv_le`). -/
theorem ae_toReal_rnDeriv_le {K : ℝ≥0} {m : Measure X} (hm : m ≤ K • lam) :
    ∀ᵐ x ∂lam, (m.rnDeriv lam x).toReal ≤ K := by
  have h : m ≤ ENNReal.ofReal K • lam := by rw [ENNReal.ofReal_coe_nnreal]; exact hm
  haveI := isFiniteMeasure_of_le _ hm
  filter_upwards [dirichlet_ae_rnDeriv_le h] with x hx
  exact ENNReal.toReal_le_of_le_ofReal K.coe_nonneg hx

/-- Two measures `≤ K λ` have a density difference in `L²(λ)`. -/
theorem memLp_densityDiff_of_le {K : ℝ≥0} {Finit Fterm : Measure X} (h0 : Finit ≤ K • lam)
    (h1 : Fterm ≤ K • lam) : MemLp (densityDiff lam Finit Fterm) 2 lam := by
  refine MemLp.of_bound ((Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
    (Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable K ?_
  filter_upwards [ae_toReal_rnDeriv_le h0, ae_toReal_rnDeriv_le h1] with x h2 h3
  rw [Real.norm_eq_abs, densityDiff, abs_le]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := Finit.rnDeriv lam x),
    ENNReal.toReal_nonneg (a := Fterm.rnDeriv lam x)]

/-! ## (4) The closed-graph step -/

/-- The inclusion `L^∞(λ) → L²(λ)`, `λ` a probability. -/
def topToTwo (lam : Measure X) [IsProbabilityMeasure lam] : Lp ℝ ⊤ lam →L[ℝ] Lp ℝ 2 lam :=
  LinearMap.mkContinuous
    { toFun := fun u => ((Lp.memLp u).mono_exponent le_top).toLp u
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_add u v)
      map_smul' := fun a u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul a u) } 1 fun u => by
    rw [one_mul]
    change ‖((Lp.memLp u).mono_exponent le_top).toLp u‖ ≤ ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
      (eLpNorm_le_eLpNorm_of_exponent_le le_top (Lp.aestronglyMeasurable u))

theorem coeFn_topToTwo (u : Lp ℝ ⊤ lam) : (topToTwo lam u : X → ℝ) =ᵐ[lam] u :=
  MemLp.coeFn_toLp ((Lp.memLp u).mono_exponent le_top)

theorem topToTwo_injective : Function.Injective (topToTwo lam) := fun u v h =>
  Lp.ext ((coeFn_topToTwo u).symm.trans ((by rw [h] : (topToTwo lam u : X → ℝ) =ᵐ[lam]
    topToTwo lam v).trans (coeFn_topToTwo v)))

/-- `u ↦ u − ∫ u dλ`, from `L^∞(λ)` to `L²₀(λ)`. -/
def topToL2Zero (lam : Measure X) [IsProbabilityMeasure lam] : Lp ℝ ⊤ lam →L[ℝ] L2Zero ℝ lam :=
  ((1 - meanProj lam).comp (topToTwo lam)).codRestrict (L2Zero ℝ lam) fun u =>
    sub_meanProj_mem_L2Zero lam (topToTwo lam u)

theorem coe_topToL2Zero (u : Lp ℝ ⊤ lam) :
    (topToL2Zero lam u : Lp ℝ 2 lam) = topToTwo lam u - meanProj lam (topToTwo lam u) := rfl

theorem memLp_top_topToL2Zero (u : Lp ℝ ⊤ lam) : MemLp (topToL2Zero lam u : X → ℝ) ⊤ lam := by
  rw [coe_topToL2Zero, meanProj_apply]
  set r := (∫ x, (topToTwo lam u : X → ℝ) x ∂lam) / (lam Set.univ).toReal
  refine MemLp.ae_eq (f := fun x => (u : X → ℝ) x - r) ?_ ((Lp.memLp u).sub (memLp_const r))
  filter_upwards [Lp.coeFn_sub (topToTwo lam u) (r • Lp.const 2 lam (1 : ℝ)),
    Lp.coeFn_smul r (Lp.const 2 lam (1 : ℝ)), Lp.coeFn_const 2 lam (1 : ℝ), coeFn_topToTwo u]
    with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4]
  simp

omit [IsMarkovKernel π] in
include hinv in
/-- The transfer of a bounded function is bounded: `|Lf| ≤ M` a.e. if `|f| ≤ M`. -/
theorem abs_transfer_le {f : X → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    ∀ᵐ x ∂lam, |transfer π lam 1 f x| ≤ M := by
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure lam
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀)
  have key : ∀ g : X → ℝ, (∀ x, g x ≤ M) →
      (lam.withDensity fun x => ENNReal.ofReal (g x)).bind π ≤ M.toNNReal • lam := by
    intro g hg
    have h1 : (lam.withDensity fun x => ENNReal.ofReal (g x)) ≤ M.toNNReal • lam := by
      refine (withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hg x))).trans_eq ?_
      rw [withDensity_const]; rfl
    refine Measure.le_iff.2 fun s hs => ?_
    calc (lam.withDensity fun x => ENNReal.ofReal (g x)).bind π s
        = ∫⁻ x, π x s ∂(lam.withDensity fun x => ENNReal.ofReal (g x)) :=
          Measure.bind_apply hs π.aemeasurable
      _ ≤ ∫⁻ x, π x s ∂(M.toNNReal • lam) := lintegral_mono' h1 le_rfl
      _ = (M.toNNReal • lam) s := by
          rw [← Measure.bind_apply hs π.aemeasurable]
          have h2 : (M.toNNReal • lam).bind π = M.toNNReal • lam.bind π :=
            Measure.bind_smul (M.toNNReal : ℝ≥0∞) lam π
          rw [h2, hinv]
  filter_upwards [ae_toReal_rnDeriv_le (key f fun x => (abs_le.1 (hM x)).2),
    ae_toReal_rnDeriv_le (key (fun x => -f x) fun x => by linarith [(abs_le.1 (hM x)).1])]
    with x h1 h2
  rw [Real.coe_toNNReal _ hM0] at h1 h2
  have e : transfer π lam 1 f x
      = (((lam.withDensity fun x => ENNReal.ofReal (f x)).bind π).rnDeriv lam x).toReal
        - (((lam.withDensity fun x => ENNReal.ofReal (-f x)).bind π).rnDeriv lam x).toReal := rfl
  rw [e, abs_le]
  constructor <;> linarith [ENNReal.toReal_nonneg
      (a := ((lam.withDensity fun x => ENNReal.ofReal (f x)).bind π).rnDeriv lam x),
    ENNReal.toReal_nonneg
      (a := ((lam.withDensity fun x => ENNReal.ofReal (-f x)).bind π).rnDeriv lam x)]

/-- If every source `f_init λ`, `|f_init − 1| ≤ δ`, has a finite exact outflow to `λ`, then `Gy` is
bounded below for every bounded `y ∈ L²₀`. -/
theorem exists_lower_bound_greenSol {c : ℝ} (hc : c < 1)
    (hgap : OneSidedGap (transferOp₀ π lam hinv) c) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hall : ∀ f : X → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, |f x - 1| ≤ δ) →
      ∫ x, f x ∂lam = 1 → ∃ Fout : Measure X, IsFiniteMeasure Fout ∧
        IsFlowMatching π Fout (lam.withDensity fun x => ENNReal.ofReal (f x)) lam)
    (y : L2Zero ℝ lam) (hy : MemLp (y : X → ℝ) ⊤ lam) :
    ∃ C : ℝ, ∀ᵐ x ∂lam, -C ≤ (greenSol hinv y : X → ℝ) x := by
  set M : ℝ := (eLpNorm (y : X → ℝ) ⊤ lam).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hyM : ∀ᵐ x ∂lam, |(y : X → ℝ) x| ≤ M := by
    have h1 := ae_le_eLpNormEssSup (μ := lam) (f := (y : X → ℝ))
    rw [← eLpNorm_exponent_top] at h1
    filter_upwards [h1] with x hx
    have h2 := ENNReal.toReal_mono hy.2.ne hx
    rwa [toReal_enorm, Real.norm_eq_abs] at h2
  have hym : Measurable (y : X → ℝ) := (Lp.stronglyMeasurable _).measurable
  set ψ : X → ℝ := fun x => max (-M) (min M ((y : X → ℝ) x)) with hψ
  have hψm : Measurable ψ := measurable_const.max (measurable_const.min hym)
  have hψM : ∀ x, |ψ x| ≤ M := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hψy : ψ =ᵐ[lam] (y : X → ℝ) := hyM.mono fun x hx => by
    rw [abs_le] at hx
    simp only [hψ]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  set t : ℝ := δ / (M + 1) with ht
  have ht0 : 0 < t := by positivity
  have htM : t * M ≤ δ := by
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  set f : X → ℝ := fun x => 1 + t * ψ x with hf
  have hfm : Measurable f := measurable_const.add (measurable_const.mul hψm)
  have hfδ : ∀ x, |f x - 1| ≤ δ := fun x => by
    simp only [hf, add_sub_cancel_left, abs_mul, abs_of_pos ht0]
    exact (mul_le_mul_of_nonneg_left (hψM x) ht0.le).trans htM
  have hf0 : ∀ x, 0 ≤ f x := fun x => by have := (abs_le.1 (hfδ x)).1; linarith
  have hψi : Integrable ψ lam := integrable_of_abs_le hψm hψM
  have hf1 : ∫ x, f x ∂lam = 1 := by
    simp only [hf]
    rw [integral_add (integrable_const _) (hψi.const_mul t), integral_const_mul,
      integral_congr_ae hψy, mem_L2Zero_iff.1 y.2]
    simp
  obtain ⟨Fout, hfin, hFM⟩ := hall f hfm hf0 hfδ hf1
  have hfi : Integrable f lam := (integrable_const _).add (hψi.const_mul t)
  haveI : IsFiniteMeasure (lam.withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal hfi.2
  have hφ : ((t • y : L2Zero ℝ lam) : X → ℝ)
      =ᵐ[lam] densityDiff lam (lam.withDensity fun x => ENNReal.ofReal (f x)) lam := by
    filter_upwards [Lp.coeFn_smul t (y : Lp ℝ 2 lam), Measure.rnDeriv_self lam, hψy,
      Measure.rnDeriv_withDensity lam (f := fun x => ENNReal.ofReal (f x)) hfm.ennreal_ofReal]
      with x h1 h2 h3 h4
    rw [densityDiff, h2, h4, ENNReal.toReal_ofReal (hf0 x), Submodule.coe_smul, h1, Pi.smul_apply,
      ← h3]
    simp [hf]
  have hlm := ne_top_of_le_ne_top (measure_ne_top Fout Set.univ) (leastMass_le_outflow hinv hc hgap
    (withDensity_absolutelyContinuous _ _) .rfl hFM hφ).2
  obtain ⟨C, hC⟩ := (leastMass_ne_top_iff hinv _).1 hlm
  have hsm : greenSol hinv (t • y) = t • greenSol hinv y := map_smul _ _ _
  refine ⟨C / t, ?_⟩
  filter_upwards [hC, Lp.coeFn_smul t (greenSol hinv y : Lp ℝ 2 lam)] with x h1 h2
  rw [hsm, Submodule.coe_smul, h2, Pi.smul_apply, smul_eq_mul] at h1
  rw [← neg_div, div_le_iff₀ ht0]
  linarith

/-- **(4), the closed-graph step.** `λ` a probability, `λπ = λ`, a one-sided `L²` gap, and `I − L`
without bounded inverse on bounded mean-zero functions (the conclusion of
`EGF.not_exists_transfer_linfty_inverse`): for every `δ > 0` some measurable `f_init ≥ 0` with
`|f_init − 1| ≤ δ` everywhere and `∫ f_init dλ = 1` has **no finite exact outflow** to the uniform
target `λ`, `≪ λ` or not. Non-constructive: `f_init` is not exhibited. -/
theorem exists_source_without_exact_outflow {c : ℝ} (hc : c < 1)
    (hgap : OneSidedGap (transferOp₀ π lam hinv) c)
    (hno : ¬ ∃ C : ℝ≥0, ∀ f : X → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∫ x, f x ∂lam = 0 →
      eLpNorm f ⊤ lam ≤ C * eLpNorm (fun x => f x - transfer π lam 1 f x) ⊤ lam)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ finit : X → ℝ, Measurable finit ∧ (∀ x, 0 ≤ finit x) ∧ (∀ x, |finit x - 1| ≤ δ) ∧
      ∫ x, finit x ∂lam = 1 ∧ ∀ Fout : Measure X, IsFiniteMeasure Fout →
        ¬ IsFlowMatching π Fout (lam.withDensity fun x => ENNReal.ofReal (finit x)) lam := by
  by_contra hcon
  have hall : ∀ f : X → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, |f x - 1| ≤ min δ 1) →
      ∫ x, f x ∂lam = 1 → ∃ Fout : Measure X, IsFiniteMeasure Fout ∧
        IsFlowMatching π Fout (lam.withDensity fun x => ENNReal.ofReal (f x)) lam := by
    intro f h1 h2 h3 h4
    by_contra h5
    exact hcon ⟨f, h1, h2, fun x => (h3 x).trans (min_le_left _ _), h4, fun Fout h6 h7 =>
      h5 ⟨Fout, h6, h7⟩⟩
  have hlow := exists_lower_bound_greenSol hinv hc hgap (lt_min hδ one_pos) (min_le_right _ _) hall
  -- `G` maps bounded functions to bounded functions
  have hG : ∀ u : Lp ℝ ⊤ lam, MemLp (greenSol hinv (topToL2Zero lam u) : X → ℝ) ⊤ lam := by
    intro u
    obtain ⟨C, hC⟩ := hlow _ (memLp_top_topToL2Zero u)
    obtain ⟨C', hC'⟩ := hlow (topToL2Zero lam (-u)) (memLp_top_topToL2Zero (-u))
    have hneg : greenSol hinv (topToL2Zero lam (-u)) = -greenSol hinv (topToL2Zero lam u) := by
      rw [map_neg]; exact map_neg _ _
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (max C C') ?_
    filter_upwards [hC, hC', Lp.coeFn_neg (greenSol hinv (topToL2Zero lam u) : Lp ℝ 2 lam)]
      with x h1 h2 h3
    rw [hneg, Submodule.coe_neg, h3, Pi.neg_apply] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [le_max_left C C', le_max_right C C']
  let A : Lp ℝ ⊤ lam →ₗ[ℝ] Lp ℝ ⊤ lam :=
    { toFun := fun u => (hG u).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        have h : greenSol hinv (topToL2Zero lam (u + v))
            = greenSol hinv (topToL2Zero lam u) + greenSol hinv (topToL2Zero lam v) := by
          rw [map_add]; exact map_add _ _ _
        rw [h]
        exact Lp.coeFn_add _ _
      map_smul' := fun a u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        have h : greenSol hinv (topToL2Zero lam (a • u))
            = a • greenSol hinv (topToL2Zero lam u) := by
          rw [map_smul]; exact map_smul _ _ _
        rw [h]
        exact Lp.coeFn_smul _ _ }
  have hA : ∀ u, topToTwo lam (A u) = greenSol hinv (topToL2Zero lam u) := fun u =>
    Lp.ext ((coeFn_topToTwo _).trans (MemLp.coeFn_toLp (hG u)))
  -- its graph is closed, because `G` is continuous on `L²₀`
  have hAcont : Continuous A := by
    refine LinearMap.continuous_of_seq_closed_graph A fun u x z hu hz => ?_
    refine topToTwo_injective ?_
    have h1 : Tendsto (fun n => topToTwo lam (A (u n))) atTop (𝓝 (topToTwo lam z)) :=
      ((topToTwo lam).continuous.tendsto z).comp hz
    have h2 : Tendsto (fun n => topToTwo lam (A (u n))) atTop (𝓝 (topToTwo lam (A x))) := by
      simp only [hA]
      exact ((continuous_subtype_val.comp ((Ring.inverse (1 - transferOp₀ π lam hinv)).continuous.comp
        (topToL2Zero lam).continuous)).tendsto x).comp hu
    exact tendsto_nhds_unique h1 h2
  let A' : Lp ℝ ⊤ lam →L[ℝ] Lp ℝ ⊤ lam := ⟨A, hAcont⟩
  -- so `I − L` would have a bounded inverse on bounded mean-zero functions
  refine hno ⟨‖A'‖₊, fun f hf hfM hf0 => ?_⟩
  obtain ⟨M, hM⟩ := hfM
  have hf2 : MemLp f 2 lam := MemLp.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)
  have hψ : MemLp (fun x => f x - transfer π lam 1 f x) ⊤ lam :=
    (memLp_top_of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)).sub
      (memLp_top_of_bound (measurable_transfer π lam 1 f).aestronglyMeasurable M
        (abs_transfer_le hinv hM))
  set y : L2Zero ℝ lam := ⟨hf2.toLp f, toLp_mem_L2Zero hf2 hf0⟩ with hy
  have hyf : (y : X → ℝ) =ᵐ[lam] f := hf2.coeFn_toLp
  have htwo : topToTwo lam (hψ.toLp _) = ((y - transferOp₀ π lam hinv y : L2Zero ℝ lam) : Lp ℝ 2 lam) := by
    refine Lp.ext ((coeFn_topToTwo _).trans (hψ.coeFn_toLp.trans ?_))
    filter_upwards [Lp.coeFn_sub (y : Lp ℝ 2 lam) (transferOp₀ π lam hinv y : Lp ℝ 2 lam),
      coeFn_transferOp₀ hinv y, hyf] with x h1 h2 h3
    rw [Submodule.coe_sub, h1, Pi.sub_apply, h2, h3, transfer_congr_ae π lam 1 hyf]
  have hJ : topToL2Zero lam (hψ.toLp _) = y - transferOp₀ π lam hinv y := by
    refine Subtype.ext ?_
    rw [coe_topToL2Zero, htwo, meanProj_eq_zero_of_mem lam (Subtype.mem _), sub_zero]
  have hAf : (A' (hψ.toLp _) : X → ℝ) =ᵐ[lam] f := by
    refine (MemLp.coeFn_toLp (hG _)).trans ?_
    rw [hJ, (greenSol_eq_iff hinv hc hgap _ y).2 rfl]
    exact hyf
  calc eLpNorm f ⊤ lam = ‖A' (hψ.toLp _)‖ₑ := by rw [Lp.enorm_def, eLpNorm_congr_ae hAf]
    _ ≤ ‖A'‖ₑ * ‖hψ.toLp _‖ₑ := A'.le_opENorm _
    _ = _ := by rw [Lp.enorm_toLp]; rfl

end Exact

/-! ## (4) for EGF kernels -/

section Family

/-- **No family with one policy that lacks an exact outflow is universal in the exact sense of
Definition 3.2**, `main.tex:249–252`. -/
theorem not_isUniversalFamily_of_policy {X : Type*} [MeasurableSpace X] {lam : Measure X}
    [IsProbabilityMeasure lam] {π : Kernel X X} {finit : X → ℝ} (hm : Measurable finit)
    (h0 : ∀ x, 0 ≤ finit x) (h1 : ∀ x, |finit x - 1| ≤ 1) (hint : ∫ x, finit x ∂lam = 1)
    (hno : ∀ Fout : Measure X, IsFiniteMeasure Fout →
      ¬ IsFlowMatching π Fout (lam.withDensity fun x => ENNReal.ofReal (finit x)) lam)
    {𝓕 : Set (GenerativeFlow X)} (hpol : ∀ F ∈ 𝓕, F.policy = π) : ¬ IsUniversalFamily lam 𝓕 := by
  intro h
  have hi : Integrable finit lam := integrable_of_abs_le hm (M := 2) fun x => by
    rw [abs_of_nonneg (h0 x)]; linarith [(abs_le.1 (h1 x)).2]
  have hprob : IsProbabilityMeasure (lam.withDensity fun x => ENNReal.ofReal (finit x)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), hint, ENNReal.ofReal_one]
  obtain ⟨F, hF, hFM⟩ := h lam (lam.withDensity fun x => ENNReal.ofReal (finit x)) inferInstance
    hprob .rfl (withDensity_absolutelyContinuous _ _)
    ⟨1, (Measure.rnDeriv_self lam).mono fun x hx => by rw [hx]; simp⟩
    ⟨2, by
      filter_upwards [Measure.rnDeriv_withDensity lam
        (f := fun x => ENNReal.ofReal (finit x)) hm.ennreal_ofReal] with x hx
      rw [hx]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      have := (abs_le.1 (h1 x)).2
      simp only [ENNReal.coe_ofNat, ENNReal.toReal_ofNat]
      linarith⟩
  refine hno F.outflow inferInstance ?_
  rw [← hpol F hF]
  exact hFM

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} [IsProbabilityMeasure lam] {p : ℕ}
  {α : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X}

/-- **(4) for every EGF policy with constant weights and a one-sided gap**
(Bourgain–Gamburd's `HasBGSpectralGap`), invertible `λ`-preserving moves, on a probability with
small sets (e.g. without atoms): sources arbitrarily close to uniform have no finite exact outflow to
the uniform target. -/
theorem egfKernelConst_exists_source_without_exact_outflow
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (hsmall : HasSmallSets lam) (hgap : HasBGSpectralGap (egfKernelConst α hΦ) lam) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ finit : X → ℝ, Measurable finit ∧ (∀ x, 0 ≤ finit x) ∧ (∀ x, |finit x - 1| ≤ δ) ∧
      ∫ x, finit x ∂lam = 1 ∧ ∀ Fout : Measure X, IsFiniteMeasure Fout →
        ¬ IsFlowMatching (egfKernelConst α hΦ) Fout
          (lam.withDensity fun x => ENNReal.ofReal (finit x)) lam := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  have hinv := bind_egfKernelConst hΦ hα0 hα1
  obtain ⟨c, hc, hg⟩ := (hasOneSidedSpectralGap_iff_transferOp₀ hinv).1
    ((hasOneSidedSpectralGap_iff_hasBGSpectralGap hΦ hα0 hα1).2 hgap)
  exact exists_source_without_exact_outflow hinv hc hg
    (not_exists_transfer_linfty_inverse hΦ hα0 hα1 hsmall) hδ

/-- **(4) EGF's minimal four moves on `𝕋²`, uniform weights, every translation `b`**: for every
`δ > 0` some measurable `f_init ≥ 0`, `|f_init − 1| ≤ δ`, `∫ f_init = 1`, has no finite exact outflow
to the uniform target, although the policy has the `L²` gap `23/2640`. No finite outflow is
excluded, `≪ λ` or not. `f_init` depends on `b` and is not exhibited. -/
theorem minimalMoves_exists_source_without_exact_outflow (b : Fin 4 → UnitAddTorus (Fin 2)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ finit : UnitAddTorus (Fin 2) → ℝ, Measurable finit ∧ (∀ x, 0 ≤ finit x) ∧
      (∀ x, |finit x - 1| ≤ δ) ∧ ∫ x, finit x = 1 ∧
      ∀ Fout : Measure (UnitAddTorus (Fin 2)), IsFiniteMeasure Fout →
        ¬ IsFlowMatching (torusUniformKernel minimalMoves b) Fout
          (volume.withDensity fun x => ENNReal.ofReal (finit x)) volume := by
  have hgap := (minimalMoves_gaps b).2.2.2.2.1
  rw [torusUniformKernel_eq_egfKernelConst isUnit_det_minimalMoves b] at hgap ⊢
  exact egfKernelConst_exists_source_without_exact_outflow _ burgerTorus_uniformWeight_nonneg
    burgerTorus_sum_uniformWeight (hasSmallSets_unitAddTorus 2) hgap hδ

/-- **(4), the sampler's form**: for those sources no generative flow with the minimal-move policy
is flow matching from `f_init λ` to `λ`, so the infimum of `𝔼(τ)` over them is `∞` (it is over the
empty set). -/
theorem minimalMoves_iInf_stopTime_eq_top (b : Fin 4 → UnitAddTorus (Fin 2)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ finit : UnitAddTorus (Fin 2) → ℝ, Measurable finit ∧ (∀ x, 0 ≤ finit x) ∧
      (∀ x, |finit x - 1| ≤ δ) ∧ ∫ x, finit x = 1 ∧
      ⨅ (F : GenerativeFlow (UnitAddTorus (Fin 2)))
        (_ : F.policy = torusUniformKernel minimalMoves b)
        (_ : F.IsFlowMatching (volume.withDensity fun x => ENNReal.ofReal (finit x)) volume),
        ∫⁻ ω, (stopTime ω : ℝ≥0∞)
          ∂(F.pathLaw (volume.withDensity fun x => ENNReal.ofReal (finit x)) volume) = ∞ := by
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := minimalMoves_exists_source_without_exact_outflow b hδ
  refine ⟨f, h1, h2, h3, h4, ?_⟩
  simp only [iInf_eq_top]
  exact fun F hpol hFM => (h5 F.outflow inferInstance (hpol ▸ hFM)).elim

/-- The Neumann series: `∑ₙ Tⁿx = (1 − T)⁻¹x` for `‖T‖ < 1` on a Banach space. -/
theorem hasSum_pow_apply_ringInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hT : ‖T‖ < 1) (x : E) :
    HasSum (fun n : ℕ => (T ^ n) x) (Ring.inverse (1 - T) x) := by
  have hs := (summable_geometric_of_norm_lt_one hT).hasSum
  rw [geom_series_eq_inverse _ hT] at hs
  exact hs.mapL (ContinuousLinearMap.apply ℝ E x)

/-- **(4) as a statement on the series** `∑ₙ (F_init − F_term)πⁿ` (v2, l.906, l.921): on `𝕋²`, minimal
four moves, every `b`, the density series `∑ₙ L₀ⁿφ` converges in `L²` (to `Gφ`), and for some source
`f_init`, `|f_init − 1| ≤ δ`, and the uniform target **no finite multiple of `λ` lifts its sum to a
non-negative outflow**: `m* = ∞`. Each partial sum is bounded, so the lifts it needs diverge
(not stated in Lean). -/
theorem minimalMoves_series_not_liftable (b : Fin 4 → UnitAddTorus (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (finit : UnitAddTorus (Fin 2) → ℝ)
      (φ : L2Zero ℝ (volume : Measure (UnitAddTorus (Fin 2)))),
      Measurable finit ∧ (∀ x, 0 ≤ finit x) ∧ (∀ x, |finit x - 1| ≤ δ) ∧ ∫ x, finit x = 1 ∧
      (φ : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] (fun x => finit x - 1) ∧
      HasSum (fun n : ℕ => (transferOp₀ (torusUniformKernel minimalMoves b) volume
          (bind_torusUniformKernel isUnit_det_minimalMoves b) ^ n) φ)
        (greenSol (bind_torusUniformKernel isUnit_det_minimalMoves b) φ) ∧
      leastMass (bind_torusUniformKernel isUnit_det_minimalMoves b) φ = ∞ ∧
      ∀ a : ℝ, ¬ ∀ᵐ x, 0 ≤ (greenSol (bind_torusUniformKernel isUnit_det_minimalMoves b) φ :
        UnitAddTorus (Fin 2) → ℝ) x + a := by
  have hinv := bind_torusUniformKernel isUnit_det_minimalMoves b
  have hgap := (minimalMoves_l2_inverse b).1
  have hc : (1 : ℝ) - 23 / 2640 < 1 := by norm_num
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := minimalMoves_exists_source_without_exact_outflow b hδ
  have hfM : ∀ x, |f x| ≤ 1 + δ := fun x => by
    rw [abs_of_nonneg (h2 x)]; linarith [(abs_le.1 (h3 x)).2]
  have hfi : Integrable f volume := integrable_of_abs_le h1 hfM
  have hL2 : MemLp (fun x => f x - 1) 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    MemLp.of_bound (h1.sub_const 1).aestronglyMeasurable δ (ae_of_all _ h3)
  have h0 : ∫ x, (f x - 1) = 0 := by
    rw [integral_sub hfi (integrable_const _), h4]; simp
  set φ : L2Zero ℝ (volume : Measure (UnitAddTorus (Fin 2))) :=
    ⟨hL2.toLp _, toLp_mem_L2Zero hL2 h0⟩ with hφdef
  have hφ : (φ : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] fun x => f x - 1 := hL2.coeFn_toLp
  haveI : IsFiniteMeasure ((volume : Measure (UnitAddTorus (Fin 2))).withDensity
      fun x => ENNReal.ofReal (f x)) := isFiniteMeasure_withDensity_ofReal hfi.2
  have hφ' : (φ : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] densityDiff volume
      (volume.withDensity fun x => ENNReal.ofReal (f x)) volume := by
    filter_upwards [hφ, Measure.rnDeriv_self (volume : Measure (UnitAddTorus (Fin 2))),
      Measure.rnDeriv_withDensity (volume : Measure (UnitAddTorus (Fin 2)))
        (f := fun x => ENNReal.ofReal (f x)) h1.ennreal_ofReal] with x e1 e2 e3
    rw [e1, densityDiff, e2, e3, ENNReal.toReal_ofReal (h2 x), ENNReal.toReal_one]
  have hnl : ∀ a : ℝ, ¬ ∀ᵐ x, 0 ≤ (greenSol hinv φ : UnitAddTorus (Fin 2) → ℝ) x + a :=
    fun a ha => by
      obtain ⟨hfin, -, hFM⟩ := isFlowMatching_greenSol_add hinv hc hgap
        (withDensity_absolutelyContinuous _ _) .rfl hφ' ha
      exact h5 _ hfin hFM
  refine ⟨f, φ, h1, h2, h3, h4, hφ, ?_, ?_, hnl⟩
  · have hT : ‖transferOp₀ (torusUniformKernel minimalMoves b) volume hinv‖ < 1 := by
      have e := transferOp₀_egfKernelConst (measurePreserving_torusAffineMEquiv
        isUnit_det_minimalMoves b) burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight
      have h : ‖ContinuousLinearMap.adjoint (markovOp₀ ℝ (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ))
          (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b))‖ < 1 := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact lt_of_le_of_lt (minimalMoves_gaps b).1 hc
      rw [← e] at h
      exact h
    exact hasSum_pow_apply_ringInverse _ hT φ
  · by_contra h
    exact hnl _ (greenSol_add_leastMass_nonneg hinv h)

/-- **On `𝕋²` the minimal-move EGF family of the `L²` model at fixed translations `b` is
`ε`-universal and not universal in the exact sense of Definition 3.2 as printed**
(`main.tex:249–252`; C-18): `EGF.l2ToroidalModel`, every `f_out ≥ 0` in `L²`. Its flows are EGFs, its
policy has a spectral gap; the target of the failing pair is uniform. The family of `main.tex:288`
has the translations among its parameters, and a softmax head; its uniform-weight form
(`EGF.l2ToroidalModelFree`) is not refuted, but its restriction to countably many translations is
(`EGF.minimalMoves_countable_eps_universal_not_exact`). -/
theorem minimalMoves_eps_universal_not_exact (b : Fin 4 → UnitAddTorus (Fin 2)) :
    IsUniversalFamilyEps volume
        (affineToroidalFamily minimalMoves (l2ToroidalModel (by norm_num) b)) ∧
      IsRichToroidalModel minimalMoves b
        (affineToroidalFamily minimalMoves (l2ToroidalModel (by norm_num) b)) ∧
      (∀ F ∈ affineToroidalFamily minimalMoves (l2ToroidalModel (by norm_num) b),
        F.policy = torusUniformKernel minimalMoves b ∧
        IsEGFErgodic volume F
          (fun i => torusAffineME (minimalMoves i) (b i) (isUnit_det_minimalMoves i))
          fun _ _ => 1 / ((4 : ℕ) : ℝ)) ∧
      HasBGSpectralGap (torusUniformKernel minimalMoves b) volume ∧
      ¬ IsUniversalFamily volume
        (affineToroidalFamily minimalMoves (l2ToroidalModel (by norm_num) b)) := by
  have hpol : ∀ F ∈ affineToroidalFamily minimalMoves (l2ToroidalModel (by norm_num) b),
      F.policy = torusUniformKernel minimalMoves b := by
    rintro F ⟨θ, rfl⟩; rfl
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := minimalMoves_exists_source_without_exact_outflow b one_pos
  refine ⟨universality_tori_minimal_l2 b, isRichToroidalModel_l2ToroidalModel _ minimalMoves b,
    fun F hF => ⟨hpol F hF, ?_⟩, (minimalMoves_gaps b).2.2.2.2.1,
    not_isUniversalFamily_of_policy h1 h2 h3 h4 h5 hpol⟩
  have he := isEGFPolicy_torusUniformKernel (by norm_num : 0 < 4) minimalMoves b
  rw [← hpol F hF] at he
  refine isEGFErgodic_of_isKernelErgodic he (fun _ => nonsingular_torusAffineME _ _ _) ?_
  rw [hpol F hF]
  exact StoppingTorus.isKernelErgodic b

/-- The tori statement for the minimal four moves (`main.tex:293`) with C-31's richness and
Definition 3.2 as printed (exact flow matching), for every family rich at fixed translations `b`.
Kept beside its refutation, which uses a family with `b` fixed: it does not cover the family of
`main.tex:288`, whose translations are free and whose weights depend on the state. -/
def MinimalMovesUniversalityExact : Prop :=
  ∀ (b : Fin 4 → UnitAddTorus (Fin 2)) (𝓕 : Set (GenerativeFlow (UnitAddTorus (Fin 2)))),
    IsRichToroidalModel minimalMoves b 𝓕 → IsUniversalFamily volume 𝓕

/-- It is false (`universality_tori_minimal` is its `ε`-form, which is true). -/
theorem not_minimalMovesUniversalityExact : ¬ MinimalMovesUniversalityExact := fun h =>
  (minimalMoves_eps_universal_not_exact 0).2.2.2.2 (h 0 _
    (minimalMoves_eps_universal_not_exact 0).2.1)

/-- **`theo:universality` with the cone correction and the exact Definition 3.2 is false on `𝕋²`**
(`EGF.not_universalityExactCone` is the same on `Bool`). -/
theorem not_universalityExactCone_torus :
    ¬ UniversalityExactCone (volume : Measure (UnitAddTorus (Fin 2))) := by
  intro h
  obtain ⟨-, ⟨D, hD, hF⟩, -, -, hno⟩ := minimalMoves_eps_universal_not_exact 0
  exact hno (h _ (torusUniformKernel minimalMoves 0) D
    (minimalMoves_gaps 0).2.2.2.2.2.2.2.2.2.1 hF hD)

/-- **An instance on `𝕋²` with an exact outflow and `0 < m* < 1`**: some source `F_init ≤ 2λ`, a
probability, has the exact outflow `λ|_B` to `λ` for the minimal four moves, `m* = λ(B) ∈ (0, 1)`,
and the infimum of `𝔼(τ)` over the exact samplers with that policy is `1 + λ(B)`, attained by
`exists_lintegral_stopTime_eq_leastMass`. -/
theorem minimalMoves_exact_instance (b : Fin 4 → UnitAddTorus (Fin 2)) :
    ∃ (B : Set (UnitAddTorus (Fin 2))) (Finit : Measure (UnitAddTorus (Fin 2)))
      (φ : L2Zero ℝ (volume : Measure (UnitAddTorus (Fin 2)))),
      MeasurableSet B ∧ 0 < volume B ∧ volume B < 1 ∧ IsProbabilityMeasure Finit ∧
      Finit ≤ (2 : ℝ≥0) • volume ∧
      (φ : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] densityDiff volume Finit volume ∧
      IsFlowMatching (torusUniformKernel minimalMoves b) (volume.restrict B) Finit volume ∧
      leastMass (bind_torusUniformKernel isUnit_det_minimalMoves b) φ = volume B ∧
      ⨅ (F : GenerativeFlow (UnitAddTorus (Fin 2)))
        (_ : F.policy = torusUniformKernel minimalMoves b) (_ : F.IsFlowMatching Finit volume),
        ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit volume) = volume B + 1 := by
  have hinv := bind_torusUniformKernel isUnit_det_minimalMoves b
  have hgap := (minimalMoves_l2_inverse b).1
  have hc : (1 : ℝ) - 23 / 2640 < 1 := by norm_num
  obtain ⟨B, hB, hB0, hB1⟩ := hasSmallSets_unitAddTorus 2 2⁻¹ (by simp)
  have hB1' : volume B < 1 := hB1.trans_lt (by simp)
  obtain ⟨Finit, hP, hle, hFM, hm⟩ := leastMass_restrict hinv hc hgap hB hB1'
  have hac : Finit ≪ volume :=
    Measure.absolutelyContinuous_of_le_smul (c := ((2 : ℝ≥0) : ℝ≥0∞)) hle
  have hmass : Finit Set.univ = (volume : Measure (UnitAddTorus (Fin 2))) Set.univ := by
    rw [measure_univ, measure_univ]
  have hL2 : MemLp (densityDiff volume Finit volume) 2 volume :=
    memLp_densityDiff_of_le hle (by
      rw [two_smul]; exact Measure.le_add_left le_rfl)
  have hφ := coeFn_densityDiffL2 hac .rfl hmass hL2
  refine ⟨B, Finit, _, hB, hB0, hB1', hP, hle, hφ, hFM, hm _ hφ, ?_⟩
  rw [iInf_lintegral_stopTime_eq hinv hc hgap hac .rfl hmass (IsProbabilityMeasure.ne_zero _) hφ,
    hm _ hφ, measure_univ, div_one]

end Family

end

end EGF
