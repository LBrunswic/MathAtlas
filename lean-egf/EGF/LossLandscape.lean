import EGF.Loss
import EGF.MixingCriteria

/-!
# The KL-weakFM loss at the zero flow: value, penalty-free rays, first order, convexity, global minimality

`cor:pinsker_negative_control` — `main.tex:374` (not marked: the label is marked in
`EGF/SamplingCorollaries.lean`; this file sits under its row because Eq. (15) and Algorithm 1, the
loss, carry no label). Target `T-egf-loss-landscape-lean` (DEC-300 (1)): the flow-space statements
of `T-egf-loss-landscape-theory`'s `THEORY.md` (egf-reproduction `409d109`, its statement 16).

> Let $\deltafinit=\min(0,\finit+\finstar-\foutstar)$  and
> $\ftermhat = \max(0,\finit+\finstar-\foutstar)$. The KL-weakFM loss can then be defined as
> follows: $\mathcal L_{KL-wFM} (\theta) := b\mathbb E_{s\sim \nu_{\mathrm{train}}} \deltafinit( s)-
> \mathbb E_{s\sim \target}\log \ftermhat(s)$, for some training distribution of paths
> $\nu_{\mathrm{train}}$ and  $b>0$. (`main.tex:362–366`)

> $\mathcal L =\frac{1}{2B}\sum_{t=1}^\tau\deltafinit(\underline s_t)p_t(\underline s)- b
> \mathbb E_{s\sim \target}\log \ftermhat(s),$ (`main.tex:395`)

> First, the weak-FM term $\mathbb E_{\underline s} \sum_{t=1}^\tau
> \left(\deltafinit(\underline s_t)\right)^2$ in equation \eqref{equ:weakFM} controls the term
> $\frac{\delta}{1 + \delta}$ in equation \eqref{equ:control_pinsker}. (`main.tex:407`)

Notation: `δf_init` is the negative part (C-1); `f = f_init`; a ray (`IsRay`) has `f_out = εu`,
`f_in = εv`, `D = v − u` (forward `rayFlow`: `u = g`, `v = Tg = transfer π λ 1 g`); `Z = {f = 0}`;
`h = (dκ/dλ)/f` (`ratioDensity`); `K h(x) = ∫ h dπ(x)` (`kernelIntegral`). Forms: `klwfmLossReal`
(Eq. (15)), `klwfmLossSqReal` (`:407`), `klwfmLossAlg1Real` (`:395`, `ν` for the buffer), `outflowReg`
(`:443`, `ν` for the path expectation).

## What is proved (no `sorry`), by THEORY.md statement

Where a row gives one loss formula it is Eq. (15)'s (in 2 also the squared form's; Algorithm 1's has
`b` times the cross-entropy). In 1, `R = 0` takes `ν ≪ λ`. In 3, `hasDerivWithinAt_rayFlow_loss` has
the further term `b ∫_Z (Tg − g)⁻ dν`, which is `0` when `f ≥ c` (`_of_le`). In 5(c), and for the
bound in 9, `κ = F_init/F_init(𝒮)`; the zero flow is compared with the flows with `F_out, F_in ≪ λ`.

| | |
|---|---|
| 1 | `zeroFlow_loss`: at `F_out = 0`, `δf_init = 0`, `f̂ = f`, `L = L₀ := −∫ log f dκ` (eq15, squared), `b L₀` (alg1), every `b`, `ν`; `zeroFlow_klwfmLoss`, `zeroFlow_outflowReg` (`R = 0`) |
| 2 | `IsRay.deltaFinit_ae_eq_zero_iff` and `penaltyFree_iff_le_ratio`: `δf_init = 0` iff `ε ≤ f/(−D)` a.e. on `{D < 0}` (the exact `ε*`); `penaltyFree_mono`; `IsRay.loss_eq_of_penaltyFree`: there `L + rR = −∫ log(f + εD) dκ + rε²∫u²dν` for every `b`; `IsRay.integral_deltaFinit_pos` (sharp); `penaltyFree_of_le`, `penaltyFree_of_abs_le` (`c/‖u‖`, `c/‖D‖`) |
| 3, 9 | `IsRay.hasDerivWithinAt_loss`: `L'(0⁺) = b∫_Z D⁻dν − ∫ D/f dκ`, `−∫ D/f dκ`, `∫_Z D⁻dν − b∫ D/f dκ`; `IsRay.hasDerivWithinAt_loss_of_le` (`f ≥ c`: `−∫ D/f dκ`); `integral_transfer_mul_eq_kernelIntegral`: `∫ (Tg) h dλ = ∫ g (Kh) dλ`, no invariance; `hasDerivWithinAt_rayFlow_loss(_of_le)`: `−∫ g (Kh − h) dλ`; `IsRay.outflowReg_props` |
| 4 | `IsRay.convexOn_loss`: convex on `[0, ε₁]` when `f + ε₁D ≥ η > 0` `κ`-a.e. |
| 5(a), 9 | `exists_rayFlow_deriv_neg_iff`: a descent ray iff `λ{Kh > h} > 0`; `hasDerivWithinAt_rayFlow_escape`: slope `−∫(Kh − h)⁺dλ`; `IsRay.loss_ge_supportLine`: `L(F_ε) ≥ L₀ + ε L'(0⁺)`, all `ε ≥ 0`; `IsRay.localMin_iff` (each form); `IsRay.zeroFlow_le_of_deriv_nonneg`, `rayFlow_zeroFlow_le_of_kernelIntegral_le` |
| 5(b) | `ae_eq_const_of_kernelIntegral_le`, `ae_eq_const_of_le_kernelIntegral` (reversed), `kernelIntegral_le_iff_eq_normalize`: `Kh ≤ h` iff `κ = F_init/F_init(𝒮)`; `exists_rayFlow_deriv_neg_of_ne`, `zeroFlow_not_localMin_of_ne` |
| 5(c), 9 | `loss_ge_zeroFlow_sub`; `zeroFlow_le_loss_of_normalize`: global minimizer for `b ≥ N/F_init(𝒮)`; `zeroFlow_le_loss_of_normalize_of_pos`: every `b ≥ 0` if `f > 0`; `rayFlow_deriv_nonneg_of_normalize` (`b*_all` bound); `rayFlow_penaltyZ_eq_zero` |
| 7(a), 8, 14 | `IsRay.algFactors_tendsto`; `klwfmLossAlg1Real_eq_mul`; `loss_smulOutflow`, `algFactors_smulOutflow` |
| 5(d) | `Landscape.bool_exists_deriv_neg`, `Landscape.bool_not_localMin`, `Landscape.bool_zeroFlow_min` |
| setting | `isRay_rayFlow`; `IsEGFPolicy.bind_le_smul`: `λπ ≤ pλ` for `λ`-preserving moves; `transfer_le_of_bind_le`; `Landscape.transfer_constTrue`: `Tg ≤ ‖g‖_∞` fails (`T1 = 2` on `Bool`) |

## Hypothesis checklist (against THEORY.md)

| THEORY.md | here |
|---|---|
| `(𝒮, λ)` a measure space, `λ`-preserving moves | ⚠ weakened: `λ` σ-finite; any Markov `π` with `λπ ≤ Cλ` (forward), any `IsRay` (generic); EGF policies have `C = p` |
| `g ≥ 0` bounded | ✓ measurable, `0 ≤ g ≤ G`; `g ∈ L¹(λ)` makes `F_ε` a generative flow (finite outflow) |
| `f ≥ c > 0` (1–5) | ✓ `λ`-a.e. (1 needs nothing) |
| `f` vanishing on `Z`, `κ(Z) = 0` (9) | ⚠ strengthened: `f = 0 ∨ c ≤ f` `λ`-a.e. (a convenience, not minimal); ✓ `f > 0` `κ`-a.e. |
| "every `ν`" | ⚠ strengthened on rays: `ν ≪ λ`; `ν` finite in 3, 4, 5(a)–(b), 9 |
| `L₀` finite | ⚠ strengthened (presupposed): `log f ∈ L¹(κ)` |
| 5(b): invariant `μ ~ λ`, `h ∈ L¹(μ)`, `μ`-ergodic | ✓ `μ.bind π = μ`, `μ ≪ λ ≪ μ`, `IsKernelErgodic π μ` |
| 5(c): `b ≥ ‖dλ/dν‖_∞/F_init(𝒮)` | ✓ `λ ≤ Nν`, `N/F_init(𝒮) ≤ b`; ⚠ weakened to `0 ≤ b` when `f > 0` `λ`-a.e. |
| 7(a): `φ → 0` | ⚠ strengthened: along `εₙ ↓ 0`, where `u > 0` (forward) or `v > 0` (reversed factor) |
| 14 | ⚠ strengthened: the loss finite at the mass-1 point (`LossFinite`) |

## SCOPE (disclosed)

No `sorry`; no label marked. Flow space only; "local minimum" is along rays. The reversed
parameterization enters through `IsRay` (`u = T^β g`, `v = g`) and `ae_eq_const_of_le_kernelIntegral`
(5(b) for the backward kernel); its ray is not constructed. Not formalized: 4 on `[0, ∞)` in `EReal`,
5(a)'s KKT conditions, 5(d)'s policy floor, 6, 7(b)–(c) and 9's blindness of `ν̂(0⁺)` (path
measures), `b*_all` beyond its bound, the numeric values, 10–13 and 15. 14 relates exact losses, not
the estimate's gradients. Statement 9's hypothesis `f = 0 ∨ c ≤ f` `λ`-a.e. is not the minimal one: the
first-order formulas need only `c ≤ f` `κ`-a.e. (the off-`Z` penalty is `≤ εM ν{0 < f < εM} = o(ε)`),
not done here; THEORY 9's formula itself presupposes `∫ |Dg|/f dκ < ∞`, which `κ(Z) = 0` alone does
not give. Nothing ported from GFNBounds; the rational separating family in
`ae_eq_const_of_harmonic` is copied from `EGF.Markov.ae_eq_const_of_densityAction_eq`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

variable {S : Type*} [MeasurableSpace S]

/-! ## 0. The loss forms and the two operators -/

/-- **The squared form** (the weak-FM term of `main.tex:407`, `ν` in place of the path expectation; THEORY.md
`squared`): `b ∫ δf_init² dν − ∫ log f̂_term dκ`, `δf_init` the negative part (C-1). -/
noncomputable def klwfmLossSqReal (lam νtrain : Measure S) (b : ℝ) (F : GenerativeFlow S)
    (Finit κ : Measure S) : ℝ :=
  b * ∫ s, deltaFinitDensity lam F.policy F.outflow Finit s ^ 2 ∂νtrain
    - ∫ s, Real.log (ftermHatDensity lam F.policy F.outflow Finit s) ∂κ

/-- **Algorithm 1's form** (`main.tex:395`, `b` on the cross-entropy; the exact measure `ν` in place of
the buffer's weighted average; THEORY.md `alg1`): `∫ δf_init dν − b ∫ log f̂_term dκ`. -/
noncomputable def klwfmLossAlg1Real (lam νtrain : Measure S) (b : ℝ) (F : GenerativeFlow S)
    (Finit κ : Measure S) : ℝ :=
  ∫ s, deltaFinitDensity lam F.policy F.outflow Finit s ∂νtrain
    - b * ∫ s, Real.log (ftermHatDensity lam F.policy F.outflow Finit s) ∂κ

/-- **The regularizer** `R = ∫ f_out² dν`: `main.tex:443` (`equ:RL_reg`) defines `R` as the path
expectation `E_s ∑ₜ (f_out)²(sₜ)`, used in IL at `main.tex:493`; here THEORY.md §0's form of it, the
exact measure `ν` in place of the path expectation (v2 l.538 at `c48e1dd`). -/
noncomputable def outflowReg (lam νtrain : Measure S) (F : GenerativeFlow S) : ℝ :=
  ∫ s, dens lam F.outflow s ^ 2 ∂νtrain

/-- **The Koopman (Markov) operator** of THEORY.md §0, `K h (x) = ∫ h dπ(x)` (for an EGF policy,
`∑ᵢ αᵢ(x) h(Φᵢ x)`); the adjoint of the transfer `T` (`integral_transfer_mul_eq_kernelIntegral`). -/
noncomputable def kernelIntegral (π : Kernel S S) (h : S → ℝ) (s : S) : ℝ := ∫ y, h y ∂(π s)

/-- The density ratio of THEORY.md §0, `h = (dκ/dλ)/f_init`, `0` where `f_init = 0`. -/
noncomputable def ratioDensity (lam κ Finit : Measure S) (s : S) : ℝ :=
  dens lam κ s / dens lam Finit s

/-! ## 1. The zero flow (statement 1) -/

/-- At a flow with no outflow (any policy), the defect density is `f_init`, everywhere. -/
theorem zeroFlow_defectDensity (lam : Measure S) (F : GenerativeFlow S) (hF : F.outflow = 0)
    (Finit : Measure S) : defectDensity lam F.policy F.outflow Finit = dens lam Finit := by
  funext s
  simp only [defectDensity, inflow, hF, Measure.bind_zero_left, add_sub_cancel_right]

/-- **THEORY.md statement 1.** At a flow with no outflow (any policy), everywhere `δf_init = 0` and
`f̂_term = f_init`; Eq. (15) and the squared form equal `L₀ = −∫ log f_init dκ`, Algorithm 1's form
`b L₀`, for every `b`, `ν`, `κ` (no hypothesis). -/
theorem zeroFlow_loss (lam νtrain : Measure S) (F : GenerativeFlow S) (hF : F.outflow = 0)
    (Finit κ : Measure S) (b : ℝ) :
    deltaFinitDensity lam F.policy F.outflow Finit = 0 ∧
    ftermHatDensity lam F.policy F.outflow Finit = dens lam Finit ∧
    klwfmLossReal lam νtrain b F Finit κ = -∫ s, Real.log (dens lam Finit s) ∂κ ∧
    klwfmLossSqReal lam νtrain b F Finit κ = -∫ s, Real.log (dens lam Finit s) ∂κ ∧
    klwfmLossAlg1Real lam νtrain b F Finit κ = b * -∫ s, Real.log (dens lam Finit s) ∂κ := by
  have hd := zeroFlow_defectDensity lam F hF Finit
  have hδ : deltaFinitDensity lam F.policy F.outflow Finit = 0 := by
    funext s
    simp only [deltaFinitDensity, hd, Pi.zero_apply]
    exact max_eq_left (neg_nonpos.2 ENNReal.toReal_nonneg)
  have hf : ftermHatDensity lam F.policy F.outflow Finit = dens lam Finit := by
    funext s
    simp only [ftermHatDensity, hd]
    exact max_eq_right ENNReal.toReal_nonneg
  refine ⟨hδ, hf, ?_, ?_, ?_⟩
  · simp [klwfmLossReal, hδ, hf]
  · simp [klwfmLossSqReal, hδ, hf]
  · simp [klwfmLossAlg1Real, hδ, hf]

/-- **THEORY.md statement 1, `R(0) = 0`**, for `ν ≪ λ` (`f_out = 0` only `λ`-a.e.). -/
theorem zeroFlow_outflowReg (lam νtrain : Measure S) [SigmaFinite lam] (hν : νtrain ≪ lam)
    (F : GenerativeFlow S) (hF : F.outflow = 0) : outflowReg lam νtrain F = 0 := by
  have h0 : (fun s => dens lam F.outflow s ^ 2) =ᵐ[νtrain] fun _ => (0 : ℝ) := by
    refine hν.ae_le ?_
    filter_upwards [Measure.rnDeriv_zero lam] with s hs
    simp [dens, hF, hs]
  rw [outflowReg, integral_congr_ae h0, integral_zero]

/-- At a flow with no outflow, if `f_init > 0` `κ`-a.e. and `log f_init ∈ L¹(κ)`, the `EReal` loss is
finite and equal to `L₀ = −∫ log f_init dκ`. -/
theorem zeroFlow_klwfmLoss (lam νtrain : Measure S) (F : GenerativeFlow S) (hF : F.outflow = 0)
    (Finit κ : Measure S) (b : ℝ) (hpos : ∀ᵐ s ∂κ, 0 < dens lam Finit s)
    (hce : Integrable (fun s => Real.log (dens lam Finit s)) κ) :
    klwfmLoss lam νtrain b F Finit κ = ((-∫ s, Real.log (dens lam Finit s) ∂κ : ℝ) : EReal) := by
  obtain ⟨hδ, hf, hL, -⟩ := zeroFlow_loss lam νtrain F hF Finit κ b
  have hfin : LossFinite lam νtrain F Finit κ := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [hf] using hpos
    · simpa [hf] using hce
    · rw [hδ]; exact integrable_zero _ _ _
  rw [klwfmLoss_of_finite hfin, hL]

/-! ## 2. Rays -/

/-- `F` is a ray of direction `(u, v)`: for `ε ≥ 0` the star outflow of `F ε` has density `ε u` and
its star inflow density `ε v`, `λ`-a.e. -/
structure IsRay (lam : Measure S) (F : ℝ → GenerativeFlow S) (u v : S → ℝ) : Prop where
  outflow_dens : ∀ ε, 0 ≤ ε → dens lam (F ε).outflow =ᵐ[lam] fun x => ε * u x
  inflow_dens : ∀ ε, 0 ≤ ε →
    dens lam (inflow (F ε).policy (F ε).outflow) =ᵐ[lam] fun x => ε * v x

/-- The forward ray `F_ε = ⟨π, (ε g) λ⟩`. -/
noncomputable def rayFlow (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S) (g : S → ℝ)
    (hg : Integrable g lam) (ε : ℝ) : GenerativeFlow S where
  policy := π
  outflow := lam.withDensity fun x => ENNReal.ofReal (ε * g x)
  isMarkovKernel_policy := inferInstance
  isFiniteMeasure_outflow := isFiniteMeasure_withDensity_ofReal (hg.const_mul ε).hasFiniteIntegral

/-- The forward ray at `ε = 0` is the zero flow. -/
theorem rayFlow_zero_outflow (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S) (g : S → ℝ)
    (hg : Integrable g lam) : (rayFlow π lam g hg 0).outflow = 0 := by
  simp only [rayFlow, zero_mul, ENNReal.ofReal_zero]
  exact withDensity_zero

/-- **The forward ray is a ray**: for `g ≥ 0` measurable and integrable, `F_ε = ⟨π, (εg)λ⟩` has
`f_out = εg` and `f_in = ε Tg` `λ`-a.e., `Tg = transfer π λ 1 g` (no `≪` needed: densities are
`rnDeriv`s). -/
theorem isRay_rayFlow (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S) [SigmaFinite lam]
    {g : S → ℝ} (hg : Integrable g lam) (hgm : Measurable g) (hg0 : 0 ≤ g) :
    IsRay lam (rayFlow π lam g hg) g (transfer π lam 1 g) := by
  have hmg : Measurable fun x => ENNReal.ofReal (g x) := hgm.ennreal_ofReal
  haveI : IsFiniteMeasure (lam.withDensity fun x => ENNReal.ofReal (g x)) :=
    isFiniteMeasure_withDensity_ofReal hg.hasFiniteIntegral
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · have hm : Measurable fun x => ENNReal.ofReal (ε * g x) :=
      (measurable_const.mul hgm).ennreal_ofReal
    filter_upwards [Measure.rnDeriv_withDensity lam hm] with x hx
    simp only [dens, rayFlow, hx, ENNReal.toReal_ofReal (mul_nonneg hε (hg0 x))]
  · set m := (lam.withDensity fun x => ENNReal.ofReal (g x)).bind π with hmdef
    have hout : (rayFlow π lam g hg ε).outflow
        = ENNReal.ofReal ε • lam.withDensity fun x => ENNReal.ofReal (g x) := by
      rw [← withDensity_smul _ hmg]
      simp only [rayFlow]
      congr 1
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hε]
    have hinfl : inflow (rayFlow π lam g hg ε).policy (rayFlow π lam g hg ε).outflow
        = ENNReal.ofReal ε • m := by
      simp only [inflow, hout, hmdef]
      exact Measure.bind_smul _ _ _
    have hneg : (lam.withDensity fun x => ENNReal.ofReal (-g x)) = 0 := by
      have : (fun x => ENNReal.ofReal (-g x)) = fun _ => 0 := by
        funext x; exact ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hg0 x))
      rw [this]; exact withDensity_zero
    filter_upwards [Measure.rnDeriv_smul_left_of_ne_top m lam
      (r := ENNReal.ofReal ε) ENNReal.ofReal_ne_top, Measure.rnDeriv_zero lam] with x hx h0
    rw [dens, hinfl, hx]
    simp only [transfer, hneg, pushIter_zero_measure, h0, Pi.zero_apply, ENNReal.toReal_zero,
      sub_zero, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε]
    rfl

/-! ## 3. The loss along a ray -/

/-- On a ray, `f_init + f_in − f_out = f_init + εD` `λ`-a.e. (`D = v − u`, `ε ≥ 0`). -/
theorem IsRay.defect_ae {lam : Measure S} {F : ℝ → GenerativeFlow S} {u v : S → ℝ}
    (hF : IsRay lam F u v) (Finit : Measure S) {ε : ℝ} (hε : 0 ≤ ε) :
    defectDensity lam (F ε).policy (F ε).outflow Finit
      =ᵐ[lam] fun x => dens lam Finit x + ε * (v x - u x) := by
  filter_upwards [hF.outflow_dens ε hε, hF.inflow_dens ε hε] with x h1 h2
  simp only [defectDensity, h1, h2]
  ring

/-- The three loss forms and `R` along a ray, in terms of `f_init + εD` (`ν, κ ≪ λ`, `ε ≥ 0`). -/
theorem IsRay.loss_eq {lam : Measure S} {F : ℝ → GenerativeFlow S} {u v : S → ℝ}
    (hF : IsRay lam F u v) {νtrain Finit κ : Measure S} (hν : νtrain ≪ lam) (hκ : κ ≪ lam)
    {ε : ℝ} (hε : 0 ≤ ε) (b : ℝ) :
    klwfmLossReal lam νtrain b (F ε) Finit κ
        = b * ∫ x, max 0 (-(dens lam Finit x + ε * (v x - u x))) ∂νtrain
          - ∫ x, Real.log (max 0 (dens lam Finit x + ε * (v x - u x))) ∂κ ∧
    klwfmLossSqReal lam νtrain b (F ε) Finit κ
        = b * ∫ x, max 0 (-(dens lam Finit x + ε * (v x - u x))) ^ 2 ∂νtrain
          - ∫ x, Real.log (max 0 (dens lam Finit x + ε * (v x - u x))) ∂κ ∧
    klwfmLossAlg1Real lam νtrain b (F ε) Finit κ
        = ∫ x, max 0 (-(dens lam Finit x + ε * (v x - u x))) ∂νtrain
          - b * ∫ x, Real.log (max 0 (dens lam Finit x + ε * (v x - u x))) ∂κ ∧
    outflowReg lam νtrain (F ε) = ε ^ 2 * ∫ x, u x ^ 2 ∂νtrain := by
  have hd := hF.defect_ae Finit hε
  have hδν : deltaFinitDensity lam (F ε).policy (F ε).outflow Finit
      =ᵐ[νtrain] fun x => max 0 (-(dens lam Finit x + ε * (v x - u x))) :=
    hν.ae_le (hd.mono fun x hx => by simp only [deltaFinitDensity, hx])
  have hδ2 : (fun x => deltaFinitDensity lam (F ε).policy (F ε).outflow Finit x ^ 2)
      =ᵐ[νtrain] fun x => max 0 (-(dens lam Finit x + ε * (v x - u x))) ^ 2 :=
    hδν.mono fun x hx => by simp only [hx]
  have hlog : (fun x => Real.log (ftermHatDensity lam (F ε).policy (F ε).outflow Finit x))
      =ᵐ[κ] fun x => Real.log (max 0 (dens lam Finit x + ε * (v x - u x))) :=
    hκ.ae_le (hd.mono fun x hx => by simp only [ftermHatDensity, hx])
  have hR : (fun x => dens lam (F ε).outflow x ^ 2) =ᵐ[νtrain] fun x => ε ^ 2 * u x ^ 2 :=
    hν.ae_le ((hF.outflow_dens ε hε).mono fun x hx => by simp only [hx]; ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [klwfmLossReal, integral_congr_ae hδν, integral_congr_ae hlog]
  · rw [klwfmLossSqReal, integral_congr_ae hδ2, integral_congr_ae hlog]
  · rw [klwfmLossAlg1Real, integral_congr_ae hδν, integral_congr_ae hlog]
  · rw [outflowReg, integral_congr_ae hR, integral_const_mul]

/-! ## 4. The penalty vanishes near the zero flow (statement 2) -/

/-- **THEORY.md statement 2(a), the penalty-free condition**: on a ray, `δf_init = 0` `λ`-a.e. iff
`f_init + εD ≥ 0` `λ`-a.e. -/
theorem IsRay.deltaFinit_ae_eq_zero_iff {lam : Measure S} {F : ℝ → GenerativeFlow S}
    {u v : S → ℝ} (hF : IsRay lam F u v) (Finit : Measure S) {ε : ℝ} (hε : 0 ≤ ε) :
    deltaFinitDensity lam (F ε).policy (F ε).outflow Finit =ᵐ[lam] 0
      ↔ ∀ᵐ x ∂lam, 0 ≤ dens lam Finit x + ε * (v x - u x) := by
  have hd := hF.defect_ae Finit hε
  constructor
  · intro h
    filter_upwards [h, hd] with x hx hdx
    simp only [deltaFinitDensity, hdx, Pi.zero_apply] at hx
    have := le_max_right 0 (-(dens lam Finit x + ε * (v x - u x)))
    linarith
  · intro h
    filter_upwards [h, hd] with x hx hdx
    simp only [deltaFinitDensity, hdx, Pi.zero_apply]
    exact max_eq_left (by linarith)

/-- The penalty-free set of `ε` is an interval `[0, ε*]`: it is closed downward in `[0, ∞)`
(`f_init ≥ 0`). -/
theorem penaltyFree_mono {lam Finit : Measure S} {D : S → ℝ} {ε ε' : ℝ}
    (h : ∀ᵐ x ∂lam, 0 ≤ dens lam Finit x + ε * D x) (h0 : 0 ≤ ε') (h1 : ε' ≤ ε) :
    ∀ᵐ x ∂lam, 0 ≤ dens lam Finit x + ε' * D x := by
  filter_upwards [h] with x hx
  have hf : 0 ≤ dens lam Finit x := ENNReal.toReal_nonneg
  rcases (h0.trans h1).eq_or_lt with he | he
  · have : ε' = 0 := le_antisymm (he ▸ h1) h0
    simp [this, hf]
  · have key : dens lam Finit x + ε' * D x
        = (1 - ε' / ε) * dens lam Finit x + (ε' / ε) * (dens lam Finit x + ε * D x) := by
      field_simp
      ring
    rw [key]
    have ht0 : 0 ≤ ε' / ε := div_nonneg h0 he.le
    have ht1 : ε' / ε ≤ 1 := (div_le_one he).2 h1
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) hf, mul_nonneg ht0 hx]

/-- **The exact threshold** of statement 2: for `ε ≥ 0` the penalty-free condition is
`ε ≤ f_init/(−D)` `λ`-a.e. on `{D < 0}`, which is THEORY's `ε ≤ ε* = inf_{D<0} f_init/(−D)` read as
an essential infimum (`ε*` is not defined as a number here). -/
theorem penaltyFree_iff_le_ratio {lam Finit : Measure S} {D : S → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ᵐ x ∂lam, 0 ≤ dens lam Finit x + ε * D x)
      ↔ ∀ᵐ x ∂lam, D x < 0 → ε ≤ dens lam Finit x / (-D x) := by
  have key : ∀ x, (0 ≤ dens lam Finit x + ε * D x) ↔ (D x < 0 → ε ≤ dens lam Finit x / (-D x)) := by
    intro x
    have hf : 0 ≤ dens lam Finit x := ENNReal.toReal_nonneg
    constructor
    · intro h hD
      rw [le_div_iff₀ (neg_pos.2 hD)]
      linarith
    · intro h
      rcases lt_or_ge (D x) 0 with hD | hD
      · have := h hD
        rw [le_div_iff₀ (neg_pos.2 hD)] at this
        linarith
      · nlinarith [mul_nonneg hε hD]
  exact ⟨fun h => h.mono fun x hx => (key x).1 hx, fun h => h.mono fun x hx => (key x).2 hx⟩

/-- **THEORY.md statement 2(a), the value**: where the penalty vanishes,
`L + rR = −∫ log (f_init + εD) dκ + r ε² ∫ u² dν` for Eq. (15) and the squared form, for every `b`;
Algorithm 1's form is `b` times the cross-entropy plus `rR`. -/
theorem IsRay.loss_eq_of_penaltyFree {lam : Measure S} {F : ℝ → GenerativeFlow S} {u v : S → ℝ}
    (hF : IsRay lam F u v) {νtrain Finit κ : Measure S} (hν : νtrain ≪ lam) (hκ : κ ≪ lam)
    {ε : ℝ} (hε : 0 ≤ ε) (hfree : ∀ᵐ x ∂lam, 0 ≤ dens lam Finit x + ε * (v x - u x)) (b r : ℝ) :
    klwfmLossReal lam νtrain b (F ε) Finit κ + r * outflowReg lam νtrain (F ε)
        = -∫ x, Real.log (dens lam Finit x + ε * (v x - u x)) ∂κ
          + r * (ε ^ 2 * ∫ x, u x ^ 2 ∂νtrain) ∧
    klwfmLossSqReal lam νtrain b (F ε) Finit κ + r * outflowReg lam νtrain (F ε)
        = -∫ x, Real.log (dens lam Finit x + ε * (v x - u x)) ∂κ
          + r * (ε ^ 2 * ∫ x, u x ^ 2 ∂νtrain) ∧
    klwfmLossAlg1Real lam νtrain b (F ε) Finit κ + r * outflowReg lam νtrain (F ε)
        = b * -∫ x, Real.log (dens lam Finit x + ε * (v x - u x)) ∂κ
          + r * (ε ^ 2 * ∫ x, u x ^ 2 ∂νtrain) := by
  obtain ⟨h1, h2, h3, h4⟩ := hF.loss_eq hν hκ hε b
  have hz : ∫ x, max 0 (-(dens lam Finit x + ε * (v x - u x))) ∂νtrain = 0 :=
    integral_eq_zero_of_ae (hν.ae_le (hfree.mono fun x hx => by
      simp only [Pi.zero_apply]; exact max_eq_left (by linarith)))
  have hz2 : ∫ x, max 0 (-(dens lam Finit x + ε * (v x - u x))) ^ 2 ∂νtrain = 0 :=
    integral_eq_zero_of_ae (hν.ae_le (hfree.mono fun x hx => by
      simp only [Pi.zero_apply]; rw [max_eq_left (by linarith)]; ring))
  have hl : ∫ x, Real.log (max 0 (dens lam Finit x + ε * (v x - u x))) ∂κ
      = ∫ x, Real.log (dens lam Finit x + ε * (v x - u x)) ∂κ :=
    integral_congr_ae (hκ.ae_le (hfree.mono fun x hx => by simp only [max_eq_right hx]))
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h4, hz, hl]; ring
  · rw [h2, h4, hz2, hl]; ring
  · rw [h3, h4, hz, hl]; ring

/-- **THEORY.md statement 2(a), sharpness**: past the threshold (`f_init + εD < 0` on a set of
positive `λ`-measure) the penalty `∫ δf_init dν` is positive, for `λ ≪ ν`. -/
theorem IsRay.integral_deltaFinit_pos {lam : Measure S} {F : ℝ → GenerativeFlow S}
    {u v : S → ℝ} (hF : IsRay lam F u v) {νtrain Finit : Measure S} (hlamν : lam ≪ νtrain)
    {ε : ℝ} (hε : 0 ≤ ε) (hnot : ¬ ∀ᵐ x ∂lam, 0 ≤ dens lam Finit x + ε * (v x - u x))
    (hint : Integrable (deltaFinitDensity lam (F ε).policy (F ε).outflow Finit) νtrain) :
    0 < ∫ x, deltaFinitDensity lam (F ε).policy (F ε).outflow Finit x ∂νtrain := by
  have hd := hF.defect_ae Finit hε
  have hδ0 : 0 ≤ deltaFinitDensity lam (F ε).policy (F ε).outflow Finit :=
    fun x => le_max_left _ _
  rw [integral_pos_iff_support_of_nonneg hδ0 hint]
  by_contra hcon
  have hν0 : νtrain (Function.support (deltaFinitDensity lam (F ε).policy (F ε).outflow Finit))
      = 0 := le_antisymm (not_lt.mp hcon) zero_le
  have hlam0 := hlamν hν0
  apply hnot
  have h0 : ∀ᵐ x ∂lam, deltaFinitDensity lam (F ε).policy (F ε).outflow Finit x = 0 :=
    (measure_eq_zero_iff_ae_notMem.mp hlam0).mono fun x hx => by
      simpa [Function.mem_support] using hx
  filter_upwards [h0, hd] with x hx hdx
  simp only [deltaFinitDensity, hdx] at hx
  have := le_max_right 0 (-(dens lam Finit x + ε * (v x - u x)))
  linarith

/-- **THEORY.md statement 2(b)**: `v ≥ 0`, `u ≤ U`, `f_init ≥ c` and `εU ≤ c` give no penalty, so
`ε* ≥ c/‖u‖_∞` (forward `u = g`: `ε* ≥ c/‖g‖_∞`; reversed `u = T^β g`). -/
theorem penaltyFree_of_le {lam Finit : Measure S} {u v : S → ℝ} {c U ε : ℝ}
    (hc : ∀ᵐ x ∂lam, c ≤ dens lam Finit x) (hv : ∀ᵐ x ∂lam, 0 ≤ v x)
    (hu : ∀ᵐ x ∂lam, u x ≤ U) (hε0 : 0 ≤ ε) (hε : ε * U ≤ c) :
    ∀ᵐ x ∂lam, 0 ≤ dens lam Finit x + ε * (v x - u x) := by
  filter_upwards [hc, hv, hu] with x h1 h2 h3
  nlinarith [mul_nonneg hε0 h2, mul_le_mul_of_nonneg_left h3 hε0]

/-- **THEORY.md statement 2(b)**: `|D| ≤ M`, `f_init ≥ c` and `εM ≤ c` give no penalty, so
`ε* ≥ c/‖Dg‖_∞ ≥ c/(‖Tg‖_∞ + ‖g‖_∞)`. -/
theorem penaltyFree_of_abs_le {lam Finit : Measure S} {D : S → ℝ} {c M ε : ℝ}
    (hc : ∀ᵐ x ∂lam, c ≤ dens lam Finit x) (hD : ∀ᵐ x ∂lam, |D x| ≤ M) (hε0 : 0 ≤ ε)
    (hε : ε * M ≤ c) : ∀ᵐ x ∂lam, 0 ≤ dens lam Finit x + ε * D x := by
  filter_upwards [hc, hD] with x h1 h2
  have h3 := neg_abs_le (D x)
  nlinarith [mul_le_mul_of_nonneg_left h2 hε0, mul_le_mul_of_nonneg_left h3 hε0]

/-- For `g ≥ 0`, `Tg ≥ 0` `λ`-a.e. -/
theorem transfer_nonneg_ae (π : Kernel S S) (lam : Measure S) {g : S → ℝ} (hg0 : 0 ≤ g) :
    ∀ᵐ x ∂lam, 0 ≤ transfer π lam 1 g x := by
  have hneg : (lam.withDensity fun x => ENNReal.ofReal (-g x)) = 0 := by
    have : (fun x => ENNReal.ofReal (-g x)) = fun _ => 0 := by
      funext x; exact ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hg0 x))
    rw [this]; exact withDensity_zero
  filter_upwards [Measure.rnDeriv_zero lam] with x h0
  simp only [transfer, hneg, pushIter_zero_measure, h0, Pi.zero_apply, ENNReal.toReal_zero,
    sub_zero]
  exact ENNReal.toReal_nonneg


/-! ### Analytic lemmas for the first order -/

/-- `|log(1 + t) − t| ≤ 2 t²` for `|t| ≤ 1/2`. -/
theorem abs_log_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have h1 : -(1 / 2) ≤ t := by linarith [neg_abs_le t]
  have hpos : 0 < 1 + t := by linarith
  have hne : 1 + t ≠ 0 := hpos.ne'
  have hup : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hlow : 1 - (1 + t)⁻¹ ≤ Real.log (1 + t) := Real.one_sub_inv_le_log_of_pos hpos
  have key : t - (1 - (1 + t)⁻¹) ≤ 2 * t ^ 2 := by
    have e : t - (1 - (1 + t)⁻¹) = t ^ 2 / (1 + t) := by field_simp; ring
    rw [e, div_le_iff₀ hpos]
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (show (0 : ℝ) ≤ 1 + 2 * t by linarith)]
  rw [abs_le]
  constructor
  · linarith
  · nlinarith [sq_nonneg t]

/-- A quadratic remainder on `[0, ε₀]` gives a right derivative at `0`. -/
theorem hasDerivWithinAt_Ici_of_sq_bound {L : ℝ → ℝ} {d K ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ ε ∈ Icc 0 ε₀, |L ε - L 0 - ε * d| ≤ K * ε ^ 2) : HasDerivWithinAt L d (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have hO : (fun x => L x - L 0 - (x - 0) • d) =O[𝓝[Ici 0] 0] fun x : ℝ => x ^ 2 := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [Icc_mem_nhdsGE hε₀] with x hx
    rw [sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    exact h x hx
  have ho : (fun x : ℝ => x ^ 2) =o[𝓝[Ici 0] 0] fun x => x - 0 := by
    simp only [sub_zero]
    exact (Asymptotics.isLittleO_pow_id one_lt_two).mono nhdsWithin_le_nhds
  exact hO.trans_isLittleO ho

/-- Near the zero flow the penalty lives on `Z = {f_init = 0}`: for `ε K ≤ c/2`,
`∫ (f + εD)⁻ dν = ε ∫_Z D⁻ dν`, and the same for the square. -/
theorem integral_max_neg_eq_of_small {lam νtrain : Measure S} (hν : νtrain ≪ lam) {f D : S → ℝ}
    (hfm : Measurable f) {c K ε : ℝ} (hc : 0 < c) (hfc : ∀ᵐ x ∂lam, f x = 0 ∨ c ≤ f x)
    (hDK : ∀ᵐ x ∂lam, |D x| ≤ K) (hε0 : 0 ≤ ε) (hε : ε * K ≤ c / 2) :
    ∫ x, max 0 (-(f x + ε * D x)) ∂νtrain = ε * ∫ x in {x | f x = 0}, max 0 (-D x) ∂νtrain ∧
    ∫ x, max 0 (-(f x + ε * D x)) ^ 2 ∂νtrain
      = ε ^ 2 * ∫ x in {x | f x = 0}, max 0 (-D x) ^ 2 ∂νtrain := by
  have hZm : MeasurableSet {x | f x = 0} := hfm (measurableSet_singleton 0)
  have hpt : ∀ᵐ x ∂lam, max 0 (-(f x + ε * D x))
      = {x | f x = 0}.indicator (fun x => ε * max 0 (-D x)) x := by
    filter_upwards [hfc, hDK] with x h1 h2
    rcases h1 with h0 | hcx
    · rw [Set.indicator_of_mem (show x ∈ {x | f x = 0} from h0), h0, zero_add,
        mul_max_of_nonneg _ _ hε0, mul_zero, mul_neg]
    · have hx : x ∉ {x | f x = 0} := fun h => by
        simp only [Set.mem_setOf_eq] at h; linarith
      rw [Set.indicator_of_notMem hx]
      have := neg_abs_le (D x)
      apply max_eq_left
      nlinarith [mul_le_mul_of_nonneg_left h2 hε0, mul_le_mul_of_nonneg_left this hε0]
  have hpt' : (fun x => max 0 (-(f x + ε * D x)))
      =ᵐ[νtrain] fun x => {x | f x = 0}.indicator (fun x => ε * max 0 (-D x)) x := hν.ae_le hpt
  constructor
  · rw [integral_congr_ae hpt', integral_indicator hZm, integral_const_mul]
  · have h2 : (fun x => max 0 (-(f x + ε * D x)) ^ 2)
        =ᵐ[νtrain] fun x => {x | f x = 0}.indicator (fun x => ε ^ 2 * max 0 (-D x) ^ 2) x :=
      hpt'.mono fun x hx => by
        beta_reduce at hx ⊢
        rw [hx]
        by_cases h : x ∈ {x | f x = 0}
        · simp only [Set.indicator_of_mem h]; ring
        · simp only [Set.indicator_of_notMem h]; ring
    rw [integral_congr_ae h2, integral_indicator hZm, integral_const_mul]

/-- Along the whole ray the penalty is at least its value on `Z`: `∫ (f + εD)⁻ dν ≥ ε ∫_Z D⁻ dν`. -/
theorem integral_max_neg_ge {lam νtrain : Measure S} [IsFiniteMeasure νtrain]
    (hν : νtrain ≪ lam) {f D : S → ℝ} (hfm : Measurable f) (hDm : Measurable D) {K ε : ℝ}
    (hDK : ∀ᵐ x ∂lam, |D x| ≤ K) (hε0 : 0 ≤ ε)
    (hint : Integrable (fun x => max 0 (-(f x + ε * D x))) νtrain) :
    ε * ∫ x in {x | f x = 0}, max 0 (-D x) ∂νtrain ≤ ∫ x, max 0 (-(f x + ε * D x)) ∂νtrain := by
  have hZm : MeasurableSet {x | f x = 0} := hfm (measurableSet_singleton 0)
  rw [← integral_const_mul, ← integral_indicator hZm]
  have hgi : Integrable (fun x => ε * max 0 (-D x)) νtrain := by
    refine Integrable.of_bound ((measurable_const.mul
      (measurable_const.max hDm.neg)).aestronglyMeasurable) (ε * K) ?_
    filter_upwards [hν.ae_le hDK] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε0 (le_max_left _ _))]
    have h1 : max 0 (-D x) ≤ |D x| := max_le (abs_nonneg _) (neg_le_abs _)
    exact mul_le_mul_of_nonneg_left (h1.trans hx) hε0
  refine integral_mono_ae (hgi.indicator hZm) hint (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ {x | f x = 0}
  · simp only [Set.indicator_of_mem hx]
    have h0 : f x = 0 := hx
    rw [h0, zero_add, mul_max_of_nonneg _ _ hε0, mul_zero, mul_neg]
  · simp only [Set.indicator_of_notMem hx]
    exact le_max_left _ _

/-- The cross-entropy near the zero flow: integrability, positivity, and a quadratic remainder
`|∫ log (f + εD) dκ − ∫ log f dκ − ε ∫ D/f dκ| ≤ 2 (K/c)² ε²` for `ε K ≤ c/2`. -/
theorem ce_small {κ : Measure S} [IsProbabilityMeasure κ] {f D : S → ℝ} (hfm : Measurable f)
    (hDm : Measurable D) {c K ε : ℝ} (hc : 0 < c) (hκc : ∀ᵐ x ∂κ, c ≤ f x)
    (hDK : ∀ᵐ x ∂κ, |D x| ≤ K) (hε0 : 0 ≤ ε) (hε : ε * K ≤ c / 2)
    (hL0 : Integrable (fun x => Real.log (f x)) κ) :
    Integrable (fun x => D x / f x) κ ∧
    Integrable (fun x => Real.log (max 0 (f x + ε * D x))) κ ∧
    (∀ᵐ x ∂κ, 0 < f x + ε * D x) ∧
    |∫ x, Real.log (max 0 (f x + ε * D x)) ∂κ - ∫ x, Real.log (f x) ∂κ
        - ε * ∫ x, D x / f x ∂κ| ≤ 2 * (K / c) ^ 2 * ε ^ 2 := by
  -- the pointwise facts
  have hpt : ∀ᵐ x ∂κ, |D x / f x| ≤ K / c ∧ 0 < f x + ε * D x ∧
      |Real.log (max 0 (f x + ε * D x)) - Real.log (f x) - ε * (D x / f x)|
        ≤ 2 * (K / c) ^ 2 * ε ^ 2 := by
    filter_upwards [hκc, hDK] with x h1 h2
    have hfx : 0 < f x := hc.trans_le h1
    have hK0 : 0 ≤ K := (abs_nonneg _).trans h2
    have hq : |D x / f x| ≤ K / c := by
      rw [abs_div, abs_of_pos hfx]
      exact div_le_div₀ hK0 h2 hc h1
    have ht : |ε * (D x / f x)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hε0]
      calc ε * |D x / f x| ≤ ε * (K / c) := mul_le_mul_of_nonneg_left hq hε0
        _ = ε * K / c := by ring
        _ ≤ (c / 2) / c := div_le_div_of_nonneg_right hε hc.le
        _ = 1 / 2 := by field_simp
    have he : f x + ε * D x = f x * (1 + ε * (D x / f x)) := by field_simp
    have h1t : 0 < 1 + ε * (D x / f x) := by linarith [neg_abs_le (ε * (D x / f x))]
    have hpos : 0 < f x + ε * D x := by rw [he]; positivity
    refine ⟨hq, hpos, ?_⟩
    rw [max_eq_right hpos.le, he, Real.log_mul hfx.ne' h1t.ne']
    have hb := abs_log_one_add_sub_le ht
    calc |Real.log (f x) + Real.log (1 + ε * (D x / f x)) - Real.log (f x) - ε * (D x / f x)|
        = |Real.log (1 + ε * (D x / f x)) - ε * (D x / f x)| := by ring_nf
      _ ≤ 2 * (ε * (D x / f x)) ^ 2 := hb
      _ ≤ 2 * (K / c) ^ 2 * ε ^ 2 := by
          have hab : |ε * (D x / f x)| ≤ ε * (K / c) := by
            rw [abs_mul, abs_of_nonneg hε0]; exact mul_le_mul_of_nonneg_left hq hε0
          have : (ε * (D x / f x)) ^ 2 ≤ (ε * (K / c)) ^ 2 :=
            sq_le_sq.mpr (hab.trans (le_abs_self _))
          nlinarith
  have hDf : Integrable (fun x => D x / f x) κ :=
    Integrable.of_bound (hDm.div hfm).aestronglyMeasurable (K / c)
      (hpt.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx.1)
  have hlm : Measurable fun x => Real.log (max 0 (f x + ε * D x)) :=
    Real.measurable_log.comp (measurable_const.max (hfm.add (measurable_const.mul hDm)))
  have hRm : Measurable fun x =>
      Real.log (max 0 (f x + ε * D x)) - Real.log (f x) - ε * (D x / f x) :=
    (hlm.sub (Real.measurable_log.comp hfm)).sub (measurable_const.mul (hDm.div hfm))
  have hRi : Integrable (fun x =>
      Real.log (max 0 (f x + ε * D x)) - Real.log (f x) - ε * (D x / f x)) κ :=
    Integrable.of_bound hRm.aestronglyMeasurable _
      (hpt.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx.2.2)
  have hI : Integrable (fun x => Real.log (max 0 (f x + ε * D x))) κ := by
    have := (hRi.add hL0).add (hDf.const_mul ε)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    ring
  refine ⟨hDf, hI, hpt.mono fun x hx => hx.2.1, ?_⟩
  have e : ∫ x, Real.log (max 0 (f x + ε * D x)) ∂κ - ∫ x, Real.log (f x) ∂κ
      - ε * ∫ x, D x / f x ∂κ
      = ∫ x, (Real.log (max 0 (f x + ε * D x)) - Real.log (f x) - ε * (D x / f x)) ∂κ := by
    rw [← integral_const_mul, ← integral_sub hI hL0]
    exact (integral_sub (hI.sub hL0) (hDf.const_mul ε)).symm
  rw [e]
  have hb := norm_integral_le_of_norm_le_const (μ := κ) (C := 2 * (K / c) ^ 2 * ε ^ 2)
    (f := fun x => Real.log (max 0 (f x + ε * D x)) - Real.log (f x) - ε * (D x / f x))
    (hpt.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx.2.2)
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at hb
  exact hb

/-- The tangent of the logarithm: `∫ log (f + εD) dκ ≤ ∫ log f dκ + ε ∫ D/f dκ` wherever
`f + εD > 0` `κ`-a.e. -/
theorem ce_tangent_le {κ : Measure S} {f D : S → ℝ} {ε : ℝ} (hfpos : ∀ᵐ x ∂κ, 0 < f x)
    (hpos : ∀ᵐ x ∂κ, 0 < f x + ε * D x)
    (hI : Integrable (fun x => Real.log (max 0 (f x + ε * D x))) κ)
    (hL0 : Integrable (fun x => Real.log (f x)) κ) (hDf : Integrable (fun x => D x / f x) κ) :
    ∫ x, Real.log (max 0 (f x + ε * D x)) ∂κ ≤ ∫ x, Real.log (f x) ∂κ + ε * ∫ x, D x / f x ∂κ := by
  rw [← integral_const_mul, ← integral_add hL0 (hDf.const_mul ε)]
  refine integral_mono_ae hI (hL0.add (hDf.const_mul ε)) ?_
  filter_upwards [hfpos, hpos] with x h1 h2
  rw [max_eq_right h2.le]
  have h3 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at h3
  have h4 : (f x + ε * D x) / f x - 1 = ε * (D x / f x) := by field_simp; ring
  linarith


/-- A function `p ε + q ε² + r φ(ε)` on `[0, ε₀]`, with `φ` differentiable at `0` from the right to
second order, has right derivative `p + r d₁` at `0`. -/
theorem hasDerivWithinAt_of_affine_add {L φ : ℝ → ℝ} {p q r d₁ C ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hL : ∀ ε ∈ Icc 0 ε₀, L ε = p * ε + q * ε ^ 2 + r * φ ε)
    (hφ : ∀ ε ∈ Icc 0 ε₀, |φ ε - φ 0 - ε * d₁| ≤ C * ε ^ 2) :
    HasDerivWithinAt L (p + r * d₁) (Ici 0) 0 := by
  refine hasDerivWithinAt_Ici_of_sq_bound (K := |q| + |r| * C) hε₀ fun ε hε => ?_
  rw [hL ε hε, hL 0 ⟨le_rfl, hε₀.le⟩]
  have h := hφ ε hε
  have e : p * ε + q * ε ^ 2 + r * φ ε - (p * 0 + q * 0 ^ 2 + r * φ 0) - ε * (p + r * d₁)
      = q * ε ^ 2 + r * (φ ε - φ 0 - ε * d₁) := by ring
  rw [e]
  calc |q * ε ^ 2 + r * (φ ε - φ 0 - ε * d₁)|
      ≤ |q * ε ^ 2| + |r * (φ ε - φ 0 - ε * d₁)| := abs_add_le _ _
    _ = |q| * ε ^ 2 + |r| * |φ ε - φ 0 - ε * d₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    _ ≤ |q| * ε ^ 2 + |r| * (C * ε ^ 2) := by gcongr
    _ = (|q| + |r| * C) * ε ^ 2 := by ring

/-- At `ε = 0` the logarithm reads `log f_init`. -/
theorem integral_log_max_zero_mul (lam Finit κ : Measure S) (D : S → ℝ) :
    ∫ x, Real.log (max 0 (dens lam Finit x + 0 * D x)) ∂κ
      = ∫ x, Real.log (dens lam Finit x) ∂κ := by
  congr 1
  funext x
  rw [zero_mul, add_zero, max_eq_right (show 0 ≤ dens lam Finit x from ENNReal.toReal_nonneg)]

/-! ## 5. The right derivative at the zero flow (statements 3 and 9) -/

/-- **THEORY.md statements 3 and 9, first order on a ray**: with `f_init = 0` or `≥ c` `λ`-a.e.,
`κ(Z) = 0`, `|D| ≤ M` and `log f_init ∈ L¹(κ)`, the right derivatives at `ε = 0` are
`b ∫_Z D⁻ dν − ∫ D/f_init dκ` (Eq. (15)), `−∫ D/f_init dκ` (squared) and
`∫_Z D⁻ dν − b ∫ D/f_init dκ` (Algorithm 1), for every real `b`. Where `f_init ≥ c` `λ`-a.e.,
`Z` is `ν`-null and the `b` term is `0` (statement 3). -/
theorem IsRay.hasDerivWithinAt_loss {lam : Measure S} [SigmaFinite lam] {F : ℝ → GenerativeFlow S}
    {u v : S → ℝ} (hF : IsRay lam F u v) (hum : Measurable u) (hvm : Measurable v)
    {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain] [IsProbabilityMeasure κ]
    (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c M : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x)
    (hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x) (hM : ∀ᵐ x ∂lam, |v x - u x| ≤ M)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) (b : ℝ) :
    HasDerivWithinAt (fun ε => klwfmLossReal lam νtrain b (F ε) Finit κ)
      (b * ∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ∂νtrain
        - ∫ x, (v x - u x) / dens lam Finit x ∂κ) (Ici 0) 0 ∧
    HasDerivWithinAt (fun ε => klwfmLossSqReal lam νtrain b (F ε) Finit κ)
      (-∫ x, (v x - u x) / dens lam Finit x ∂κ) (Ici 0) 0 ∧
    HasDerivWithinAt (fun ε => klwfmLossAlg1Real lam νtrain b (F ε) Finit κ)
      (∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ∂νtrain
        - b * ∫ x, (v x - u x) / dens lam Finit x ∂κ) (Ici 0) 0 := by
  have hfm : Measurable (dens lam Finit) := measurable_dens lam Finit
  have hDm : Measurable fun x => v x - u x := hvm.sub hum
  have hK : 0 < |M| + 1 := by positivity
  have hDK : ∀ᵐ x ∂lam, |v x - u x| ≤ |M| + 1 := hM.mono fun x hx => by linarith [le_abs_self M]
  have hε₀ : 0 < c / (2 * (|M| + 1)) := by positivity
  have hsmall : ∀ ε ∈ Icc (0 : ℝ) (c / (2 * (|M| + 1))), ε * (|M| + 1) ≤ c / 2 := fun ε hε => by
    have h := hε.2
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hκc : ∀ᵐ x ∂κ, c ≤ dens lam Finit x := by
    filter_upwards [hκ.ae_le hfc, hκZ] with x h1 h2
    rcases h1 with h | h
    · rw [h] at h2; exact absurd h2 (lt_irrefl 0)
    · exact h
  have hκK : ∀ᵐ x ∂κ, |v x - u x| ≤ |M| + 1 := hκ.ae_le hDK
  have hφ : ∀ ε ∈ Icc (0 : ℝ) (c / (2 * (|M| + 1))),
      |(fun ε => ∫ x, Real.log (max 0 (dens lam Finit x + ε * (v x - u x))) ∂κ) ε
        - (fun ε => ∫ x, Real.log (max 0 (dens lam Finit x + ε * (v x - u x))) ∂κ) 0
        - ε * ∫ x, (v x - u x) / dens lam Finit x ∂κ|
        ≤ 2 * ((|M| + 1) / c) ^ 2 * ε ^ 2 := by
    intro ε hε
    have h := (ce_small (D := fun x => v x - u x) hfm hDm hc hκc hκK hε.1 (hsmall ε hε)
      hL0).2.2.2
    beta_reduce at h ⊢
    rw [integral_log_max_zero_mul lam Finit κ (fun x => v x - u x)]
    exact h
  have hpen : ∀ ε ∈ Icc (0 : ℝ) (c / (2 * (|M| + 1))),
      ∫ x, max 0 (-(dens lam Finit x + ε * (v x - u x))) ∂νtrain
        = ε * ∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ∂νtrain ∧
      ∫ x, max 0 (-(dens lam Finit x + ε * (v x - u x))) ^ 2 ∂νtrain
        = ε ^ 2 * ∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ^ 2 ∂νtrain :=
    fun ε hε => integral_max_neg_eq_of_small (D := fun x => v x - u x) hν hfm hc hfc hDK hε.1
      (hsmall ε hε)
  refine ⟨?_, ?_, ?_⟩
  · refine (hasDerivWithinAt_of_affine_add
      (p := b * ∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ∂νtrain) (q := 0)
      (r := -1) hε₀ (fun ε hε => ?_) hφ).congr_deriv (by ring)
    rw [(hF.loss_eq hν hκ hε.1 b).1, (hpen ε hε).1]
    ring
  · refine (hasDerivWithinAt_of_affine_add (p := 0)
      (q := b * ∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ^ 2 ∂νtrain)
      (r := -1) hε₀ (fun ε hε => ?_) hφ).congr_deriv (by ring)
    rw [(hF.loss_eq hν hκ hε.1 b).2.1, (hpen ε hε).2]
    ring
  · refine (hasDerivWithinAt_of_affine_add
      (p := ∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ∂νtrain) (q := 0)
      (r := -b) hε₀ (fun ε hε => ?_) hφ).congr_deriv (by ring)
    rw [(hF.loss_eq hν hκ hε.1 b).2.2.1, (hpen ε hε).1]
    ring

/-! ## 6. Convexity along rays (statement 4) -/

/-- **THEORY.md statement 4**: for `b ≥ 0` the three forms are convex in `ε` on `[0, ε₁]` as soon as
`f_init + ε₁D ≥ η > 0` `κ`-a.e. (the penalty may be active there); with `f_init ≥ c` this covers
every `ε₁ < ε*`. Not the `EReal` convexity on `[0, ∞)`. -/
theorem IsRay.convexOn_loss {lam : Measure S} [SigmaFinite lam] {F : ℝ → GenerativeFlow S}
    {u v : S → ℝ} (hF : IsRay lam F u v) (hum : Measurable u) (hvm : Measurable v)
    {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain] [IsProbabilityMeasure κ]
    (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c M η ε₁ : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hκc : ∀ᵐ x ∂κ, c ≤ dens lam Finit x) (hM : ∀ᵐ x ∂lam, |v x - u x| ≤ M)
    (hε₁ : ∀ᵐ x ∂κ, η ≤ dens lam Finit x + ε₁ * (v x - u x))
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) {b : ℝ} (hb : 0 ≤ b) :
    ConvexOn ℝ (Icc 0 ε₁) (fun ε => klwfmLossReal lam νtrain b (F ε) Finit κ) ∧
    ConvexOn ℝ (Icc 0 ε₁) (fun ε => klwfmLossSqReal lam νtrain b (F ε) Finit κ) ∧
    ConvexOn ℝ (Icc 0 ε₁) (fun ε => klwfmLossAlg1Real lam νtrain b (F ε) Finit κ) := by
  have hfm : Measurable (dens lam Finit) := measurable_dens lam Finit
  have hDm : Measurable fun x => v x - u x := hvm.sub hum
  have hf0 : ∀ x, 0 ≤ dens lam Finit x := fun x => ENNReal.toReal_nonneg
  set m := min c η with hm
  have hm0 : 0 < m := lt_min hc hη
  -- positivity of the argument of the logarithm on the whole interval
  have hlow : ∀ᵐ x ∂κ, ∀ ε ∈ Icc 0 ε₁, m ≤ dens lam Finit x + ε * (v x - u x) := by
    filter_upwards [hκc, hε₁] with x h1 h2 ε hε
    have hmc : m ≤ c := min_le_left _ _
    have hmη : m ≤ η := min_le_right _ _
    rcases (hε.1.trans hε.2).eq_or_lt with he | he
    · have : ε = 0 := le_antisymm (he ▸ hε.2) hε.1
      rw [this, zero_mul, add_zero]; linarith
    · have key : ε₁ * (dens lam Finit x + ε * (v x - u x))
          = (ε₁ - ε) * dens lam Finit x + ε * (dens lam Finit x + ε₁ * (v x - u x)) := by ring
      have h3 : ε₁ * m ≤ ε₁ * (dens lam Finit x + ε * (v x - u x)) := by
        rw [key]
        nlinarith [mul_le_mul_of_nonneg_left (hmc.trans h1) (sub_nonneg.2 hε.2),
          mul_le_mul_of_nonneg_left (hmη.trans h2) hε.1]
      exact le_of_mul_le_mul_left h3 he
  -- the penalty integrands are bounded
  have hPint : ∀ ε ∈ Icc 0 ε₁,
      Integrable (fun x => max 0 (-(dens lam Finit x + ε * (v x - u x)))) νtrain := by
    intro ε hε
    refine Integrable.of_bound ((measurable_const.max (hfm.add (measurable_const.mul
      hDm)).neg).aestronglyMeasurable) (ε * M) ?_
    filter_upwards [hν.ae_le hM] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    refine max_le (mul_nonneg hε.1 ((abs_nonneg _).trans hx)) ?_
    have := neg_abs_le (v x - u x)
    nlinarith [hf0 x, mul_le_mul_of_nonneg_left hx hε.1, mul_le_mul_of_nonneg_left this hε.1]
  have hP2int : ∀ ε ∈ Icc 0 ε₁,
      Integrable (fun x => max 0 (-(dens lam Finit x + ε * (v x - u x))) ^ 2) νtrain := by
    intro ε hε
    refine Integrable.of_bound (((measurable_const.max (hfm.add (measurable_const.mul
      hDm)).neg).pow_const 2).aestronglyMeasurable) ((ε * M) ^ 2) ?_
    filter_upwards [hν.ae_le hM] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 := le_max_left 0 (-(dens lam Finit x + ε * (v x - u x)))
    have h1 : max 0 (-(dens lam Finit x + ε * (v x - u x))) ≤ ε * M := by
      refine max_le (mul_nonneg hε.1 ((abs_nonneg _).trans hx)) ?_
      have := neg_abs_le (v x - u x)
      nlinarith [hf0 x, mul_le_mul_of_nonneg_left hx hε.1, mul_le_mul_of_nonneg_left this hε.1]
    exact pow_le_pow_left₀ h0 h1 2
  -- the logarithm integrands are integrable
  have hφint : ∀ ε ∈ Icc 0 ε₁,
      Integrable (fun x => Real.log (max 0 (dens lam Finit x + ε * (v x - u x)))) κ := by
    intro ε hε
    refine Integrable.mono' (hL0.norm.add (integrable_const (|Real.log m| + ε₁ * |M| / c)))
      ((Real.measurable_log.comp (measurable_const.max (hfm.add (measurable_const.mul
        hDm)))).aestronglyMeasurable) ?_
    filter_upwards [hlow, hκc, hκ.ae_le hM] with x h1 h2 h3
    have hpos := hm0.trans_le (h1 ε hε)
    have hfx : 0 < dens lam Finit x := hc.trans_le h2
    rw [max_eq_right hpos.le, Real.norm_eq_abs, Pi.add_apply]
    -- lower bound
    have hlo : Real.log m ≤ Real.log (dens lam Finit x + ε * (v x - u x)) :=
      Real.log_le_log hm0 (h1 ε hε)
    -- upper bound by the tangent
    have hup : Real.log (dens lam Finit x + ε * (v x - u x))
        ≤ Real.log (dens lam Finit x) + ε₁ * |M| / c := by
      have h4 := Real.log_le_sub_one_of_pos (div_pos hpos hfx)
      rw [Real.log_div hpos.ne' hfx.ne'] at h4
      have h5 : (dens lam Finit x + ε * (v x - u x)) / dens lam Finit x - 1
          = ε * (v x - u x) / dens lam Finit x := by field_simp; ring
      have h6 : ε * (v x - u x) / dens lam Finit x ≤ ε₁ * |M| / c := by
        rw [div_le_div_iff₀ hfx hc]
        have h7 : ε * (v x - u x) ≤ ε₁ * |M| :=
          (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hε.1]
                                    exact mul_le_mul hε.2 (h3.trans (le_abs_self M))
                                      (abs_nonneg _) (hε.1.trans hε.2))
        nlinarith [mul_nonneg (hε.1.trans hε.2) (abs_nonneg M)]
      linarith
    rw [Real.norm_eq_abs] 
    rw [abs_le]
    constructor
    · have := neg_abs_le (Real.log m)
      have := le_abs_self (Real.log (dens lam Finit x))
      have := neg_abs_le (Real.log (dens lam Finit x))
      have : 0 ≤ ε₁ * |M| / c := div_nonneg (mul_nonneg (hε.1.trans hε.2) (abs_nonneg M)) hc.le
      linarith
    · have := le_abs_self (Real.log (dens lam Finit x))
      have := abs_nonneg (Real.log m)
      linarith
  -- convexity of the pieces
  have hP : ∀ ⦃ε⦄, ε ∈ Icc 0 ε₁ → ∀ ⦃ε'⦄, ε' ∈ Icc 0 ε₁ → ∀ ⦃a a' : ℝ⦄, 0 ≤ a → 0 ≤ a' →
      a + a' = 1 →
      ∫ x, max 0 (-(dens lam Finit x + (a * ε + a' * ε') * (v x - u x))) ∂νtrain
        ≤ a * ∫ x, max 0 (-(dens lam Finit x + ε * (v x - u x))) ∂νtrain
          + a' * ∫ x, max 0 (-(dens lam Finit x + ε' * (v x - u x))) ∂νtrain ∧
      ∫ x, max 0 (-(dens lam Finit x + (a * ε + a' * ε') * (v x - u x))) ^ 2 ∂νtrain
        ≤ a * ∫ x, max 0 (-(dens lam Finit x + ε * (v x - u x))) ^ 2 ∂νtrain
          + a' * ∫ x, max 0 (-(dens lam Finit x + ε' * (v x - u x))) ^ 2 ∂νtrain := by
    intro ε hε ε' hε' a a' ha ha' haa
    have hmem : a * ε + a' * ε' ∈ Icc 0 ε₁ := (convex_Icc 0 ε₁) hε hε' ha ha' haa
    constructor
    · rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hPint ε hε).const_mul a) ((hPint ε' hε').const_mul a')]
      refine integral_mono (hPint _ hmem) (((hPint ε hε).const_mul a).add
        ((hPint ε' hε').const_mul a')) fun x => ?_
      simp only
      have e : -(dens lam Finit x + (a * ε + a' * ε') * (v x - u x))
          = a * -(dens lam Finit x + ε * (v x - u x))
            + a' * -(dens lam Finit x + ε' * (v x - u x)) := by
        have : dens lam Finit x = (a + a') * dens lam Finit x := by rw [haa, one_mul]
        linear_combination (-1 : ℝ) * this
      rw [e]
      refine max_le (by positivity) ?_
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ha')
    · rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hP2int ε hε).const_mul a) ((hP2int ε' hε').const_mul a')]
      refine integral_mono (hP2int _ hmem) (((hP2int ε hε).const_mul a).add
        ((hP2int ε' hε').const_mul a')) fun x => ?_
      simp only
      set y := -(dens lam Finit x + ε * (v x - u x))
      set y' := -(dens lam Finit x + ε' * (v x - u x))
      have e : -(dens lam Finit x + (a * ε + a' * ε') * (v x - u x)) = a * y + a' * y' := by
        have : dens lam Finit x = (a + a') * dens lam Finit x := by rw [haa, one_mul]
        simp only [y, y']
        linear_combination (-1 : ℝ) * this
      rw [e]
      have h0 := le_max_left 0 (a * y + a' * y')
      have h1 : max 0 (a * y + a' * y') ≤ a * max 0 y + a' * max 0 y' :=
        max_le (by positivity) (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ha'))
      have h2 := pow_le_pow_left₀ h0 h1 2
      have h3 : (a * max 0 y + a' * max 0 y') ^ 2 ≤ a * max 0 y ^ 2 + a' * max 0 y' ^ 2 := by
        have ha'' : a' = 1 - a := by linarith
        subst ha''
        nlinarith [mul_nonneg ha ha', sq_nonneg (max 0 y - max 0 y')]
      linarith
  have hφ : ∀ ⦃ε⦄, ε ∈ Icc 0 ε₁ → ∀ ⦃ε'⦄, ε' ∈ Icc 0 ε₁ → ∀ ⦃a a' : ℝ⦄, 0 ≤ a → 0 ≤ a' →
      a + a' = 1 →
      a * ∫ x, Real.log (max 0 (dens lam Finit x + ε * (v x - u x))) ∂κ
          + a' * ∫ x, Real.log (max 0 (dens lam Finit x + ε' * (v x - u x))) ∂κ
        ≤ ∫ x, Real.log (max 0 (dens lam Finit x + (a * ε + a' * ε') * (v x - u x))) ∂κ := by
    intro ε hε ε' hε' a a' ha ha' haa
    have hmem : a * ε + a' * ε' ∈ Icc 0 ε₁ := (convex_Icc 0 ε₁) hε hε' ha ha' haa
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hφint ε hε).const_mul a) ((hφint ε' hε').const_mul a')]
    refine integral_mono_ae (((hφint ε hε).const_mul a).add ((hφint ε' hε').const_mul a'))
      (hφint _ hmem) ?_
    filter_upwards [hlow] with x hx
    have h1 := hm0.trans_le (hx ε hε)
    have h2 := hm0.trans_le (hx ε' hε')
    have h3 := hm0.trans_le (hx _ hmem)
    rw [max_eq_right h1.le, max_eq_right h2.le, max_eq_right h3.le]
    have e : dens lam Finit x + (a * ε + a' * ε') * (v x - u x)
        = a * (dens lam Finit x + ε * (v x - u x)) + a' * (dens lam Finit x + ε' * (v x - u x)) := by
      have : dens lam Finit x = (a + a') * dens lam Finit x := by rw [haa, one_mul]
      linear_combination this
    rw [e]
    have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2) ha ha' haa
    simpa only [smul_eq_mul] using this
  -- assemble
  have hL : ∀ ε ∈ Icc 0 ε₁, klwfmLossReal lam νtrain b (F ε) Finit κ
      = b * ∫ x, max 0 (-(dens lam Finit x + ε * (v x - u x))) ∂νtrain
        - ∫ x, Real.log (max 0 (dens lam Finit x + ε * (v x - u x))) ∂κ :=
    fun ε hε => (hF.loss_eq hν hκ hε.1 b).1
  have hLs : ∀ ε ∈ Icc 0 ε₁, klwfmLossSqReal lam νtrain b (F ε) Finit κ
      = b * ∫ x, max 0 (-(dens lam Finit x + ε * (v x - u x))) ^ 2 ∂νtrain
        - ∫ x, Real.log (max 0 (dens lam Finit x + ε * (v x - u x))) ∂κ :=
    fun ε hε => (hF.loss_eq hν hκ hε.1 b).2.1
  have hLa : ∀ ε ∈ Icc 0 ε₁, klwfmLossAlg1Real lam νtrain b (F ε) Finit κ
      = ∫ x, max 0 (-(dens lam Finit x + ε * (v x - u x))) ∂νtrain
        - b * ∫ x, Real.log (max 0 (dens lam Finit x + ε * (v x - u x))) ∂κ :=
    fun ε hε => (hF.loss_eq hν hκ hε.1 b).2.2.1
  refine ⟨⟨convex_Icc 0 ε₁, fun ε hε ε' hε' a a' ha ha' haa => ?_⟩,
    ⟨convex_Icc 0 ε₁, fun ε hε ε' hε' a a' ha ha' haa => ?_⟩,
    ⟨convex_Icc 0 ε₁, fun ε hε ε' hε' a a' ha ha' haa => ?_⟩⟩
  all_goals
    have hmem : a • ε + a' • ε' ∈ Icc 0 ε₁ := (convex_Icc 0 ε₁) hε hε' ha ha' haa
    simp only [smul_eq_mul] at hmem ⊢
    obtain ⟨hP1, hP2⟩ := hP hε hε' ha ha' haa
    have hφ1 := hφ hε hε' ha ha' haa
  · rw [hL _ hmem, hL ε hε, hL ε' hε']
    nlinarith [mul_le_mul_of_nonneg_left hP1 hb]
  · rw [hLs _ hmem, hLs ε hε, hLs ε' hε']
    nlinarith [mul_le_mul_of_nonneg_left hP2 hb]
  · rw [hLa _ hmem, hLa ε hε, hLa ε' hε']
    nlinarith [mul_le_mul_of_nonneg_left hφ1 hb]

/-- The regularizer along a ray: `R(F_ε) = ε² ∫ u² dν`, with right derivative `0` at `0`, and
convex on `[0, ∞)`; so statements 3 and 4 hold for `L + r R` (`r ≥ 0`) by `HasDerivWithinAt.add`
and `ConvexOn.add`. -/
theorem IsRay.outflowReg_props {lam : Measure S} {F : ℝ → GenerativeFlow S} {u v : S → ℝ}
    (hF : IsRay lam F u v) {νtrain : Measure S} (hν : νtrain ≪ lam) :
    (∀ ε, 0 ≤ ε → outflowReg lam νtrain (F ε) = ε ^ 2 * ∫ x, u x ^ 2 ∂νtrain) ∧
    HasDerivWithinAt (fun ε => outflowReg lam νtrain (F ε)) 0 (Ici 0) 0 ∧
    ConvexOn ℝ (Ici 0) (fun ε => outflowReg lam νtrain (F ε)) := by
  have hR : ∀ ε, 0 ≤ ε → outflowReg lam νtrain (F ε) = ε ^ 2 * ∫ x, u x ^ 2 ∂νtrain :=
    fun ε hε => (hF.loss_eq (κ := lam) (Finit := lam) hν Measure.AbsolutelyContinuous.rfl hε
      0).2.2.2
  have hQ : 0 ≤ ∫ x, u x ^ 2 ∂νtrain := integral_nonneg fun x => sq_nonneg _
  refine ⟨hR, ?_, ?_⟩
  · refine hasDerivWithinAt_Ici_of_sq_bound (K := ∫ x, u x ^ 2 ∂νtrain) one_pos
      fun ε hε => ?_
    rw [hR ε hε.1, hR 0 le_rfl]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
      mul_zero]
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg ε) hQ), mul_comm]
  · refine ((convexOn_pow 2).smul hQ).congr fun ε hε => ?_
    simp only [smul_eq_mul]
    rw [hR ε hε, mul_comm]

/-! ## 7. The supporting line and the local-minimum criterion along a ray (statements 5(a), 9) -/

/-- A negative right derivative at `0` gives points `ε ∈ (0, δ)` with `L ε < L 0`, for every `δ > 0`. -/
theorem not_localMin_of_hasDerivWithinAt_neg {L : ℝ → ℝ} {d : ℝ}
    (h : HasDerivWithinAt L d (Ici 0) 0) (hd : d < 0) :
    ∀ δ > 0, ∃ ε ∈ Ioo 0 δ, L ε < L 0 := by
  intro δ hδ
  have h1 := h.limsup_slope_le hd
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩
  rw [hset] at h1
  obtain ⟨z, hz1, hz2⟩ := (h1.and (Ioo_mem_nhdsGT hδ)).exists
  refine ⟨z, hz2, ?_⟩
  rw [slope_def_field, sub_zero] at hz1
  have := (div_lt_iff₀ hz2.1).mp hz1
  linarith


/-- At the zero flow of a ray the loss is finite and equals `−∫ log f_init dκ`. -/
theorem IsRay.lossFinite_zero {lam : Measure S} {F : ℝ → GenerativeFlow S} {u v : S → ℝ}
    (hF : IsRay lam F u v) {νtrain Finit κ : Measure S} (hν : νtrain ≪ lam) (hκ : κ ≪ lam)
    (hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) (b : ℝ) :
    LossFinite lam νtrain (F 0) Finit κ ∧
    klwfmLossReal lam νtrain b (F 0) Finit κ = -∫ x, Real.log (dens lam Finit x) ∂κ := by
  have hd := hF.defect_ae Finit le_rfl
  have hf0 : ∀ x, 0 ≤ dens lam Finit x := fun x => ENNReal.toReal_nonneg
  have hfh : ftermHatDensity lam (F 0).policy (F 0).outflow Finit =ᵐ[lam] dens lam Finit :=
    hd.mono fun x hx => by
      simp only [ftermHatDensity, hx, zero_mul, add_zero]; exact max_eq_right (hf0 x)
  have hδ : deltaFinitDensity lam (F 0).policy (F 0).outflow Finit =ᵐ[lam] 0 :=
    hd.mono fun x hx => by
      simp only [deltaFinitDensity, hx, zero_mul, add_zero, Pi.zero_apply]
      exact max_eq_left (neg_nonpos.2 (hf0 x))
  have hfhκ : ftermHatDensity lam (F 0).policy (F 0).outflow Finit =ᵐ[κ] dens lam Finit :=
    hκ.ae_le hfh
  have hδν : deltaFinitDensity lam (F 0).policy (F 0).outflow Finit =ᵐ[νtrain] 0 := hν.ae_le hδ
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [hfhκ, hκZ] with x h1 h2
    rw [h1]; exact h2
  · exact hL0.congr (hfhκ.mono fun x hx => by simp only [hx])
  · exact (integrable_zero _ _ _).congr hδν.symm
  · have hlog : (fun x => Real.log (ftermHatDensity lam (F 0).policy (F 0).outflow Finit x))
        =ᵐ[κ] fun x => Real.log (dens lam Finit x) := hfhκ.mono fun x hx => by simp only [hx]
    rw [klwfmLossReal, integral_congr_ae hδν, integral_congr_ae hlog]
    simp

/-- The supporting lines near the zero flow: for `ε ∈ [0, ε₀]`, `L(F_ε) ≥ L(F_0) + ε L'(0⁺)`
for the three forms (`b ≥ 0`). -/
theorem IsRay.tangent_small {lam : Measure S} [SigmaFinite lam] {F : ℝ → GenerativeFlow S}
    {u v : S → ℝ} (hF : IsRay lam F u v) (hum : Measurable u) (hvm : Measurable v)
    {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain] [IsProbabilityMeasure κ]
    (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c M : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x)
    (hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x) (hM : ∀ᵐ x ∂lam, |v x - u x| ≤ M)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ ε₀ > 0, ∀ ε ∈ Icc 0 ε₀,
      klwfmLossReal lam νtrain b (F 0) Finit κ
          + ε * (b * ∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ∂νtrain
            - ∫ x, (v x - u x) / dens lam Finit x ∂κ)
        ≤ klwfmLossReal lam νtrain b (F ε) Finit κ ∧
      klwfmLossSqReal lam νtrain b (F 0) Finit κ
          + ε * (-∫ x, (v x - u x) / dens lam Finit x ∂κ)
        ≤ klwfmLossSqReal lam νtrain b (F ε) Finit κ ∧
      klwfmLossAlg1Real lam νtrain b (F 0) Finit κ
          + ε * (∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ∂νtrain
            - b * ∫ x, (v x - u x) / dens lam Finit x ∂κ)
        ≤ klwfmLossAlg1Real lam νtrain b (F ε) Finit κ := by
  have hfm : Measurable (dens lam Finit) := measurable_dens lam Finit
  have hDm : Measurable fun x => v x - u x := hvm.sub hum
  have hK : 0 < |M| + 1 := by positivity
  have hDK : ∀ᵐ x ∂lam, |v x - u x| ≤ |M| + 1 := hM.mono fun x hx => by linarith [le_abs_self M]
  have hε₀ : 0 < c / (2 * (|M| + 1)) := by positivity
  have hsmall : ∀ ε ∈ Icc (0 : ℝ) (c / (2 * (|M| + 1))), ε * (|M| + 1) ≤ c / 2 := fun ε hε => by
    have h := hε.2
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hκc : ∀ᵐ x ∂κ, c ≤ dens lam Finit x := by
    filter_upwards [hκ.ae_le hfc, hκZ] with x h1 h2
    rcases h1 with h | h
    · rw [h] at h2; exact absurd h2 (lt_irrefl 0)
    · exact h
  have hκK : ∀ᵐ x ∂κ, |v x - u x| ≤ |M| + 1 := hκ.ae_le hDK
  refine ⟨c / (2 * (|M| + 1)), hε₀, fun ε hε => ?_⟩
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (c / (2 * (|M| + 1))) := ⟨le_rfl, hε₀.le⟩
  obtain ⟨hDf, hI, hpos, -⟩ := ce_small (D := fun x => v x - u x) hfm hDm hc hκc hκK hε.1
    (hsmall ε hε) hL0
  have htan := ce_tangent_le (D := fun x => v x - u x) (hκZ) hpos hI hL0 hDf
  have hpen := integral_max_neg_eq_of_small (D := fun x => v x - u x) hν hfm hc hfc hDK hε.1
    (hsmall ε hε)
  have hpen0 := integral_max_neg_eq_of_small (D := fun x => v x - u x) hν hfm hc hfc hDK le_rfl
    (hsmall 0 h0mem)
  have hlog0 := integral_log_max_zero_mul lam Finit κ (fun x => v x - u x)
  have hQ : 0 ≤ ∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ^ 2 ∂νtrain :=
    integral_nonneg fun x => sq_nonneg _
  obtain ⟨e1, e2, e3, -⟩ := hF.loss_eq hν hκ hε.1 b
  obtain ⟨f1, f2, f3, -⟩ := hF.loss_eq hν hκ (le_refl (0 : ℝ)) b
  beta_reduce at htan hpen hpen0 hlog0
  rw [e1, e2, e3, f1, f2, f3, hpen.1, hpen.2, hpen0.1, hpen0.2, hlog0]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [mul_nonneg (mul_nonneg hb (sq_nonneg ε)) hQ]
  · nlinarith [mul_le_mul_of_nonneg_left htan hb]


/-- **The supporting line on the whole ray**: for `b ≥ 0` and every `ε ≥ 0`,
`L(F_ε) ≥ L₀ + ε (b ∫_Z D⁻ dν − ∫ D/f_init dκ)` in `(−∞, +∞]` (the `EReal` loss: `⊤` off
`LossFinite`). -/
theorem IsRay.loss_ge_supportLine {lam : Measure S} [SigmaFinite lam] {F : ℝ → GenerativeFlow S}
    {u v : S → ℝ} (hF : IsRay lam F u v) (hum : Measurable u) (hvm : Measurable v)
    {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain] [IsProbabilityMeasure κ]
    (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c M : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x)
    (hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x) (hM : ∀ᵐ x ∂lam, |v x - u x| ≤ M)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) {b : ℝ} (hb : 0 ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((-∫ x, Real.log (dens lam Finit x) ∂κ
        + ε * (b * ∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ∂νtrain
          - ∫ x, (v x - u x) / dens lam Finit x ∂κ) : ℝ) : EReal)
      ≤ klwfmLoss lam νtrain b (F ε) Finit κ := by
  by_cases hfin : LossFinite lam νtrain (F ε) Finit κ
  swap
  · rw [klwfmLoss, if_neg hfin]; exact le_top
  rw [klwfmLoss_of_finite hfin, EReal.coe_le_coe_iff]
  obtain ⟨hpos, hce, hpen⟩ := hfin
  have hfm : Measurable (dens lam Finit) := measurable_dens lam Finit
  have hDm : Measurable fun x => v x - u x := hvm.sub hum
  have hd := hF.defect_ae Finit hε
  have hκc : ∀ᵐ x ∂κ, c ≤ dens lam Finit x := by
    filter_upwards [hκ.ae_le hfc, hκZ] with x h1 h2
    rcases h1 with h | h
    · rw [h] at h2; exact absurd h2 (lt_irrefl 0)
    · exact h
  have hpen' : Integrable (fun x => max 0 (-(dens lam Finit x + ε * (v x - u x)))) νtrain :=
    hpen.congr (hν.ae_le (hd.mono fun x hx => by simp only [deltaFinitDensity, hx]))
  have hce' : Integrable (fun x => Real.log (max 0 (dens lam Finit x + ε * (v x - u x)))) κ :=
    hce.congr (hκ.ae_le (hd.mono fun x hx => by simp only [ftermHatDensity, hx]))
  have hpos' : ∀ᵐ x ∂κ, 0 < dens lam Finit x + ε * (v x - u x) := by
    filter_upwards [hpos, hκ.ae_le hd] with x h1 h2
    simp only [ftermHatDensity, h2] at h1
    by_contra hcon
    rw [max_eq_left (not_lt.mp hcon)] at h1
    exact lt_irrefl 0 h1
  have hDf := (ce_small (D := fun x => v x - u x) (ε := 0) hfm hDm hc hκc (hκ.ae_le hM) le_rfl
    (by rw [zero_mul]; positivity) hL0).1
  have h1 := integral_max_neg_ge (D := fun x => v x - u x) hν hfm hDm hM hε hpen'
  have h2 := ce_tangent_le (D := fun x => v x - u x) hκZ hpos' hce' hL0 hDf
  rw [(hF.loss_eq hν hκ hε b).1]
  nlinarith [mul_le_mul_of_nonneg_left h1 hb]

/-- **THEORY.md statements 5(a) and 9, the per-direction criterion**: for `b ≥ 0` the zero flow is a
minimum of the loss on some `[0, δ)` of the ray iff the right derivative is `≥ 0`, for each of the
three forms: `0 ≤ bP − A` (Eq. (15)), `0 ≤ −A` (squared), `0 ≤ P − bA` (Algorithm 1), with
`P = ∫_Z D⁻ dν`, `A = ∫ D/f_init dκ`. -/
theorem IsRay.localMin_iff {lam : Measure S} [SigmaFinite lam] {F : ℝ → GenerativeFlow S}
    {u v : S → ℝ} (hF : IsRay lam F u v) (hum : Measurable u) (hvm : Measurable v)
    {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain] [IsProbabilityMeasure κ]
    (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c M : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x)
    (hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x) (hM : ∀ᵐ x ∂lam, |v x - u x| ≤ M)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) {b : ℝ} (hb : 0 ≤ b) :
    ((∃ δ > 0, ∀ ε ∈ Ico 0 δ,
        klwfmLossReal lam νtrain b (F 0) Finit κ ≤ klwfmLossReal lam νtrain b (F ε) Finit κ)
      ↔ 0 ≤ b * ∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ∂νtrain
          - ∫ x, (v x - u x) / dens lam Finit x ∂κ) ∧
    ((∃ δ > 0, ∀ ε ∈ Ico 0 δ,
        klwfmLossSqReal lam νtrain b (F 0) Finit κ ≤ klwfmLossSqReal lam νtrain b (F ε) Finit κ)
      ↔ 0 ≤ -∫ x, (v x - u x) / dens lam Finit x ∂κ) ∧
    ((∃ δ > 0, ∀ ε ∈ Ico 0 δ, klwfmLossAlg1Real lam νtrain b (F 0) Finit κ
          ≤ klwfmLossAlg1Real lam νtrain b (F ε) Finit κ)
      ↔ 0 ≤ ∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ∂νtrain
          - b * ∫ x, (v x - u x) / dens lam Finit x ∂κ) := by
  have hder := hF.hasDerivWithinAt_loss hum hvm hν hκ hc hfc hκZ hM hL0 b
  obtain ⟨ε₀, hε₀, htan⟩ := hF.tangent_small hum hvm hν hκ hc hfc hκZ hM hL0 hb
  refine ⟨⟨fun h => ?_, fun hd => ⟨ε₀, hε₀, fun ε hε => ?_⟩⟩,
    ⟨fun h => ?_, fun hd => ⟨ε₀, hε₀, fun ε hε => ?_⟩⟩,
    ⟨fun h => ?_, fun hd => ⟨ε₀, hε₀, fun ε hε => ?_⟩⟩⟩
  · by_contra hneg
    obtain ⟨δ, hδ, hδmin⟩ := h
    obtain ⟨ε, hε, hlt⟩ := not_localMin_of_hasDerivWithinAt_neg hder.1 (not_le.mp hneg) δ hδ
    exact absurd (hδmin ε ⟨hε.1.le, hε.2⟩) (not_le.mpr hlt)
  · have := (htan ε ⟨hε.1, hε.2.le⟩).1
    nlinarith [mul_nonneg hε.1 hd]
  · by_contra hneg
    obtain ⟨δ, hδ, hδmin⟩ := h
    obtain ⟨ε, hε, hlt⟩ := not_localMin_of_hasDerivWithinAt_neg hder.2.1 (not_le.mp hneg) δ hδ
    exact absurd (hδmin ε ⟨hε.1.le, hε.2⟩) (not_le.mpr hlt)
  · have := (htan ε ⟨hε.1, hε.2.le⟩).2.1
    nlinarith [mul_nonneg hε.1 hd]
  · by_contra hneg
    obtain ⟨δ, hδ, hδmin⟩ := h
    obtain ⟨ε, hε, hlt⟩ := not_localMin_of_hasDerivWithinAt_neg hder.2.2 (not_le.mp hneg) δ hδ
    exact absurd (hδmin ε ⟨hε.1.le, hε.2⟩) (not_le.mpr hlt)
  · have := (htan ε ⟨hε.1, hε.2.le⟩).2.2
    nlinarith [mul_nonneg hε.1 hd]

/-- A non-negative right derivative makes the zero flow the minimum of the `EReal` loss along the
whole ray (`b ≥ 0`). -/
theorem IsRay.zeroFlow_le_of_deriv_nonneg {lam : Measure S} [SigmaFinite lam]
    {F : ℝ → GenerativeFlow S} {u v : S → ℝ} (hF : IsRay lam F u v) (hum : Measurable u)
    (hvm : Measurable v) {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain]
    [IsProbabilityMeasure κ] (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c M : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x)
    (hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x) (hM : ∀ᵐ x ∂lam, |v x - u x| ≤ M)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) {b : ℝ} (hb : 0 ≤ b)
    (hd : 0 ≤ b * ∫ x in {x | dens lam Finit x = 0}, max 0 (-(v x - u x)) ∂νtrain
          - ∫ x, (v x - u x) / dens lam Finit x ∂κ) {ε : ℝ} (hε : 0 ≤ ε) :
    klwfmLoss lam νtrain b (F 0) Finit κ ≤ klwfmLoss lam νtrain b (F ε) Finit κ := by
  obtain ⟨hfin0, hL⟩ := hF.lossFinite_zero hν hκ hκZ hL0 b
  rw [klwfmLoss_of_finite hfin0, hL]
  refine le_trans ?_ (hF.loss_ge_supportLine hum hvm hν hκ hc hfc hκZ hM hL0 hb hε)
  exact EReal.coe_le_coe_iff.2 (by nlinarith [mul_nonneg hε hd])

/-! ## 8. Forward rays: the duality and the first-order criterion (statements 3, 5(a)) -/

/-- For `g ≥ 0`, `transfer π λ 1 g` is the density of `(gλ)π`, `λ`-a.e. -/
theorem transfer_ae_eq_rnDeriv (π : Kernel S S) (lam : Measure S) {g : S → ℝ} (hg0 : 0 ≤ g) :
    transfer π lam 1 g =ᵐ[lam] fun x =>
      (((lam.withDensity fun y => ENNReal.ofReal (g y)).bind π).rnDeriv lam x).toReal := by
  have hneg : (lam.withDensity fun x => ENNReal.ofReal (-g x)) = 0 := by
    have : (fun x => ENNReal.ofReal (-g x)) = fun _ => 0 := by
      funext x; exact ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hg0 x))
    rw [this]; exact withDensity_zero
  filter_upwards [Measure.rnDeriv_zero lam] with x h0
  simp only [transfer, hneg, pushIter_zero_measure, h0, Pi.zero_apply, ENNReal.toReal_zero,
    sub_zero]
  rfl

/-- `μ ≤ ν` gives `μπ ≤ νπ`. -/
theorem bind_mono_left (π : Kernel S S) {μ ν : Measure S} (h : μ ≤ ν) : μ.bind π ≤ ν.bind π := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.bind_apply hs π.aemeasurable, Measure.bind_apply hs π.aemeasurable]
  exact lintegral_mono' h le_rfl

/-- With `λπ ≤ C λ` and `0 ≤ g ≤ G`: `(gλ)π ≤ (G C) λ`. -/
theorem bind_withDensity_le (π : Kernel S S) (lam : Measure S) {C : ℝ≥0}
    (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam) {g : S → ℝ} {G : ℝ} (hgG : ∀ x, g x ≤ G) :
    (lam.withDensity fun y => ENNReal.ofReal (g y)).bind π ≤ (ENNReal.ofReal G * C) • lam := by
  have h1 : (lam.withDensity fun y => ENNReal.ofReal (g y)) ≤ ENNReal.ofReal G • lam := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hgG x))
  refine (bind_mono_left π h1).trans ?_
  rw [Measure.bind_smul, mul_smul]
  rw [Measure.le_iff]
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' le_rfl ((Measure.le_iff.1 hC) s hs |>.trans (by simp))

/-- **An EGF policy of `λ`-preserving moves has `λπ ≤ p λ`** (`αᵢ ≤ 1`): the hypothesis `λπ ≤ Cλ`
of the forward results holds with `C = p`. (`λπ = λ` needs `∑ αᵢ ∘ Φᵢ⁻¹ = 1`, which a
state-dependent policy need not satisfy.) -/
theorem IsEGFPolicy.bind_le_smul {π : Kernel S S} {p : ℕ} {Φ : Fin p → S → S}
    {α : Fin p → S → ℝ} (h : IsEGFPolicy π Φ α) {lam : Measure S}
    (hmp : ∀ i, MeasurePreserving (Φ i) lam lam) : lam.bind π ≤ (p : ℝ≥0∞) • lam := by
  rw [h.bind_eq_sum_map lam]
  have hterm : ∀ i, (lam.withDensity fun s => ENNReal.ofReal (α i s)).map (Φ i) ≤ lam := by
    intro i
    calc (lam.withDensity fun s => ENNReal.ofReal (α i s)).map (Φ i) ≤ lam.map (Φ i) := by
          refine Measure.map_mono ?_ (h.measurable_map i)
          calc (lam.withDensity fun s => ENNReal.ofReal (α i s))
              ≤ lam.withDensity fun _ => 1 :=
                withDensity_mono (ae_of_all _ fun s => by
                  simpa using ENNReal.ofReal_le_ofReal (h.weight_le_one i s))
            _ = lam := by rw [withDensity_const, one_smul]
      _ = lam := (hmp i).map_eq
  calc ∑ i, (lam.withDensity fun s => ENNReal.ofReal (α i s)).map (Φ i)
      ≤ ∑ _i : Fin p, lam := Finset.sum_le_sum fun i _ => hterm i
    _ = (p : ℝ≥0∞) • lam := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]

/-- With `λπ ≤ Cλ` and `0 ≤ g ≤ G`: `Tg ≤ CG` `λ`-a.e. -/
theorem transfer_le_of_bind_le (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [SigmaFinite lam] {C : ℝ≥0} (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam) {g : S → ℝ}
    (hg0 : 0 ≤ g) {G : ℝ} (hgG : ∀ x, g x ≤ G) :
    ∀ᵐ x ∂lam, transfer π lam 1 g x ≤ C * G := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · exact Filter.Eventually.of_forall fun x => isEmptyElim x
  have hG : 0 ≤ G := (hg0 x₀).trans (hgG x₀)
  set m := (lam.withDensity fun y => ENNReal.ofReal (g y)).bind π
  have hm : m ≤ (ENNReal.ofReal G * C) • lam := bind_withDensity_le π lam hC hgG
  have hle : m.rnDeriv lam ≤ᵐ[lam] fun _ => ENNReal.ofReal G * C := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s hs _ => ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le s).trans
      (by simpa using (Measure.le_iff.1 hm) s hs)
  filter_upwards [transfer_ae_eq_rnDeriv π lam hg0, hle] with x h1 h2
  rw [h1]
  calc (m.rnDeriv lam x).toReal ≤ (ENNReal.ofReal G * C).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) h2
    _ = C * G := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hG, ENNReal.coe_toReal, mul_comm]

/-- **The duality of THEORY.md §0**: `∫ (Tg) h dλ = ∫ g (K h) dλ` for `g, h ≥ 0`, `g` bounded,
`h ∈ L¹(λ)` and `λπ ≤ Cλ`; no invariance of `λ` is used. -/
theorem integral_transfer_mul_eq_kernelIntegral (π : Kernel S S) [IsMarkovKernel π]
    (lam : Measure S) [SigmaFinite lam] {C : ℝ≥0} (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam)
    {g h : S → ℝ} (hgm : Measurable g) (hg0 : 0 ≤ g) {G : ℝ} (hgG : ∀ x, g x ≤ G)
    (hhm : Measurable h) (hh0 : 0 ≤ h) (hhi : Integrable h lam) :
    ∫ x, transfer π lam 1 g x * h x ∂lam = ∫ x, g x * kernelIntegral π h x ∂lam := by
  set m := (lam.withDensity fun y => ENNReal.ofReal (g y)).bind π with hmdef
  haveI : SigmaFinite ((ENNReal.ofReal G * C) • lam) := by
    rw [← ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top),
      ← ENNReal.smul_def]
    infer_instance
  haveI : SigmaFinite m :=
    Measure.sigmaFinite_of_le _ (bind_withDensity_le π lam hC hgG)
  have hm_ac : m ≪ lam :=
    (Markov.bind_absolutelyContinuous_bind π (withDensity_absolutelyContinuous lam _)).trans
      ((Measure.absolutelyContinuous_of_le hC).trans Measure.smul_absolutelyContinuous)
  have hHm : Measurable fun y => ENNReal.ofReal (h y) := hhm.ennreal_ofReal
  have hKm : Measurable fun x => ∫⁻ y, ENNReal.ofReal (h y) ∂π x := hHm.lintegral_kernel
  have hKfin : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (h y) ∂π x ∂lam ≠ ∞ := by
    rw [← Measure.lintegral_bind π.aemeasurable hHm.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono' hC le_rfl)
    rw [lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hhi.lintegral_lt_top.ne
  have hKae : ∀ᵐ x ∂lam, ∫⁻ y, ENNReal.ofReal (h y) ∂π x < ∞ := ae_lt_top hKm hKfin
  have hL : ∫ x, transfer π lam 1 g x * h x ∂lam
      = ∫ x, (m.rnDeriv lam x * ENNReal.ofReal (h x)).toReal ∂lam := by
    refine integral_congr_ae ?_
    filter_upwards [transfer_ae_eq_rnDeriv π lam hg0] with x hx
    rw [hx, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hh0 x)]
  have hR : ∫ x, g x * kernelIntegral π h x ∂lam
      = ∫ x, (ENNReal.ofReal (g x) * ∫⁻ y, ENNReal.ofReal (h y) ∂π x).toReal ∂lam := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [kernelIntegral, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh0)
      hhm.aestronglyMeasurable, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 x)]
  have hA1 : AEMeasurable (fun x => m.rnDeriv lam x * ENNReal.ofReal (h x)) lam :=
    ((Measure.measurable_rnDeriv m lam).mul hHm).aemeasurable
  have hA2 : ∀ᵐ x ∂lam, m.rnDeriv lam x * ENNReal.ofReal (h x) < ∞ :=
    (Measure.rnDeriv_lt_top m lam).mono fun x hx => ENNReal.mul_lt_top hx ENNReal.ofReal_lt_top
  have hB1 : AEMeasurable
      (fun x => ENNReal.ofReal (g x) * ∫⁻ y, ENNReal.ofReal (h y) ∂π x) lam :=
    (hgm.ennreal_ofReal.mul hKm).aemeasurable
  have hB2 : ∀ᵐ x ∂lam, ENNReal.ofReal (g x) * ∫⁻ y, ENNReal.ofReal (h y) ∂π x < ∞ :=
    hKae.mono fun x hx => ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx
  rw [hL, hR, integral_toReal hA1 hA2, integral_toReal hB1 hB2]
  congr 1
  rw [lintegral_rnDeriv_mul hm_ac hHm.aemeasurable, hmdef,
    Measure.lintegral_bind π.aemeasurable hHm.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hgm.ennreal_ofReal hKm]
  rfl

/-- `h = (dκ/dλ)/f_init` is measurable. -/
theorem measurable_ratioDensity (lam κ Finit : Measure S) : Measurable (ratioDensity lam κ Finit) :=
  (measurable_dens lam κ).div (measurable_dens lam Finit)

/-- `h = (dκ/dλ)/f_init ≥ 0`. -/
theorem ratioDensity_nonneg (lam κ Finit : Measure S) : 0 ≤ ratioDensity lam κ Finit :=
  fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- `h = (dκ/dλ)/f_init ∈ L¹(λ)` when `f_init` is `0` or `≥ c` (`h ≤ (dκ/dλ)/c`). -/
theorem integrable_ratioDensity {lam κ Finit : Measure S} [IsFiniteMeasure κ] {c : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x) :
    Integrable (ratioDensity lam κ Finit) lam := by
  refine Integrable.mono' ((Measure.integrable_toReal_rnDeriv (μ := κ) (ν := lam)).div_const c)
    (measurable_ratioDensity lam κ Finit).aestronglyMeasurable ?_
  filter_upwards [hfc] with x hx
  have hk : 0 ≤ dens lam κ x := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, ratioDensity]
  rcases hx with h0 | h1
  · rw [h0, div_zero, abs_zero]; exact div_nonneg hk hc.le
  · rw [abs_of_nonneg (div_nonneg hk (hc.le.trans h1))]
    exact div_le_div_of_nonneg_left hk hc h1

/-- `∫∫ h dπ(x) dλ(x) = ∫ h d(λπ) ≤ C ∫ h dλ < ∞`. -/
theorem lintegral_kernel_ofReal_ne_top (π : Kernel S S) (lam : Measure S) {C : ℝ≥0}
    (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam) {h : S → ℝ} (hhm : Measurable h)
    (hhi : Integrable h lam) : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (h y) ∂π x ∂lam ≠ ∞ := by
  rw [← Measure.lintegral_bind π.aemeasurable hhm.ennreal_ofReal.aemeasurable]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono' hC le_rfl)
  rw [lintegral_smul_measure, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hhi.lintegral_lt_top.ne

/-- `g K h ∈ L¹(λ)` for bounded `g ≥ 0`, `h ≥ 0` integrable and `λπ ≤ C λ`. -/
theorem integrable_mul_kernelIntegral (π : Kernel S S) (lam : Measure S) {C : ℝ≥0}
    (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam) {g h : S → ℝ} (hgm : Measurable g) (hg0 : 0 ≤ g)
    {G : ℝ} (hgG : ∀ x, g x ≤ G) (hhm : Measurable h) (hh0 : 0 ≤ h) (hhi : Integrable h lam) :
    Integrable (fun x => g x * kernelIntegral π h x) lam := by
  have hHm : Measurable fun y => ENNReal.ofReal (h y) := hhm.ennreal_ofReal
  have hKm : Measurable fun x => ∫⁻ y, ENNReal.ofReal (h y) ∂π x := hHm.lintegral_kernel
  have hfin : ∫⁻ x, ENNReal.ofReal (g x) * ∫⁻ y, ENNReal.ofReal (h y) ∂π x ∂lam ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun x =>
      ENNReal.ofReal G * ∫⁻ y, ENNReal.ofReal (h y) ∂π x)
      fun x => mul_le_mul' (ENNReal.ofReal_le_ofReal (hgG x)) le_rfl)
    rw [lintegral_const_mul _ hKm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lintegral_kernel_ofReal_ne_top π lam hC hhm hhi)
  refine (integrable_toReal_of_lintegral_ne_top (hgm.ennreal_ofReal.mul hKm).aemeasurable
    hfin).congr (ae_of_all _ fun x => ?_)
  simp only
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 x), kernelIntegral,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh0) hhm.aestronglyMeasurable]

/-- **The duality** in the form the derivative needs: `∫ (Tg − g)/f_init dκ = ∫ g (K h − h) dλ`. -/
theorem integral_div_dens_eq (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [SigmaFinite lam] {C : ℝ≥0} (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam) {g : S → ℝ}
    (hgm : Measurable g) (hg0 : 0 ≤ g) {G : ℝ} (hgG : ∀ x, g x ≤ G) {Finit κ : Measure S}
    [IsFiniteMeasure κ] (hκ : κ ≪ lam) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x) :
    ∫ x, (transfer π lam 1 g x - g x) / dens lam Finit x ∂κ
      = ∫ x, g x * (kernelIntegral π (ratioDensity lam κ Finit) x
          - ratioDensity lam κ Finit x) ∂lam := by
  have hhi := integrable_ratioDensity (κ := κ) hc hfc
  have hhm := measurable_ratioDensity lam κ Finit
  have hh0 := ratioDensity_nonneg lam κ Finit
  have hT0 := transfer_nonneg_ae π lam hg0
  have hTG := transfer_le_of_bind_le π lam hC hg0 hgG
  have hTh : Integrable (fun x => transfer π lam 1 g x * ratioDensity lam κ Finit x) lam :=
    hhi.bdd_mul (measurable_transfer π lam 1 g).aestronglyMeasurable
      (c := C * G) (by
        filter_upwards [hT0, hTG] with x h1 h2
        rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2)
  have hgh : Integrable (fun x => g x * ratioDensity lam κ Finit x) lam :=
    hhi.bdd_mul hgm.aestronglyMeasurable (c := G) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hgG x)
  have hgK := integrable_mul_kernelIntegral π lam hC hgm hg0 hgG hhm hh0 hhi
  rw [← integral_rnDeriv_smul hκ]
  calc ∫ x, (κ.rnDeriv lam x).toReal • ((transfer π lam 1 g x - g x) / dens lam Finit x) ∂lam
      = ∫ x, (transfer π lam 1 g x * ratioDensity lam κ Finit x
          - g x * ratioDensity lam κ Finit x) ∂lam := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [ratioDensity, dens, smul_eq_mul, div_eq_mul_inv]
        ring
    _ = ∫ x, transfer π lam 1 g x * ratioDensity lam κ Finit x ∂lam
          - ∫ x, g x * ratioDensity lam κ Finit x ∂lam := integral_sub hTh hgh
    _ = ∫ x, g x * kernelIntegral π (ratioDensity lam κ Finit) x ∂lam
          - ∫ x, g x * ratioDensity lam κ Finit x ∂lam := by
        rw [integral_transfer_mul_eq_kernelIntegral π lam hC hgm hg0 hgG hhm hh0 hhi]
    _ = ∫ x, (g x * kernelIntegral π (ratioDensity lam κ Finit) x
          - g x * ratioDensity lam κ Finit x) ∂lam := (integral_sub hgK hgh).symm
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only
        ring

/-- `c ≤ f_init` `λ`-a.e. with `F_init` finite forces `λ` finite. -/
theorem isFiniteMeasure_of_le_dens {lam Finit : Measure S} [IsFiniteMeasure Finit] {c : ℝ}
    (hc : 0 < c) (hfc : ∀ᵐ x ∂lam, c ≤ dens lam Finit x) : IsFiniteMeasure lam := by
  refine ⟨?_⟩
  have h1 : ENNReal.ofReal c * lam Set.univ ≤ Finit Set.univ := by
    calc ENNReal.ofReal c * lam Set.univ = ∫⁻ _, ENNReal.ofReal c ∂lam := by
          rw [lintegral_const]
      _ ≤ ∫⁻ x, Finit.rnDeriv lam x ∂lam := by
          refine lintegral_mono_ae ?_
          filter_upwards [hfc] with x hx
          exact (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_toReal_le
      _ ≤ Finit Set.univ := Measure.lintegral_rnDeriv_le
  have h2 : ENNReal.ofReal c * lam Set.univ < ∞ := h1.trans_lt (measure_lt_top _ _)
  exact (ENNReal.mul_lt_top_iff.1 h2).elim (fun h => h.2) (fun h => h.elim
    (fun h0 => absurd h0 (ENNReal.ofReal_pos.2 hc).ne') (fun h0 => by rw [h0]; exact
      ENNReal.zero_lt_top))

/-- **THEORY.md statement 3 (forward)**: along `F_ε = ⟨π, (εg)λ⟩` the right derivative of Eq. (15) at
`0` is `b ∫_Z (Tg − g)⁻ dν − ∫ g (K h − h) dλ`, `h = (dκ/dλ)/f_init`. -/
theorem hasDerivWithinAt_rayFlow_loss (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [SigmaFinite lam] {C : ℝ≥0} (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam) {g : S → ℝ}
    (hg : Integrable g lam) (hgm : Measurable g) (hg0 : 0 ≤ g) {G : ℝ} (hgG : ∀ x, g x ≤ G)
    {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain] [IsProbabilityMeasure κ]
    (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x)
    (hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) (b : ℝ) :
    HasDerivWithinAt (fun ε => klwfmLossReal lam νtrain b (rayFlow π lam g hg ε) Finit κ)
      (b * ∫ x in {x | dens lam Finit x = 0}, max 0 (-(transfer π lam 1 g x - g x)) ∂νtrain
        - ∫ x, g x * (kernelIntegral π (ratioDensity lam κ Finit) x
            - ratioDensity lam κ Finit x) ∂lam) (Ici 0) 0 := by
  have hray := isRay_rayFlow π lam hg hgm hg0
  have hT0 := transfer_nonneg_ae π lam hg0
  have hTG := transfer_le_of_bind_le π lam hC hg0 hgG
  have hM : ∀ᵐ x ∂lam, |transfer π lam 1 g x - g x| ≤ C * G + G := by
    filter_upwards [hT0, hTG] with x h1 h2
    have hG : 0 ≤ G := (hg0 x).trans (hgG x)
    have h3 : 0 ≤ g x := hg0 x
    have h4 := hgG x
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg C.coe_nonneg hG]
  have hd := (hray.hasDerivWithinAt_loss hgm (measurable_transfer π lam 1 g) hν hκ hc hfc hκZ hM
    hL0 b).1
  rw [← integral_div_dens_eq π lam hC hgm hg0 hgG hκ hc hfc]
  exact hd

/-- Where `f_init ≥ c` `λ`-a.e., the zero set `Z` of `f_init` carries no penalty: `∫_Z · dν = 0`. -/
theorem setIntegral_zeroSet_eq_zero {lam νtrain Finit : Measure S} (hν : νtrain ≪ lam) {c : ℝ}
    (hc : 0 < c) (hfc : ∀ᵐ x ∂lam, c ≤ dens lam Finit x) (F : S → ℝ) :
    ∫ x in {x | dens lam Finit x = 0}, F x ∂νtrain = 0 := by
  have hZ0 : lam {x | dens lam Finit x = 0} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hfc.mono fun x hx h0 => by
      simp only [Set.mem_setOf_eq] at h0; linarith)
  exact setIntegral_measure_zero _ (hν hZ0)

/-- **THEORY.md statement 3, as printed there**: with `f_init ≥ c > 0` `λ`-a.e. the right derivative
of Eq. (15) at the zero flow of a ray is `−∫ D/f_init dκ`, for every `b` (the penalty does not
enter at first order). -/
theorem IsRay.hasDerivWithinAt_loss_of_le {lam : Measure S} [SigmaFinite lam]
    {F : ℝ → GenerativeFlow S} {u v : S → ℝ} (hF : IsRay lam F u v) (hum : Measurable u)
    (hvm : Measurable v) {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain]
    [IsProbabilityMeasure κ] (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c M : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, c ≤ dens lam Finit x) (hM : ∀ᵐ x ∂lam, |v x - u x| ≤ M)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) (b : ℝ) :
    HasDerivWithinAt (fun ε => klwfmLossReal lam νtrain b (F ε) Finit κ)
      (-∫ x, (v x - u x) / dens lam Finit x ∂κ) (Ici 0) 0 := by
  have hfc' : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x :=
    hfc.mono fun x hx => Or.inr hx
  have hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x := hκ.ae_le (hfc.mono fun x hx => hc.trans_le hx)
  have h := (hF.hasDerivWithinAt_loss hum hvm hν hκ hc hfc' hκZ hM hL0 b).1
  rwa [setIntegral_zeroSet_eq_zero hν hc hfc, mul_zero, zero_sub] at h

/-- **THEORY.md statement 3, forward, as printed there**: with `f_init ≥ c > 0` `λ`-a.e. the right
derivative of Eq. (15) along `F_ε = ⟨π, (εg)λ⟩` at `0` is `−∫ g (K h − h) dλ`, for every `b`. -/
theorem hasDerivWithinAt_rayFlow_loss_of_le (π : Kernel S S) [IsMarkovKernel π]
    (lam : Measure S) [SigmaFinite lam] {C : ℝ≥0} (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam)
    {g : S → ℝ} (hg : Integrable g lam) (hgm : Measurable g) (hg0 : 0 ≤ g) {G : ℝ}
    (hgG : ∀ x, g x ≤ G) {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain]
    [IsProbabilityMeasure κ] (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, c ≤ dens lam Finit x)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) (b : ℝ) :
    HasDerivWithinAt (fun ε => klwfmLossReal lam νtrain b (rayFlow π lam g hg ε) Finit κ)
      (-∫ x, g x * (kernelIntegral π (ratioDensity lam κ Finit) x
            - ratioDensity lam κ Finit x) ∂lam) (Ici 0) 0 := by
  have hfc' : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x :=
    hfc.mono fun x hx => Or.inr hx
  have hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x := hκ.ae_le (hfc.mono fun x hx => hc.trans_le hx)
  have h := hasDerivWithinAt_rayFlow_loss π lam hC hg hgm hg0 hgG hν hκ hc hfc' hκZ hL0 b
  rwa [setIntegral_zeroSet_eq_zero hν hc hfc, mul_zero, zero_sub] at h

/-- The escape set `{h < K h}` and its indicator. -/
theorem measurableSet_escape (π : Kernel S S) (lam κ Finit : Measure S) :
    MeasurableSet {x | ratioDensity lam κ Finit x < kernelIntegral π (ratioDensity lam κ Finit) x} :=
  measurableSet_lt (measurable_ratioDensity lam κ Finit)
    ((measurable_ratioDensity lam κ Finit).stronglyMeasurable.integral_kernel).measurable

/-- **THEORY.md statement 5(a)**: with `f_init ≥ c` `λ`-a.e., some bounded measurable `g ≥ 0` has a
negative right derivative at the zero flow iff `λ{K h > h} > 0`, for every `b`. -/
theorem exists_rayFlow_deriv_neg_iff (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [SigmaFinite lam] {C : ℝ≥0} (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam)
    {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain] [IsFiniteMeasure Finit]
    [IsProbabilityMeasure κ] (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, c ≤ dens lam Finit x)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) (b : ℝ) :
    (∃ (g : S → ℝ) (hg : Integrable g lam), Measurable g ∧ 0 ≤ g ∧ (∃ G, ∀ x, g x ≤ G) ∧
        ∃ d < 0, HasDerivWithinAt
          (fun ε => klwfmLossReal lam νtrain b (rayFlow π lam g hg ε) Finit κ) d (Ici 0) 0)
      ↔ 0 < lam {x | ratioDensity lam κ Finit x
          < kernelIntegral π (ratioDensity lam κ Finit) x} := by
  haveI := isFiniteMeasure_of_le_dens hc hfc
  have hfc' : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x := hfc.mono fun x hx => Or.inr hx
  have hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x := hκ.ae_le (hfc.mono fun x hx => hc.trans_le hx)
  have hhi := integrable_ratioDensity (κ := κ) hc hfc'
  have hhm := measurable_ratioDensity lam κ Finit
  have hh0 := ratioDensity_nonneg lam κ Finit
  set E := {x | ratioDensity lam κ Finit x < kernelIntegral π (ratioDensity lam κ Finit) x}
    with hEdef
  have hEm : MeasurableSet E := measurableSet_escape π lam κ Finit
  have hK1 : Integrable (fun x => (fun _ => (1 : ℝ)) x * kernelIntegral π (ratioDensity lam κ Finit) x) lam :=
    integrable_mul_kernelIntegral π lam hC measurable_const (fun _ => zero_le_one) (G := 1)
      (fun _ => le_rfl) hhm hh0 hhi
  have hKh : Integrable (fun x => kernelIntegral π (ratioDensity lam κ Finit) x
      - ratioDensity lam κ Finit x) lam := by
    refine (hK1.sub hhi).congr (ae_of_all _ fun x => ?_)
    simp
  constructor
  · rintro ⟨g, hg, hgm, hg0, ⟨G, hgG⟩, d, hd, hder⟩
    by_contra hE0
    have hE : lam E = 0 := le_antisymm (not_lt.mp hE0) zero_le
    have hle : ∀ᵐ x ∂lam, kernelIntegral π (ratioDensity lam κ Finit) x
        ≤ ratioDensity lam κ Finit x :=
      (measure_eq_zero_iff_ae_notMem.mp hE).mono fun x hx => not_lt.mp hx
    have hder' := hasDerivWithinAt_rayFlow_loss π lam hC hg hgm hg0 hgG hν hκ hc hfc' hκZ hL0 b
    have heq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hder hder'
    rw [setIntegral_zeroSet_eq_zero hν hc hfc, mul_zero, zero_sub] at heq
    have hnp : ∫ x, g x * (kernelIntegral π (ratioDensity lam κ Finit) x
        - ratioDensity lam κ Finit x) ∂lam ≤ 0 :=
      integral_nonpos_of_ae (hle.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos (hg0 x)
        (sub_nonpos.2 hx))
    linarith
  · intro hpos
    have hgi : Integrable (E.indicator fun _ => (1 : ℝ)) lam := (integrable_const 1).indicator hEm
    refine ⟨E.indicator fun _ => (1 : ℝ), hgi,
      (measurable_const.indicator hEm), fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x,
      ⟨1, fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x |>.trans le_rfl⟩, ?_⟩
    have hder := hasDerivWithinAt_rayFlow_loss π lam hC hgi (measurable_const.indicator hEm)
      (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
      (G := 1) (fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x) hν hκ hc hfc' hκZ hL0 b
    rw [setIntegral_zeroSet_eq_zero hν hc hfc, mul_zero, zero_sub] at hder
    refine ⟨_, ?_, hder⟩
    rw [neg_lt_zero]
    have hfun : (fun x => E.indicator (fun _ => (1 : ℝ)) x * (kernelIntegral π
        (ratioDensity lam κ Finit) x - ratioDensity lam κ Finit x))
        = E.indicator fun x => kernelIntegral π (ratioDensity lam κ Finit) x
          - ratioDensity lam κ Finit x := by
      funext x
      by_cases hx : x ∈ E
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    rw [hfun, integral_pos_iff_support_of_nonneg (fun x => ?_) (hKh.indicator hEm)]
    · have hsupp : Function.support (E.indicator fun x =>
          kernelIntegral π (ratioDensity lam κ Finit) x - ratioDensity lam κ Finit x) = E := by
        ext x
        by_cases hx : x ∈ E
        · simp only [Function.mem_support, Set.indicator_of_mem hx, hx, iff_true]
          exact (sub_pos.2 hx).ne'
        · simp only [Function.mem_support, Set.indicator_of_notMem hx, hx, iff_false,
            not_not]
      rw [hsupp]; exact hpos
    · by_cases hx : x ∈ E
      · simp only [Pi.zero_apply, Set.indicator_of_mem hx]
        exact (sub_pos.2 hx).le
      · simp only [Pi.zero_apply, Set.indicator_of_notMem hx, le_refl]

/-- **THEORY.md statement 5(a), the escape drive**: `g = 1_{K h > h}` has slope `−∫ (K h − h)⁺ dλ`
(the integrability of `g`, automatic here since `λ` is finite, is an argument of `rayFlow`). -/
theorem hasDerivWithinAt_rayFlow_escape (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [SigmaFinite lam] {C : ℝ≥0} (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam)
    {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain] [IsFiniteMeasure Finit]
    [IsProbabilityMeasure κ] (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, c ≤ dens lam Finit x)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) (b : ℝ)
    (hg : Integrable ({x | ratioDensity lam κ Finit x
      < kernelIntegral π (ratioDensity lam κ Finit) x}.indicator (fun _ => (1 : ℝ))) lam) :
    HasDerivWithinAt (fun ε => klwfmLossReal lam νtrain b (rayFlow π lam
        ({x | ratioDensity lam κ Finit x
          < kernelIntegral π (ratioDensity lam κ Finit) x}.indicator (fun _ => (1 : ℝ))) hg ε)
        Finit κ)
      (-∫ x, max 0 (kernelIntegral π (ratioDensity lam κ Finit) x
        - ratioDensity lam κ Finit x) ∂lam) (Ici 0) 0 := by
  have hfc' : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x := hfc.mono fun x hx => Or.inr hx
  have hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x := hκ.ae_le (hfc.mono fun x hx => hc.trans_le hx)
  have hEm := measurableSet_escape π lam κ Finit
  have hder := hasDerivWithinAt_rayFlow_loss π lam hC hg (measurable_const.indicator hEm)
    (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    (G := 1) (fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x) hν hκ hc hfc' hκZ hL0 b
  rw [setIntegral_zeroSet_eq_zero hν hc hfc, mul_zero, zero_sub] at hder
  refine hder.congr_deriv ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ {x | ratioDensity lam κ Finit x
      < kernelIntegral π (ratioDensity lam κ Finit) x}
  · simp only [Set.indicator_of_mem hx, one_mul]
    exact (max_eq_right (sub_pos.2 hx).le).symm
  · simp only [Set.indicator_of_notMem hx, zero_mul]
    exact (max_eq_left (sub_nonpos.2 (not_lt.mp hx))).symm

/-- **Statement 5(a), the other half**: if `K h ≤ h` `λ`-a.e. (escape drive `0`), the zero flow
minimizes the loss along every forward ray, globally on `[0, ∞)` (`b ≥ 0`). -/
theorem rayFlow_zeroFlow_le_of_kernelIntegral_le (π : Kernel S S) [IsMarkovKernel π]
    (lam : Measure S) [SigmaFinite lam] {C : ℝ≥0} (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam)
    {g : S → ℝ} (hg : Integrable g lam) (hgm : Measurable g) (hg0 : 0 ≤ g) {G : ℝ}
    (hgG : ∀ x, g x ≤ G) {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain]
    [IsProbabilityMeasure κ] (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x)
    (hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) {b : ℝ} (hb : 0 ≤ b)
    (hle : ∀ᵐ x ∂lam, kernelIntegral π (ratioDensity lam κ Finit) x
      ≤ ratioDensity lam κ Finit x) {ε : ℝ} (hε : 0 ≤ ε) :
    klwfmLoss lam νtrain b (rayFlow π lam g hg 0) Finit κ
      ≤ klwfmLoss lam νtrain b (rayFlow π lam g hg ε) Finit κ := by
  have hray := isRay_rayFlow π lam hg hgm hg0
  have hT0 := transfer_nonneg_ae π lam hg0
  have hTG := transfer_le_of_bind_le π lam hC hg0 hgG
  have hM : ∀ᵐ x ∂lam, |transfer π lam 1 g x - g x| ≤ C * G + G := by
    filter_upwards [hT0, hTG] with x h1 h2
    have hG : 0 ≤ G := (hg0 x).trans (hgG x)
    have h3 : 0 ≤ g x := hg0 x
    have h4 := hgG x
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg C.coe_nonneg hG]
  refine hray.zeroFlow_le_of_deriv_nonneg hgm (measurable_transfer π lam 1 g) hν hκ hc hfc hκZ
    hM hL0 hb ?_ hε
  rw [integral_div_dens_eq π lam hC hgm hg0 hgG hκ hc hfc]
  have hP : 0 ≤ ∫ x in {x | dens lam Finit x = 0}, max 0 (-(transfer π lam 1 g x - g x)) ∂νtrain :=
    integral_nonneg fun x => le_max_left _ _
  have hA : ∫ x, g x * (kernelIntegral π (ratioDensity lam κ Finit) x
      - ratioDensity lam κ Finit x) ∂lam ≤ 0 :=
    integral_nonpos_of_ae (hle.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos (hg0 x)
      (sub_nonpos.2 hx))
  nlinarith [mul_nonneg hb hP]

/-! ## 9. Ergodicity forces `κ = F_init/F_init(𝒮)` (statement 5(b)) -/

/-- **The core of statement 5(b)**: for `μ` `π`-invariant, `π` ergodic for `μ` and `h ≥ 0` in `L¹(μ)`,
a harmonic `h` (`∫ h dπ(x) = h(x)` `μ`-a.e., in `[0, ∞]`) is `μ`-a.e. constant. -/
theorem ae_eq_const_of_harmonic (π : Kernel S S) [IsMarkovKernel π] (μ : Measure S)
    (hinv : μ.bind π = μ) (herg : IsKernelErgodic π μ) {h : S → ℝ} (hm : Measurable h)
    (h0 : 0 ≤ h) (hi : Integrable h μ)
    (hKHeq : (fun x => ∫⁻ y, ENNReal.ofReal (h y) ∂π x) =ᵐ[μ] fun x => ENNReal.ofReal (h x)) :
    ∃ a : ℝ, h =ᵐ[μ] fun _ => a := by
  set H : S → ℝ≥0∞ := fun x => ENNReal.ofReal (h x) with hHdef
  have hHm : Measurable H := hm.ennreal_ofReal
  have hHfin : ∫⁻ x, H x ∂μ ≠ ∞ := hi.lintegral_lt_top.ne
  -- the integral of `K F` is the integral of `F` (invariance)
  have hinvL : ∀ F : S → ℝ≥0∞, Measurable F → ∫⁻ x, ∫⁻ y, F y ∂π x ∂μ = ∫⁻ x, F x ∂μ := by
    intro F hF
    rw [← Measure.lintegral_bind π.aemeasurable hF.aemeasurable, hinv]
  -- superharmonic and subharmonic functions of finite integral are harmonic
  have harm : ∀ F : S → ℝ≥0∞, Measurable F → ∫⁻ x, F x ∂μ ≠ ∞ →
      (∀ᵐ x ∂μ, ∫⁻ y, F y ∂π x ≤ F x) → (fun x => ∫⁻ y, F y ∂π x) =ᵐ[μ] F := by
    intro F hF hfin hsup
    exact ae_eq_of_ae_le_of_lintegral_le hsup (by rwa [hinvL F hF]) hF.aemeasurable
      (by rw [hinvL F hF])
  have harm' : ∀ F : S → ℝ≥0∞, Measurable F → ∫⁻ x, F x ∂μ ≠ ∞ →
      (∀ᵐ x ∂μ, F x ≤ ∫⁻ y, F y ∂π x) → F =ᵐ[μ] fun x => ∫⁻ y, F y ∂π x := by
    intro F hF hfin hsub
    exact ae_eq_of_ae_le_of_lintegral_le hsub hfin hF.lintegral_kernel.aemeasurable
      (by rw [hinvL F hF])
  -- every superlevel set `{t < H}` is invariant
  have hlevel : ∀ t : ℝ≥0∞, ∀ᵐ x ∂μ, π x {y | t < H y} = {y | t < H y}.indicator 1 x := by
    intro t
    have hUm : Measurable fun x => H x - t := hHm.sub measurable_const
    have hUfin : ∫⁻ x, (H x - t) ∂μ ≠ ∞ :=
      ne_top_of_le_ne_top hHfin (lintegral_mono fun x => tsub_le_self)
    have hUsub : ∀ᵐ x ∂μ, H x - t ≤ ∫⁻ y, (H y - t) ∂π x := by
      filter_upwards [hKHeq] with x hx
      have h1 : ∫⁻ y, H y ∂π x ≤ ∫⁻ y, (H y - t) ∂π x + t := by
        calc ∫⁻ y, H y ∂π x ≤ ∫⁻ y, ((H y - t) + t) ∂π x :=
              lintegral_mono fun y => le_tsub_add
          _ = ∫⁻ y, (H y - t) ∂π x + t := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      have hx' : ∫⁻ y, H y ∂π x = H x := hx
      rw [← hx']
      exact tsub_le_iff_right.2 h1
    have hUharm := harm' (fun x => H x - t) hUm hUfin hUsub
    have hVm : ∀ n : ℕ, Measurable fun x => min ((n : ℝ≥0∞) * (H x - t)) 1 :=
      fun n => (measurable_const.mul hUm).min measurable_const
    have hVharm : ∀ n : ℕ, (fun x => ∫⁻ y, min ((n : ℝ≥0∞) * (H y - t)) 1 ∂π x)
        =ᵐ[μ] fun x => min ((n : ℝ≥0∞) * (H x - t)) 1 := by
      intro n
      refine harm _ (hVm n) ?_ ?_
      · refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x => min_le_left _ _)
        rw [lintegral_const_mul _ hUm]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hUfin
      · filter_upwards [hUharm] with x hx
        have hx' : H x - t = ∫⁻ y, (H y - t) ∂π x := hx
        calc ∫⁻ y, min ((n : ℝ≥0∞) * (H y - t)) 1 ∂π x
            ≤ min (∫⁻ y, (n : ℝ≥0∞) * (H y - t) ∂π x) (∫⁻ _y, (1 : ℝ≥0∞) ∂π x) :=
              le_min (lintegral_mono fun y => min_le_left _ _)
                (lintegral_mono fun y => min_le_right _ _)
          _ = min ((n : ℝ≥0∞) * (H x - t)) 1 := by
              rw [lintegral_const_mul _ hUm, lintegral_const, measure_univ, mul_one, ← hx']
    have hsup : ∀ x, (⨆ n : ℕ, min ((n : ℝ≥0∞) * (H x - t)) 1) = {y | t < H y}.indicator 1 x := by
      intro x
      by_cases hx : t < H x
      · rw [Set.indicator_of_mem (show x ∈ {y | t < H y} from hx), Pi.one_apply]
        have hU0 : H x - t ≠ 0 := (tsub_pos_iff_lt.2 hx).ne'
        refine le_antisymm (iSup_le fun n => min_le_right _ _) ?_
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hU0 ENNReal.one_ne_top
        exact le_iSup_of_le n (le_min hn.le le_rfl)
      · rw [Set.indicator_of_notMem (show x ∉ {y | t < H y} from hx)]
        have hU0 : H x - t = 0 := tsub_eq_zero_of_le (not_lt.mp hx)
        simp [hU0]
    have hmono : Monotone fun (n : ℕ) (x : S) => min ((n : ℝ≥0∞) * (H x - t)) 1 :=
      fun n m hnm x => min_le_min (mul_le_mul' (Nat.cast_le.2 hnm) le_rfl) le_rfl
    have hAm : MeasurableSet {y | t < H y} := measurableSet_lt measurable_const hHm
    filter_upwards [ae_all_iff.2 hVharm] with x hx
    rw [← lintegral_indicator_one hAm]
    simp_rw [← hsup]
    rw [lintegral_iSup hVm hmono]
    exact iSup_congr fun n => hx n
  -- ergodicity: every superlevel set is null or conull
  have hnull : ∀ t : ℝ≥0∞, μ {y | t < H y} = 0 ∨ μ {y | t < H y}ᶜ = 0 := fun t =>
    herg _ (measurableSet_lt measurable_const hHm) (hlevel t)
  -- the rational half-lines separate the points of `ℝ`: copied from
  -- EGF.Markov.ae_eq_const_of_densityAction_eq (EGF/UniversalityErgodic.lean)
  haveI hsep : HasCountableSeparatingOn ℝ (fun U => ∃ q : ℚ, U = Set.Ioi (q : ℝ)) Set.univ := by
    refine ⟨⟨Set.range fun q : ℚ => Set.Ioi (q : ℝ), Set.countable_range _, ?_, ?_⟩⟩
    · rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩
    · intro x _ y _ h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hlt
        have := h _ ⟨q, rfl⟩
        simp only [Set.mem_Ioi] at this
        exact absurd (this.mpr hqy) (not_lt.mpr hxq.le)
      · obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn hlt
        have := h _ ⟨q, rfl⟩
        simp only [Set.mem_Ioi] at this
        exact absurd (this.mp hqx) (not_lt.mpr hyq.le)
  obtain ⟨a, ha⟩ := Filter.exists_eventuallyEq_const_of_forall_separating (l := ae μ) (f := h)
    (fun U => ∃ q : ℚ, U = Set.Ioi (q : ℝ)) (by
      rintro U ⟨q, rfl⟩
      by_cases hq : (q : ℝ) < 0
      · left
        exact ae_of_all _ fun x => Set.mem_Ioi.2 (hq.trans_le (h0 x))
      · have heq : {y | ENNReal.ofReal q < H y} = {y | (q : ℝ) < h y} := by
          ext y
          simp only [Set.mem_setOf_eq, hHdef]
          exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.mp hq)
        rcases hnull (ENNReal.ofReal q) with h1 | h1
        · right
          rw [heq] at h1
          exact measure_eq_zero_iff_ae_notMem.mp h1
        · left
          rw [heq] at h1
          exact mem_ae_iff.mpr h1)
  exact ⟨a, ha⟩

/-- `K h = ∫ h dπ(·)` as the `toReal` of the kernel lintegral, for `h ≥ 0`. -/
theorem kernelIntegral_eq_toReal (π : Kernel S S) {h : S → ℝ} (hm : Measurable h) (h0 : 0 ≤ h)
    (x : S) : kernelIntegral π h x = (∫⁻ y, ENNReal.ofReal (h y) ∂π x).toReal := by
  rw [kernelIntegral, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable]

/-- **Statement 5(b), forward**: for `μ` invariant, `π` ergodic for `μ`, `h ≥ 0` in `L¹(μ)`,
`K h ≤ h` `μ`-a.e. forces `h` to be `μ`-a.e. constant. -/
theorem ae_eq_const_of_kernelIntegral_le (π : Kernel S S) [IsMarkovKernel π] (μ : Measure S)
    (hinv : μ.bind π = μ) (herg : IsKernelErgodic π μ) {h : S → ℝ} (hm : Measurable h)
    (h0 : 0 ≤ h) (hi : Integrable h μ) (hle : ∀ᵐ x ∂μ, kernelIntegral π h x ≤ h x) :
    ∃ a : ℝ, h =ᵐ[μ] fun _ => a := by
  have hHm : Measurable fun x => ENNReal.ofReal (h x) := hm.ennreal_ofReal
  have hinvL : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (h y) ∂π x ∂μ = ∫⁻ x, ENNReal.ofReal (h x) ∂μ := by
    rw [← Measure.lintegral_bind π.aemeasurable hHm.aemeasurable, hinv]
  have hfinK : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (h y) ∂π x < ∞ :=
    ae_lt_top hHm.lintegral_kernel (by rw [hinvL]; exact hi.lintegral_lt_top.ne)
  have hKH : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (h y) ∂π x ≤ ENNReal.ofReal (h x) := by
    filter_upwards [hle, hfinK] with x hx hxf
    rw [kernelIntegral_eq_toReal π hm h0] at hx
    calc ∫⁻ y, ENNReal.ofReal (h y) ∂π x
        = ENNReal.ofReal ((∫⁻ y, ENNReal.ofReal (h y) ∂π x).toReal) :=
          (ENNReal.ofReal_toReal hxf.ne).symm
      _ ≤ ENNReal.ofReal (h x) := ENNReal.ofReal_le_ofReal hx
  exact ae_eq_const_of_harmonic π μ hinv herg hm h0 hi
    (ae_eq_of_ae_le_of_lintegral_le hKH (by rw [hinvL]; exact hi.lintegral_lt_top.ne)
      hHm.aemeasurable (by rw [hinvL]))

/-- **Statement 5(b), reversed** (`D*h = h − K^β h ≤ 0`): `h ≤ K h` `μ`-a.e., with the same
hypotheses, forces `h` to be `μ`-a.e. constant; applied to the backward kernel. -/
theorem ae_eq_const_of_le_kernelIntegral (π : Kernel S S) [IsMarkovKernel π] (μ : Measure S)
    (hinv : μ.bind π = μ) (herg : IsKernelErgodic π μ) {h : S → ℝ} (hm : Measurable h)
    (h0 : 0 ≤ h) (hi : Integrable h μ) (hle : ∀ᵐ x ∂μ, h x ≤ kernelIntegral π h x) :
    ∃ a : ℝ, h =ᵐ[μ] fun _ => a := by
  have hHm : Measurable fun x => ENNReal.ofReal (h x) := hm.ennreal_ofReal
  have hinvL : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (h y) ∂π x ∂μ = ∫⁻ x, ENNReal.ofReal (h x) ∂μ := by
    rw [← Measure.lintegral_bind π.aemeasurable hHm.aemeasurable, hinv]
  have hKH : ∀ᵐ x ∂μ, ENNReal.ofReal (h x) ≤ ∫⁻ y, ENNReal.ofReal (h y) ∂π x := by
    filter_upwards [hle] with x hx
    rw [kernelIntegral_eq_toReal π hm h0] at hx
    exact (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_toReal_le
  exact ae_eq_const_of_harmonic π μ hinv herg hm h0 hi
    (ae_eq_of_ae_le_of_lintegral_le hKH hi.lintegral_lt_top.ne hHm.lintegral_kernel.aemeasurable
      (by rw [hinvL])).symm

/-- **THEORY.md statement 5(b)**: with `f_init ≥ c`, `λπ ≤ Cλ`, an invariant `μ ~ λ`, `π` ergodic for
`μ` and `h ∈ L¹(μ)`: `K h ≤ h` `λ`-a.e. iff `κ = F_init/F_init(𝒮)`. -/
theorem kernelIntegral_le_iff_eq_normalize (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [SigmaFinite lam] {C : ℝ≥0} (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam) {Finit κ : Measure S}
    [IsFiniteMeasure Finit] [IsProbabilityMeasure κ] (hinit : Finit ≪ lam) (hκ : κ ≪ lam)
    {c : ℝ} (hc : 0 < c) (hfc : ∀ᵐ x ∂lam, c ≤ dens lam Finit x) (μ : Measure S)
    (hinv : μ.bind π = μ) (hμlam : μ ≪ lam) (hlamμ : lam ≪ μ) (herg : IsKernelErgodic π μ)
    (hi : Integrable (ratioDensity lam κ Finit) μ) :
    (∀ᵐ x ∂lam, kernelIntegral π (ratioDensity lam κ Finit) x ≤ ratioDensity lam κ Finit x)
      ↔ κ = normalize Finit := by
  have hhm := measurable_ratioDensity lam κ Finit
  have hh0 := ratioDensity_nonneg lam κ Finit
  have hfpos : ∀ᵐ x ∂lam, 0 < dens lam Finit x := hfc.mono fun x hx => hc.trans_le hx
  constructor
  · intro hle
    obtain ⟨a₀, ha⟩ := ae_eq_const_of_kernelIntegral_le π μ hinv herg hhm hh0 hi
      (hμlam.ae_le hle)
    have ha1 : ratioDensity lam κ Finit =ᵐ[lam] fun _ => a₀ := hlamμ.ae_le ha
    have ha' : ratioDensity lam κ Finit =ᵐ[lam] fun _ => max a₀ 0 :=
      ha1.mono fun x hx => by
        have hx' : ratioDensity lam κ Finit x = a₀ := hx
        rw [hx']
        exact (max_eq_left (hx' ▸ hh0 x)).symm
    have ha0 : 0 ≤ max a₀ 0 := le_max_right _ _
    have hk : ∀ᵐ x ∂lam, dens lam κ x = max a₀ 0 * dens lam Finit x := by
      filter_upwards [ha', hfpos] with x hx hf
      have : dens lam κ x / dens lam Finit x = max a₀ 0 := hx
      rw [← this]
      field_simp
    have hκeq : κ = ENNReal.ofReal (max a₀ 0) • Finit := by
      ext s hs
      rw [Measure.smul_apply, smul_eq_mul]
      have e1 : κ s = (lam.withDensity fun x => ENNReal.ofReal (dens lam κ x)) s :=
        congrArg (fun m : Measure S => m s) (eq_withDensity_dens hκ)
      have e2 : Finit s = (lam.withDensity fun x => ENNReal.ofReal (dens lam Finit x)) s :=
        congrArg (fun m : Measure S => m s) (eq_withDensity_dens hinit)
      rw [e1, e2, withDensity_apply _ hs, withDensity_apply _ hs,
        ← lintegral_const_mul _ (measurable_dens lam Finit).ennreal_ofReal]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hk] with x hx
      rw [hx, ENNReal.ofReal_mul ha0]
    have hone : ENNReal.ofReal (max a₀ 0) * Finit Set.univ = 1 := by
      have := measure_univ (μ := κ)
      rw [hκeq, Measure.smul_apply, smul_eq_mul] at this
      exact this
    rw [hκeq, ENNReal.eq_inv_of_mul_eq_one_left hone]
    rfl
  · intro hκeq
    have hZ : Finit Set.univ ≠ 0 := by
      intro h0
      have := measure_univ (μ := κ)
      rw [hκeq, normalize, Measure.smul_apply, h0, smul_eq_mul, mul_zero] at this
      exact zero_ne_one this
    have hZinv : (Finit Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hZ
    -- `h` is the constant `z = 1/F_init(𝒮)`
    set z : ℝ := ((Finit Set.univ)⁻¹).toReal with hz
    have hhz : ratioDensity lam κ Finit =ᵐ[lam] fun _ => z := by
      have hr := Measure.rnDeriv_smul_left_of_ne_top Finit lam hZinv
      filter_upwards [hr, hfpos] with x hx hf
      simp only [ratioDensity, dens]
      rw [hκeq, normalize, hx]
      simp only [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
      have hf' : (Finit.rnDeriv lam x).toReal ≠ 0 := hf.ne'
      field_simp
      rfl
    -- `π(x)` does not charge the `λ`-null set where `h ≠ z`
    set N := {y | ratioDensity lam κ Finit y ≠ z}
    have hNm : MeasurableSet N := (hhm (measurableSet_singleton z)).compl
    have hN0 : lam N = 0 := measure_eq_zero_iff_ae_notMem.2 (hhz.mono fun x hx hxN => hxN hx)
    have hπN : ∀ᵐ x ∂lam, π x N = 0 := by
      have h1 : (lam.bind π) N = 0 := by
        refine le_antisymm ?_ zero_le
        calc (lam.bind π) N ≤ ((C : ℝ≥0∞) • lam) N := (Measure.le_iff.1 hC) N hNm
          _ = 0 := by rw [Measure.smul_apply, hN0, smul_zero]
      rw [Measure.bind_apply hNm π.aemeasurable] at h1
      exact (lintegral_eq_zero_iff (π.measurable_coe hNm)).1 h1
    filter_upwards [hπN, hhz] with x hx hxz
    have hK : kernelIntegral π (ratioDensity lam κ Finit) x = z := by
      rw [kernelIntegral]
      have : ratioDensity lam κ Finit =ᵐ[π x] fun _ => z :=
        measure_eq_zero_iff_ae_notMem.1 hx |>.mono fun y hy => not_not.mp hy
      rw [integral_congr_ae this, integral_const, probReal_univ, one_smul]
    rw [hK, hxz]

/-- **Statements 5(a) + 5(b)**: if `κ ≠ F_init/F_init(𝒮)` (with an invariant `μ ~ λ`, `π`
`μ`-ergodic, `h ∈ L¹(μ)`), some bounded `g ≥ 0` has a negative right derivative at the zero flow. -/
theorem exists_rayFlow_deriv_neg_of_ne (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [SigmaFinite lam] {C : ℝ≥0} (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam)
    {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain] [IsFiniteMeasure Finit]
    [IsProbabilityMeasure κ] (hν : νtrain ≪ lam) (hinit : Finit ≪ lam) (hκ : κ ≪ lam)
    {c : ℝ} (hc : 0 < c) (hfc : ∀ᵐ x ∂lam, c ≤ dens lam Finit x)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) (μ : Measure S)
    (hinv : μ.bind π = μ) (hμlam : μ ≪ lam) (hlamμ : lam ≪ μ) (herg : IsKernelErgodic π μ)
    (hi : Integrable (ratioDensity lam κ Finit) μ) (hne : κ ≠ normalize Finit) (b : ℝ) :
    ∃ (g : S → ℝ) (hg : Integrable g lam), Measurable g ∧ 0 ≤ g ∧ (∃ G, ∀ x, g x ≤ G) ∧
      ∃ d < 0, HasDerivWithinAt
        (fun ε => klwfmLossReal lam νtrain b (rayFlow π lam g hg ε) Finit κ) d (Ici 0) 0 := by
  have hnot : ¬ ∀ᵐ x ∂lam, kernelIntegral π (ratioDensity lam κ Finit) x
      ≤ ratioDensity lam κ Finit x := fun hle =>
    hne ((kernelIntegral_le_iff_eq_normalize π lam hC hinit hκ hc hfc μ hinv hμlam hlamμ herg
      hi).1 hle)
  have hpos : 0 < lam {x | ratioDensity lam κ Finit x
      < kernelIntegral π (ratioDensity lam κ Finit) x} := by
    rw [ae_iff] at hnot
    simp only [not_le] at hnot
    exact pos_iff_ne_zero.2 hnot
  exact (exists_rayFlow_deriv_neg_iff π lam hC hν hκ hc hfc hL0 b).2 hpos

/-- **THEORY.md statements 5(a)–(b), the conclusion**: if `κ ≠ F_init/F_init(𝒮)` (with an invariant
`μ ~ λ`, `π` `μ`-ergodic, `h ∈ L¹(μ)`, `f_init ≥ c`, `λπ ≤ Cλ`), the zero flow is not a local
minimum along some forward ray: loss values below `L(F_0)` at arbitrarily small `ε > 0`. -/
theorem zeroFlow_not_localMin_of_ne (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [SigmaFinite lam] {C : ℝ≥0} (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam)
    {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain] [IsFiniteMeasure Finit]
    [IsProbabilityMeasure κ] (hν : νtrain ≪ lam) (hinit : Finit ≪ lam) (hκ : κ ≪ lam)
    {c : ℝ} (hc : 0 < c) (hfc : ∀ᵐ x ∂lam, c ≤ dens lam Finit x)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) (μ : Measure S)
    (hinv : μ.bind π = μ) (hμlam : μ ≪ lam) (hlamμ : lam ≪ μ) (herg : IsKernelErgodic π μ)
    (hi : Integrable (ratioDensity lam κ Finit) μ) (hne : κ ≠ normalize Finit) (b : ℝ) :
    ∃ (g : S → ℝ) (hg : Integrable g lam), Measurable g ∧ 0 ≤ g ∧ (∃ G, ∀ x, g x ≤ G) ∧
      ∀ δ > 0, ∃ ε ∈ Ioo 0 δ, klwfmLossReal lam νtrain b (rayFlow π lam g hg ε) Finit κ
        < klwfmLossReal lam νtrain b (rayFlow π lam g hg 0) Finit κ := by
  obtain ⟨g, hg, hgm, hg0, hG, d, hd, hder⟩ :=
    exists_rayFlow_deriv_neg_of_ne π lam hC hν hinit hκ hc hfc hL0 μ hinv hμlam hlamμ herg hi
      hne b
  exact ⟨g, hg, hgm, hg0, hG, not_localMin_of_hasDerivWithinAt_neg hder hd⟩

/-! ## 10. Global minimality at `κ = F_init/F_init(𝒮)` (statements 5(c), 9) -/

/-- **The inequality behind statement 5(c)**: at `κ = F_init/F_init(𝒮)`, every flow with `F_out ≪ λ`
and `F_in ≪ λ` and a finite loss has
`L(F) ≥ L₀ + b ∫ δf_init dν − F_init(𝒮)⁻¹ ∫_Z δf_init dλ` (tangent of `log` and mass
conservation; no Jensen needed). -/
theorem loss_ge_zeroFlow_sub (lam : Measure S) [SigmaFinite lam] (νtrain : Measure S)
    (F : GenerativeFlow S) {Finit : Measure S} [IsFiniteMeasure Finit] (hZ : Finit ≠ 0)
    (hinit : Finit ≪ lam) (hout : F.outflow ≪ lam) (hin : InflowAC lam F)
    (hfin : LossFinite lam νtrain F Finit (normalize Finit))
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) (normalize Finit)) (b : ℝ) :
    -∫ x, Real.log (dens lam Finit x) ∂(normalize Finit)
        + b * ∫ x, deltaFinitDensity lam F.policy F.outflow Finit x ∂νtrain
        - (Finit univ).toReal⁻¹ * ∫ x in {x | dens lam Finit x = 0},
            deltaFinitDensity lam F.policy F.outflow Finit x ∂lam
      ≤ klwfmLossReal lam νtrain b F Finit (normalize Finit) := by
  obtain ⟨hpos, hce, hpen⟩ := hfin
  have hZ' : Finit Set.univ ≠ 0 := fun h => hZ (Measure.measure_univ_eq_zero.1 h)
  have hZpos : 0 < (Finit Set.univ).toReal := ENNReal.toReal_pos hZ' (measure_ne_top _ _)
  have hfm := measurable_dens lam Finit
  have hem := measurable_defectDensity lam F.policy F.outflow Finit
  have hκF : normalize Finit ≪ Finit := Measure.smul_absolutelyContinuous
  -- `f_init > 0` and `f̂_term > 0`, `κ`-a.e.
  have hfκ : ∀ᵐ x ∂(normalize Finit), 0 < dens lam Finit x := by
    have h1 : ∀ᵐ x ∂Finit, 0 < Finit.rnDeriv lam x := Measure.rnDeriv_pos hinit
    have h2 : ∀ᵐ x ∂Finit, Finit.rnDeriv lam x < ∞ :=
      hinit.ae_le (Measure.rnDeriv_lt_top Finit lam)
    filter_upwards [hκF.ae_le h1, hκF.ae_le h2] with x h1 h2
    exact ENNReal.toReal_pos h1.ne' h2.ne
  have heκ : ∀ᵐ x ∂(normalize Finit), 0 < defectDensity lam F.policy F.outflow Finit x :=
    hpos.mono fun x hx => by
      simp only [ftermHatDensity] at hx
      by_contra h
      rw [max_eq_left (not_lt.mp h)] at hx
      exact lt_irrefl _ hx
  -- `f • (e − f)/f = 1_{f ≠ 0} (f_in − f_out)`
  have hZm : MeasurableSet {x | dens lam Finit x = 0} := hfm (measurableSet_singleton 0)
  have hfφ : (fun x => (Finit.rnDeriv lam x).toReal •
      ((defectDensity lam F.policy F.outflow Finit x - dens lam Finit x) / dens lam Finit x))
      = {x | dens lam Finit x = 0}ᶜ.indicator (fun x =>
          dens lam (inflow F.policy F.outflow) x - dens lam F.outflow x) := by
    funext x
    by_cases hx : dens lam Finit x = 0
    · rw [Set.indicator_of_notMem (by simpa using hx)]
      have hx' : (Finit.rnDeriv lam x).toReal = 0 := hx
      rw [hx', zero_smul]
    · rw [Set.indicator_of_mem (show x ∈ {x | dens lam Finit x = 0}ᶜ from hx)]
      have hx' : (Finit.rnDeriv lam x).toReal ≠ 0 := hx
      simp only [smul_eq_mul, defectDensity]
      unfold dens at hx ⊢
      field_simp
      ring
  have hinI : Integrable (dens lam (inflow F.policy F.outflow)) lam :=
    Measure.integrable_toReal_rnDeriv
  have houtI : Integrable (dens lam F.outflow) lam := Measure.integrable_toReal_rnDeriv
  have hdI : Integrable (fun x => dens lam (inflow F.policy F.outflow) x - dens lam F.outflow x)
      lam := hinI.sub houtI
  have hφF : Integrable (fun x =>
      (defectDensity lam F.policy F.outflow Finit x - dens lam Finit x) / dens lam Finit x) Finit :=
    (integrable_rnDeriv_smul_iff hinit).1 (by rw [hfφ]; exact hdI.indicator hZm.compl)
  have hφκ : Integrable (fun x =>
      (defectDensity lam F.policy F.outflow Finit x - dens lam Finit x) / dens lam Finit x)
      (normalize Finit) := hφF.smul_measure (ENNReal.inv_ne_top.2 hZ')
  have hφint : ∫ x, (defectDensity lam F.policy F.outflow Finit x - dens lam Finit x)
        / dens lam Finit x ∂(normalize Finit)
      = (Finit Set.univ).toReal⁻¹ * ∫ x in {x | dens lam Finit x = 0}ᶜ,
          (dens lam (inflow F.policy F.outflow) x - dens lam F.outflow x) ∂lam := by
    rw [normalize, integral_smul_measure, ← integral_rnDeriv_smul hinit, hfφ,
      integral_indicator hZm.compl, ENNReal.toReal_inv, smul_eq_mul]
  -- mass conservation: `∫ (f_in − f_out) dλ = 0`
  have hmass : ∫ x, (dens lam (inflow F.policy F.outflow) x - dens lam F.outflow x) ∂lam = 0 := by
    rw [integral_sub hinI houtI]
    have e1 : ∫ x, dens lam (inflow F.policy F.outflow) x ∂lam
        = (inflow F.policy F.outflow).real Set.univ := Measure.integral_toReal_rnDeriv hin
    have e2 : ∫ x, dens lam F.outflow x ∂lam = F.outflow.real Set.univ :=
      Measure.integral_toReal_rnDeriv hout
    rw [e1, e2, Measure.real, Measure.real, inflow, bind_univ, sub_self]
  have hsplit := integral_add_compl hZm hdI
  -- on `Z`, `f_out − f_in ≤ δf_init`
  have hδI : Integrable (deltaFinitDensity lam F.policy F.outflow Finit) lam := by
    refine Integrable.mono' houtI (measurable_deltaFinitDensity lam F.policy F.outflow
      Finit).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h1 : 0 ≤ dens lam Finit x := ENNReal.toReal_nonneg
    have h2 : 0 ≤ dens lam (inflow F.policy F.outflow) x := ENNReal.toReal_nonneg
    have h3 : 0 ≤ dens lam F.outflow x := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    simp only [deltaFinitDensity, defectDensity]
    exact max_le h3 (by linarith)
  have hZle : ∫ x in {x | dens lam Finit x = 0},
        -(dens lam (inflow F.policy F.outflow) x - dens lam F.outflow x) ∂lam
      ≤ ∫ x in {x | dens lam Finit x = 0}, deltaFinitDensity lam F.policy F.outflow Finit x ∂lam :=
    setIntegral_mono_on hdI.neg.integrableOn hδI.integrableOn hZm fun x hx => by
      have hx' : dens lam Finit x = 0 := hx
      simp only [deltaFinitDensity, defectDensity, hx', zero_add]
      exact le_max_right _ _
  rw [integral_neg] at hZle
  -- the tangent of the logarithm, `κ`-a.e.
  have htan : ∫ x, Real.log (ftermHatDensity lam F.policy F.outflow Finit x) ∂(normalize Finit)
      ≤ ∫ x, Real.log (dens lam Finit x) ∂(normalize Finit)
        + ∫ x, (defectDensity lam F.policy F.outflow Finit x - dens lam Finit x)
            / dens lam Finit x ∂(normalize Finit) := by
    rw [← integral_add hL0 hφκ]
    refine integral_mono_ae hce (hL0.add hφκ) ?_
    filter_upwards [hfκ, heκ] with x h1 h2
    simp only [ftermHatDensity]
    rw [max_eq_right h2.le]
    have h3 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    rw [Real.log_div h2.ne' h1.ne'] at h3
    have h4 : defectDensity lam F.policy F.outflow Finit x / dens lam Finit x - 1
        = (defectDensity lam F.policy F.outflow Finit x - dens lam Finit x)
          / dens lam Finit x := by
      field_simp
    linarith
  have hZinv : 0 ≤ (Finit Set.univ).toReal⁻¹ := inv_nonneg.2 hZpos.le
  have hbound := mul_le_mul_of_nonneg_left hZle hZinv
  rw [klwfmLossReal]
  nlinarith [hφint, hsplit, hmass, hbound, htan]

/-- `f_init > 0`, `F_init/F_init(𝒮)`-a.e. -/
theorem ae_dens_pos_normalize (lam : Measure S) [SigmaFinite lam] {Finit : Measure S}
    [IsFiniteMeasure Finit] (hinit : Finit ≪ lam) :
    ∀ᵐ x ∂(normalize Finit), 0 < dens lam Finit x := by
  have hκF : normalize Finit ≪ Finit := Measure.smul_absolutelyContinuous
  have h1 : ∀ᵐ x ∂Finit, 0 < Finit.rnDeriv lam x := Measure.rnDeriv_pos hinit
  have h2 : ∀ᵐ x ∂Finit, Finit.rnDeriv lam x < ∞ := hinit.ae_le (Measure.rnDeriv_lt_top Finit lam)
  filter_upwards [hκF.ae_le h1, hκF.ae_le h2] with x h1 h2
  exact ENNReal.toReal_pos h1.ne' h2.ne

/-- `δf_init ≤ f_out`, so `δf_init ∈ L¹(λ)` for every flow (no `≪` needed). -/
theorem integrable_deltaFinitDensity (lam : Measure S) (F : GenerativeFlow S)
    (Finit : Measure S) : Integrable (deltaFinitDensity lam F.policy F.outflow Finit) lam := by
  refine Integrable.mono' (Measure.integrable_toReal_rnDeriv (μ := F.outflow) (ν := lam))
    (measurable_deltaFinitDensity lam F.policy F.outflow Finit).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h1 : 0 ≤ dens lam Finit x := ENNReal.toReal_nonneg
  have h2 : 0 ≤ dens lam (inflow F.policy F.outflow) x := ENNReal.toReal_nonneg
  have h3 : 0 ≤ dens lam F.outflow x := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  simp only [deltaFinitDensity, defectDensity]
  exact max_le h3 (by unfold dens at h1 h2 ⊢; linarith)

/-- **THEORY.md statement 5(c)**: at `κ = F_init/F_init(𝒮)`, `λ ≤ Nν` and `b ≥ N/F_init(𝒮)`, the zero
flow is a global minimizer of the `EReal` Eq. (15) loss over every flow (any policy) with
`F_out, F_in ≪ λ`. -/
theorem zeroFlow_le_loss_of_normalize (lam : Measure S) [SigmaFinite lam] (νtrain : Measure S)
    (F F₀ : GenerativeFlow S) (hF₀ : F₀.outflow = 0) {Finit : Measure S} [IsFiniteMeasure Finit]
    (hZ : Finit ≠ 0) (hinit : Finit ≪ lam) (hout : F.outflow ≪ lam) (hin : InflowAC lam F)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) (normalize Finit)) {N : ℝ≥0}
    (hN : lam ≤ (N : ℝ≥0∞) • νtrain) {b : ℝ} (hb : (N : ℝ) / (Finit univ).toReal ≤ b) :
    klwfmLoss lam νtrain b F₀ Finit (normalize Finit)
      ≤ klwfmLoss lam νtrain b F Finit (normalize Finit) := by
  have hfκ := ae_dens_pos_normalize lam hinit
  rw [zeroFlow_klwfmLoss lam νtrain F₀ hF₀ Finit (normalize Finit) b hfκ hL0]
  by_cases hfin : LossFinite lam νtrain F Finit (normalize Finit)
  swap
  · rw [klwfmLoss, if_neg hfin]; exact le_top
  rw [klwfmLoss_of_finite hfin, EReal.coe_le_coe_iff]
  have h := loss_ge_zeroFlow_sub lam νtrain F hZ hinit hout hin hfin hL0 b
  have hZ' : Finit Set.univ ≠ 0 := fun h => hZ (Measure.measure_univ_eq_zero.1 h)
  have hZpos : 0 < (Finit Set.univ).toReal := ENNReal.toReal_pos hZ' (measure_ne_top _ _)
  have hδ0 : ∀ x, 0 ≤ deltaFinitDensity lam F.policy F.outflow Finit x := fun x => le_max_left _ _
  have h1 : ∫ x in {x | dens lam Finit x = 0}, deltaFinitDensity lam F.policy F.outflow Finit x ∂lam
      ≤ ∫ x, deltaFinitDensity lam F.policy F.outflow Finit x ∂lam :=
    setIntegral_le_integral (integrable_deltaFinitDensity lam F Finit) (ae_of_all _ hδ0)
  have h2 : ∫ x, deltaFinitDensity lam F.policy F.outflow Finit x ∂lam
      ≤ N * ∫ x, deltaFinitDensity lam F.policy F.outflow Finit x ∂νtrain :=
    integral_le_mul_of_le_smul hN hδ0 hfin.pen
  have hP0 : 0 ≤ ∫ x, deltaFinitDensity lam F.policy F.outflow Finit x ∂νtrain :=
    integral_nonneg hδ0
  have hZinv : 0 ≤ (Finit Set.univ).toReal⁻¹ := inv_nonneg.2 hZpos.le
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hZinv
  have h4 : (Finit Set.univ).toReal⁻¹ * (N * ∫ x, deltaFinitDensity lam F.policy F.outflow
      Finit x ∂νtrain) = (N : ℝ) / (Finit Set.univ).toReal
        * ∫ x, deltaFinitDensity lam F.policy F.outflow Finit x ∂νtrain := by ring
  have h5 := mul_le_mul_of_nonneg_right hb hP0
  linarith

/-- **Statement 5(c) without its threshold**: if moreover `f_init > 0` `λ`-a.e. (THEORY's setting
`f_init ≥ c`), the zero flow is a global minimizer for every `b ≥ 0`, with no condition on `ν`. -/
theorem zeroFlow_le_loss_of_normalize_of_pos (lam : Measure S) [SigmaFinite lam]
    (νtrain : Measure S) (F F₀ : GenerativeFlow S) (hF₀ : F₀.outflow = 0) {Finit : Measure S}
    [IsFiniteMeasure Finit] (hZ : Finit ≠ 0) (hinit : Finit ≪ lam) (hout : F.outflow ≪ lam)
    (hin : InflowAC lam F)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) (normalize Finit))
    (hpos : ∀ᵐ x ∂lam, 0 < dens lam Finit x) {b : ℝ} (hb : 0 ≤ b) :
    klwfmLoss lam νtrain b F₀ Finit (normalize Finit)
      ≤ klwfmLoss lam νtrain b F Finit (normalize Finit) := by
  have hfκ := ae_dens_pos_normalize lam hinit
  rw [zeroFlow_klwfmLoss lam νtrain F₀ hF₀ Finit (normalize Finit) b hfκ hL0]
  by_cases hfin : LossFinite lam νtrain F Finit (normalize Finit)
  swap
  · rw [klwfmLoss, if_neg hfin]; exact le_top
  rw [klwfmLoss_of_finite hfin, EReal.coe_le_coe_iff]
  have h := loss_ge_zeroFlow_sub lam νtrain F hZ hinit hout hin hfin hL0 b
  have hZ0 : lam {x | dens lam Finit x = 0} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hpos.mono fun x hx h0 => by
      simp only [Set.mem_setOf_eq] at h0; linarith)
  rw [setIntegral_measure_zero _ hZ0, mul_zero, sub_zero] at h
  have hP0 : 0 ≤ ∫ x, deltaFinitDensity lam F.policy F.outflow Finit x ∂νtrain :=
    integral_nonneg fun x => le_max_left _ _
  nlinarith [mul_nonneg hb hP0]

/-! ## 11. Where `f_init` vanishes (statement 9) -/

/-- **THEORY.md statement 9 (forward)**: a direction `g` vanishing on `Z` escapes the penalty:
`∫_Z (Tg − g)⁻ dν = 0` (`Dg = Tg ≥ 0` on `Z`). -/
theorem rayFlow_penaltyZ_eq_zero (π : Kernel S S) (lam : Measure S) {g : S → ℝ} (hg0 : 0 ≤ g)
    {νtrain Finit : Measure S} (hν : νtrain ≪ lam)
    (hgZ : ∀ᵐ x ∂lam, dens lam Finit x = 0 → g x = 0) :
    ∫ x in {x | dens lam Finit x = 0}, max 0 (-(transfer π lam 1 g x - g x)) ∂νtrain = 0 := by
  have hZm : MeasurableSet {x | dens lam Finit x = 0} :=
    (measurable_dens lam Finit) (measurableSet_singleton 0)
  refine integral_eq_zero_of_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' hZm]
  filter_upwards [hν.ae_le hgZ, hν.ae_le (transfer_nonneg_ae π lam hg0)] with x h1 h2 hx
  rw [h1 hx, sub_zero, Pi.zero_apply]
  exact max_eq_left (neg_nonpos.2 h2)

/-- Near the zero flow every flow of the ray has a finite loss. -/
theorem IsRay.lossFinite_small {lam : Measure S} [SigmaFinite lam] {F : ℝ → GenerativeFlow S}
    {u v : S → ℝ} (hF : IsRay lam F u v) (hum : Measurable u) (hvm : Measurable v)
    {νtrain Finit κ : Measure S} [IsFiniteMeasure νtrain] [IsProbabilityMeasure κ]
    (hν : νtrain ≪ lam) (hκ : κ ≪ lam) {c M : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x)
    (hκZ : ∀ᵐ x ∂κ, 0 < dens lam Finit x) (hM : ∀ᵐ x ∂lam, |v x - u x| ≤ M)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) κ) :
    ∃ ε₀ > 0, ∀ ε ∈ Icc 0 ε₀, LossFinite lam νtrain (F ε) Finit κ := by
  have hfm : Measurable (dens lam Finit) := measurable_dens lam Finit
  have hDm : Measurable fun x => v x - u x := hvm.sub hum
  have hK : 0 < |M| + 1 := by positivity
  have hDK : ∀ᵐ x ∂lam, |v x - u x| ≤ |M| + 1 := hM.mono fun x hx => by linarith [le_abs_self M]
  have hε₀ : 0 < c / (2 * (|M| + 1)) := by positivity
  have hsmall : ∀ ε ∈ Icc (0 : ℝ) (c / (2 * (|M| + 1))), ε * (|M| + 1) ≤ c / 2 := fun ε hε => by
    have h := hε.2
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hκc : ∀ᵐ x ∂κ, c ≤ dens lam Finit x := by
    filter_upwards [hκ.ae_le hfc, hκZ] with x h1 h2
    rcases h1 with h | h
    · rw [h] at h2; exact absurd h2 (lt_irrefl 0)
    · exact h
  have hκK : ∀ᵐ x ∂κ, |v x - u x| ≤ |M| + 1 := hκ.ae_le hDK
  refine ⟨c / (2 * (|M| + 1)), hε₀, fun ε hε => ?_⟩
  obtain ⟨-, hI, hpos, -⟩ := ce_small (D := fun x => v x - u x) hfm hDm hc hκc hκK hε.1
    (hsmall ε hε) hL0
  have hd := hF.defect_ae Finit hε.1
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hpos, hκ.ae_le hd] with x h1 h2
    simp only [ftermHatDensity, h2]
    exact lt_max_of_lt_right h1
  · refine hI.congr (hκ.ae_le (hd.mono fun x hx => ?_))
    simp only [ftermHatDensity, hx]
  · refine Integrable.of_bound (measurable_deltaFinitDensity lam (F ε).policy (F ε).outflow
      Finit).aestronglyMeasurable (ε * (|M| + 1)) ?_
    filter_upwards [hν.ae_le hd, hν.ae_le hDK] with x h1 h2
    have hf0 : 0 ≤ dens lam Finit x := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    simp only [deltaFinitDensity, h1]
    have h3 := neg_abs_le (v x - u x)
    refine max_le (mul_nonneg hε.1 hK.le) ?_
    nlinarith [mul_le_mul_of_nonneg_left h2 hε.1, mul_le_mul_of_nonneg_left h3 hε.1]

/-- `InflowAC` along a forward ray when `λπ ≤ C λ`. -/
theorem inflowAC_rayFlow (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S) {C : ℝ≥0}
    (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam) {g : S → ℝ} (hg : Integrable g lam) (ε : ℝ) :
    InflowAC lam (rayFlow π lam g hg ε) :=
  (Markov.bind_absolutelyContinuous_bind π (withDensity_absolutelyContinuous lam _)).trans
    ((Measure.absolutelyContinuous_of_le hC).trans Measure.smul_absolutelyContinuous)

/-- **THEORY.md statement 9, `b*_all ≤ ‖dλ/dν‖_∞/F_init(𝒮)`**: at `κ = F_init/F_init(𝒮)`, `λ ≤ Nν` and
`b ≥ N/F_init(𝒮)`, every forward direction has a non-negative right derivative. -/
theorem rayFlow_deriv_nonneg_of_normalize (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [SigmaFinite lam] {C : ℝ≥0} (hC : lam.bind π ≤ (C : ℝ≥0∞) • lam) {g : S → ℝ}
    (hg : Integrable g lam) (hgm : Measurable g) (hg0 : 0 ≤ g) {G : ℝ} (hgG : ∀ x, g x ≤ G)
    {νtrain Finit : Measure S} [IsFiniteMeasure νtrain] [IsFiniteMeasure Finit] (hZ : Finit ≠ 0)
    (hν : νtrain ≪ lam) (hinit : Finit ≪ lam) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ x ∂lam, dens lam Finit x = 0 ∨ c ≤ dens lam Finit x)
    (hL0 : Integrable (fun x => Real.log (dens lam Finit x)) (normalize Finit)) {N : ℝ≥0}
    (hN : lam ≤ (N : ℝ≥0∞) • νtrain) {b : ℝ} (hb : (N : ℝ) / (Finit univ).toReal ≤ b) :
    0 ≤ b * ∫ x in {x | dens lam Finit x = 0}, max 0 (-(transfer π lam 1 g x - g x)) ∂νtrain
        - ∫ x, g x * (kernelIntegral π (ratioDensity lam (normalize Finit) Finit) x
            - ratioDensity lam (normalize Finit) Finit x) ∂lam := by
  by_contra hneg
  haveI : IsProbabilityMeasure (normalize Finit) := ⟨normalize_univ Finit hZ⟩
  have hκ : normalize Finit ≪ lam := Measure.smul_absolutelyContinuous.trans hinit
  have hκZ := ae_dens_pos_normalize lam hinit
  have hder := hasDerivWithinAt_rayFlow_loss π lam hC hg hgm hg0 hgG hν hκ hc hfc hκZ hL0 b
  have hray := isRay_rayFlow π lam hg hgm hg0
  have hT0 := transfer_nonneg_ae π lam hg0
  have hTG := transfer_le_of_bind_le π lam hC hg0 hgG
  have hM : ∀ᵐ x ∂lam, |transfer π lam 1 g x - g x| ≤ C * G + G := by
    filter_upwards [hT0, hTG] with x h1 h2
    have hG : 0 ≤ G := (hg0 x).trans (hgG x)
    have h3 : 0 ≤ g x := hg0 x
    have h4 := hgG x
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg C.coe_nonneg hG]
  obtain ⟨ε₀, hε₀, hfinε⟩ := hray.lossFinite_small hgm (measurable_transfer π lam 1 g) hν hκ hc
    hfc hκZ hM hL0
  obtain ⟨ε, hε, hlt⟩ := not_localMin_of_hasDerivWithinAt_neg hder (not_le.mp hneg) ε₀ hε₀
  have hmin := zeroFlow_le_loss_of_normalize lam νtrain (rayFlow π lam g hg ε)
    (rayFlow π lam g hg 0) (rayFlow_zero_outflow π lam g hg) hZ hinit
    (withDensity_absolutelyContinuous _ _) (inflowAC_rayFlow π lam hC hg ε) hL0 hN hb
  rw [klwfmLoss_of_finite (hfinε ε ⟨hε.1.le, hε.2.le⟩),
    klwfmLoss_of_finite (hfinε 0 ⟨le_rfl, hε₀.le⟩)] at hmin
  exact absurd (EReal.coe_le_coe_iff.1 hmin) (not_le.mpr hlt)

/-! ## 12. Algorithm 1's factors at the zero flow (statement 7(a)) and the forms (statement 8) -/

/-- `(1 + a/b)⁻¹ = b/(a + b)` for `b > 0`. -/
theorem inv_one_add_div_eq {a b : ℝ} (hb : 0 < b) : (1 + a / b)⁻¹ = b / (a + b) := by
  rw [one_add_div hb.ne', inv_div, add_comm]


/-- **THEORY.md statement 7(a)** along `εₙ ↓ 0`, `λ`-a.e. where `f_init > 0`: the forward continuation
`(1 + f̂_term/f_out)⁻¹ → 0` (where `u > 0`), the reversed backward factor
`(1 + (f_init + δf_init)/f_in)⁻¹ → 0` (where `v > 0`), and the factor of `main.tex:400`,
`(1 + δf_init/f_in)⁻¹`, is eventually `1`. -/
theorem IsRay.algFactors_tendsto {lam : Measure S} {F : ℝ → GenerativeFlow S} {u v : S → ℝ}
    (hF : IsRay lam F u v) (Finit : Measure S) {εs : ℕ → ℝ} (hpos : ∀ n, 0 < εs n)
    (hlim : Tendsto εs atTop (𝓝 0)) :
    ∀ᵐ x ∂lam, 0 < dens lam Finit x →
      (0 < u x → Tendsto (fun n => algForwardFactor lam (F (εs n)) Finit x) atTop (𝓝 0)) ∧
      (0 < v x →
        Tendsto (fun n => algBackwardFactorReversed lam (F (εs n)) Finit x) atTop (𝓝 0)) ∧
      Tendsto (fun n => algBackwardFactor lam (F (εs n)) Finit x) atTop (𝓝 1) := by
  have hout : ∀ᵐ x ∂lam, ∀ n, dens lam (F (εs n)).outflow x = εs n * u x :=
    ae_all_iff.2 fun n => hF.outflow_dens _ (hpos n).le
  have hin : ∀ᵐ x ∂lam, ∀ n,
      dens lam (inflow (F (εs n)).policy (F (εs n)).outflow) x = εs n * v x :=
    ae_all_iff.2 fun n => hF.inflow_dens _ (hpos n).le
  filter_upwards [hout, hin] with x h1 h2 hf
  have hdef : ∀ n, defectDensity lam (F (εs n)).policy (F (εs n)).outflow Finit x
      = dens lam Finit x + εs n * (v x - u x) := fun n => by
    simp only [defectDensity, h1 n, h2 n]; ring
  have hmax0 : max 0 (dens lam Finit x) = dens lam Finit x := max_eq_right hf.le
  refine ⟨fun hu => ?_, fun hv => ?_, ?_⟩
  · -- the forward continuation `f_out/(f̂_term + f_out)`
    have e : ∀ n, algForwardFactor lam (F (εs n)) Finit x
        = εs n * u x / (max 0 (dens lam Finit x + εs n * (v x - u x)) + εs n * u x) := by
      intro n
      have hpo : 0 < εs n * u x := mul_pos (hpos n) hu
      have hm := le_max_left 0 (dens lam Finit x + εs n * (v x - u x))
      have hne : max 0 (dens lam Finit x + εs n * (v x - u x)) + εs n * u x ≠ 0 :=
        (add_pos_of_nonneg_of_pos hm hpo).ne'
      simp only [algForwardFactor, ftermHatDensity, hdef n, h1 n]
      exact inv_one_add_div_eq hpo
    have hcont : ContinuousAt
        (fun ε : ℝ => ε * u x / (max 0 (dens lam Finit x + ε * (v x - u x)) + ε * u x)) 0 := by
      refine ((continuous_id.mul continuous_const).continuousAt).div
        ((continuous_const.max (continuous_const.add (continuous_id.mul continuous_const))).add
          (continuous_id.mul continuous_const)).continuousAt ?_
      simp only [zero_mul, add_zero, hmax0]
      exact hf.ne'
    have hlimit := hcont.tendsto.comp hlim
    rw [show (0 : ℝ) * u x / (max 0 (dens lam Finit x + 0 * (v x - u x)) + 0 * u x) = 0 by simp]
      at hlimit
    exact hlimit.congr fun n => (e n).symm
  · -- the reversed backward factor `f_in/(f_init + δf_init + f_in)`
    have e : ∀ n, algBackwardFactorReversed lam (F (εs n)) Finit x
        = εs n * v x / (dens lam Finit x + max 0 (-(dens lam Finit x + εs n * (v x - u x)))
          + εs n * v x) := by
      intro n
      have hpo : 0 < εs n * v x := mul_pos (hpos n) hv
      have hm := le_max_left 0 (-(dens lam Finit x + εs n * (v x - u x)))
      have hne : dens lam Finit x + max 0 (-(dens lam Finit x + εs n * (v x - u x)))
          + εs n * v x ≠ 0 := by
        have : 0 < dens lam Finit x + max 0 (-(dens lam Finit x + εs n * (v x - u x)))
            + εs n * v x := by linarith
        exact this.ne'
      simp only [algBackwardFactorReversed, deltaFinitDensity, hdef n, h2 n]
      exact inv_one_add_div_eq hpo
    have hcont : ContinuousAt (fun ε : ℝ => ε * v x / (dens lam Finit x
        + max 0 (-(dens lam Finit x + ε * (v x - u x))) + ε * v x)) 0 := by
      refine ((continuous_id.mul continuous_const).continuousAt).div
        ((continuous_const.add (continuous_const.max (continuous_const.add
          (continuous_id.mul continuous_const)).neg)).add
          (continuous_id.mul continuous_const)).continuousAt ?_
      simp only [zero_mul, add_zero]
      rw [max_eq_left (neg_nonpos.2 hf.le), add_zero]
      exact hf.ne'
    have hlimit := hcont.tendsto.comp hlim
    rw [show (0 : ℝ) * v x / (dens lam Finit x
        + max 0 (-(dens lam Finit x + 0 * (v x - u x))) + 0 * v x) = 0 by simp] at hlimit
    exact hlimit.congr fun n => (e n).symm
  · -- the factor of `main.tex:400`: `δf_init = 0` near the zero flow, so it is `1`
    have hev : ∀ᶠ n in atTop, εs n * |v x - u x| < dens lam Finit x :=
      (hlim.mul_const |v x - u x|).eventually (gt_mem_nhds (by rw [zero_mul]; exact hf))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have h3 := neg_abs_le (v x - u x)
    have hle : -(dens lam Finit x + εs n * (v x - u x)) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (hpos n).le]
    simp only [algBackwardFactor, deltaFinitDensity, hdef n]
    rw [max_eq_left hle, zero_div, add_zero, inv_one]

/-- **THEORY.md statement 8**: `alg1(b) + rR = b (eq15(1/b) + (r/b) R)` on every flow, `b ≠ 0`. -/
theorem klwfmLossAlg1Real_eq_mul (lam νtrain : Measure S) {b : ℝ} (hb : b ≠ 0)
    (F : GenerativeFlow S) (Finit κ : Measure S) (r : ℝ) :
    klwfmLossAlg1Real lam νtrain b F Finit κ + r * outflowReg lam νtrain F
      = b * (klwfmLossReal lam νtrain b⁻¹ F Finit κ + (r / b) * outflowReg lam νtrain F) := by
  simp only [klwfmLossAlg1Real, klwfmLossReal]
  field_simp

/-! ## 13. Mass, scale and `b` (statement 14) -/

/-- The flow with the same policy and its star outflow multiplied by `M`. -/
noncomputable def GenerativeFlow.smulOutflow (F : GenerativeFlow S) (M : ℝ≥0) :
    GenerativeFlow S where
  policy := F.policy
  outflow := M • F.outflow
  isMarkovKernel_policy := F.isMarkovKernel_policy
  isFiniteMeasure_outflow := inferInstance

/-- `d(Mμ)/dλ = M dμ/dλ`, `λ`-a.e. -/
theorem dens_smul_ae (lam : Measure S) [SigmaFinite lam] (μ : Measure S) [IsFiniteMeasure μ]
    (M : ℝ≥0) : dens lam (M • μ) =ᵐ[lam] fun x => (M : ℝ) * dens lam μ x := by
  filter_upwards [Measure.rnDeriv_smul_left' μ lam M] with x hx
  rw [dens, hx, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal]
  rfl

/-- Scaling the outflow by `M` scales the inflow by `M`. -/
theorem inflow_smulOutflow (F : GenerativeFlow S) (M : ℝ≥0) :
    inflow (F.smulOutflow M).policy (F.smulOutflow M).outflow = M • inflow F.policy F.outflow :=
  Measure.bind_smul _ _ _


/-- **Statement 14, densities**: `(M F_init, M F_out)` has `M` times the defect, `λ`-a.e. -/
theorem defectDensity_smulOutflow (lam : Measure S) [SigmaFinite lam] (F : GenerativeFlow S)
    (Finit : Measure S) [IsFiniteMeasure Finit] (M : ℝ≥0) :
    defectDensity lam (F.smulOutflow M).policy (F.smulOutflow M).outflow (M • Finit)
      =ᵐ[lam] fun x => (M : ℝ) * defectDensity lam F.policy F.outflow Finit x := by
  filter_upwards [dens_smul_ae lam Finit M, dens_smul_ae lam F.outflow M,
    dens_smul_ae lam (inflow F.policy F.outflow) M] with x h1 h2 h3
  simp only [defectDensity, inflow_smulOutflow]
  change dens lam (M • Finit) x + dens lam (M • inflow F.policy F.outflow) x
    - dens lam (M • F.outflow) x = _
  rw [h1, h2, h3]
  ring

/-- **THEORY.md statement 14**: mass `M` at `(M F, b, r)` is mass `1` at `(F, Mb, M²r)` for Eq. (15),
`(F, M²b, M²r)` for the squared form, and `M` times `(F, b/M, Mr)` for Algorithm 1's form, up to the
constant `−log M` (resp. `−b log M`); `κ` a probability, the loss finite at the mass-1 point. -/
theorem loss_smulOutflow (lam : Measure S) [SigmaFinite lam] {νtrain κ : Measure S}
    [IsProbabilityMeasure κ] (hν : νtrain ≪ lam) (hκ : κ ≪ lam)
    (F : GenerativeFlow S) (Finit : Measure S) [IsFiniteMeasure Finit] {M : ℝ≥0} (hM : M ≠ 0)
    (hfin : LossFinite lam νtrain F Finit κ) (b r : ℝ) :
    LossFinite lam νtrain (F.smulOutflow M) (M • Finit) κ ∧
    klwfmLossReal lam νtrain b (F.smulOutflow M) (M • Finit) κ
        + r * outflowReg lam νtrain (F.smulOutflow M)
      = klwfmLossReal lam νtrain (M * b) F Finit κ + (M ^ 2 * r) * outflowReg lam νtrain F
        - Real.log M ∧
    klwfmLossSqReal lam νtrain b (F.smulOutflow M) (M • Finit) κ
        + r * outflowReg lam νtrain (F.smulOutflow M)
      = klwfmLossSqReal lam νtrain (M ^ 2 * b) F Finit κ + (M ^ 2 * r) * outflowReg lam νtrain F
        - Real.log M ∧
    klwfmLossAlg1Real lam νtrain b (F.smulOutflow M) (M • Finit) κ
        + r * outflowReg lam νtrain (F.smulOutflow M)
      = M * (klwfmLossAlg1Real lam νtrain (b / M) F Finit κ + (M * r) * outflowReg lam νtrain F)
        - b * Real.log M := by
  have hM0 : (0 : ℝ) ≤ M := M.coe_nonneg
  have hMpos : (0 : ℝ) < M := lt_of_le_of_ne hM0 (by exact_mod_cast hM.symm)
  have hd := defectDensity_smulOutflow lam F Finit M
  have hδ : deltaFinitDensity lam (F.smulOutflow M).policy (F.smulOutflow M).outflow (M • Finit)
      =ᵐ[lam] fun x => (M : ℝ) * deltaFinitDensity lam F.policy F.outflow Finit x :=
    hd.mono fun x hx => by
      simp only [deltaFinitDensity, hx]
      rw [← mul_neg, mul_max_of_nonneg _ _ hM0, mul_zero]
  have hf : ftermHatDensity lam (F.smulOutflow M).policy (F.smulOutflow M).outflow (M • Finit)
      =ᵐ[lam] fun x => (M : ℝ) * ftermHatDensity lam F.policy F.outflow Finit x :=
    hd.mono fun x hx => by
      simp only [ftermHatDensity, hx]
      rw [mul_max_of_nonneg _ _ hM0, mul_zero]
  have hR : (fun x => dens lam (F.smulOutflow M).outflow x ^ 2)
      =ᵐ[νtrain] fun x => (M : ℝ) ^ 2 * dens lam F.outflow x ^ 2 :=
    hν.ae_le ((dens_smul_ae lam F.outflow M).mono fun x hx => by
      change dens lam (M • F.outflow) x ^ 2 = _
      rw [hx]; ring)
  obtain ⟨hpos, hce, hpen⟩ := hfin
  have hδν : deltaFinitDensity lam (F.smulOutflow M).policy (F.smulOutflow M).outflow (M • Finit)
      =ᵐ[νtrain] fun x => (M : ℝ) * deltaFinitDensity lam F.policy F.outflow Finit x :=
    hν.ae_le hδ
  have hfκ : ftermHatDensity lam (F.smulOutflow M).policy (F.smulOutflow M).outflow (M • Finit)
      =ᵐ[κ] fun x => (M : ℝ) * ftermHatDensity lam F.policy F.outflow Finit x := hκ.ae_le hf
  have hlog : (fun x => Real.log (ftermHatDensity lam (F.smulOutflow M).policy
      (F.smulOutflow M).outflow (M • Finit) x))
      =ᵐ[κ] fun x => Real.log M + Real.log (ftermHatDensity lam F.policy F.outflow Finit x) := by
    filter_upwards [hfκ, hpos] with x h1 h2
    simp only [h1]
    exact Real.log_mul hMpos.ne' h2.ne'
  have hfin' : LossFinite lam νtrain (F.smulOutflow M) (M • Finit) κ := by
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hfκ, hpos] with x h1 h2
      rw [h1]; exact mul_pos hMpos h2
    · exact ((integrable_const (Real.log M)).add hce).congr hlog.symm
    · exact (hpen.const_mul (M : ℝ)).congr hδν.symm
  have i1 : ∫ x, deltaFinitDensity lam (F.smulOutflow M).policy (F.smulOutflow M).outflow
      (M • Finit) x ∂νtrain = M * ∫ x, deltaFinitDensity lam F.policy F.outflow Finit x ∂νtrain := by
    rw [integral_congr_ae hδν, integral_const_mul]
  have i2 : ∫ x, deltaFinitDensity lam (F.smulOutflow M).policy (F.smulOutflow M).outflow
      (M • Finit) x ^ 2 ∂νtrain
      = M ^ 2 * ∫ x, deltaFinitDensity lam F.policy F.outflow Finit x ^ 2 ∂νtrain := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hδν.mono fun x hx => by simp only [hx]; ring)
  have i3 : ∫ x, Real.log (ftermHatDensity lam (F.smulOutflow M).policy (F.smulOutflow M).outflow
      (M • Finit) x) ∂κ
      = Real.log M + ∫ x, Real.log (ftermHatDensity lam F.policy F.outflow Finit x) ∂κ := by
    rw [integral_congr_ae hlog, integral_add (integrable_const _) hce, integral_const,
      probReal_univ, one_smul]
  have i4 : outflowReg lam νtrain (F.smulOutflow M) = M ^ 2 * outflowReg lam νtrain F := by
    rw [outflowReg, integral_congr_ae hR, integral_const_mul, outflowReg]
  refine ⟨hfin', ?_, ?_, ?_⟩
  · rw [klwfmLossReal, klwfmLossReal, i1, i3, i4]; ring
  · rw [klwfmLossSqReal, klwfmLossSqReal, i2, i3, i4]; ring
  · rw [klwfmLossAlg1Real, klwfmLossAlg1Real, i1, i3, i4]
    field_simp
    ring

/-- `max 0 (ab) = a max 0 b` for `a ≥ 0`. -/
theorem max_zero_mul_eq {a b : ℝ} (ha : 0 ≤ a) : max 0 (a * b) = a * max 0 b := by
  rw [mul_max_of_nonneg _ _ ha, mul_zero]


/-- **Statement 14, the path weights**: the three factors are homogeneous of degree `0` in
`(F_init, F_out)`, `λ`-a.e. -/
theorem algFactors_smulOutflow (lam : Measure S) [SigmaFinite lam] (F : GenerativeFlow S)
    (Finit : Measure S) [IsFiniteMeasure Finit] {M : ℝ≥0} (hM : M ≠ 0) :
    (algForwardFactor lam (F.smulOutflow M) (M • Finit) =ᵐ[lam] algForwardFactor lam F Finit) ∧
    (algBackwardFactor lam (F.smulOutflow M) (M • Finit) =ᵐ[lam] algBackwardFactor lam F Finit) ∧
    (algBackwardFactorReversed lam (F.smulOutflow M) (M • Finit)
      =ᵐ[lam] algBackwardFactorReversed lam F Finit) := by
  have hM0' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := M.coe_nonneg
  have hd := defectDensity_smulOutflow lam F Finit M
  have h1 := dens_smul_ae lam Finit M
  have h2 := dens_smul_ae lam F.outflow M
  have h3 := dens_smul_ae lam (inflow F.policy F.outflow) M
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hd, h2] with x hx hx2
    simp only [algForwardFactor, ftermHatDensity, hx]
    change (1 + max 0 ((M : ℝ) * _) / dens lam (M • F.outflow) x)⁻¹ = _
    rw [hx2, max_zero_mul_eq hM0, mul_div_mul_left _ _ hM0']
  · filter_upwards [hd, h3] with x hx hx3
    simp only [algBackwardFactor, deltaFinitDensity, hx, inflow_smulOutflow]
    rw [hx3, ← mul_neg, max_zero_mul_eq hM0, mul_div_mul_left _ _ hM0']
  · filter_upwards [hd, h1, h3] with x hx hx1 hx3
    simp only [algBackwardFactorReversed, deltaFinitDensity, hx, inflow_smulOutflow]
    rw [hx1, hx3, ← mul_neg, max_zero_mul_eq hM0, ← mul_add, mul_div_mul_left _ _ hM0']

/-! ## 14. Witnesses on `Bool` (statement 5(d)'s planned witnesses) -/

namespace Landscape

/-- The uniform probability on `Bool` has density `1/2` against the counting measure. -/
theorem dens_unif (b : Bool) : dens Measure.count Null.unif b = 1 / 2 := by
  rw [dens_count_bool, Null.unif_apply]

/-- The swap leaves the counting measure on `Bool` invariant. -/
theorem count_bind_swap : (Measure.count : Measure Bool).bind Swap.flow.policy = Measure.count := by
  change (Measure.count : Measure Bool).bind (fun b => Measure.dirac (!b)) = Measure.count
  rw [Measure.bind_dirac_eq_map _ (measurable_of_countable _), Measure.ext_iff_singleton]
  intro b
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]
  have : (fun x : Bool => !x) ⁻¹' {b} = {!b} := by
    ext x; cases x <;> cases b <;> simp
  rw [this, Measure.count_singleton, Measure.count_singleton]

/-- The counting measure on `Bool` is `≪` the uniform probability. -/
theorem count_ac_coinLam : (Measure.count : Measure Bool) ≪ Coin.lam := by
  intro s hs
  have : s = ∅ := by
    by_contra hne
    obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.2 hne
    have h1 := measure_mono (μ := Coin.lam) (Set.singleton_subset_iff.2 hb)
    rw [hs, Coin.lam_singleton] at h1
    exact absurd h1 (by norm_num)
  rw [this, measure_empty]

/-- The swap is ergodic for the counting measure on `Bool`. -/
theorem isKernelErgodic_swap_count : IsKernelErgodic Swap.flow.policy Measure.count :=
  (isKernelErgodic_congr (Swap.ac_count Coin.lam) count_ac_coinLam).1 Swap.isKernelErgodic_policy

/-- `δ_true ≠` the normalized uniform source. -/
theorem dirac_true_ne_normalize_unif : Measure.dirac true ≠ normalize Null.unif := by
  intro h
  rw [normalize, measure_univ, inv_one, one_smul] at h
  have h1 := congrArg (fun m : Measure Bool => (m {false}).toReal) h
  simp only [Null.unif_apply] at h1
  rw [Measure.dirac_apply' _ (measurableSet_singleton false)] at h1
  norm_num at h1


/-- **The planned witness, derivative form**: on `Bool` with the counting measure, the swap policy,
`F_init` uniform and `κ = δ_true`, some bounded `g ≥ 0` has a negative right derivative. -/
theorem bool_exists_deriv_neg (b : ℝ) :
    ∃ (g : Bool → ℝ) (hg : Integrable g Measure.count), Measurable g ∧ 0 ≤ g ∧
      (∃ G, ∀ x, g x ≤ G) ∧ ∃ d < 0, HasDerivWithinAt
        (fun ε => klwfmLossReal Measure.count Measure.count b
          (rayFlow Swap.flow.policy Measure.count g hg ε) Null.unif (Measure.dirac true))
        d (Ici 0) 0 := by
  have hC : (Measure.count : Measure Bool).bind Swap.flow.policy
      ≤ ((1 : ℝ≥0) : ℝ≥0∞) • Measure.count := by
    rw [count_bind_swap, ENNReal.coe_one, one_smul]
  exact exists_rayFlow_deriv_neg_of_ne Swap.flow.policy Measure.count hC
    Measure.AbsolutelyContinuous.rfl (Swap.ac_count _) (Swap.ac_count _) (c := 1 / 2)
    (by norm_num) (ae_of_all _ fun x => by rw [dens_unif]) Integrable.of_finite
    Measure.count count_bind_swap Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl isKernelErgodic_swap_count Integrable.of_finite
    dirac_true_ne_normalize_unif b

/-- **The planned witness**: on `Bool`, swap policy, uniform `F_init`, `κ = δ_true`: the zero flow is not
a local minimum along some ray, for every `b` (every hypothesis of `zeroFlow_not_localMin_of_ne`
holds). -/
theorem bool_not_localMin (b : ℝ) :
    ∃ (g : Bool → ℝ) (hg : Integrable g Measure.count), Measurable g ∧ 0 ≤ g ∧
      (∃ G, ∀ x, g x ≤ G) ∧ ∀ δ > 0, ∃ ε ∈ Ioo 0 δ,
        klwfmLossReal Measure.count Measure.count b
            (rayFlow Swap.flow.policy Measure.count g hg ε) Null.unif (Measure.dirac true)
          < klwfmLossReal Measure.count Measure.count b
            (rayFlow Swap.flow.policy Measure.count g hg 0) Null.unif (Measure.dirac true) := by
  have hC : (Measure.count : Measure Bool).bind Swap.flow.policy
      ≤ ((1 : ℝ≥0) : ℝ≥0∞) • Measure.count := by
    rw [count_bind_swap, ENNReal.coe_one, one_smul]
  exact zeroFlow_not_localMin_of_ne Swap.flow.policy Measure.count hC
    Measure.AbsolutelyContinuous.rfl (Swap.ac_count _) (Swap.ac_count _) (c := 1 / 2)
    (by norm_num) (ae_of_all _ fun x => by rw [dens_unif]) Integrable.of_finite
    Measure.count count_bind_swap Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl isKernelErgodic_swap_count Integrable.of_finite
    dirac_true_ne_normalize_unif b

/-- **The planned witness, `κ = F_init`**: on `Bool` with the uniform source and target, the zero flow
minimizes the `EReal` Eq. (15) loss over every flow, for every `b ≥ 0`. -/
theorem bool_zeroFlow_min (F F₀ : GenerativeFlow Bool) (hF₀ : F₀.outflow = 0) {b : ℝ}
    (hb : 0 ≤ b) :
    klwfmLoss Measure.count Measure.count b F₀ Null.unif Null.unif
      ≤ klwfmLoss Measure.count Measure.count b F Null.unif Null.unif := by
  have hn : normalize Null.unif = Null.unif := by
    rw [normalize, measure_univ, inv_one, one_smul]
  have h := zeroFlow_le_loss_of_normalize_of_pos Measure.count Measure.count F F₀ hF₀
    (Finit := Null.unif) (IsProbabilityMeasure.ne_zero _) (Swap.ac_count _) (Swap.ac_count _)
    (Swap.ac_count _) Integrable.of_finite
    (ae_of_all _ fun x => by rw [dens_unif]; norm_num) hb
  rwa [hn] at h

/-- The kernel `s ↦ δ_true` on `Bool`: the EGF policy of the moves `id`, `not` with the weights
`1_{true}`, `1_{false}` (`isEGFPolicy_constTrue`). -/
noncomputable def constTrue : Kernel Bool Bool := Kernel.const Bool (Measure.dirac true)

theorem isEGFPolicy_constTrue :
    IsEGFPolicy constTrue ![id, fun b => !b]
      ![fun b => if b then 1 else 0, fun b => if b then 0 else 1] where
  measurable_map := fun _ => measurable_of_countable _
  measurable_weight := fun _ => measurable_of_countable _
  weight_nonneg := by intro i s; fin_cases i <;> cases s <;> simp
  weight_sum := by intro s; cases s <;> simp [Fin.sum_univ_two]
  apply_eq := by intro s; cases s <;> simp [constTrue, Fin.sum_univ_two]

/-- `not` preserves the counting measure on `Bool`. -/
theorem measurePreserving_not_count :
    MeasurePreserving (fun b : Bool => !b) Measure.count Measure.count := by
  refine ⟨measurable_of_countable _, ?_⟩
  rw [Measure.ext_iff_singleton]
  intro b
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]
  have : (fun x : Bool => !x) ⁻¹' {b} = {!b} := by
    ext x; cases x <;> cases b <;> simp
  rw [this, Measure.count_singleton, Measure.count_singleton]

/-- **A remark on the roadmap's plan (its item (2): "transfer g ≤ ‖g‖_∞" for an EGF policy of
`λ`-preserving moves)**: false for state-dependent weights. On `Bool` with the counting measure, the
moves `id`, `not` (both measure-preserving) and the weights `1_{true}`, `1_{false}` give the policy
`s ↦ δ_true`, and `T1(true) = 2 = p ‖1‖_∞`. The bound that holds is `Tg ≤ p ‖g‖_∞`
(`IsEGFPolicy.bind_le_smul`, `transfer_le_of_bind_le`); `Tg ≤ ‖g‖_∞` needs `∑ᵢ αᵢ ∘ Φᵢ⁻¹ ≤ 1`. -/
theorem transfer_constTrue :
    IsEGFPolicy constTrue ![id, fun b => !b]
        ![fun b => if b then 1 else 0, fun b => if b then 0 else 1] ∧
      (∀ i, MeasurePreserving (![id, fun b => !b] i) Measure.count Measure.count) ∧
      transfer constTrue Measure.count 1 (fun _ => 1) true = 2 := by
  refine ⟨isEGFPolicy_constTrue, fun i => ?_, ?_⟩
  · fin_cases i
    · exact MeasurePreserving.id _
    · exact measurePreserving_not_count
  have h1 : (Measure.count.withDensity fun _ : Bool => ENNReal.ofReal 1) = Measure.count := by
    rw [ENNReal.ofReal_one]; exact withDensity_one
  have h2 : (Measure.count.withDensity fun _ : Bool => ENNReal.ofReal (-1)) = 0 := by
    rw [ENNReal.ofReal_of_nonpos (by norm_num)]; exact withDensity_zero
  have h3 : (Measure.count : Measure Bool).bind constTrue = (2 : ℝ≥0) • Measure.dirac true := by
    change Measure.count.bind (fun _ => Measure.dirac true) = _
    rw [Measure.bind_const, Measure.count_univ, ENNReal.smul_def]
    norm_num
  simp only [transfer, h1, h2, pushIter_zero_measure]
  change (((Measure.count : Measure Bool).bind constTrue).rnDeriv Measure.count true).toReal
    - (((0 : Measure Bool)).rnDeriv Measure.count true).toReal = 2
  rw [h3, rnDeriv_count_bool, rnDeriv_count_bool]
  simp

end Landscape

end EGF
