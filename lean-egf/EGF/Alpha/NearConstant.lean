import EGF.Alpha.Invariance
import EGF.Alpha.Kozlov
import EGF.Alpha.LambdaPreserving
import EGF.SpectralGap.Bridges
import EGF.SpectralGap.Relations

/-!
# The near-constant class of state-dependent weights: an invariant `λ̂ = hλ` with `‖h − 1‖₂ ≤ δ/(1 − ρ − δ)`, decay in `L²(λ)` at rate `ρ + δ`, and Theorem B.1

`theo:universality_true` — `main.tex:775` (not marked: this file supplies the hypothesis of the
corrected form C-29 for a class of EGF policies; the label is marked in `EGF/Universality.lean`; see
SCOPE)

> Assume that $\ForwardPolicyStar$ is ergodic on $(\Statespace,\lambda)$ with summable
> $L^2$-mixing coefficients (`main.tex:775`)

> This property is in particular satisfied if the policy $\pi$ induces a Koopman operator
> $\phi \mapsto \frac{d (\phi\lambda)\pi}{d\lambda}$ on $L^2(\Statespace)$, which has a so-called
> {\it spectral gap} \cite{conze2013ergodicity}. (`main.tex:273`)

v2 (`~/Dropbox/ErgodicGFN arXiv/source/main.tex` at `c48e1dd`, l.903, C-29 applied) takes as a
hypothesis "a finite invariant measure $\widehat\lambda$ equivalent to $\lambda$ for which it is
ergodic". Here that measure is **constructed** for every policy
`π(s) = ∑ᵢ αⁱ(s) δ_{Φᵢ(s)}` (`main.tex:219`) of invertible `λ`-preserving moves whose weights are
close to constant weights `w` with a norm gap: `‖P_w|L²₀(λ)‖ ≤ ρ`, `|αᵢ − wᵢ| ≤ δᵢ` a.e.,
`ρ + δ < 1`, `δ = ∑ᵢ δᵢ` (SYNTHESIS "Q5–Q8", Q5 "The near-constant theorem [D]", A3, B9; proved
here, not cited). `L_α h = ∑ᵢ (αᵢ h) ∘ Φᵢ⁻¹` is the paper's transfer, `S_α = L_α 1`.

## What is proved

| | |
|---|---|
| `transferOpW`, `coeFn_transferOpW`, `IsEGFPolicy.coeFn_transferOpW_pow`, `transferOpW₀`, `transferOpW₀_const`, `IsEGFPolicy.transferOpW₀_eq_transferOp₀` | (1) `L_α` on `L²(λ)` and `L²₀(λ)`, `λ` not invariant; its powers are the iterates `φπⁿ`; constant weights give `P_w*` |
| `markovOpW`, `adjoint_markovOpW`, `norm_markovOpW_le`, `norm_transferOpW_le_sqrt` | (1, optional) `P_α* = L_α`, `‖P_α‖ ≤ ‖S_α‖_∞^{1/2} ≤ √p` |
| `norm_transferOpW_sub_le`, `normGap_transferOpW₀` | (2) `‖L_α − L_w‖ ≤ δ`; `L_α` has norm `≤ ρ + δ` on `L²₀(λ)` |
| `exists_fixed_transferOpW`, `fixedDensity_nonneg`, `exists_fixedDensity` | (3), (4) under any gap `κ < 1` of `L_α`: `h ≥ 0`, `L_α h = h`, `∫ h dλ = 1`, `‖h − 1‖₂ ≤ ‖S_α − 1‖₂/(1 − κ)` |
| `tendsto_integral_abs_transferFun_iterate_sub`, `fixedDensity_unique`, `IsEGFPolicy.eq_withDensity_of_invariant_of_normGap` | (5) `L_αⁿ φ → (∫φ dλ) h` in `L¹(λ)`; `λ̂` is the only invariant probability `≪ λ`, even if weights vanish |
| `ergodic_moves_of_normGap` | (6) the gap makes the moves ergodic |
| `IsEGFPolicy.eLpNorm_transfer_sub_le_of_normGap`, `IsEGFPolicy.mixingCoeff_le_of_normGap` | (7) decay at rate `κ`; (8) `γₙ ≤ M κ^{2n}` if `λ̂ ≤ M λ` |
| `IsEGFPolicy.nearConst_invariant`, `IsEGFPolicy.nearConst_universal`, `IsEGFPolicy.nearConst_mixing` | the near-constant theorem, `κ = ρ + δ` |
| `NearConstZMod3.witness` | an instance: `ZMod 3`, moves `±1`, weights `(q, 1 − q)`, `q = (1/2, 1/2, 3/8)`, `ρ = 1/2`, `δ = 1/4`, `λπ ≠ λ`, `h = (11/12, 13/12, 1)` |
| `NearConstVanishing.counterexample` | (6) fails without positive weights: `ρ = 0`, `δ = 5/6`, `λ̂ = (0, 1/2, 1/2)`, `π` not universal |

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `(𝒮, λ)` with `λ` finite (v2 l.903) | ⚠ strengthened: `λ` a probability (a normalization); no topology |
| a finite invariant `λ̂ ~ λ` for which `π` is ergodic (v2 l.903) | ⚠ weakened: proved, from the hypotheses below |
| added (B.1 is for any kernel) | ⚠ strengthened: `π` is an EGF policy (`IsEGFPolicy`, C-27) of invertible moves with `∀ i, MeasurePreserving (Φ i) lam lam`; `NormGap (markovOp₀ ℝ w hΦ) ρ`; `∑ᵢ wᵢ = 1`; `αᵢ` within `δᵢ` of `wᵢ` a.e.; `ρ + ∑ᵢ δᵢ < 1` |
| `w ≥ 0`, `ρ ≥ 0`, `δᵢ ≥ 0` (the plan) | not assumed: `w ≥ 0` is unused, the others follow |
| weights positive a.e. | only for `λ ≪ λ̂`, ergodicity, universality and summable mixing (needed: `NearConstVanishing`); `δᵢ < wᵢ` suffices (`nearConst_pos_of_lt`) |
| `h ≤ M` a.e. | only for (8) |

## SCOPE (disclosed)

No `sorry`. Not marked: `theo:universality_true` is certified in its printed form by
`EGF.main_universality`; this file proves its hypothesis for the near-constant class, a
strengthening of v2 for the new iteration (DEC-303) that anchors no corrections entry. The decay
(7) is in `L²(λ)`, while `def:summably_mixing` (`main.tex:262`) weighs `γₙ` by `λ̂`: summable
mixing is proved only under an `L^∞` bound on `h` and positive weights. Such a bound is neither
proved nor refuted; the gap gives `h ∈ L^q(λ)` for some `q > 2`
(`EGF.IsEGFPolicy.nearConst_moments`, `EGF/Alpha/DensityTails.lean`). No spectral
gap of `P_α` itself on `L²(λ)` (Keller–Liverani) is stated, nor the 𝕋² constants
(`T-egf-alpha-torus`).
Uniqueness is among probabilities `≪ λ`. Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-alpha-near-constant` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

noncomputable section

/-! ## (1) The transfer operator on `L²(λ)`, `λ` not invariant -/

section Operator

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} {p : ℕ}

/-- The product of an `L²` class by a bounded measurable function is in `L²`. -/
theorem memLp_nearConstMul {a : X → ℝ} (ha : Measurable a) {C : ℝ} (hC : ∀ x, |a x| ≤ C)
    (f : Lp ℝ 2 lam) : MemLp (fun x => a x * f x) 2 lam :=
  (Lp.memLp f).of_le_mul (c := C)
    (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- **Multiplication by a bounded measurable function** `a`, on `L²(λ)`. -/
def nearConstMul {a : X → ℝ} (ha : Measurable a) {C : ℝ} (hC : ∀ x, |a x| ≤ C) :
    Lp ℝ 2 lam →L[ℝ] Lp ℝ 2 lam :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_nearConstMul ha hC f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx]
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
    C fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_nearConstMul ha hC f).coeFn_toLp] with x hx
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- `M_a f = a f`, almost everywhere. -/
theorem coeFn_nearConstMul {a : X → ℝ} (ha : Measurable a) {C : ℝ} (hC : ∀ x, |a x| ≤ C)
    (f : Lp ℝ 2 lam) : nearConstMul ha hC f =ᵐ[lam] fun x => a x * f x :=
  (memLp_nearConstMul ha hC f).coeFn_toLp

omit [MeasurableSpace X] in
/-- Weights with values in the simplex are bounded by `1`. -/
theorem abs_weight_le_one {α : Fin p → X → ℝ} (hα0 : ∀ i x, 0 ≤ α i x)
    (hα1 : ∀ x, ∑ i, α i x = 1) (i : Fin p) (x : X) : |α i x| ≤ 1 := by
  rw [abs_of_nonneg (hα0 i x), ← hα1 x]
  exact Finset.single_le_sum (fun j _ => hα0 j x) (Finset.mem_univ i)

/-- **The transfer operator on `L²(λ)`** `L_α = ∑ᵢ U_{Φᵢ⁻¹} M_{αᵢ}`, for `λ`-preserving moves and
bounded state-dependent weights, `λ` not assumed invariant (SYNTHESIS A3). -/
def transferOpW {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    {α : Fin p → X → ℝ} (hα : ∀ i, Measurable (α i)) {C : ℝ} (hC : ∀ i x, |α i x| ≤ C) :
    Lp ℝ 2 lam →L[ℝ] Lp ℝ 2 lam :=
  ∑ i, koopman ℝ (MeasurePreserving.symm (Φ i) (hΦ i)) ∘L nearConstMul (hα i) (hC i)

variable {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {α : Fin p → X → ℝ}

theorem transferOpW_apply (hα : ∀ i, Measurable (α i)) {C : ℝ} (hC : ∀ i x, |α i x| ≤ C)
    (f : Lp ℝ 2 lam) : transferOpW hΦ hα hC f =
      ∑ i, koopman ℝ (MeasurePreserving.symm (Φ i) (hΦ i)) (nearConstMul (hα i) (hC i) f) := by
  simp only [transferOpW, _root_.sum_apply, ContinuousLinearMap.comp_apply]

/-- **`L_α f = ∑ᵢ (αᵢ f) ∘ Φᵢ⁻¹`** almost everywhere: the operator is `transferFun`. -/
theorem coeFn_transferOpW (hα : ∀ i, Measurable (α i)) {C : ℝ} (hC : ∀ i x, |α i x| ≤ C)
    (f : Lp ℝ 2 lam) : transferOpW hΦ hα hC f =ᵐ[lam] transferFun Φ α f := by
  rw [transferOpW_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h : ∀ i, (koopman ℝ (MeasurePreserving.symm (Φ i) (hΦ i))
      (nearConstMul (hα i) (hC i) f) : X → ℝ) =ᵐ[lam]
      fun x => α i ((Φ i).symm x) * f ((Φ i).symm x) := fun i =>
    (coeFn_koopman _ _).trans ((MeasurePreserving.symm (Φ i)
      (hΦ i)).quasiMeasurePreserving.ae_eq_comp (coeFn_nearConstMul (hα i) (hC i) f))
  filter_upwards [ae_all_iff.2 h] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

/-- **`L_αⁿ f` is the `n`-th iterate of `transferFun`**. -/
theorem coeFn_transferOpW_pow (hα : ∀ i, Measurable (α i)) {C : ℝ} (hC : ∀ i x, |α i x| ≤ C)
    (n : ℕ) (f : Lp ℝ 2 lam) :
    ((transferOpW hΦ hα hC ^ n) f : X → ℝ) =ᵐ[lam] (transferFun Φ α)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      Function.iterate_succ_apply']
    exact (coeFn_transferOpW hΦ hα hC _).trans (transferFun_congr_ae α hΦ ih)

/-- **The operator is the paper's `φ ↦ d((φλ)π)/dλ`** (`main.tex:273`), and its powers are the
iterates `φπⁿ`, without `λπ = λ`. -/
theorem IsEGFPolicy.coeFn_transferOpW_pow [SigmaFinite lam] {π : Kernel X X}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) {C : ℝ} (hC : ∀ i x, |α i x| ≤ C) (n : ℕ)
    (f : Lp ℝ 2 lam) :
    ((transferOpW hΦ hπ.measurable_weight hC ^ n) f : X → ℝ) =ᵐ[lam] transfer π lam n f :=
  (EGF.coeFn_transferOpW_pow hΦ hπ.measurable_weight hC n f).trans
    (hπ.transfer_ae_iterate hΦ n (Lp.aestronglyMeasurable f).aemeasurable).symm

/-- **Constant weights**: `L_w = ∑ᵢ wᵢ U_{Φᵢ⁻¹} = P_w*` on `L²(λ)`, for any real weights. -/
theorem transferOpW_const (w : Fin p → ℝ) {C : ℝ} (hC : ∀ i (_ : X), |w i| ≤ C) :
    transferOpW hΦ (α := fun i _ => w i) (fun _ => measurable_const) hC =
      ContinuousLinearMap.adjoint (markovOp ℝ w hΦ) := by
  rw [adjoint_markovOp]
  ext1 f
  refine Lp.ext ((coeFn_transferOpW hΦ _ hC f).trans ?_)
  filter_upwards [coeFn_markovOp (𝕜 := ℝ) w
    (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) f] with x hx
  rw [hx]
  rfl

/-! ### `L²₀(λ)` -/

/-- `∫ L_α f dλ = ∫ f dλ`. -/
theorem integral_transferOpW [IsFiniteMeasure lam] (hα : ∀ i, Measurable (α i))
    (hα0 : ∀ i x, 0 ≤ α i x) (hα1 : ∀ x, ∑ i, α i x = 1) (f : Lp ℝ 2 lam) :
    ∫ x, transferOpW hΦ hα (abs_weight_le_one hα0 hα1) f x ∂lam = ∫ x, f x ∂lam := by
  rw [integral_congr_ae (coeFn_transferOpW hΦ hα _ f)]
  exact integral_transferFun hΦ hα hα0 hα1 ((Lp.memLp f).integrable one_le_two)

/-- `L_α` maps `L²₀(λ)` into itself. -/
theorem transferOpW_mapsTo_L2Zero [IsFiniteMeasure lam] (hα : ∀ i, Measurable (α i))
    (hα0 : ∀ i x, 0 ≤ α i x) (hα1 : ∀ x, ∑ i, α i x = 1) {f : Lp ℝ 2 lam}
    (hf : f ∈ L2Zero ℝ lam) :
    transferOpW hΦ hα (abs_weight_le_one hα0 hα1) f ∈ L2Zero ℝ lam := by
  rw [mem_L2Zero_iff] at hf ⊢
  rw [integral_transferOpW hΦ hα hα0 hα1, hf]

/-- **The transfer operator on `L²₀(λ)`**, `λ` not assumed invariant. -/
def transferOpW₀ [IsFiniteMeasure lam] (hα : ∀ i, Measurable (α i))
    (hα0 : ∀ i x, 0 ≤ α i x) (hα1 : ∀ x, ∑ i, α i x = 1) : L2Zero ℝ lam →L[ℝ] L2Zero ℝ lam :=
  ((transferOpW hΦ hα (abs_weight_le_one hα0 hα1)).comp (L2Zero ℝ lam).subtypeL).codRestrict
    (L2Zero ℝ lam) fun f => transferOpW_mapsTo_L2Zero hΦ hα hα0 hα1 f.2

/-- `transferOpW₀` is `transferOpW` on `L²₀`. -/
theorem coe_transferOpW₀_apply [IsFiniteMeasure lam] (hα : ∀ i, Measurable (α i))
    (hα0 : ∀ i x, 0 ≤ α i x) (hα1 : ∀ x, ∑ i, α i x = 1) (f : L2Zero ℝ lam) :
    (transferOpW₀ hΦ hα hα0 hα1 f : Lp ℝ 2 lam) =
      transferOpW hΦ hα (abs_weight_le_one hα0 hα1) f := rfl

/-- The powers of `transferOpW₀` are those of `transferOpW`. -/
theorem coe_transferOpW₀_pow_apply [IsFiniteMeasure lam] (hα : ∀ i, Measurable (α i))
    (hα0 : ∀ i x, 0 ≤ α i x) (hα1 : ∀ x, ∑ i, α i x = 1) (n : ℕ) (f : L2Zero ℝ lam) :
    (((transferOpW₀ hΦ hα hα0 hα1 ^ n) f : L2Zero ℝ lam) : Lp ℝ 2 lam) =
      (transferOpW hΦ hα (abs_weight_le_one hα0 hα1) ^ n) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, coe_transferOpW₀_apply, ih]

/-- **Constant weights on `L²₀(λ)`**: `L_w|L²₀ = (P_w|L²₀)*`. -/
theorem transferOpW₀_const [IsFiniteMeasure lam] {w : Fin p → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) :
    transferOpW₀ hΦ (α := fun i _ => w i) (fun _ => measurable_const) (fun i _ => hw0 i)
      (fun _ => hw1) = ContinuousLinearMap.adjoint (markovOp₀ ℝ w hΦ) := by
  rw [adjoint_markovOp₀]
  ext1 f
  refine Subtype.ext ?_
  rw [coe_transferOpW₀_apply, transferOpW_const, adjoint_markovOp, coe_markovOp₀_apply]

/-- When `λ` is invariant the operator is the library's `transferOp₀`. -/
theorem IsEGFPolicy.transferOpW₀_eq_transferOp₀ [IsFiniteMeasure lam] {π : Kernel X X}
    [IsMarkovKernel π] (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hinv : lam.bind π = lam) :
    transferOpW₀ hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum =
      transferOp₀ π lam hinv := by
  ext1 f
  refine Subtype.ext (Lp.ext ?_)
  rw [coe_transferOpW₀_apply]
  exact (coeFn_transferOpW hΦ _ _ _).trans ((coeFn_transferOp₀ hinv f).trans
    (hπ.transfer_one_ae hΦ (Lp.aestronglyMeasurable _).aemeasurable)).symm

/-! ### The Markov side: `P_α` on `L²(λ)`, optional -/

/-- **The Markov operator on `L²(λ)`** `P_α f = ∑ᵢ αᵢ · f ∘ Φᵢ` with state-dependent weights. -/
def markovOpW (hα : ∀ i, Measurable (α i)) {C : ℝ} (hC : ∀ i x, |α i x| ≤ C) :
    Lp ℝ 2 lam →L[ℝ] Lp ℝ 2 lam :=
  ∑ i, nearConstMul (hα i) (hC i) ∘L koopman ℝ (hΦ i)

/-- `P_α f(x) = ∑ᵢ αᵢ(x) f(Φᵢ x)` almost everywhere. -/
theorem coeFn_markovOpW (hα : ∀ i, Measurable (α i)) {C : ℝ} (hC : ∀ i x, |α i x| ≤ C)
    (f : Lp ℝ 2 lam) : markovOpW hΦ hα hC f =ᵐ[lam] fun x => ∑ i, α i x * f (Φ i x) := by
  simp only [markovOpW, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h : ∀ i, (nearConstMul (hα i) (hC i) (koopman ℝ (hΦ i) f) : X → ℝ) =ᵐ[lam]
      fun x => α i x * f (Φ i x) := fun i => by
    filter_upwards [coeFn_nearConstMul (hα i) (hC i) (koopman ℝ (hΦ i) f),
      coeFn_koopman (𝕜 := ℝ) (hΦ i) f] with x h1 h2
    rw [h1, h2, Function.comp_apply]
  filter_upwards [ae_all_iff.2 h] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

/-- **`L_α = P_α*`** on `L²(λ)` (SYNTHESIS A3). -/
theorem adjoint_markovOpW (hα : ∀ i, Measurable (α i))
    (hα0 : ∀ i x, 0 ≤ α i x) (hα1 : ∀ x, ∑ i, α i x = 1) :
    ContinuousLinearMap.adjoint (markovOpW hΦ hα (abs_weight_le_one hα0 hα1)) =
      transferOpW hΦ hα (abs_weight_le_one hα0 hα1) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun h f => ?_).symm
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have e1 : ∫ x, ⟪transferOpW hΦ hα (abs_weight_le_one hα0 hα1) h x, f x⟫_ℝ ∂lam
      = ∫ x, transferFun Φ α h x * f x ∂lam := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_transferOpW hΦ hα (abs_weight_le_one hα0 hα1) h] with x hx
    rw [hx, real_inner_eq_re_inner, RCLike.inner_apply', RCLike.re_to_real]
    simp
  have e2 : ∫ x, ⟪h x, markovOpW hΦ hα (abs_weight_le_one hα0 hα1) f x⟫_ℝ ∂lam
      = ∫ x, h x * ∑ i, α i x * f (Φ i x) ∂lam := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_markovOpW hΦ hα (abs_weight_le_one hα0 hα1) f] with x hx
    rw [hx, real_inner_eq_re_inner, RCLike.inner_apply', RCLike.re_to_real]
    simp
  rw [e1, e2]
  exact integral_transferFun_mul hΦ hα hα0 hα1 (Lp.memLp h) (Lp.memLp f)

/-- **`‖P_α f‖² ≤ B ‖f‖²`** when `S_α ≤ B` a.e.: `(P_α f)² ≤ P_α (f²)` (Cauchy–Schwarz) and
`∫ P_α (f²) dλ = ∫ S_α f² dλ`. -/
theorem norm_markovOpW_le (hα : ∀ i, Measurable (α i)) (hα0 : ∀ i x, 0 ≤ α i x)
    (hα1 : ∀ x, ∑ i, α i x = 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂lam, weightPushSum Φ α x ≤ B) :
    ‖markovOpW hΦ hα (abs_weight_le_one hα0 hα1)‖ ≤ √B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
  have hf2 : Integrable (fun x => f x ^ 2) lam := (Lp.memLp f).integrable_sq
  have hsymm : ∀ i, MeasurePreserving (Φ i).symm lam lam := fun i =>
    MeasurePreserving.symm (Φ i) (hΦ i)
  have hG : ∀ i, Integrable (fun y => α i y * f (Φ i y) ^ 2) lam := fun i =>
    (((hΦ i).integrable_comp_emb (Φ i).measurableEmbedding).2 hf2).bdd_mul
      (hα i).aestronglyMeasurable (ae_of_all _ fun x => abs_weight_le_one hα0 hα1 i x)
  have hH : ∀ i, Integrable (fun x => α i ((Φ i).symm x) * f x ^ 2) lam := fun i =>
    hf2.bdd_mul ((hα i).comp (Φ i).symm.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => abs_weight_le_one hα0 hα1 i _)
  have hcv : ∀ i, ∫ y, α i y * f (Φ i y) ^ 2 ∂lam = ∫ x, α i ((Φ i).symm x) * f x ^ 2 ∂lam :=
    fun i => by
      rw [← (hΦ i).integral_comp' (fun x => α i ((Φ i).symm x) * f x ^ 2)]
      simp only [MeasurableEquiv.symm_apply_apply]
  have key : ‖markovOpW hΦ hα (abs_weight_le_one hα0 hα1) f‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
    rw [norm_sq_eq_integral_sq, norm_sq_eq_integral_sq]
    calc ∫ x, markovOpW hΦ hα (abs_weight_le_one hα0 hα1) f x ^ 2 ∂lam
        ≤ ∫ x, ∑ i, α i x * f (Φ i x) ^ 2 ∂lam := by
          refine integral_mono_ae (Lp.memLp _).integrable_sq
            (integrable_finsetSum _ fun i _ => hG i) ?_
          filter_upwards [coeFn_markovOpW hΦ hα (abs_weight_le_one hα0 hα1) f] with x hx
          rw [hx]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(α i x))
            (fun i => √(α i x) * f (Φ i x))
          have e1 : ∀ i, √(α i x) * (√(α i x) * f (Φ i x)) = α i x * f (Φ i x) := fun i => by
            rw [← mul_assoc, Real.mul_self_sqrt (hα0 i x)]
          have e2 : ∀ i, √(α i x) ^ 2 = α i x := fun i => Real.sq_sqrt (hα0 i x)
          have e3 : ∀ i, (√(α i x) * f (Φ i x)) ^ 2 = α i x * f (Φ i x) ^ 2 := fun i => by
            rw [mul_pow, e2]
          simp only [e1, e2, e3, hα1 x, one_mul] at hcs
          exact hcs
      _ = ∫ x, weightPushSum Φ α x * f x ^ 2 ∂lam := by
          rw [integral_finsetSum _ fun i _ => hG i]
          simp_rw [hcv]
          rw [← integral_finsetSum _ fun i _ => hH i]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [weightPushSum, Finset.sum_mul]
      _ ≤ ∫ x, B * f x ^ 2 ∂lam := by
          refine integral_mono_ae ?_ (hf2.const_mul B) ?_
          · simp only [weightPushSum, Finset.sum_mul]
            exact integrable_finsetSum _ fun i _ => hH i
          · filter_upwards [hB] with x hx
            exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = B * ∫ x, f x ^ 2 ∂lam := integral_const_mul _ _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt hB0]
  exact key

/-- **`‖P_α‖ = ‖L_α‖ ≤ √p`** on `L²(λ)` (`S_α ≤ p`). -/
theorem norm_transferOpW_le_sqrt (hα : ∀ i, Measurable (α i)) (hα0 : ∀ i x, 0 ≤ α i x)
    (hα1 : ∀ x, ∑ i, α i x = 1) :
    ‖transferOpW hΦ hα (abs_weight_le_one hα0 hα1)‖ ≤ √p := by
  rw [← adjoint_markovOpW hΦ hα hα0 hα1, ContinuousLinearMap.adjoint.norm_map]
  exact norm_markovOpW_le hΦ hα hα0 hα1 (Nat.cast_nonneg p)
    (ae_of_all _ fun x => weightPushSum_le hα0 hα1 x)

end Operator

/-! ## (2) The perturbation bound -/

section Perturbation

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} {p : ℕ}
  {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {α : Fin p → X → ℝ}

/-- **(2) `‖L_α f − P_w* f‖ ≤ (∑ᵢ δᵢ) ‖f‖`** when `|αᵢ − wᵢ| ≤ δᵢ` a.e.; `w` is any real vector. -/
theorem norm_transferOpW_sub_apply_le (hα : ∀ i, Measurable (α i)) {C : ℝ}
    (hC : ∀ i x, |α i x| ≤ C) {w δ : Fin p → ℝ} (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i)
    (f : Lp ℝ 2 lam) :
    ‖transferOpW hΦ hα hC f - ContinuousLinearMap.adjoint (markovOp ℝ w hΦ) f‖
      ≤ (∑ i, δ i) * ‖f‖ := by
  rw [adjoint_markovOp, markovOp, avgOp_apply, transferOpW_apply, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← map_smul, ← map_sub, norm_koopman_apply]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hδ i, coeFn_nearConstMul (hα i) (hC i) f,
    Lp.coeFn_sub (nearConstMul (hα i) (hC i) f) (((w i : ℝ) : ℝ) • f),
    Lp.coeFn_smul (w i) f] with x h1 h2 h3 h4
  have h4' : (((w i : ℝ) • f : Lp ℝ 2 lam) : X → ℝ) x = w i * f x := by
    rw [h4]; rfl
  have e : ((nearConstMul (hα i) (hC i) f - (w i : ℝ) • f : Lp ℝ 2 lam) : X → ℝ) x
      = (α i x - w i) * f x := by
    refine h3.trans ?_
    rw [Pi.sub_apply, h2]
    refine (congrArg _ h4').trans ?_
    ring
  refine le_of_eq_of_le (congrArg _ e) ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- The deviations are non-negative on a non-zero measure. -/
theorem nearConst_dev_nonneg [NeZero lam] {w δ : Fin p → ℝ}
    (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i) (i : Fin p) : 0 ≤ δ i := by
  obtain ⟨x, hx⟩ := (hδ i).exists
  exact (abs_nonneg _).trans hx

/-- **(2) `‖L_α − L_w‖ ≤ δ := ∑ᵢ δᵢ`** on `L²(λ)`, in the operator norm. -/
theorem norm_transferOpW_sub_le [NeZero lam] (hα : ∀ i, Measurable (α i)) {C : ℝ}
    (hC : ∀ i x, |α i x| ≤ C) {w δ : Fin p → ℝ} (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i) :
    ‖transferOpW hΦ hα hC - ContinuousLinearMap.adjoint (markovOp ℝ w hΦ)‖ ≤ ∑ i, δ i :=
  ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => nearConst_dev_nonneg hδ i)
    fun f => norm_transferOpW_sub_apply_le hΦ hα hC hδ f

/-- (2) with `L_w` written as a `transferOpW` (`transferOpW_const`). -/
theorem norm_transferOpW_sub_const_le [NeZero lam] (hα : ∀ i, Measurable (α i)) {C C' : ℝ}
    (hC : ∀ i x, |α i x| ≤ C) {w δ : Fin p → ℝ} (hC' : ∀ i (_ : X), |w i| ≤ C')
    (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i) :
    ‖transferOpW hΦ hα hC - transferOpW hΦ (α := fun i _ => w i) (fun _ => measurable_const) hC'‖
      ≤ ∑ i, δ i := by
  rw [transferOpW_const]
  exact norm_transferOpW_sub_le hΦ hα hC hδ

/-- **(2) The norm gap survives**: `‖P_w|L²₀(λ)‖ ≤ ρ` and `|αᵢ − wᵢ| ≤ δᵢ` a.e. give
`‖L_α|L²₀(λ)‖ ≤ ρ + ∑ᵢ δᵢ`. The vector `w` need not be a probability here. -/
theorem normGap_transferOpW₀ [IsFiniteMeasure lam] [NeZero lam] (hα : ∀ i, Measurable (α i))
    (hα0 : ∀ i x, 0 ≤ α i x) (hα1 : ∀ x, ∑ i, α i x = 1) {w δ : Fin p → ℝ}
    (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i) {ρ : ℝ} (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ) :
    NormGap (transferOpW₀ hΦ hα hα0 hα1) (ρ + ∑ i, δ i) := by
  have hρ' : NormGap (ContinuousLinearMap.adjoint (markovOp₀ ℝ w hΦ)) ρ :=
    normGap_adjoint_iff.2 hρ
  have hρ0 : 0 ≤ ρ := (norm_nonneg (markovOp₀ ℝ w hΦ)).trans hρ
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg hρ0 (Finset.sum_nonneg fun i _ => nearConst_dev_nonneg hδ i)) fun f => ?_
  have h1 := norm_transferOpW_sub_apply_le hΦ hα (abs_weight_le_one hα0 hα1) hδ (f : Lp ℝ 2 lam)
  have h2 : ‖ContinuousLinearMap.adjoint (markovOp ℝ w hΦ) (f : Lp ℝ 2 lam)‖ ≤ ρ * ‖f‖ := by
    have e : ContinuousLinearMap.adjoint (markovOp ℝ w hΦ) (f : Lp ℝ 2 lam)
        = (ContinuousLinearMap.adjoint (markovOp₀ ℝ w hΦ) f : L2Zero ℝ lam) := by
      rw [adjoint_markovOp, adjoint_markovOp₀, coe_markovOp₀_apply]
    rw [e, ← Submodule.coe_norm]
    exact ContinuousLinearMap.le_of_opNorm_le _ hρ' f
  rw [Submodule.coe_norm, coe_transferOpW₀_apply]
  rw [Submodule.coe_norm] at h2
  calc ‖transferOpW hΦ hα (abs_weight_le_one hα0 hα1) (f : Lp ℝ 2 lam)‖
      = ‖(transferOpW hΦ hα (abs_weight_le_one hα0 hα1) (f : Lp ℝ 2 lam)
          - ContinuousLinearMap.adjoint (markovOp ℝ w hΦ) (f : Lp ℝ 2 lam))
          + ContinuousLinearMap.adjoint (markovOp ℝ w hΦ) (f : Lp ℝ 2 lam)‖ := by
        rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ (∑ i, δ i) * ‖(f : Lp ℝ 2 lam)‖ + ρ * ‖(f : Lp ℝ 2 lam)‖ := add_le_add h1 h2
    _ = (ρ + ∑ i, δ i) * ‖(f : Lp ℝ 2 lam)‖ := by ring

end Perturbation

/-! ## (3)–(8) under a norm gap `κ < 1` of `L_α` on `L²₀(λ)`

The near-constant class enters only through (2). Everything below holds for any EGF policy of
`λ`-preserving moves with `‖L_α|L²₀(λ)‖ ≤ κ < 1`. -/

section Gap

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} {p : ℕ}
  {Φ : Fin p → X ≃ᵐ X} (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {α : Fin p → X → ℝ}

/-- `c κⁿ → 0` in `ℝ≥0∞`. -/
theorem tendsto_ofReal_pow_mul_zero {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) {C : ℝ≥0∞} (hC : C ≠ ∞) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (κ ^ n) * C) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1)
  rw [ENNReal.ofReal_zero] at h
  simpa using ENNReal.Tendsto.mul_const h (Or.inr hC)

/-- `L_αⁿ (c u) = c L_αⁿ u`, pointwise. -/
theorem transferFun_iterate_const_mul (n : ℕ) (c : ℝ) (u : X → ℝ) :
    (transferFun Φ α)^[n] (fun x => c * u x) = fun x => c * (transferFun Φ α)^[n] u x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x
    simp only [transferFun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

include hΦ in
/-- A fixed density stays fixed under the iterates. -/
theorem transferFun_iterate_fixed {h : X → ℝ} (hfix : transferFun Φ α h =ᵐ[lam] h) (n : ℕ) :
    (transferFun Φ α)^[n] h =ᵐ[lam] h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (transferFun_congr_ae α hΦ ih).trans hfix

/-- `L_αⁿ 1 ≥ 0`, and more generally `L_αⁿ u ≥ 0` for `u ≥ 0`. -/
theorem transferFun_iterate_nonneg (hα0 : ∀ i x, 0 ≤ α i x) {u : X → ℝ} (hu : ∀ x, 0 ≤ u x)
    (n : ℕ) : ∀ x, 0 ≤ (transferFun Φ α)^[n] u x := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply']
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hα0 i _) (ih _)

variable [IsProbabilityMeasure lam]
  (hα : ∀ i, Measurable (α i)) (hα0 : ∀ i x, 0 ≤ α i x) (hα1 : ∀ x, ∑ i, α i x = 1)
  {κ : ℝ} (hκ : NormGap (transferOpW₀ hΦ hα hα0 hα1) κ)

include hκ

/-- **(3) Existence by the Neumann series**, in `L²(λ)`: a fixed point `H` of `L_α` of mean `1`,
with `‖H − 1‖ ≤ ‖L_α 1 − 1‖ / (1 − κ)`. -/
theorem exists_fixed_transferOpW (hκ1 : κ < 1) :
    ∃ H : Lp ℝ 2 lam, transferOpW hΦ hα (abs_weight_le_one hα0 hα1) H = H ∧ ∫ x, H x ∂lam = 1 ∧
      ‖H - Lp.const 2 lam (1 : ℝ)‖ ≤
        ‖transferOpW hΦ hα (abs_weight_le_one hα0 hα1) (Lp.const 2 lam (1 : ℝ))
          - Lp.const 2 lam (1 : ℝ)‖ / (1 - κ) := by
  set T := transferOpW hΦ hα (abs_weight_le_one hα0 hα1) with hT
  set o : Lp ℝ 2 lam := Lp.const 2 lam (1 : ℝ) with ho
  have hio : ∫ x, o x ∂lam = 1 := by
    rw [integral_congr_ae (Lp.coeFn_const 2 lam (1 : ℝ))]
    simp
  have hint : ∀ f : Lp ℝ 2 lam, Integrable f lam := fun f =>
    (Lp.memLp f).integrable one_le_two
  have he : T o - o ∈ L2Zero ℝ lam := by
    rw [mem_L2Zero_iff, integral_congr_ae (Lp.coeFn_sub (T o) o)]
    simp only [Pi.sub_apply]
    rw [integral_sub (hint _) (hint _), hT, integral_transferOpW hΦ hα hα0 hα1, sub_self]
  obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := hκ.oneSidedGap.existsUnique_poisson hκ1 ⟨T o - o, he⟩
  have hg1' : (g : Lp ℝ 2 lam) - T g = T o - o := by
    have := congrArg (fun u : L2Zero ℝ lam => (u : Lp ℝ 2 lam)) hg1
    simpa only [Submodule.coe_sub, coe_transferOpW₀_apply] using this
  refine ⟨o + g, ?_, ?_, ?_⟩
  · rw [map_add]
    have h2 : T g = (g : Lp ℝ 2 lam) - (T o - o) := by rw [← hg1']; abel
    rw [h2]; abel
  · rw [integral_congr_ae (Lp.coeFn_add o (g : Lp ℝ 2 lam))]
    simp only [Pi.add_apply]
    rw [integral_add (hint _) (hint _), hio, mem_L2Zero_iff.1 g.2, add_zero]
  · rw [add_sub_cancel_left]
    simpa only [Submodule.coe_norm] using hg2

/-- **Decay on mean-zero functions**: `‖L_αⁿ u‖₂ ≤ κⁿ ‖u‖₂` for `u ∈ L²(λ)`, `∫ u dλ = 0`. -/
theorem eLpNorm_transferFun_iterate_le {u : X → ℝ} (hu : MemLp u 2 lam) (hu0 : ∫ x, u x ∂lam = 0)
    (n : ℕ) :
    eLpNorm ((transferFun Φ α)^[n] u) 2 lam ≤ ENNReal.ofReal (κ ^ n) * eLpNorm u 2 lam := by
  set U : L2Zero ℝ lam := ⟨hu.toLp u, toLp_mem_L2Zero hu hu0⟩ with hU
  have hκ0 : 0 ≤ κ := (norm_nonneg (transferOpW₀ hΦ hα hα0 hα1)).trans hκ
  have h1 : ((((transferOpW₀ hΦ hα hα0 hα1 ^ n) U : L2Zero ℝ lam) : Lp ℝ 2 lam) : X → ℝ)
      =ᵐ[lam] (transferFun Φ α)^[n] u := by
    rw [coe_transferOpW₀_pow_apply]
    exact (coeFn_transferOpW_pow hΦ hα _ n _).trans
      (transferFun_iterate_congr_ae α hΦ hu.coeFn_toLp n)
  have h2 : ‖(transferOpW₀ hΦ hα hα0 hα1 ^ n) U‖ ≤ κ ^ n * ‖U‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ ((norm_opPow_le _ n).trans
      (pow_le_pow_left₀ (norm_nonneg (transferOpW₀ hΦ hα hα0 hα1)) hκ n)) U
  have h3 : ∀ f : Lp ℝ 2 lam, eLpNorm f 2 lam = ENNReal.ofReal ‖f‖ := fun f => by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [← eLpNorm_congr_ae h1, ← eLpNorm_congr_ae hu.coeFn_toLp, h3, h3,
    ← ENNReal.ofReal_mul (pow_nonneg hκ0 n)]
  exact ENNReal.ofReal_le_ofReal h2

/-- **(7) Decay in `L²(λ)`** on functions: `‖L_αⁿ φ − (∫φ dλ) h‖₂ ≤ κⁿ ‖φ − (∫φ dλ) h‖₂`. -/
theorem eLpNorm_transferFun_iterate_sub_le {h : X → ℝ} (hh : MemLp h 2 lam)
    (hfix : transferFun Φ α h =ᵐ[lam] h) (hh1 : ∫ x, h x ∂lam = 1) {φ : X → ℝ}
    (hφ : MemLp φ 2 lam) (n : ℕ) :
    eLpNorm (fun x => (transferFun Φ α)^[n] φ x - (∫ y, φ y ∂lam) * h x) 2 lam ≤
      ENNReal.ofReal (κ ^ n) * eLpNorm (fun x => φ x - (∫ y, φ y ∂lam) * h x) 2 lam := by
  set c := ∫ y, φ y ∂lam with hc
  have hch : MemLp (fun x => c * h x) 2 lam := hh.const_mul c
  have hu : MemLp (fun x => φ x - c * h x) 2 lam := hφ.sub hch
  have hu0 : ∫ x, (φ x - c * h x) ∂lam = 0 := by
    rw [integral_sub (hφ.integrable one_le_two) (hch.integrable one_le_two), integral_const_mul,
      hh1, mul_one, ← hc, sub_self]
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_)
    (eLpNorm_transferFun_iterate_le hΦ hα hα0 hα1 hκ hu hu0 n)
  rw [transferFun_iterate_sub, transferFun_iterate_const_mul]
  filter_upwards [transferFun_iterate_fixed hΦ hfix n] with x hx
  rw [hx]

/-- **(4) Positivity**: a fixed density of mean `1` in `L²(λ)` is `≥ 0` a.e. (`h = lim L_αⁿ 1`). -/
theorem fixedDensity_nonneg (hκ1 : κ < 1) {h : X → ℝ} (hh : MemLp h 2 lam)
    (hfix : transferFun Φ α h =ᵐ[lam] h) (hh1 : ∫ x, h x ∂lam = 1) : ∀ᵐ x ∂lam, 0 ≤ h x := by
  have hκ0 : 0 ≤ κ := (norm_nonneg (transferOpW₀ hΦ hα hα0 hα1)).trans hκ
  have h1 : MemLp (fun _ : X => (1 : ℝ)) 2 lam := memLp_const 1
  have hle : ∀ n : ℕ, eLpNorm (fun x => max (-h x) 0) 2 lam ≤
      ENNReal.ofReal (κ ^ n) * eLpNorm (fun x => (1 : ℝ) - (∫ _, (1 : ℝ) ∂lam) * h x) 2 lam := by
    intro n
    refine le_trans (eLpNorm_mono fun x => ?_)
      (eLpNorm_transferFun_iterate_sub_le hΦ hα hα0 hα1 hκ hh hfix hh1 h1 n)
    have hn := transferFun_iterate_nonneg (Φ := Φ) hα0 (u := fun _ => (1 : ℝ))
      (fun _ => zero_le_one) n x
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul]
    have e : ‖max (-h x) 0‖ = max (-h x) 0 := Real.norm_of_nonneg (le_max_right _ _)
    rw [e]
    refine max_le (le_trans ?_ (Real.le_norm_self _)) (norm_nonneg _)
    linarith
  have h0 : eLpNorm (fun x => max (-h x) 0) 2 lam ≤ 0 :=
    ge_of_tendsto' (tendsto_ofReal_pow_mul_zero hκ0 hκ1 ((h1.sub (hh.const_mul _)).2.ne)) hle
  have hm : AEStronglyMeasurable (fun x => max (-h x) 0) lam :=
    (hh.1.neg.sup aestronglyMeasurable_const)
  have h2 := (eLpNorm_eq_zero_iff hm two_ne_zero).1 (nonpos_iff_eq_zero.1 h0)
  filter_upwards [h2] with x hx
  have := le_max_left (-h x) 0
  simp only [Pi.zero_apply] at hx
  linarith

/-! ### `L¹(λ)`: asymptotic stability and uniqueness without positivity of the weights -/

omit hκ [IsProbabilityMeasure lam] in
include hΦ hα hα0 hα1 in
/-- `L_α` maps `L¹(λ)` into itself. -/
theorem integrable_transferFun {u : X → ℝ} (hu : Integrable u lam) :
    Integrable (transferFun Φ α u) lam := by
  refine integrable_finsetSum _ fun i _ => ?_
  have hG : Integrable (fun y => α i y * u y) lam :=
    hu.bdd_mul (hα i).aestronglyMeasurable (ae_of_all _ fun x => abs_weight_le_one hα0 hα1 i x)
  exact ((MeasurePreserving.symm (Φ i) (hΦ i)).integrable_comp_emb
    (Φ i).symm.measurableEmbedding).2 hG

omit hκ [IsProbabilityMeasure lam] in
include hΦ hα hα0 hα1 in
/-- **`L_α` contracts `L¹(λ)`**: `L_αⁿ u ∈ L¹(λ)` and `∫ |L_αⁿ u| dλ ≤ ∫ |u| dλ`. -/
theorem integral_abs_transferFun_iterate_le {u : X → ℝ} (hu : Integrable u lam) (n : ℕ) :
    Integrable ((transferFun Φ α)^[n] u) lam ∧
      ∫ x, |(transferFun Φ α)^[n] u x| ∂lam ≤ ∫ x, |u x| ∂lam := by
  induction n with
  | zero => exact ⟨hu, le_rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Function.iterate_succ_apply']
    set v := (transferFun Φ α)^[n] u with hv
    refine ⟨integrable_transferFun hΦ hα hα0 hα1 h1, le_trans ?_ h2⟩
    rw [← integral_transferFun hΦ hα hα0 hα1 h1.abs]
    refine integral_mono (integrable_transferFun hΦ hα hα0 hα1 h1).abs
      (integrable_transferFun hΦ hα hα0 hα1 h1.abs) fun x => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hα0 i _)]

omit hκ in
/-- `‖u‖₁ ≤ ‖u‖₂` on a probability space, in `ℝ`. -/
theorem integral_abs_le_toReal_eLpNorm_two {u : X → ℝ} (hu : MemLp u 2 lam) :
    ∫ x, |u x| ∂lam ≤ (eLpNorm u 2 lam).toReal := by
  have h1 : ∫ x, |u x| ∂lam = (eLpNorm u 1 lam).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hu.1]
    rfl
  rw [h1]
  exact ENNReal.toReal_mono hu.2.ne (eLpNorm_le_eLpNorm_of_exponent_le one_le_two hu.1)

/-- **(7) in `L¹(λ)`, for every integrable `φ`**: `L_αⁿ φ → (∫φ dλ) h` in `L¹(λ)` (no rate). -/
theorem tendsto_integral_abs_transferFun_iterate_sub (hκ1 : κ < 1) {h : X → ℝ}
    (hh : MemLp h 2 lam) (hfix : transferFun Φ α h =ᵐ[lam] h) (hh1 : ∫ x, h x ∂lam = 1)
    {φ : X → ℝ} (hφ : Integrable φ lam) :
    Tendsto (fun n : ℕ => ∫ x, |(transferFun Φ α)^[n] φ x - (∫ y, φ y ∂lam) * h x| ∂lam)
      atTop (𝓝 0) := by
  have hκ0 : 0 ≤ κ := (norm_nonneg (transferOpW₀ hΦ hα hα0 hα1)).trans hκ
  have hhi : Integrable h lam := hh.integrable one_le_two
  set K := ∫ x, |h x| ∂lam with hK
  have hK0 : 0 ≤ K := integral_nonneg fun x => abs_nonneg _
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set η := ε / (2 * (1 + K)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨g, hg1, hg2⟩ := (memLp_one_iff_integrable.2 hφ).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hη0).ne'
  have hgi : Integrable g lam := memLp_one_iff_integrable.1 hg2
  have hgL2 : MemLp g 2 lam := g.memLp_of_isFiniteMeasure 2 lam
  have hφg : Integrable (fun x => φ x - g x) lam := hφ.sub hgi
  have hd : ∫ x, |φ x - g x| ∂lam ≤ η := by
    have h1 : ∫ x, |φ x - g x| ∂lam = (eLpNorm (φ - ⇑g) 1 lam).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm]
      exact integral_norm_eq_lintegral_enorm hφg.1
    rw [h1]
    exact ENNReal.toReal_le_of_le_ofReal hη0.le hg1.le
  set c := ∫ y, φ y ∂lam with hc
  set c' := ∫ y, g y ∂lam with hc'
  have hcc : |c' - c| ≤ η := by
    rw [abs_sub_comm, hc, hc', ← integral_sub hφ hgi]
    exact (abs_integral_le_integral_abs).trans hd
  have hD : MemLp (fun x => g x - c' * h x) 2 lam := hgL2.sub (hh.const_mul c')
  set D := (eLpNorm (fun x => g x - c' * h x) 2 lam).toReal with hDdef
  have hdec : ∀ n : ℕ, ∫ x, |(transferFun Φ α)^[n] g x - c' * h x| ∂lam ≤ κ ^ n * D := by
    intro n
    have hle := eLpNorm_transferFun_iterate_sub_le hΦ hα hα0 hα1 hκ hh hfix hh1 hgL2 n
    have htop : ENNReal.ofReal (κ ^ n) * eLpNorm (fun x => g x - c' * h x) 2 lam ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD.2.ne
    have hm : MemLp (fun x => (transferFun Φ α)^[n] g x - c' * h x) 2 lam :=
      ⟨((integral_abs_transferFun_iterate_le hΦ hα hα0 hα1 hgi n).1.1.sub
        (hh.const_mul c').1), hle.trans_lt (lt_top_iff_ne_top.2 htop)⟩
    refine (integral_abs_le_toReal_eLpNorm_two hm).trans ?_
    refine (ENNReal.toReal_mono htop hle).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hκ0 n)]
  have htend : Tendsto (fun n : ℕ => κ ^ n * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const D
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero] at hNn ⊢
  have i1 := integral_abs_transferFun_iterate_le hΦ hα hα0 hα1 hφg n
  have i2 : Integrable (fun x => (transferFun Φ α)^[n] g x - c' * h x) lam :=
    (integral_abs_transferFun_iterate_le hΦ hα hα0 hα1 hgi n).1.sub (hhi.const_mul c')
  have hpt : ∀ x, |(transferFun Φ α)^[n] φ x - c * h x| ≤
      |(transferFun Φ α)^[n] (fun x => φ x - g x) x| +
        |(transferFun Φ α)^[n] g x - c' * h x| + |c' - c| * |h x| := by
    intro x
    have e := congrFun (transferFun_iterate_sub Φ α n φ g) x
    rw [← abs_mul]
    refine le_trans (le_of_eq ?_) (abs_add_three _ _ _)
    rw [e]
    congr 1
    ring
  have hbound : ∫ x, |(transferFun Φ α)^[n] φ x - c * h x| ∂lam ≤ η + κ ^ n * D + η * K := by
    calc ∫ x, |(transferFun Φ α)^[n] φ x - c * h x| ∂lam
        ≤ ∫ x, (|(transferFun Φ α)^[n] (fun x => φ x - g x) x| +
            |(transferFun Φ α)^[n] g x - c' * h x| + |c' - c| * |h x|) ∂lam :=
          integral_mono
            ((integral_abs_transferFun_iterate_le hΦ hα hα0 hα1 hφ n).1.sub
              (hhi.const_mul c)).abs
            ((i1.1.abs.add i2.abs).add (hhi.abs.const_mul _)) hpt
      _ = (∫ x, |(transferFun Φ α)^[n] (fun x => φ x - g x) x| ∂lam) +
            (∫ x, |(transferFun Φ α)^[n] g x - c' * h x| ∂lam) + |c' - c| * K := by
          have a1 : Integrable (fun x => |(transferFun Φ α)^[n] (fun x => φ x - g x) x| +
            |(transferFun Φ α)^[n] g x - c' * h x|) lam := i1.1.abs.add i2.abs
          rw [integral_add a1 (hhi.abs.const_mul _), integral_add i1.1.abs i2.abs,
            integral_const_mul]
      _ ≤ η + κ ^ n * D + η * K := by
          gcongr
          · exact i1.2.trans hd
          · exact hdec n
  have hηK : η + η * K = ε / 2 := by
    rw [hη]; field_simp
  rw [abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)]
  have := le_abs_self (κ ^ n * D)
  linarith

/-- **(5) Uniqueness of the fixed density in `L¹(λ)`**, with no positivity of the weights. -/
theorem fixedDensity_unique (hκ1 : κ < 1) {h : X → ℝ} (hh : MemLp h 2 lam)
    (hfix : transferFun Φ α h =ᵐ[lam] h) (hh1 : ∫ x, h x ∂lam = 1) {k : X → ℝ}
    (hk : Integrable k lam) (hkfix : transferFun Φ α k =ᵐ[lam] k) (hk1 : ∫ x, k x ∂lam = 1) :
    k =ᵐ[lam] h := by
  have ht := tendsto_integral_abs_transferFun_iterate_sub hΦ hα hα0 hα1 hκ hκ1 hh hfix hh1 hk
  have hconst : ∀ n : ℕ, ∫ x, |(transferFun Φ α)^[n] k x - (∫ y, k y ∂lam) * h x| ∂lam
      = ∫ x, |k x - h x| ∂lam := fun n => by
    refine integral_congr_ae ?_
    filter_upwards [transferFun_iterate_fixed hΦ hkfix n] with x hx
    rw [hx, hk1, one_mul]
  simp only [hconst] at ht
  have h0 := tendsto_nhds_unique ht tendsto_const_nhds
  have hint : Integrable (fun x => k x - h x) lam := hk.sub (hh.integrable one_le_two)
  have := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) hint.abs).1
    (tendsto_nhds_unique tendsto_const_nhds ht)
  filter_upwards [this] with x hx
  exact sub_eq_zero.1 (abs_eq_zero.1 hx)

/-! ### The moves are ergodic -/

/-- **(6) The gap makes the moves ergodic**: a set a.e.-invariant under every move is null or
conull. For `f = 𝟙_A − λ(A)`, `‖f‖² = ∫ f · P_α f dλ = ⟪L_α f, f⟫ ≤ κ ‖f‖²`. -/
theorem ergodic_moves_of_normGap (hκ1 : κ < 1) (A : Set X) (hA : MeasurableSet A)
    (hinv : ∀ i, Φ i ⁻¹' A =ᵐ[lam] A) : lam A = 0 ∨ lam Aᶜ = 0 := by
  set f : X → ℝ := fun x => A.indicator (fun _ => (1 : ℝ)) x - lam.real A with hf
  have hind : MemLp (A.indicator fun _ => (1 : ℝ)) 2 lam := (memLp_const 1).indicator hA
  have hfL : MemLp f 2 lam := hind.sub (memLp_const _)
  have hf0 : ∫ x, f x ∂lam = 0 := by
    rw [hf, integral_sub (hind.integrable one_le_two) (integrable_const _),
      integral_indicator_const _ hA]
    simp
  have hfi : ∀ i, (fun x => f (Φ i x)) =ᵐ[lam] f := fun i => by
    filter_upwards [hinv i] with x hx
    have hx' : Φ i x ∈ A ↔ x ∈ A := Iff.of_eq hx
    by_cases h1 : x ∈ A
    · simp only [hf, Set.indicator_of_mem h1, Set.indicator_of_mem (hx'.2 h1)]
    · simp only [hf, Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hx'.1 h1)]
  set F : L2Zero ℝ lam := ⟨hfL.toLp f, toLp_mem_L2Zero hfL hf0⟩ with hF
  have hFf : ((F : Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] f := hfL.coeFn_toLp
  have hnorm : ‖F‖ ^ 2 = ∫ x, f x * f x ∂lam := by
    rw [Submodule.coe_norm, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hFf] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
  have hin : ⟪transferOpW₀ hΦ hα hα0 hα1 F, F⟫_ℝ = ∫ x, f x * f x ∂lam := by
    rw [Submodule.coe_inner, MeasureTheory.L2.inner_def, coe_transferOpW₀_apply]
    have e1 : ∫ x, ⟪transferOpW hΦ hα (abs_weight_le_one hα0 hα1) (F : Lp ℝ 2 lam) x,
        (F : Lp ℝ 2 lam) x⟫_ℝ ∂lam = ∫ x, transferFun Φ α f x * f x ∂lam := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_transferOpW hΦ hα (abs_weight_le_one hα0 hα1) (F : Lp ℝ 2 lam),
        transferFun_congr_ae α hΦ hFf, hFf] with x h1 h2 h3
      rw [h1, h2, h3, real_inner_eq_re_inner, RCLike.inner_apply', RCLike.re_to_real]
      simp
    rw [e1, integral_transferFun_mul hΦ hα hα0 hα1 hfL hfL]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 hfi] with x hx
    simp only [hx]
    rw [← Finset.sum_mul, hα1, one_mul]
  have hgap := hκ.oneSidedGap F
  rw [RCLike.re_to_real, hin, ← hnorm] at hgap
  have hF0 : ‖F‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖F‖]
  have hF0' : (F : Lp ℝ 2 lam) = 0 := by
    have : F = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hF0)
    rw [this]; rfl
  have hfz : f =ᵐ[lam] 0 := by
    rw [hF0'] at hFf
    exact hFf.symm.trans (Lp.coeFn_zero ℝ 2 lam)
  by_contra hcon
  rw [not_or] at hcon
  have hfreq1 : ∃ᵐ x ∂lam, x ∈ A := frequently_ae_mem_iff.2 hcon.1
  have hfreq2 : ∃ᵐ x ∂lam, x ∈ Aᶜ := frequently_ae_mem_iff.2 hcon.2
  obtain ⟨x, hxA, hx⟩ := (hfreq1.and_eventually hfz).exists
  obtain ⟨y, hyA, hy⟩ := (hfreq2.and_eventually hfz).exists
  simp only [hf, Set.indicator_of_mem hxA, Pi.zero_apply] at hx
  simp only [hf, Set.indicator_of_notMem hyA, Pi.zero_apply] at hy
  linarith

omit hκ in
/-- `‖L_α 1 − 1‖₂ = ‖S_α − 1‖₂`. -/
theorem eLpNorm_weightPushSum_sub_one :
    eLpNorm (fun x => weightPushSum Φ α x - 1) 2 lam = ENNReal.ofReal
      ‖transferOpW hΦ hα (abs_weight_le_one hα0 hα1) (Lp.const 2 lam (1 : ℝ))
        - Lp.const 2 lam (1 : ℝ)‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  refine eLpNorm_congr_ae ?_
  have h1 := (coeFn_transferOpW hΦ hα (abs_weight_le_one hα0 hα1) (Lp.const 2 lam (1 : ℝ))).trans
    (transferFun_congr_ae α hΦ (Lp.coeFn_const 2 lam (1 : ℝ)))
  filter_upwards [h1, Lp.coeFn_const 2 lam (1 : ℝ),
    Lp.coeFn_sub (transferOpW hΦ hα (abs_weight_le_one hα0 hα1) (Lp.const 2 lam (1 : ℝ)))
      (Lp.const 2 lam (1 : ℝ))] with x hx1 hx2 hx3
  rw [hx3, Pi.sub_apply, hx1, hx2, weightPushSum_eq_transferFun_one]
  rfl

/-- **(3)–(4) The invariant density**: a measurable `h ≥ 0` in `L²(λ)` with `L_α h = h` a.e.,
`∫ h dλ = 1` and `‖h − 1‖₂ ≤ ‖S_α − 1‖₂ / (1 − κ)`. -/
theorem exists_fixedDensity (hκ1 : κ < 1) :
    ∃ h : X → ℝ, Measurable h ∧ (∀ x, 0 ≤ h x) ∧ MemLp h 2 lam ∧ transferFun Φ α h =ᵐ[lam] h ∧
      ∫ x, h x ∂lam = 1 ∧ eLpNorm (fun x => h x - 1) 2 lam ≤
        eLpNorm (fun x => weightPushSum Φ α x - 1) 2 lam / ENNReal.ofReal (1 - κ) := by
  obtain ⟨H, hH1, hH2, hH3⟩ := exists_fixed_transferOpW hΦ hα hα0 hα1 hκ hκ1
  have hHm : AEStronglyMeasurable H lam := Lp.aestronglyMeasurable H
  have hfixH : transferFun Φ α H =ᵐ[lam] H := by
    have := coeFn_transferOpW hΦ hα (abs_weight_le_one hα0 hα1) H
    rw [hH1] at this
    exact this.symm
  have hpos := fixedDensity_nonneg hΦ hα hα0 hα1 hκ hκ1 (Lp.memLp H) hfixH hH2
  set h : X → ℝ := fun x => max (hHm.mk H x) 0 with hh
  have hhH : h =ᵐ[lam] H := by
    filter_upwards [hpos, hHm.ae_eq_mk] with x h1 h2
    rw [hh]
    simp only
    rw [← h2, max_eq_left h1]
  refine ⟨h, hHm.stronglyMeasurable_mk.measurable.max measurable_const, fun x => le_max_right _ _,
    (memLp_congr_ae hhH).2 (Lp.memLp H),
    (transferFun_congr_ae α hΦ hhH).trans (hfixH.trans hhH.symm),
    (integral_congr_ae hhH).trans hH2, ?_⟩
  have e : (fun x => h x - 1) =ᵐ[lam] (H - Lp.const 2 lam (1 : ℝ) : Lp ℝ 2 lam) := by
    filter_upwards [hhH, Lp.coeFn_sub H (Lp.const 2 lam (1 : ℝ)),
      Lp.coeFn_const 2 lam (1 : ℝ)] with x h1 h2 h3
    rw [h2, Pi.sub_apply, h1, h3]
    rfl
  rw [eLpNorm_congr_ae e, eLpNorm_weightPushSum_sub_one hΦ hα hα0 hα1,
    ← ENNReal.ofReal_div_of_pos (sub_pos.2 hκ1),
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (H - Lp.const 2 lam (1 : ℝ))), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal hH3

end Gap

/-! ### The kernel form -/

section Kernel

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} [IsProbabilityMeasure lam] {p : ℕ}
  {Φ : Fin p → X ≃ᵐ X} {α : Fin p → X → ℝ} {π : Kernel X X}

omit [IsProbabilityMeasure lam] in
/-- `λ̂ = hλ` is a probability when `h ≥ 0` has mean `1`. -/
theorem isProbabilityMeasure_withDensity_of_integral_eq_one {h : X → ℝ} (hh0 : ∀ x, 0 ≤ h x)
    (hhi : Integrable h lam) (hh1 : ∫ x, h x ∂lam = 1) :
    IsProbabilityMeasure (lam.withDensity fun x => ENNReal.ofReal (h x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hhi (ae_of_all _ hh0), hh1, ENNReal.ofReal_one]

/-- **(5) Uniqueness among all invariant probabilities `≪ λ`** under a norm gap of `L_α`, with no
positivity of the weights and no `L²` hypothesis on the competitor. -/
theorem IsEGFPolicy.eq_withDensity_of_invariant_of_normGap
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {κ : ℝ}
    (hκ : NormGap (transferOpW₀ hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum) κ)
    (hκ1 : κ < 1) {h : X → ℝ} (hh : MemLp h 2 lam) (hfix : transferFun Φ α h =ᵐ[lam] h)
    (hh1 : ∫ x, h x ∂lam = 1) {μ : Measure X} [IsProbabilityMeasure μ] (hμ : μ.bind π = μ)
    (hμl : μ ≪ lam) : μ = lam.withDensity fun x => ENNReal.ofReal (h x) := by
  set k : X → ℝ := fun x => (μ.rnDeriv lam x).toReal with hk
  have hkm : Measurable k := (Measure.measurable_rnDeriv μ lam).ennreal_toReal
  have hwd : lam.withDensity (fun x => ENNReal.ofReal (k x)) = μ := by
    conv_rhs => rw [← Measure.withDensity_rnDeriv_eq μ lam hμl]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ lam] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hkfix : transferFun Φ α k =ᵐ[lam] k :=
    (hπ.bind_withDensity_ofReal_eq_self_iff hΦ hkm fun x => ENNReal.toReal_nonneg).1
      (by rw [hwd, hμ])
  have hk1 : ∫ x, k x ∂lam = 1 := by
    rw [hk, Measure.integral_toReal_rnDeriv hμl, probReal_univ]
  have hkh := fixedDensity_unique hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum hκ hκ1 hh
    hfix hh1 Measure.integrable_toReal_rnDeriv hkfix hk1
  rw [← hwd]
  refine withDensity_congr_ae ?_
  filter_upwards [hkh] with x hx
  exact congrArg ENNReal.ofReal hx

/-- **(7) Decay of the paper's iterates in `L²(λ)`** under a norm gap of `L_α`. -/
theorem IsEGFPolicy.eLpNorm_transfer_sub_le_of_normGap
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {κ : ℝ}
    (hκ : NormGap (transferOpW₀ hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum) κ)
    {h : X → ℝ} (hh : MemLp h 2 lam) (hfix : transferFun Φ α h =ᵐ[lam] h)
    (hh1 : ∫ x, h x ∂lam = 1) {φ : X → ℝ} (hφ : MemLp φ 2 lam) (n : ℕ) :
    eLpNorm (fun x => transfer π lam n φ x - (∫ y, φ y ∂lam) * h x) 2 lam ≤
      ENNReal.ofReal (κ ^ n) * eLpNorm (fun x => φ x - (∫ y, φ y ∂lam) * h x) 2 lam := by
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (eLpNorm_transferFun_iterate_sub_le hΦ
    hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum hκ hh hfix hh1 hφ n)
  filter_upwards [hπ.transfer_ae_iterate hΦ n hφ.1.aemeasurable] with x hx
  rw [hx]

/-- **(8) The mixing coefficients under a bounded density**: if `λ̂ ≤ M λ` then
`γₙ ≤ M κ^{2n}`. -/
theorem IsEGFPolicy.mixingCoeff_le_of_normGap
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {κ : ℝ}
    (hκ : NormGap (transferOpW₀ hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum) κ)
    {lamHat : Measure X} {M : ℝ} (hM : lamHat ≤ ENNReal.ofReal M • lam) (n : ℕ) :
    mixingCoeff π lam lamHat n ≤ ENNReal.ofReal (M * κ ^ (2 * n)) := by
  have hκ0 : 0 ≤ κ := (norm_nonneg
    (transferOpW₀ hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum)).trans hκ
  refine iSup₂_le fun φ hφ => ?_
  have h1 : eLpNorm (transfer π lam n φ) 2 lam ≤ ENNReal.ofReal (κ ^ n) := by
    rw [eLpNorm_congr_ae (hπ.transfer_ae_iterate hΦ n hφ.1.1.aemeasurable)]
    have := eLpNorm_transferFun_iterate_le hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum
      hκ hφ.1 hφ.2.2 n
    rwa [hφ.2.1, mul_one] at this
  calc ∫⁻ s, ENNReal.ofReal (transfer π lam n φ s ^ 2) ∂lamHat
      ≤ ∫⁻ s, ENNReal.ofReal (transfer π lam n φ s ^ 2) ∂(ENNReal.ofReal M • lam) :=
        lintegral_mono' hM le_rfl
    _ = ENNReal.ofReal M * eLpNorm (transfer π lam n φ) 2 lam ^ 2 := by
        rw [lintegral_smul_measure, smul_eq_mul, eLpNorm_two_sq_eq_lintegral]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (κ ^ n) ^ 2 := by gcongr
    _ = ENNReal.ofReal (M * κ ^ (2 * n)) := by
        rw [← ENNReal.ofReal_pow (pow_nonneg hκ0 n), ← ENNReal.ofReal_mul' (by positivity),
          ← pow_mul, mul_comm n 2]

omit [IsProbabilityMeasure lam] in
/-- `h ≤ M` a.e. gives `hλ ≤ M λ`. -/
theorem withDensity_ofReal_le_smul {h : X → ℝ} {M : ℝ} (hM : ∀ᵐ x ∂lam, h x ≤ M) :
    lam.withDensity (fun x => ENNReal.ofReal (h x)) ≤ ENNReal.ofReal M • lam := by
  rw [← withDensity_const]
  exact withDensity_mono (hM.mono fun x hx => ENNReal.ofReal_le_ofReal hx)

/-- A geometric bound makes the coefficients summable. -/
theorem IsEGFPolicy.tsum_mixingCoeff_ne_top_of_normGap
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {κ : ℝ}
    (hκ : NormGap (transferOpW₀ hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum) κ)
    (hκ1 : κ < 1) {lamHat : Measure X} {M : ℝ} (hM : lamHat ≤ ENNReal.ofReal M • lam) :
    ∑' n, mixingCoeff π lam lamHat n ≠ ∞ := by
  have hκ0 : 0 ≤ κ := (norm_nonneg
    (transferOpW₀ hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum)).trans hκ
  have hs : Summable fun n : ℕ => M * κ ^ (2 * n) := by
    simp_rw [pow_mul]
    exact (summable_geometric_of_lt_one (sq_nonneg κ) (by nlinarith)).mul_left M
  exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum fun n => hπ.mixingCoeff_le_of_normGap hΦ hκ hM n)

/-! ## The near-constant class -/

/-- **(3)–(5), (7) The near-constant theorem** (SYNTHESIS Q5, B9). Let the
constant weights `w` (`∑ᵢ wᵢ = 1`) have a norm gap `‖P_w|L²₀(λ)‖ ≤ ρ`, let `|αᵢ − wᵢ| ≤ δᵢ` a.e. and
`ρ + δ < 1`, `δ = ∑ᵢ δᵢ`. Then there is a measurable `h ≥ 0` with
`‖h − 1‖_{L²(λ)} ≤ δ/(1 − ρ − δ)` such that `λ̂ = hλ` is a `π`-invariant probability, the only one
`≪ λ`, and `‖φπⁿ − (∫φ dλ) h‖_{L²(λ)} ≤ (ρ + δ)ⁿ ‖φ − (∫φ dλ) h‖_{L²(λ)}` for every `φ ∈ L²(λ)`.
The weights may vanish. -/
theorem IsEGFPolicy.nearConst_invariant (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {w δ : Fin p → ℝ} (hw1 : ∑ i, w i = 1)
    (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i) {ρ : ℝ} (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ)
    (hlt : ρ + ∑ i, δ i < 1) :
    ∃ h : X → ℝ, Measurable h ∧ (∀ x, 0 ≤ h x) ∧ MemLp h 2 lam ∧ ∫ x, h x ∂lam = 1 ∧
      eLpNorm (fun x => h x - 1) 2 lam ≤ ENNReal.ofReal ((∑ i, δ i) / (1 - ρ - ∑ i, δ i)) ∧
      IsProbabilityMeasure (lam.withDensity fun x => ENNReal.ofReal (h x)) ∧
      (lam.withDensity fun x => ENNReal.ofReal (h x)).bind π
        = lam.withDensity (fun x => ENNReal.ofReal (h x)) ∧
      (∀ μ : Measure X, IsProbabilityMeasure μ → μ.bind π = μ → μ ≪ lam →
        μ = lam.withDensity fun x => ENNReal.ofReal (h x)) ∧
      ∀ φ : X → ℝ, MemLp φ 2 lam → ∀ n : ℕ,
        eLpNorm (fun x => transfer π lam n φ x - (∫ y, φ y ∂lam) * h x) 2 lam ≤
          ENNReal.ofReal ((ρ + ∑ i, δ i) ^ n) *
            eLpNorm (fun x => φ x - (∫ y, φ y ∂lam) * h x) 2 lam := by
  have hα := hπ.measurable_weight
  have hα0 := hπ.weight_nonneg
  have hα1 := hπ.weight_sum
  have hκ := normGap_transferOpW₀ hΦ hα hα0 hα1 hδ hρ
  obtain ⟨h, hm, h0, hL, hfix, h1, hb⟩ := exists_fixedDensity hΦ hα hα0 hα1 hκ hlt
  refine ⟨h, hm, h0, hL, h1, hb.trans ?_,
    isProbabilityMeasure_withDensity_of_integral_eq_one h0 (hL.integrable one_le_two) h1,
    (hπ.bind_withDensity_ofReal_eq_self_iff hΦ hm h0).2 hfix,
    fun μ hμ hinv hac => hπ.eq_withDensity_of_invariant_of_normGap hΦ hκ hlt hL hfix h1 hinv hac,
    fun φ hφ n => hπ.eLpNorm_transfer_sub_le_of_normGap hΦ hκ hL hfix h1 hφ n⟩
  rw [eLpNorm_weightPushSum_sub_one hΦ hα hα0 hα1, ← ENNReal.ofReal_div_of_pos (sub_pos.2 hlt),
    sub_sub]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sub_pos.2 hlt).le)
  set o : Lp ℝ 2 lam := Lp.const 2 lam (1 : ℝ) with ho
  have hfixo : ContinuousLinearMap.adjoint (markovOp ℝ w hΦ) o = o := by
    rw [adjoint_markovOp]
    exact markovOp_const_of_sum_eq_one _ hw1 1
  have ho1 : ‖o‖ = 1 := by
    have e := Lp.norm_const' (p := 2) (μ := lam) (c := (1 : ℝ)) two_ne_zero ENNReal.ofNat_ne_top
    exact e.trans (by simp)
  have := norm_transferOpW_sub_apply_le hΦ hα (abs_weight_le_one hα0 hα1) hδ o
  rwa [hfixo, ho1, mul_one] at this

/-- **(6) Equivalence, ergodicity and Theorem B.1 for the near-constant class**: with weights
positive a.e., every invariant probability `λ̂ ≪ λ` is equivalent to `λ`, `π` is ergodic for it, and
`π` is universal for `λ`. No ergodicity of the moves is assumed: the gap gives it. -/
theorem IsEGFPolicy.nearConst_universal (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {w δ : Fin p → ℝ} (hw1 : ∑ i, w i = 1)
    (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i) {ρ : ℝ} (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ)
    (hlt : ρ + ∑ i, δ i < 1) (hpos : ∀ i, ∀ᵐ x ∂lam, 0 < α i x) :
    (∃ lamHat : Measure X, IsProbabilityMeasure lamHat ∧ lamHat.bind π = lamHat ∧ lamHat ≪ lam ∧
        lam ≪ lamHat ∧ IsKernelErgodic π lamHat) ∧
      (∀ lamHat : Measure X, IsProbabilityMeasure lamHat → lamHat.bind π = lamHat →
        lamHat ≪ lam → lam ≪ lamHat ∧ IsKernelErgodic π lamHat) ∧
      IsUniversalPolicy lam π := by
  have hκ := normGap_transferOpW₀ hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum hδ hρ
  have herg := ergodic_moves_of_normGap hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum
    hκ hlt
  have hall : ∀ lamHat : Measure X, IsProbabilityMeasure lamHat → lamHat.bind π = lamHat →
      lamHat ≪ lam → lam ≪ lamHat ∧ IsKernelErgodic π lamHat := fun lamHat hP hinv hac =>
    ⟨hπ.absolutelyContinuous_of_invariant hΦ hpos herg hinv hac (IsProbabilityMeasure.ne_zero _),
      hπ.isKernelErgodic_of_invariant hΦ hpos herg hinv hac (IsProbabilityMeasure.ne_zero _)⟩
  obtain ⟨h, -, -, -, -, -, hP, hinv, -, -⟩ := hπ.nearConst_invariant hΦ hw1 hδ hρ hlt
  have hac : (lam.withDensity fun x => ENNReal.ofReal (h x)) ≪ lam :=
    withDensity_absolutelyContinuous _ _
  exact ⟨⟨_, hP, hinv, hac, hall _ hP hinv hac⟩, hall,
    hπ.isUniversalPolicy_of_invariant hΦ hpos herg hinv hac (IsProbabilityMeasure.ne_zero _)⟩

omit [IsProbabilityMeasure lam] in
/-- `δᵢ < wᵢ` makes the weights positive a.e. -/
theorem nearConst_pos_of_lt {w δ : Fin p → ℝ} (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i)
    (hδw : ∀ i, δ i < w i) (i : Fin p) : ∀ᵐ x ∂lam, 0 < α i x := by
  filter_upwards [hδ i] with x hx
  have := (abs_le.1 hx).1
  linarith [hδw i]

/-- **(8) Summable `L²`-mixing for the near-constant class, under an `L^∞` bound**: for an
invariant probability `λ̂ = hλ` with `h ≤ M` a.e., `γₙ ≤ M (ρ + δ)^{2n}`; with weights positive
a.e., `π` is summably `L²`-mixing (`def:summably_mixing`). -/
theorem IsEGFPolicy.nearConst_mixing (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {w δ : Fin p → ℝ}
    (hδ : ∀ i, ∀ᵐ x ∂lam, |α i x - w i| ≤ δ i) {ρ : ℝ} (hρ : NormGap (markovOp₀ ℝ w hΦ) ρ)
    {h : X → ℝ} {M : ℝ} (hM : ∀ᵐ x ∂lam, h x ≤ M) :
    (∀ n, mixingCoeff π lam (lam.withDensity fun x => ENNReal.ofReal (h x)) n ≤
        ENNReal.ofReal (M * (ρ + ∑ i, δ i) ^ (2 * n))) ∧
      (ρ + ∑ i, δ i < 1 → (∀ i, ∀ᵐ x ∂lam, 0 < α i x) →
        IsProbabilityMeasure (lam.withDensity fun x => ENNReal.ofReal (h x)) →
        (lam.withDensity fun x => ENNReal.ofReal (h x)).bind π
          = lam.withDensity (fun x => ENNReal.ofReal (h x)) → IsSummablyL2Mixing π lam) := by
  have hκ := normGap_transferOpW₀ hΦ hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum hδ hρ
  refine ⟨fun n => hπ.mixingCoeff_le_of_normGap hΦ hκ (withDensity_ofReal_le_smul hM) n,
    fun hlt hpos hP hinv => ?_⟩
  exact hπ.isSummablyL2Mixing_of_invariant hΦ hpos (ergodic_moves_of_normGap hΦ
    hπ.measurable_weight hπ.weight_nonneg hπ.weight_sum hκ hlt) hinv
    (withDensity_absolutelyContinuous _ _) (IsProbabilityMeasure.ne_zero _)
    (hπ.tsum_mixingCoeff_ne_top_of_normGap hΦ hκ hlt (withDensity_ofReal_le_smul hM))

end Kernel

/-! ## A concrete instance on `ZMod 3`: `ρ = 1/2`, `δ = 1/4`, non-constant weights -/

namespace NearConstZMod3

/-- `q = (1/2, 1/2, 3/8)` at `(0, 1, 2)`: the weight of `x ↦ x + 1`; `x ↦ x − 1` has `1 − q`. -/
def q : ZMod 3 → ℝ := fun x => if x = 2 then 3 / 8 else 1 / 2

/-- The constant weights `(1/2, 1/2)`. -/
def w : Fin 2 → ℝ := fun _ => 1 / 2

/-- The deviations `(1/8, 1/8)`, so that `δ = 1/4`. -/
def dev : Fin 2 → ℝ := fun _ => 1 / 8

/-- `3/8 ≤ q ≤ 1/2`. -/
theorem q_mem (x : ZMod 3) : 3 / 8 ≤ q x ∧ q x ≤ 1 / 2 := by
  unfold q; split_ifs <;> norm_num

/-- The weights are positive. -/
theorem weights_pos : ∀ i x, 0 < AlphaCycle3.weights q i x := by
  intro i x
  have := q_mem x
  fin_cases i
  · change 0 < q x; linarith
  · change 0 < 1 - q x; linarith

/-- **The policy** `π(x) = q(x) δ_{x+1} + (1 − q(x)) δ_{x−1}`. -/
def policy : Kernel (ZMod 3) (ZMod 3) :=
  egfKernel (fun i => ⇑(AlphaCycle3.moves i)) (AlphaCycle3.weights q)
    (fun i => (AlphaCycle3.moves i).measurable) fun _ => measurable_of_countable _

/-- An EGF policy (`main.tex:219`). -/
theorem isEGFPolicy_policy :
    IsEGFPolicy policy (fun i => ⇑(AlphaCycle3.moves i)) (AlphaCycle3.weights q) :=
  isEGFPolicy_egfKernel _ _ _ _ (fun i x => (weights_pos i x).le) (AlphaCycle3.weights_sum q)

/-- `∑ᵢ wᵢ = 1`. -/
theorem w_sum : ∑ i, w i = 1 := by simp [w]

/-- `|αᵢ − wᵢ| ≤ 1/8` everywhere. -/
theorem abs_weights_sub_le : ∀ i x, |AlphaCycle3.weights q i x - w i| ≤ dev i := by
  intro i x
  have := q_mem x
  fin_cases i
  · change |q x - 1 / 2| ≤ 1 / 8; rw [abs_le]; constructor <;> linarith
  · change |1 - q x - 1 / 2| ≤ 1 / 8; rw [abs_le]; constructor <;> linarith

/-- `δ = 1/4`. -/
theorem dev_sum : ∑ i, dev i = 1 / 4 := by simp [dev]; norm_num

/-- **`P_w = −1/2` on `L²₀(λ)`**, so `‖P_w|L²₀‖ ≤ 1/2`: `(f(x+1) + f(x−1))/2 = −f(x)/2` for a
mean-zero `f`. -/
theorem normGap_markovOp₀ :
    NormGap (markovOp₀ ℝ w AlphaCycle3.measurePreserving_moves) (1 / 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => ?_
  rw [Submodule.coe_norm, Submodule.coe_norm]
  set F : Lp ℝ 2 Cycle3.lam := (f : Lp ℝ 2 Cycle3.lam) with hF
  refine Lp.norm_le_mul_norm_of_ae_le_mul (Cycle3.ae_lam_iff.2 fun x => ?_)
  have hmean : F 0 + F 1 + F 2 = 0 := by
    have h := mem_L2Zero_iff.1 f.2
    rw [Cycle3.integral_lam] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (inv_ne_zero (by norm_num))
    · exact h
  have h1 := Cycle3.ae_lam_iff.1 (coeFn_markovOp w AlphaCycle3.measurePreserving_moves F) x
  have h2 : ((markovOp₀ ℝ w AlphaCycle3.measurePreserving_moves f : L2Zero ℝ Cycle3.lam) :
      Lp ℝ 2 Cycle3.lam) x = -(1 / 2) * F x := by
    rw [coe_markovOp₀_apply, ← hF, h1]
    beta_reduce
    rw [Fin.sum_univ_two, AlphaCycle3.moves_zero_apply, AlphaCycle3.moves_one_apply]
    simp only [w, RCLike.ofReal_real_eq_id, id_eq]
    rcases AlphaCycle3.zmod3_cases x with rfl | rfl | rfl
    · have e1 : (0 : ZMod 3) + 1 = 1 := rfl
      have e2 : (0 : ZMod 3) - 1 = 2 := by decide
      rw [e1, e2]; linear_combination (1 / 2 : ℝ) * hmean
    · have e1 : (1 : ZMod 3) + 1 = 2 := rfl
      have e2 : (1 : ZMod 3) - 1 = 0 := by decide
      rw [e1, e2]; linear_combination (1 / 2 : ℝ) * hmean
    · have e1 : (2 : ZMod 3) + 1 = 0 := rfl
      have e2 : (2 : ZMod 3) - 1 = 1 := by decide
      rw [e1, e2]; linear_combination (1 / 2 : ℝ) * hmean
  rw [h2, norm_mul]
  norm_num

/-- `ρ + δ = 3/4 < 1`. -/
theorem gap_lt : (1 / 2 : ℝ) + ∑ i, dev i < 1 := by rw [dev_sum]; norm_num

/-- The weights are not constant. -/
theorem q_not_const : q 0 ≠ q 2 := by
  simp (config := {decide := true}) [q]
  norm_num

/-- `λ` is not invariant, so this instance is outside the `λ`-preserving class. -/
theorem bind_policy_ne : Cycle3.lam.bind policy ≠ Cycle3.lam := fun h =>
  q_not_const ((AlphaCycle3.isLambdaPreserving_iff q).1
    ((isEGFPolicy_policy.invariant_iff_isLambdaPreserving
      AlphaCycle3.measurePreserving_moves).1 h) 0 2)

/-- The invariant density `h = (11/12, 13/12, 1)`. -/
def h : ZMod 3 → ℝ := fun x => if x = 0 then 11 / 12 else if x = 1 then 13 / 12 else 1

/-- `0 ≤ h ≤ 13/12`. -/
theorem h_mem (x : ZMod 3) : 0 ≤ h x ∧ h x ≤ 13 / 12 := by
  unfold h; split_ifs <;> norm_num

/-- `L_α h = h`. -/
theorem transferFun_h : transferFun AlphaCycle3.moves (AlphaCycle3.weights q) h = h := by
  funext x
  rw [transferFun, Fin.sum_univ_two, AlphaCycle3.moves_zero_symm, AlphaCycle3.moves_one_symm]
  change q (x - 1) * h (x - 1) + (1 - q (x + 1)) * h (x + 1) = h x
  rcases AlphaCycle3.zmod3_cases x with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [q, h] <;> norm_num

/-- `∫ h dλ = 1`. -/
theorem integral_h : ∫ x, h x ∂Cycle3.lam = 1 := by
  rw [Cycle3.integral_lam]
  simp (config := {decide := true}) [h]
  norm_num

/-- `λ̂ = hλ`. -/
def lamHat : Measure (ZMod 3) := Cycle3.lam.withDensity fun x => ENNReal.ofReal (h x)

/-- `λ̂` is a probability. -/
instance isProbabilityMeasure_lamHat : IsProbabilityMeasure lamHat :=
  isProbabilityMeasure_withDensity_of_integral_eq_one (fun x => (h_mem x).1)
    ((MemLp.of_discrete (p := 1)).integrable le_rfl) integral_h

/-- `λ̂π = λ̂`. -/
theorem bind_policy_lamHat : lamHat.bind policy = lamHat :=
  (isEGFPolicy_policy.bind_withDensity_ofReal_eq_self_iff AlphaCycle3.measurePreserving_moves
    (measurable_of_countable _) fun x => (h_mem x).1).2 (by rw [transferFun_h])

/-- **The witness, bundled**: on `ZMod 3` with the moves `±1`, every hypothesis of the near-constant
theorem holds with `ρ = 1/2`, `δ = 1/4` and non-constant positive weights, `λ` is not invariant, and
the conclusions follow: `λ̂ = (11/12, 13/12, 1) λ` is the unique invariant probability `≪ λ`, the
policy is ergodic for it and universal, `γₙ ≤ (13/12)(3/4)^{2n}`, and it is summably
`L²`-mixing. -/
theorem witness :
    IsEGFPolicy policy (fun i => ⇑(AlphaCycle3.moves i)) (AlphaCycle3.weights q) ∧
      AlphaCycle3.weights q 0 0 ≠ AlphaCycle3.weights q 0 2 ∧
      (∀ i x, 0 < AlphaCycle3.weights q i x) ∧ ∑ i, w i = 1 ∧
      (∀ i x, |AlphaCycle3.weights q i x - w i| ≤ dev i) ∧
      NormGap (markovOp₀ ℝ w AlphaCycle3.measurePreserving_moves) (1 / 2) ∧
      (1 / 2 : ℝ) + ∑ i, dev i = 3 / 4 ∧ Cycle3.lam.bind policy ≠ Cycle3.lam ∧
      IsProbabilityMeasure lamHat ∧ lamHat.bind policy = lamHat ∧
      (∀ μ : Measure (ZMod 3), IsProbabilityMeasure μ → μ.bind policy = μ → μ ≪ Cycle3.lam →
        μ = lamHat) ∧
      Cycle3.lam ≪ lamHat ∧ IsKernelErgodic policy lamHat ∧ IsUniversalPolicy Cycle3.lam policy ∧
      (∀ n, mixingCoeff policy Cycle3.lam lamHat n ≤
        ENNReal.ofReal (13 / 12 * (3 / 4) ^ (2 * n))) ∧ IsSummablyL2Mixing policy Cycle3.lam := by
  have hdev : ∀ i, ∀ᵐ x ∂Cycle3.lam, |AlphaCycle3.weights q i x - w i| ≤ dev i := fun i =>
    ae_of_all _ (abs_weights_sub_le i)
  have hpos : ∀ i, ∀ᵐ x ∂Cycle3.lam, 0 < AlphaCycle3.weights q i x := fun i =>
    ae_of_all _ (weights_pos i)
  have hsum : (1 / 2 : ℝ) + ∑ i, dev i = 3 / 4 := by rw [dev_sum]; norm_num
  have hac : lamHat ≪ Cycle3.lam := withDensity_absolutelyContinuous _ _
  obtain ⟨h', -, -, -, -, -, -, -, huniq, -⟩ := isEGFPolicy_policy.nearConst_invariant
    AlphaCycle3.measurePreserving_moves w_sum hdev normGap_markovOp₀ gap_lt
  obtain ⟨-, hall, huniv⟩ := isEGFPolicy_policy.nearConst_universal
    AlphaCycle3.measurePreserving_moves w_sum hdev normGap_markovOp₀ gap_lt hpos
  obtain ⟨hmix, hsm⟩ := isEGFPolicy_policy.nearConst_mixing (h := h) (M := 13 / 12)
    AlphaCycle3.measurePreserving_moves hdev normGap_markovOp₀ (ae_of_all _ fun x => (h_mem x).2)
  rw [hsum] at hmix
  have hE := hall lamHat inferInstance bind_policy_lamHat hac
  exact ⟨isEGFPolicy_policy, q_not_const, weights_pos, w_sum, abs_weights_sub_le,
    normGap_markovOp₀, hsum, bind_policy_ne, inferInstance, bind_policy_lamHat,
    fun μ hμ hinv hμl => (huniq μ hμ hinv hμl).trans
      (huniq lamHat inferInstance bind_policy_lamHat hac).symm,
    hE.1, hE.2, huniv, hmix, hsm gap_lt hpos isProbabilityMeasure_lamHat bind_policy_lamHat⟩

end NearConstZMod3

/-! ## Positivity of the weights is needed in (6) -/

namespace NearConstVanishing

/-- The weight of `x ↦ x`: `(1/3, 1/2, 1/2)`. -/
def stay (x : ZMod 3) : ℝ := if x = 0 then 1 / 3 else 1 / 2

/-- The weight of `x ↦ x + 1`: `(1/3, 1/2, 0)`. -/
def up (x : ZMod 3) : ℝ := if x = 0 then 1 / 3 else if x = 1 then 1 / 2 else 0

/-- The weight of `x ↦ x − 1`: `(1/3, 0, 1/2)`. -/
def down (x : ZMod 3) : ℝ := if x = 0 then 1 / 3 else if x = 1 then 0 else 1 / 2

/-- The weights: `0` is entered only from itself. -/
def weights : Fin 3 → ZMod 3 → ℝ := ![stay, up, down]

/-- The deviations `(1/6, 1/3, 1/3)` from `(1/3, 1/3, 1/3)`. -/
def dev : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 3]

/-- The weights are non-negative. -/
theorem weights_nonneg : ∀ i x, 0 ≤ weights i x := by
  intro i x
  fin_cases i
  · change 0 ≤ stay x; unfold stay; split_ifs <;> norm_num
  · change 0 ≤ up x; unfold up; split_ifs <;> norm_num
  · change 0 ≤ down x; unfold down; split_ifs <;> norm_num

/-- The weights sum to `1`. -/
theorem weights_sum (x : ZMod 3) : ∑ i, weights i x = 1 := by
  rw [Fin.sum_univ_three]
  change stay x + up x + down x = 1
  unfold stay up down
  split_ifs <;> norm_num

/-- `|αᵢ − 1/3| ≤ δᵢ`. -/
theorem abs_weights_sub_le :
    ∀ i x, |weights i x - LambdaPreservingZMod3.w i| ≤ dev i := by
  intro i x
  fin_cases i
  · change |stay x - 1 / 3| ≤ 1 / 6; unfold stay; split_ifs <;> norm_num [abs_le]
  · change |up x - 1 / 3| ≤ 1 / 3; unfold up; split_ifs <;> norm_num [abs_le]
  · change |down x - 1 / 3| ≤ 1 / 3; unfold down; split_ifs <;> norm_num [abs_le]

/-- `δ = 5/6`. -/
theorem dev_sum : ∑ i, dev i = 5 / 6 := by
  rw [Fin.sum_univ_three]
  change (1 / 6 : ℝ) + 1 / 3 + 1 / 3 = 5 / 6
  norm_num

/-- The policy. -/
def policy : Kernel (ZMod 3) (ZMod 3) :=
  egfKernel (fun i => ⇑(LambdaPreservingZMod3.moves i)) weights
    (fun i => (LambdaPreservingZMod3.moves i).measurable) fun _ => measurable_of_countable _

/-- An EGF policy, with weights that vanish at some states. -/
theorem isEGFPolicy_policy :
    IsEGFPolicy policy (fun i => ⇑(LambdaPreservingZMod3.moves i)) weights :=
  isEGFPolicy_egfKernel _ _ _ _ weights_nonneg weights_sum

/-- The invariant density `(0, 3/2, 3/2)`. -/
def h : ZMod 3 → ℝ := fun x => if x = 0 then 0 else 3 / 2

/-- `h ≥ 0`. -/
theorem h_nonneg (x : ZMod 3) : 0 ≤ h x := by unfold h; split_ifs <;> norm_num

/-- `L_α h = h`. -/
theorem transferFun_h : transferFun LambdaPreservingZMod3.moves weights h = h := by
  funext x
  rw [transferFun, Fin.sum_univ_three, LambdaPreservingZMod3.moves_zero_symm,
    LambdaPreservingZMod3.moves_one_symm, LambdaPreservingZMod3.moves_two_symm]
  change stay x * h x + up (x - 1) * h (x - 1) + down (x + 1) * h (x + 1) = h x
  rcases AlphaCycle3.zmod3_cases x with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [stay, up, down, h] <;> norm_num

/-- `λ̂ = hλ`, which does not charge `0`. -/
def lamHat : Measure (ZMod 3) := Cycle3.lam.withDensity fun x => ENNReal.ofReal (h x)

/-- `λ̂` is a probability. -/
instance isProbabilityMeasure_lamHat : IsProbabilityMeasure lamHat := by
  refine isProbabilityMeasure_withDensity_of_integral_eq_one h_nonneg
    ((MemLp.of_discrete (p := 1)).integrable le_rfl) ?_
  rw [Cycle3.integral_lam]
  simp (config := {decide := true}) [h]

/-- `λ̂π = λ̂`. -/
theorem bind_policy_lamHat : lamHat.bind policy = lamHat :=
  (isEGFPolicy_policy.bind_withDensity_ofReal_eq_self_iff
    LambdaPreservingZMod3.measurePreserving_moves
    (measurable_of_countable _) h_nonneg).2 (by rw [transferFun_h])

/-- `λ̂{0} = 0`. -/
theorem lamHat_zero : lamHat {0} = 0 := by
  rw [lamHat, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
  simp [h]

/-- `λ` is not `≪ λ̂`. -/
theorem not_ac : ¬ Cycle3.lam ≪ lamHat := fun hac => by
  have h0 := hac lamHat_zero
  rw [Cycle3.lam_singleton] at h0
  exact (ENNReal.inv_pos.2 (by norm_num)).ne' h0

/-- `π(x, {0}) ≤ 𝟙_{0}(x)`: `0` is entered only from itself. -/
theorem policy_zero_le (x : ZMod 3) : policy x {0} ≤ ({0} : Set (ZMod 3)).indicator 1 x := by
  haveI := isEGFPolicy_policy.isMarkovKernel
  by_cases hx : x = 0
  · subst hx
    simpa using prob_le_one
  · rw [isEGFPolicy_policy.apply_set x (measurableSet_singleton _), Fin.sum_univ_three,
      LambdaPreservingZMod3.moves_zero_apply, LambdaPreservingZMod3.moves_one_apply,
      LambdaPreservingZMod3.moves_two_apply]
    change ENNReal.ofReal (stay x) * _ + ENNReal.ofReal (up x) * _ + ENNReal.ofReal (down x) * _ ≤ _
    rcases AlphaCycle3.zmod3_cases x with rfl | rfl | rfl
    · exact absurd rfl hx
    · simp (config := {decide := true}) [up, down, Set.indicator]
    · simp (config := {decide := true}) [up, down, Set.indicator]

/-- **The policy is not universal**: no flow brings mass to `0`. -/
theorem not_isUniversalPolicy : ¬ IsUniversalPolicy Cycle3.lam policy := by
  intro hU
  have hacd : ∀ a : ZMod 3, Measure.dirac a ≪ Cycle3.lam := fun a =>
    Measure.AbsolutelyContinuous.mk fun s _ h0 => by
      have hs : s = ∅ := by
        have h1 : ∀ᵐ x ∂Cycle3.lam, x ∉ s := measure_eq_zero_iff_ae_notMem.mp h0
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        exact Cycle3.ae_lam_iff.mp h1 x
      rw [hs, measure_empty]
  obtain ⟨fout, -, -, hL, hlt⟩ := hU (Measure.dirac 1) (Measure.dirac 0) inferInstance
    inferInstance (hacd 1) (hacd 0) 1 one_pos
  set F := Cycle3.lam.withDensity fun s => ENNReal.ofReal (fout s) with hF
  haveI : IsFiniteMeasure F :=
    isFiniteMeasure_withDensity_ofReal (hL.integrable one_le_two).hasFiniteIntegral
  haveI := isEGFPolicy_policy.isMarkovKernel
  haveI : IsFiniteMeasure (inflow policy F) := by unfold inflow; infer_instance
  have hin : inflow policy F {0} ≤ F {0} := by
    rw [inflow, Measure.bind_apply (measurableSet_singleton _) policy.aemeasurable]
    refine (lintegral_mono policy_zero_le).trans (le_of_eq ?_)
    rw [lintegral_indicator_one (measurableSet_singleton _)]
  have hle : Measure.dirac (0 : ZMod 3) + F ≤ initialError policy F (Measure.dirac 1)
      (Measure.dirac 0) + (Measure.dirac 1 + inflow policy F) := by
    exact Measure.sub_le_iff_le_add.mp le_rfl
  have h0 := hle {0}
  simp only [Measure.add_apply] at h0
  have d1 : Measure.dirac (0 : ZMod 3) {0} = 1 := by simp
  have d2 : Measure.dirac (1 : ZMod 3) {0} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp (config := {decide := true})
  rw [d1, d2, zero_add] at h0
  have h1 : 1 ≤ initialError policy F (Measure.dirac 1) (Measure.dirac 0) {0} := by
    have h2 := h0.trans (add_le_add_right hin _)
    exact (ENNReal.add_le_add_iff_right (measure_ne_top F {0})).1 h2
  have h3 : 1 ≤ initialError policy F (Measure.dirac 1) (Measure.dirac 0) Set.univ :=
    h1.trans (measure_mono (Set.subset_univ _))
  exact absurd ((h3.trans le_self_add).trans_lt hlt) (lt_irrefl _)

/-- **(6) fails without positivity of the weights**: on `ZMod 3` with the moves `x, x ± 1`,
`w = (1/3, 1/3, 1/3)`, `ρ = 0` and `δ = 5/6`, every other hypothesis of the near-constant theorem
holds; the unique invariant probability `≪ λ` is `λ̂ = (0, 1/2, 1/2)`, `λ` is not `≪ λ̂`, and the
policy is not universal. -/
theorem counterexample :
    IsEGFPolicy policy (fun i => ⇑(LambdaPreservingZMod3.moves i)) weights ∧
      ∑ i, LambdaPreservingZMod3.w i = 1 ∧
      (∀ i x, |weights i x - LambdaPreservingZMod3.w i| ≤ dev i) ∧
      NormGap (markovOp₀ ℝ LambdaPreservingZMod3.w
        LambdaPreservingZMod3.measurePreserving_moves) 0 ∧
      (0 : ℝ) + ∑ i, dev i < 1 ∧ IsProbabilityMeasure lamHat ∧ lamHat.bind policy = lamHat ∧
      lamHat ≪ Cycle3.lam ∧
      (∀ μ : Measure (ZMod 3), IsProbabilityMeasure μ → μ.bind policy = μ → μ ≪ Cycle3.lam →
        μ = lamHat) ∧
      ¬ Cycle3.lam ≪ lamHat ∧ ¬ IsUniversalPolicy Cycle3.lam policy := by
  have hlt : (0 : ℝ) + ∑ i, dev i < 1 := by rw [dev_sum]; norm_num
  have hac : lamHat ≪ Cycle3.lam := withDensity_absolutelyContinuous _ _
  obtain ⟨h', -, -, -, -, -, -, -, huniq, -⟩ := isEGFPolicy_policy.nearConst_invariant
    LambdaPreservingZMod3.measurePreserving_moves LambdaPreservingZMod3.w_sum
    (fun i => ae_of_all _ (abs_weights_sub_le i)) LambdaPreservingZMod3.normGap_markovOp₀ hlt
  exact ⟨isEGFPolicy_policy, LambdaPreservingZMod3.w_sum, abs_weights_sub_le,
    LambdaPreservingZMod3.normGap_markovOp₀, hlt, inferInstance, bind_policy_lamHat, hac,
    fun μ hμ hinv hμl => (huniq μ hμ hinv hμl).trans
      (huniq lamHat inferInstance bind_policy_lamHat hac).symm, not_ac, not_isUniversalPolicy⟩

end NearConstVanishing

end

end EGF
