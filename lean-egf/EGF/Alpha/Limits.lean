import EGF.Alpha.Invariance
import EGF.Alpha.Kozlov
import EGF.ToriMinimal
import EGF.TorusFamilies
import EGF.DefEGF
import EGF.Quant.LInfty
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Probability.Kernel.Irreducible
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# What positive weights do not give: an ergodic EGF with weights in `[1/3, 2/3]` and no finite (nor σ-finite) invariant `λ̂ ~ λ`; no contraction, no irreducibility, `δ₀` invariant

`theo:universality_true` — `main.tex:775` (not marked: this file proves that the theorem's
hypothesis can fail, not the theorem; the label is marked in `EGF/Universality.lean`; see SCOPE)

> Assume that $\ForwardPolicyStar$ is ergodic on $(\Statespace,\lambda)$ with summable
> $L^2$-mixing coefficients (`main.tex:775`)

> A Markov kernel $\pi$ on $(\Statespace,\lambda)$ is summably $L^2$-mixing if $\pi$ admits an
> invariant measure $\widehat \lambda$ equivalent to $\lambda$ (`main.tex:262`)

v2 (l.903 at `c48e1dd`, C-29 applied) assumes a kernel « which admits a finite invariant measure
$\widehat\lambda$ equivalent to $\lambda$ for which it is ergodic ».

The example is conze2000marches §5.3 (« Cet exemple correspond à un milieu “presque périodique”
pour lequel on a : sur une moitié du cercle p = 2/3, q = 1/3, et sur l'autre moitié p = 1/3,
q = 2/3 »): on `ℝ/ℤ`, `π(x) = p(x) δ_{x+θ} + (1 − p(x)) δ_{x−θ}`, `p = 2/3` on `[0, ½)`, `1/3` on
`[½, 1)`, `θ` irrational.

## What is proved (no `sorry`)

| | |
|---|---|
| `isEGFErgodic_halfCircleFlow`, `halfWeights_mem`, `not_invariant_volume_halfCirclePolicy`, `halfCircle_weightPushSum_ne_one`, `cgH_halfP_mem`, `boundedVariationOn_cgH_halfP`, `integral_log_cgH_halfP` | (1) an EGF of record, weights in `[1/3, 2/3]`, `λ` not invariant, `S_α ≠ 1` on a set of positive measure; `h_θ = p/(q∘R_θ) ∈ {½, 1, 2}`, of bounded variation, `∫ log h_θ = 0` |
| `ConzeGuivarchCor58Instance`, `ConzeGuivarchHalfCircleCocycle` and **`conzeGuivarchCor58Instance`**, **`conzeGuivarchHalfCircleCocycle`** | (2) the two planned named `Prop`s, **both proved** |
| `IsMulCoboundary.log`, `halfCirclePolicy_mutuallySingular_of_cited`, `halfCirclePolicy_mutuallySingular`, `halfCirclePolicy_eq_zero_of_ac`, `halfCirclePolicy_not_exists_equivalent`, `halfCirclePolicy_not_isSummablyL2Mixing`, `halfCirclePolicy_invariant_top_smul`, **`halfCircle_limits`** | (3) the link, the planned conditional form, and the unconditional conclusions, for every irrational `θ` |
| `ae_eq_of_comp_sub_le`, `exists_current_eq_const`, `detailedBalance_of_centred`, `exists_invariant_ac_iff_coboundary`, `mutuallySingular_of_not_coboundary` | the general theorem behind (2)–(3): for any ergodic `T`, the centred case of conze2000marches Thm 3.1(2) and the singular case of Cor. 5.8 |
| `CzudekNonUniqueness`, `exists_singular_ergodic_of_czudek`, `IsEGFPolicy.ac_or_mutuallySingular` | (4) **conditional on the cited `Prop`**: analytic positive weights on `𝕋ᵈ`, `d ≥ 2`, with a singular ergodic invariant probability; pure types (unconditional) |
| `exists_dist_le_sum_dist`, `not_contracting_on_average`, `torusAffine_not_contracting_on_average`, `dirac_contracts` | (5) B10(a), and the need of `λ ≠ δ_x` |
| `IsEGFPolicy.not_isIrreducible`, `not_isIrreducible_instances` | (6) B10(b), from `EGF.Quant.LInfty` |
| `invariant_dirac_zero_of_linear`, `not_existsUnique_invariant_of_linear`, `minimalMoves_two_ergodic_invariant` | (7) B10(c) |

## Hypothesis checklist

| hypothesis | here |
|---|---|
| (1)–(3) `θ` irrational | ✓ carried; needed (`halfCircle_irrational_needed`) |
| (2)–(3) the two cited `Prop`s | ⚠ weakened: discharged; visible only in `halfCirclePolicy_mutuallySingular_of_cited` and `not_isMulCoboundary_cgH_halfP` |
| general theorem: conze2000marches has `T` a homeomorphism, `p, q` continuous (or `h` of bounded variation) | ⚠ weakened: `T` an ergodic measurable equivalence of a finite `λ`, `0 < p < 1` measurable; ⚠ strengthened: `log(p/q)` integrable with zero integral (the centred case only) |
| (4) czudek2025simple Thm 1(2) | a named hypothesis, `CzudekNonUniqueness`, never an axiom |
| (5) `X` compact metric, `λ` a probability, not a Dirac mass, `λ`-preserving moves | ✓ carried; ⚠ weakened: `r` need not be continuous, nor `α` measurable |
| (6) `λ` atomless, measurable singletons | ✓ carried (`λ ≠ 0` is needed); moves only measurable |
| (7) linear moves | ✓ carried (`b = 0`), any weights |

## SCOPE (disclosed)

`theo:universality_true` is not marked. (3) refutes its **hypothesis** for a policy bounded below,
not its conclusion: the half-circle policy is universal for every irrational `θ`
(`EGF.isUniversalPolicy_halfCirclePolicy`, `EGF/Alpha/Liouville.lean`). The conclusion fails for
another EGF with weights bounded below (`EGF.weights_bounded_below_not_universal`,
`EGF/Alpha/NotUniversal.lean`). No printed statement is refuted. The existence of an invariant probability of the half-circle
policy (Cor. 5.8, first sentence) is not proved: « every invariant probability is singular » is a
statement about whichever exist; the absence of a finite (or σ-finite) invariant `λ̂ ~ λ` does not
depend on it. Finiteness matters: `∞ · λ` is invariant and equivalent to `λ`
(`halfCirclePolicy_invariant_top_smul`), and only the summability clause of the definition of
summable `L²`-mixing (`main.tex:262`), which does not ask `λ̂` finite, excludes it. The two `Prop`s of (2)
are restrictions of the source: Cor. 5.8 to this `p` and to its singular case (the operator (∗) is
introduced in §1–§2 with continuous `p, q`, while §5 treats an `h` of bounded variation, which this
`p` gives: `boundedVariationOn_cgH_halfP`), and §5.3 to « ne peut pas être un cobord mesurable »
instead of « le cocycle est ergodique ». §5.3 states its example for `T⁻¹ν = hν` with
`h_ex = p/q`; the walk's `h` is `p/(q∘T)`; the link is `IsMulCoboundary.log`. (4) is the only
result of this file resting on a cited `Prop`; its ergodicity is read as `EGF.IsKernelErgodic`
(the source: extreme points of the invariant probabilities). The atomless clause (czudek2025simple
Thm 1(3)) and the invariant probabilities carried by general finite orbits are not formalized.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-alpha-limits` (`papers/egf/programme/roadmap.toml`; DEC-305 (1), SYNTHESIS F6, B10).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ## A sub-coboundary of zero mean is a coboundary -/

section TwoMoves

variable {S : Type*} [MeasurableSpace S]

/-- **A sub-coboundary of zero mean is a coboundary**: for `T` preserving a finite `λ`, `F`
measurable (not assumed integrable) and `f` integrable with `∫ f dλ = 0`, `F ∘ T − F ≤ f` a.e.
forces `F ∘ T − F = f` a.e. (truncate `F` and apply Fatou's lemma). -/
theorem ae_eq_of_comp_sub_le {lam : Measure S} [IsFiniteMeasure lam] {T : S → S}
    (hT : MeasurePreserving T lam lam) {F f : S → ℝ} (hF : Measurable F) (hf : Integrable f lam)
    (h0 : ∫ x, f x ∂lam = 0) (hle : ∀ᵐ x ∂lam, F (T x) - F x ≤ f x) :
    ∀ᵐ x ∂lam, F (T x) - F x = f x := by
  set tr : ℕ → ℝ → ℝ := fun n t => max (-(n : ℝ)) (min t n) with htr
  have htrm : ∀ n, Measurable (tr n) := fun n =>
    measurable_const.max (measurable_id.min measurable_const)
  have htrb : ∀ n t, |tr n t| ≤ n := fun n t => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hint : ∀ n, Integrable (fun x => tr n (F x)) lam := fun n =>
    Integrable.of_bound ((htrm n).comp hF).aestronglyMeasurable n
      (ae_of_all _ fun x => by simpa using htrb n (F x))
  have hintT : ∀ n, Integrable (fun x => tr n (F (T x))) lam := fun n =>
    Integrable.of_bound ((htrm n).comp (hF.comp hT.measurable)).aestronglyMeasurable n
      (ae_of_all _ fun x => by simpa using htrb n (F (T x)))
  have hD0 : ∀ n, ∫ x, (tr n (F (T x)) - tr n (F x)) ∂lam = 0 := fun n => by
    rw [integral_sub (hintT n) (hint n), sub_eq_zero]
    have := integral_map (μ := lam) hT.measurable.aemeasurable
      (f := fun x => tr n (F x)) (by rw [hT.map_eq]; exact (hint n).aestronglyMeasurable)
    rw [hT.map_eq] at this
    exact this.symm
  have hlip : ∀ n s t, tr n s - tr n t ≤ max (s - t) 0 := fun n s t => by
    simp only [htr]
    rcases le_total s t with h | h
    · have : max (-(n : ℝ)) (min s n) ≤ max (-(n : ℝ)) (min t n) := by gcongr
      exact (sub_nonpos.2 this).trans (le_max_right _ _)
    · refine le_trans ?_ (le_max_left _ _)
      have h1 : min s n ≤ min t n + (s - t) := by
        rw [← min_add_add_right]
        exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
      rw [sub_le_iff_le_add]
      refine max_le ?_ (h1.trans ?_)
      · linarith [le_max_left (-(n : ℝ)) (min t n)]
      · linarith [le_max_right (-(n : ℝ)) (min t n)]
  have hfp : Integrable (fun x => max (f x) 0) lam := hf.pos_part
  have hfn : Integrable (fun x => max (-f x) 0) lam := hf.neg_part
  have hpn : ∫ x, max (-f x) 0 ∂lam = ∫ x, max (f x) 0 ∂lam := by
    have h1 : ∫ x, (max (f x) 0 - max (-f x) 0) ∂lam = 0 := by
      refine Eq.trans ?_ h0
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change max (f x) 0 - max (-f x) 0 = f x
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [integral_sub hfp hfn, sub_eq_zero] at h1
    exact h1.symm
  have hfatou : ∫⁻ x, ENNReal.ofReal (max (f x) 0 - (F (T x) - F x)) ∂lam ≤
      ENNReal.ofReal (∫ x, max (f x) 0 ∂lam) := by
    have hmeas : ∀ n, AEMeasurable (fun x =>
        ENNReal.ofReal (max (f x) 0 - (tr n (F (T x)) - tr n (F x)))) lam := fun n =>
      (hfp.sub ((hintT n).sub (hint n))).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hlim : ∀ x, Tendsto (fun n : ℕ =>
        ENNReal.ofReal (max (f x) 0 - (tr n (F (T x)) - tr n (F x)))) atTop
        (𝓝 (ENNReal.ofReal (max (f x) 0 - (F (T x) - F x)))) := fun x => by
      have hev : ∀ t : ℝ, ∀ᶠ n : ℕ in atTop, tr n t = t := fun t => by
        obtain ⟨N, hN⟩ := exists_nat_ge |t|
        filter_upwards [eventually_ge_atTop N] with n hn
        have h1 : |t| ≤ n := hN.trans (by exact_mod_cast hn)
        rw [abs_le] at h1
        simp only [htr]
        rw [min_eq_left h1.2, max_eq_right h1.1]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev (F (T x)), hev (F x)] with n h1 h2
      rw [h1, h2]
    calc ∫⁻ x, ENNReal.ofReal (max (f x) 0 - (F (T x) - F x)) ∂lam
        = ∫⁻ x, liminf (fun n : ℕ =>
            ENNReal.ofReal (max (f x) 0 - (tr n (F (T x)) - tr n (F x)))) atTop ∂lam :=
          lintegral_congr fun x => (hlim x).liminf_eq.symm
      _ ≤ liminf (fun n : ℕ => ∫⁻ x,
            ENNReal.ofReal (max (f x) 0 - (tr n (F (T x)) - tr n (F x))) ∂lam) atTop :=
          lintegral_liminf_le' hmeas
      _ = liminf (fun _ : ℕ => ENNReal.ofReal (∫ x, max (f x) 0 ∂lam)) atTop := by
          congr 1
          funext n
          have hi : Integrable (fun x => max (f x) 0 - (tr n (F (T x)) - tr n (F x))) lam :=
            hfp.sub ((hintT n).sub (hint n))
          rw [← ofReal_integral_eq_lintegral_ofReal hi]
          · congr 1
            have h2 : Integrable (fun x => tr n (F (T x)) - tr n (F x)) lam := (hintT n).sub (hint n)
            rw [integral_sub hfp h2, hD0 n, sub_zero]
          · filter_upwards [hle] with x hx
            have h1 := hlip n (F (T x)) (F x)
            have h2 : max (F (T x) - F x) 0 ≤ max (f x) 0 := max_le_max_right 0 hx
            change (0 : ℝ) ≤ max (f x) 0 - (tr n (F (T x)) - tr n (F x))
            linarith
      _ = _ := liminf_const _
  have hneg : ∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂lam = ENNReal.ofReal (∫ x, max (f x) 0 ∂lam) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfn (ae_of_all _ fun x => le_max_right _ _), hpn]
  have hid : ∀ x, max (f x) 0 - f x = max (-f x) 0 := fun x => by
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hae := ae_eq_of_ae_le_of_lintegral_le (μ := lam)
    (f := fun x => ENNReal.ofReal (max (-f x) 0))
    (g := fun x => ENNReal.ofReal (max (f x) 0 - (F (T x) - F x)))
    (by filter_upwards [hle] with x hx
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← hid x]; linarith)
    (by rw [hneg]; exact ENNReal.ofReal_ne_top)
    ((hfp.aestronglyMeasurable.aemeasurable.sub
      ((hF.comp hT.measurable).sub hF).aemeasurable).ennreal_ofReal)
    (hfatou.trans_eq hneg.symm)
  filter_upwards [hae, hle] with x hx hx'
  have h1 : max (f x) 0 - (F (T x) - F x) = max (-f x) 0 := by
    refine ((ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) ?_).1 hx).symm
    have := le_max_left (f x) 0
    linarith
  have := hid x
  linarith

/-! ## The nearest-neighbour walk `x ↦ T^{±1} x` with weights `p, 1 − p` -/

/-- The moves `T, T⁻¹`. -/
def stepMoves (T : S ≃ᵐ S) : Fin 2 → S ≃ᵐ S := ![T, T.symm]

/-- The weights `p, q = 1 − p`. -/
def stepWeights (p : S → ℝ) : Fin 2 → S → ℝ := ![p, fun x => 1 - p x]

theorem measurable_stepWeights {p : S → ℝ} (hp : Measurable p) (i : Fin 2) :
    Measurable (stepWeights p i) := by
  fin_cases i
  · exact hp
  · exact measurable_const.sub hp

/-- **The walk `P f(x) = p(x) f(Tx) + q(x) f(T⁻¹x)`** of conze2000marches §1 (∗), as an EGF
kernel. -/
noncomputable def stepKernel (T : S ≃ᵐ S) (p : S → ℝ) (hp : Measurable p) : Kernel S S :=
  egfKernel (fun i => ⇑(stepMoves T i)) (stepWeights p) (fun i => (stepMoves T i).measurable)
    (measurable_stepWeights hp)

omit [MeasurableSpace S] in
theorem stepWeights_pos {p : S → ℝ} (hp0 : ∀ x, 0 < p x) (hp1 : ∀ x, p x < 1) (i : Fin 2) (x : S) :
    0 < stepWeights p i x := by
  fin_cases i
  · exact hp0 x
  · exact sub_pos.2 (hp1 x)

theorem isEGFPolicy_stepKernel (T : S ≃ᵐ S) {p : S → ℝ} (hp : Measurable p)
    (hp0 : ∀ x, 0 < p x) (hp1 : ∀ x, p x < 1) :
    IsEGFPolicy (stepKernel T p hp) (fun i => ⇑(stepMoves T i)) (stepWeights p) :=
  isEGFPolicy_egfKernel _ _ _ _ (fun i x => (stepWeights_pos hp0 hp1 i x).le)
    fun x => by simp [Fin.sum_univ_two, stepWeights]

theorem measurePreserving_stepMoves {T : S ≃ᵐ S} {lam : Measure S} (hT : MeasurePreserving T lam lam)
    (i : Fin 2) : MeasurePreserving (stepMoves T i) lam lam := by
  fin_cases i
  · exact hT
  · exact MeasurePreserving.symm T hT

/-- The moves `T, T⁻¹` have no non-trivial common a.e.-invariant set as soon as `T` is ergodic. -/
theorem ergodic_stepMoves {T : S ≃ᵐ S} {lam : Measure S} (hT : Ergodic T lam) :
    ∀ A, MeasurableSet A → (∀ i, stepMoves T i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0 := by
  intro A hA h
  rcases hT.quasiErgodic.ae_empty_or_univ₀ hA.nullMeasurableSet (h 0) with h0 | h0
  · exact Or.inl (ae_eq_empty.mp h0)
  · exact Or.inr (ae_eq_univ.mp h0)

/-- `L_α φ (x) = p(T⁻¹x) φ(T⁻¹x) + q(Tx) φ(Tx)` for the two moves. -/
theorem transferFun_stepMoves (T : S ≃ᵐ S) (p φ : S → ℝ) (x : S) :
    transferFun (stepMoves T) (stepWeights p) φ x =
      p (T.symm x) * φ (T.symm x) + (1 - p (T x)) * φ (T x) := by
  simp [transferFun, Fin.sum_univ_two, stepMoves, stepWeights]

/-- **The current is constant**: an invariant density `φ` of the walk has
`p φ − (q φ) ∘ T = c` a.e., when `T` is ergodic. -/
theorem exists_current_eq_const {T : S ≃ᵐ S} {lam : Measure S} (hT : Ergodic T lam) {p φ : S → ℝ}
    (hp : Measurable p) (hφ : Measurable φ)
    (heq : transferFun (stepMoves T) (stepWeights p) φ =ᵐ[lam] φ) :
    ∃ c : ℝ, ∀ᵐ x ∂lam, p x * φ x - (1 - p (T x)) * φ (T x) = c := by
  set J : S → ℝ := fun x => p x * φ x - (1 - p (T x)) * φ (T x) with hJ
  have hJm : Measurable J := (hp.mul hφ).sub
    ((measurable_const.sub (hp.comp T.measurable)).mul (hφ.comp T.measurable))
  have hinv : J ∘ T =ᵐ[lam] J := by
    filter_upwards [hT.quasiMeasurePreserving.ae heq] with x hx
    rw [transferFun_stepMoves, T.symm_apply_apply] at hx
    simp only [Function.comp_apply, hJ]
    linarith
  exact hT.ae_eq_const_of_ae_eq_comp₀ hJm.nullMeasurable hinv

/-- **Zero drift forces detailed balance** (the « seulement si » of conze2000marches Thm 3.1(2) in
the centred case, for an integrable `log(p/q)`): if `∫ log(p/q) dλ = 0`, an a.e. positive invariant
density `φ` has `p φ = (q φ) ∘ T` a.e., i.e. `h = p/(q ∘ T) = φ ∘ T / φ`. `φ` is not assumed
integrable. -/
theorem detailedBalance_of_centred {T : S ≃ᵐ S} {lam : Measure S} [IsFiniteMeasure lam]
    (hT : Ergodic T lam) {p φ : S → ℝ} (hp : Measurable p) (hp0 : ∀ x, 0 < p x)
    (hp1 : ∀ x, p x < 1) (hφ : Measurable φ) (hφ0 : ∀ᵐ x ∂lam, 0 < φ x)
    (heq : transferFun (stepMoves T) (stepWeights p) φ =ᵐ[lam] φ)
    (hint : Integrable (fun x => Real.log (p x / (1 - p x))) lam)
    (h0 : ∫ x, Real.log (p x / (1 - p x)) ∂lam = 0) :
    ∀ᵐ x ∂lam, p x * φ x = (1 - p (T x)) * φ (T x) := by
  obtain ⟨c, hc⟩ := exists_current_eq_const hT hp hφ heq
  have hmp := hT.toMeasurePreserving
  set F : S → ℝ := fun x => Real.log ((1 - p x) * φ x) with hF
  have hFm : Measurable F := ((measurable_const.sub hp).mul hφ).log
  have hφT := hT.quasiMeasurePreserving.ae hφ0
  have hq : ∀ x, 0 < 1 - p x := fun x => sub_pos.2 (hp1 x)
  have hlog : ∀ x, 0 < φ x → Real.log (p x / (1 - p x)) + F x = Real.log (p x * φ x) := by
    intro x hx
    simp only [hF]
    rw [← Real.log_mul (div_pos (hp0 x) (hq x)).ne' (mul_pos (hq x) hx).ne']
    congr 1
    have := (hq x).ne'
    field_simp
  have hfin : (∀ᵐ x ∂lam, F (T x) - F x = Real.log (p x / (1 - p x))) →
      ∀ᵐ x ∂lam, p x * φ x = (1 - p (T x)) * φ (T x) := by
    intro h
    filter_upwards [h, hφ0, hφT] with x h1 h2 h3
    have h4 := hlog x h2
    have h5 : Real.log ((1 - p (T x)) * φ (T x)) = Real.log (p x * φ x) := by
      rw [← h4]; simp only [hF] at h1 ⊢; linarith
    exact (Real.log_injOn_pos (mul_pos (hq _) h3) (mul_pos (hp0 x) h2) h5).symm
  rcases le_total 0 c with hc0 | hc0
  · refine hfin (ae_eq_of_comp_sub_le hmp hFm hint h0 ?_)
    filter_upwards [hc, hφ0, hφT] with x h1 h2 h3
    have h4 := hlog x h2
    have h5 : F (T x) ≤ Real.log (p x * φ x) :=
      Real.log_le_log (mul_pos (hq _) h3) (by linarith)
    linarith
  · have h := ae_eq_of_comp_sub_le hmp (F := fun x => -F x)
      (f := fun x => -Real.log (p x / (1 - p x))) hFm.neg hint.neg
      (by rw [integral_neg, h0, neg_zero]) ?_
    · refine hfin ?_
      filter_upwards [h] with x hx
      linarith
    · filter_upwards [hc, hφ0, hφT] with x h1 h2 h3
      have h4 := hlog x h2
      have h5 : Real.log (p x * φ x) ≤ F (T x) :=
        Real.log_le_log (mul_pos (hp0 x) h2) (by linarith)
      linarith

/-- **The density of an absolutely continuous invariant measure of the walk** (`T` ergodic, `ν`
σ-finite and non-zero) can be taken measurable and everywhere positive. -/
theorem exists_pos_density {T : S ≃ᵐ S} {lam : Measure S} [IsFiniteMeasure lam]
    (hT : Ergodic T lam) {π : Kernel S S} {p : S → ℝ}
    (hπ : IsEGFPolicy π (fun i => ⇑(stepMoves T i)) (stepWeights p)) (hp0 : ∀ x, 0 < p x)
    (hp1 : ∀ x, p x < 1) {ν : Measure S} [SigmaFinite ν] (hinv : ν.bind π = ν) (hac : ν ≪ lam)
    (hne : ν ≠ 0) :
    ∃ φ : S → ℝ, Measurable φ ∧ (∀ x, 0 < φ x) ∧
      ν = lam.withDensity (fun x => ENNReal.ofReal (φ x)) ∧
      transferFun (stepMoves T) (stepWeights p) φ =ᵐ[lam] φ := by
  have hmp := measurePreserving_stepMoves (lam := lam) hT.toMeasurePreserving
  have hac' : lam ≪ ν := hπ.absolutelyContinuous_of_invariant hmp
    (fun i => ae_of_all _ (stepWeights_pos hp0 hp1 i)) (ergodic_stepMoves hT) hinv hac hne
  set d := ν.rnDeriv lam with hd
  have hdm : Measurable d := Measure.measurable_rnDeriv _ _
  have hdpos : ∀ᵐ x ∂lam, 0 < d x := Measure.rnDeriv_pos' hac'
  have hdtop : ∀ᵐ x ∂lam, d x < ∞ := Measure.rnDeriv_lt_top _ _
  classical
  set φ : S → ℝ := fun x => if 0 < (d x).toReal then (d x).toReal else 1 with hφ
  have hφm : Measurable φ := Measurable.ite
    (measurableSet_lt measurable_const hdm.ennreal_toReal) hdm.ennreal_toReal measurable_const
  have hφp : ∀ x, 0 < φ x := fun x => by
    simp only [hφ]; split_ifs with h
    · exact h
    · exact one_pos
  have hνφ : ν = lam.withDensity (fun x => ENNReal.ofReal (φ x)) := by
    rw [← Measure.withDensity_rnDeriv_eq ν lam hac]
    refine withDensity_congr_ae ?_
    filter_upwards [hdpos, hdtop] with x h1 h2
    have h3 : 0 < (d x).toReal := ENNReal.toReal_pos h1.ne' h2.ne
    simp only [hφ, if_pos h3]
    exact (ENNReal.ofReal_toReal h2.ne).symm
  refine ⟨φ, hφm, hφp, hνφ, ?_⟩
  refine (hπ.bind_withDensity_ofReal_eq_self_iff hmp hφm fun x => (hφp x).le).1 ?_
  rw [← hνφ]; exact hinv

/-- **`h = p/(q ∘ T)`** of conze2000marches §1 (« `h = p/T q` », the composition by `T` being
written `T`). -/
noncomputable def cgH (T : S ≃ᵐ S) (p : S → ℝ) (x : S) : ℝ := p x / (1 - p (T x))

/-- `h` is a **measurable multiplicative coboundary**: `h = φ ∘ T/φ` a.e., `φ > 0` measurable, not
assumed integrable (conze2000marches §4: « `h = Tφ/φ`, avec `φ` mesurable `> 0` »). -/
def IsMulCoboundary (T : S ≃ᵐ S) (lam : Measure S) (h : S → ℝ) : Prop :=
  ∃ φ : S → ℝ, Measurable φ ∧ (∀ x, 0 < φ x) ∧ ∀ᵐ x ∂lam, h x = φ (T x) / φ x

/-- « `h` (donc aussi `p/q`) est un cobord multiplicatif de la forme `h = Tφ/φ`, avec `φ > 0` et `μ`-intégrable »
(conze2000marches Thm 3.1(2)(iii)), a.e. for `λ`. -/
def IsIntegrableMulCoboundary (T : S ≃ᵐ S) (lam : Measure S) (h : S → ℝ) : Prop :=
  ∃ φ : S → ℝ, Measurable φ ∧ (∀ x, 0 < φ x) ∧ Integrable φ lam ∧ ∀ᵐ x ∂lam, h x = φ (T x) / φ x

theorem IsIntegrableMulCoboundary.isMulCoboundary {T : S ≃ᵐ S} {lam : Measure S} {h : S → ℝ}
    (hh : IsIntegrableMulCoboundary T lam h) : IsMulCoboundary T lam h := by
  obtain ⟨φ, h1, h2, -, h3⟩ := hh
  exact ⟨φ, h1, h2, h3⟩

/-- `f` is a **measurable additive coboundary** for `T`: `f = ψ ∘ T − ψ` a.e., `ψ` real
measurable (conze2000marches §1: « `φ = Tψ − ψ` », « mesurable »). -/
def IsMeasurableCoboundary (T : S ≃ᵐ S) (lam : Measure S) (f : S → ℝ) : Prop :=
  ∃ ψ : S → ℝ, Measurable ψ ∧ ∀ᵐ x ∂lam, f x = ψ (T x) - ψ x

/-- **Centred case, σ-finite**: a non-zero σ-finite invariant measure `≪ λ` of the walk makes
`h = p/(q ∘ T)` a measurable multiplicative coboundary. -/
theorem isMulCoboundary_of_invariant_ac {T : S ≃ᵐ S} {lam : Measure S} [IsFiniteMeasure lam]
    (hT : Ergodic T lam) {π : Kernel S S} {p : S → ℝ}
    (hπ : IsEGFPolicy π (fun i => ⇑(stepMoves T i)) (stepWeights p)) (hp0 : ∀ x, 0 < p x)
    (hp1 : ∀ x, p x < 1) (hint : Integrable (fun x => Real.log (p x / (1 - p x))) lam)
    (h0 : ∫ x, Real.log (p x / (1 - p x)) ∂lam = 0) {ν : Measure S} [SigmaFinite ν]
    (hinv : ν.bind π = ν) (hac : ν ≪ lam) (hne : ν ≠ 0) :
    IsMulCoboundary T lam (cgH T p) := by
  have hp : Measurable p := hπ.measurable_weight 0
  obtain ⟨φ, hφm, hφp, -, htr⟩ := exists_pos_density hT hπ hp0 hp1 hinv hac hne
  refine ⟨φ, hφm, hφp, ?_⟩
  filter_upwards [detailedBalance_of_centred hT hp hp0 hp1 hφm
    (ae_of_all _ hφp) htr hint h0] with x hx
  rw [cgH, div_eq_div_iff (sub_pos.2 (hp1 _)).ne' (hφp x).ne', hx, mul_comm]

/-- **conze2000marches Thm 3.1(2), centred case, proved** (integrable `log(p/q)`, `T` ergodic, any
finite `λ`): with `∫ log(p/q) dλ = 0`, the walk has a non-zero finite invariant measure `≪ λ` iff
`h = p/(q ∘ T)` is a multiplicative coboundary with an integrable `φ > 0`. -/
theorem exists_invariant_ac_iff_coboundary {T : S ≃ᵐ S} {lam : Measure S} [IsFiniteMeasure lam]
    (hlam : lam ≠ 0) (hT : Ergodic T lam) {π : Kernel S S} {p : S → ℝ}
    (hπ : IsEGFPolicy π (fun i => ⇑(stepMoves T i)) (stepWeights p)) (hp0 : ∀ x, 0 < p x)
    (hp1 : ∀ x, p x < 1) (hint : Integrable (fun x => Real.log (p x / (1 - p x))) lam)
    (h0 : ∫ x, Real.log (p x / (1 - p x)) ∂lam = 0) :
    (∃ ν : Measure S, IsFiniteMeasure ν ∧ ν.bind π = ν ∧ ν ≪ lam ∧ ν ≠ 0) ↔
      IsIntegrableMulCoboundary T lam (cgH T p) := by
  have hp : Measurable p := hπ.measurable_weight 0
  have hq : ∀ x, 0 < 1 - p x := fun x => sub_pos.2 (hp1 x)
  constructor
  · rintro ⟨ν, hν, hinv, hac, hne⟩
    obtain ⟨φ, hφm, hφp, hνφ, htr⟩ := exists_pos_density hT hπ hp0 hp1 hinv hac hne
    refine ⟨φ, hφm, hφp, ⟨hφm.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (hφp x).le)]
      have := measure_lt_top ν Set.univ
      rwa [hνφ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    · filter_upwards [detailedBalance_of_centred hT hp hp0 hp1 hφm (ae_of_all _ hφp) htr hint h0]
        with x hx
      rw [cgH, div_eq_div_iff (hq _).ne' (hφp x).ne', hx, mul_comm]
  · rintro ⟨φ, hφm, hφp, hφi, hφ⟩
    have hbal : ∀ᵐ x ∂lam, p x * φ x = (1 - p (T x)) * φ (T x) := by
      filter_upwards [hφ] with x hx
      rw [cgH, div_eq_div_iff (hq _).ne' (hφp x).ne'] at hx
      rw [hx, mul_comm]
    have hmp := measurePreserving_stepMoves (lam := lam) hT.toMeasurePreserving
    refine ⟨lam.withDensity fun x => ENNReal.ofReal (φ x), ?_, ?_,
      withDensity_absolutelyContinuous _ _, ?_⟩
    · exact isFiniteMeasure_withDensity_ofReal hφi.2
    · refine (hπ.bind_withDensity_ofReal_eq_self_iff hmp hφm fun x => (hφp x).le).2 ?_
      filter_upwards [hbal, (hmp 1).quasiMeasurePreserving.ae hbal] with x h1 h2
      change p (T.symm x) * φ (T.symm x) = (1 - p (T (T.symm x))) * φ (T (T.symm x)) at h2
      rw [T.apply_symm_apply] at h2
      rw [transferFun_stepMoves]
      linarith
    · intro h
      rw [withDensity_eq_zero_iff hφm.ennreal_ofReal.aemeasurable] at h
      apply hlam
      rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
      filter_upwards [h] with x hx
      exact (hφp x).not_ge (ENNReal.ofReal_eq_zero.1 hx)

/-- **conze2000marches Cor. 5.8, the singular case, proved for every ergodic `T`**: if
`∫ log(p/q) dλ = 0` and `h = p/(q ∘ T)` is not a coboundary `φ ∘ T/φ` with `φ > 0` integrable, then
every finite invariant measure of the walk is singular to `λ`. No bounded variation, no
topology. -/
theorem mutuallySingular_of_not_coboundary {T : S ≃ᵐ S} {lam : Measure S} [IsFiniteMeasure lam]
    (hT : Ergodic T lam) {π : Kernel S S} {p : S → ℝ}
    (hπ : IsEGFPolicy π (fun i => ⇑(stepMoves T i)) (stepWeights p)) (hp0 : ∀ x, 0 < p x)
    (hp1 : ∀ x, p x < 1) (hint : Integrable (fun x => Real.log (p x / (1 - p x))) lam)
    (h0 : ∫ x, Real.log (p x / (1 - p x)) ∂lam = 0)
    (hcob : ¬ IsIntegrableMulCoboundary T lam (cgH T p)) {ν : Measure S} [IsFiniteMeasure ν]
    (hinv : ν.bind π = ν) : ν ⟂ₘ lam := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · exact Measure.MutuallySingular.zero_right
  have hns : ∀ i, lam.map (stepMoves T i).symm ≪ lam := fun i =>
    (nonsingular_of_measurePreserving
      (measurePreserving_stepMoves (lam := lam) hT.toMeasurePreserving i)).2
  have hacinv := hπ.bind_withDensity_rnDeriv_eq hns hinv
  by_contra hν
  refine hcob ((exists_invariant_ac_iff_coboundary hlam hT hπ hp0 hp1 hint h0).1
    ⟨lam.withDensity (ν.rnDeriv lam), inferInstance, hacinv, withDensity_absolutelyContinuous _ _,
      fun h => hν ?_⟩)
  have h1 := Measure.haveLebesgueDecomposition_add ν lam
  rw [h, add_zero] at h1
  rw [h1]
  exact Measure.mutuallySingular_singularPart ν lam

/-- **The link** (`h_θ = h_ex · q/(q ∘ T)`): if `h = p/(q ∘ T)` is a multiplicative coboundary, then
`log(p/q)` is a measurable additive coboundary, with `ψ = log(φ q)`. -/
theorem IsMulCoboundary.log {T : S ≃ᵐ S} {lam : Measure S} {p : S → ℝ}
    (hp : Measurable p) (hp1 : ∀ x, p x < 1)
    (h : IsMulCoboundary T lam (cgH T p)) :
    IsMeasurableCoboundary T lam fun x => Real.log (p x / (1 - p x)) := by
  obtain ⟨φ, hφm, hφp, hφ⟩ := h
  have hq : ∀ x, 0 < 1 - p x := fun x => sub_pos.2 (hp1 x)
  refine ⟨fun x => Real.log (φ x * (1 - p x)), (hφm.mul (measurable_const.sub hp)).log, ?_⟩
  filter_upwards [hφ] with x hx
  rw [cgH, div_eq_div_iff (hq _).ne' (hφp x).ne'] at hx
  rw [← Real.log_div (mul_pos (hφp _) (hq _)).ne' (mul_pos (hφp x) (hq x)).ne', ← hx,
    mul_comm (φ x), mul_div_mul_right _ _ (hφp x).ne']

end TwoMoves

/-! ## (1) The half-circle walk -/

section HalfCircle

/-- The rotation `x ↦ x + θ` of `ℝ/ℤ`. -/
noncomputable def circleRot (θ : ℝ) : UnitAddCircle ≃ᵐ UnitAddCircle :=
  MeasurableEquiv.addRight (θ : UnitAddCircle)

@[simp] theorem circleRot_apply (θ : ℝ) (x : UnitAddCircle) :
    circleRot θ x = x + (θ : UnitAddCircle) := rfl

@[simp] theorem circleRot_symm_apply (θ : ℝ) (x : UnitAddCircle) :
    (circleRot θ).symm x = x - (θ : UnitAddCircle) := by
  rw [sub_eq_add_neg]; rfl

/-- **An irrational rotation is ergodic** for the Haar probability. -/
theorem ergodic_circleRot {θ : ℝ} (hθ : Irrational θ) :
    Ergodic (circleRot θ) (volume : Measure UnitAddCircle) :=
  (AddCircle.ergodic_add_right (a := (θ : UnitAddCircle))).2
    (addOrderOf_coe_eq_zero_of_irrational hθ)

/-- The representative in `[0, 1)` of `t mod 1` is `t − ⌊t⌋`. -/
theorem equivIco_coe_eq_fract (t : ℝ) :
    ((AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle) : Ico (0 : ℝ) (0 + 1)) : ℝ) = Int.fract t := by
  have := AddCircle.coe_equivIco_mk_apply (1 : ℝ) t
  rwa [div_one, mul_one] at this

/-- **The first half `[0, ½)` of the circle**, through the representative in `[0, 1)`: `0` belongs
to it, `½` does not. -/
def firstHalf : Set UnitAddCircle :=
  {x | ((AddCircle.equivIco (1 : ℝ) 0 x : Ico (0 : ℝ) (0 + 1)) : ℝ) < 1 / 2}

theorem coe_mem_firstHalf {t : ℝ} : (t : UnitAddCircle) ∈ firstHalf ↔ Int.fract t < 1 / 2 := by
  rw [firstHalf, mem_setOf_eq, equivIco_coe_eq_fract]

theorem measurableSet_firstHalf : MeasurableSet firstHalf :=
  measurableSet_lt
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)
    measurable_const

/-- The rotation by `½` exchanges the two halves. -/
theorem add_half_mem_firstHalf (x : UnitAddCircle) :
    circleRot (1 / 2) x ∈ firstHalf ↔ x ∉ firstHalf := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ((t : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle)) ∈ firstHalf ↔
    (t : UnitAddCircle) ∉ firstHalf
  rw [← AddCircle.coe_add, coe_mem_firstHalf, coe_mem_firstHalf, not_lt]
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  have h2 := Int.self_sub_floor t
  by_cases h : Int.fract t < 1 / 2
  · have : Int.fract (t + 1 / 2) = Int.fract t + 1 / 2 :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊t⌋, by linarith⟩
    rw [this]; constructor <;> intro <;> linarith
  · have : Int.fract (t + 1 / 2) = Int.fract t - 1 / 2 :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊t⌋ + 1, by push_cast; linarith⟩
    rw [this]; constructor <;> intro <;> linarith

open Classical in
/-- **The weight `p`**: `2/3` on `[0, ½)`, `1/3` on `[½, 1)`. -/
noncomputable def halfP (x : UnitAddCircle) : ℝ := if x ∈ firstHalf then 2 / 3 else 1 / 3

open Classical in
/-- **The function `h` of conze2000marches §5.3**: « `h(x) = 2` pour `0 ≤ x < 1/2`, et
`h(x) = 1/2` pour `1/2 ≤ x < 1` ». -/
noncomputable def halfH (x : UnitAddCircle) : ℝ := if x ∈ firstHalf then 2 else 1 / 2

theorem measurable_halfP : Measurable halfP :=
  Measurable.ite measurableSet_firstHalf measurable_const measurable_const

theorem measurable_halfH : Measurable halfH :=
  Measurable.ite measurableSet_firstHalf measurable_const measurable_const

theorem halfP_mem (x : UnitAddCircle) : 1 / 3 ≤ halfP x ∧ halfP x ≤ 2 / 3 := by
  unfold halfP; split_ifs <;> norm_num

theorem halfP_pos (x : UnitAddCircle) : 0 < halfP x := by linarith [(halfP_mem x).1]

theorem halfP_lt_one (x : UnitAddCircle) : halfP x < 1 := by linarith [(halfP_mem x).2]

/-- `h_ex = p/q`. -/
theorem halfH_eq (x : UnitAddCircle) : halfH x = halfP x / (1 - halfP x) := by
  unfold halfH halfP; split_ifs <;> norm_num

theorem log_halfH (x : UnitAddCircle) :
    Real.log (halfH x) = Real.log 2 ∨ Real.log (halfH x) = -Real.log 2 := by
  unfold halfH; split_ifs
  · exact Or.inl rfl
  · right; rw [one_div, Real.log_inv]

theorem log_halfH_add_half (x : UnitAddCircle) :
    Real.log (halfH (circleRot (1 / 2) x)) = -Real.log (halfH x) := by
  have h := add_half_mem_firstHalf x
  by_cases hx : x ∈ firstHalf
  · have h2 : circleRot (1 / 2) x ∉ firstHalf := fun h' => h.1 h' hx
    rw [halfH, halfH, if_pos hx, if_neg h2, one_div, Real.log_inv]
  · rw [halfH, halfH, if_neg hx, if_pos (h.2 hx), one_div, Real.log_inv, neg_neg]

theorem integrable_log_halfH : Integrable (fun x => Real.log (halfH x)) volume :=
  Integrable.of_bound measurable_halfH.log.aestronglyMeasurable (Real.log 2)
    (ae_of_all _ fun x => by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      rcases log_halfH x with h | h <;> rw [h] <;> simp [abs_of_nonneg h2])

/-- **Zero drift**: `∫ log(p/q) dλ = 0`. -/
theorem integral_log_halfH : ∫ x, Real.log (halfH x) = 0 := by
  have h := (measurePreserving_add_right volume (((1 / 2 : ℝ)) : UnitAddCircle)).integral_comp
    (circleRot (1 / 2)).measurableEmbedding (fun x => Real.log (halfH x))
  have h2 : ∫ x, Real.log (halfH (x + ((1 / 2 : ℝ) : UnitAddCircle))) =
      -∫ x, Real.log (halfH x) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ log_halfH_add_half)
  linarith

/-- **The half-circle policy** `π(x) = p(x) δ_{x+θ} + q(x) δ_{x−θ}`, `p = 2/3` on `[0, ½)` and `1/3`
on `[½, 1)`. -/
noncomputable def halfCirclePolicy (θ : ℝ) : Kernel UnitAddCircle UnitAddCircle :=
  stepKernel (circleRot θ) halfP measurable_halfP

theorem isEGFPolicy_halfCirclePolicy (θ : ℝ) :
    IsEGFPolicy (halfCirclePolicy θ) (fun i => ⇑(stepMoves (circleRot θ) i)) (stepWeights halfP) :=
  isEGFPolicy_stepKernel _ measurable_halfP halfP_pos halfP_lt_one

/-- The generative flow of the half-circle policy, with outflow the Haar probability. -/
noncomputable def halfCircleFlow (θ : ℝ) : GenerativeFlow UnitAddCircle where
  policy := halfCirclePolicy θ
  outflow := volume
  isMarkovKernel_policy := (isEGFPolicy_halfCirclePolicy θ).isMarkovKernel
  isFiniteMeasure_outflow := inferInstance

theorem measurePreserving_halfMoves (θ : ℝ) (i : Fin 2) :
    MeasurePreserving (stepMoves (circleRot θ) i) volume volume :=
  measurePreserving_stepMoves (T := circleRot θ)
    (measurePreserving_add_right volume (θ : UnitAddCircle)) i

/-- **The half-circle walk is an EGF** in the sense of record (`EGF.IsEGFErgodic`). -/
theorem isEGFErgodic_halfCircleFlow {θ : ℝ} (hθ : Irrational θ) :
    IsEGFErgodic volume (halfCircleFlow θ) (stepMoves (circleRot θ)) (stepWeights halfP) :=
  isEGFErgodic_iff.2 ⟨isEGFPolicy_halfCirclePolicy θ,
    fun i => nonsingular_of_measurePreserving (measurePreserving_halfMoves θ i),
    ergodic_stepMoves (ergodic_circleRot hθ)⟩

/-- **Its weights lie in `[1/3, 2/3]`.** -/
theorem halfWeights_mem (i : Fin 2) (x : UnitAddCircle) :
    1 / 3 ≤ stepWeights halfP i x ∧ stepWeights halfP i x ≤ 2 / 3 := by
  have h := halfP_mem x
  fin_cases i
  · exact h
  · change 1 / 3 ≤ 1 - halfP x ∧ 1 - halfP x ≤ 2 / 3
    constructor <;> linarith

/-- **The chain's `h_θ = p/(q ∘ R_θ)` takes its values in `{½, 1, 2}`.** -/
theorem cgH_halfP_mem (θ : ℝ) (x : UnitAddCircle) :
    cgH (circleRot θ) halfP x = 1 / 2 ∨ cgH (circleRot θ) halfP x = 1 ∨
      cgH (circleRot θ) halfP x = 2 := by
  unfold cgH halfP; split_ifs <;> norm_num

/-- **`∫ log h_θ dλ = 0`.** -/
theorem integral_log_cgH_halfP (θ : ℝ) :
    ∫ x, Real.log (cgH (circleRot θ) halfP x) = 0 := by
  have hb : ∀ {f : UnitAddCircle → ℝ}, Measurable f → (∀ x, 1 / 3 ≤ f x ∧ f x ≤ 2 / 3) →
      Integrable (fun x => Real.log (f x)) volume := fun {f} hf hfb =>
    Integrable.of_bound hf.log.aestronglyMeasurable (-Real.log (1 / 3)) (ae_of_all _ fun x => by
      have h1 := Real.log_le_log (by norm_num) (hfb x).1
      have h2 : Real.log (f x) ≤ 0 := Real.log_nonpos (by linarith [(hfb x).1]) (by linarith [(hfb x).2])
      rw [Real.norm_eq_abs, abs_of_nonpos h2]; linarith)
  have hq := halfWeights_mem 1
  have hqm : Measurable (stepWeights halfP 1) := measurable_stepWeights measurable_halfP 1
  have h1 := hb measurable_halfP halfP_mem
  have h2 := hb hqm hq
  have h3 : ∫ x, Real.log (stepWeights halfP 1 (circleRot θ x)) =
      ∫ x, Real.log (stepWeights halfP 1 x) :=
    (measurePreserving_halfMoves θ 0).integral_comp (circleRot θ).measurableEmbedding
      (fun x => Real.log (stepWeights halfP 1 x))
  have h4 : Integrable (fun x => Real.log (stepWeights halfP 1 (circleRot θ x))) volume :=
    hb (hqm.comp (circleRot θ).measurable) fun x => hq _
  have h5 := integral_log_halfH
  have h6 : ∫ x, Real.log (halfH x) =
      ∫ x, (Real.log (halfP x) - Real.log (stepWeights halfP 1 x)) :=
    integral_congr_ae (ae_of_all _ fun x => by
      change Real.log (halfH x) = _
      rw [halfH_eq, Real.log_div (halfP_pos x).ne' (sub_pos.2 (halfP_lt_one x)).ne']; rfl)
  rw [h6, integral_sub h1 h2] at h5
  have h7 : ∫ x, Real.log (cgH (circleRot θ) halfP x) =
      ∫ x, (Real.log (halfP x) - Real.log (stepWeights halfP 1 (circleRot θ x))) :=
    integral_congr_ae (ae_of_all _ fun x => by
      change Real.log (cgH _ _ x) = _
      rw [cgH, Real.log_div (halfP_pos x).ne' (sub_pos.2 (halfP_lt_one _)).ne']; rfl)
  rw [h7, integral_sub h1 h4, h3]; exact h5

/-- A difference of monotone functions has bounded variation on `[0, 1]`. -/
theorem boundedVariationOn_sub_of_monotone {A B : ℝ → ℝ} (hA : Monotone A) (hB : Monotone B) :
    BoundedVariationOn (fun t => A t - B t) (Icc 0 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hbv : ∀ {C : ℝ → ℝ}, Monotone C → eVariationOn C (Icc 0 1) ≠ ∞ := fun {C} hC => by
    have := (hC.monotoneOn (Icc 0 1)).eVariationOn_le h0 h1
    rw [inter_self] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hbv hA, hbv hB⟩) ?_
  refine iSup_le ?_
  rintro ⟨n, u, hu, us⟩
  calc ∑ i ∈ Finset.range n, edist (A (u (i + 1)) - B (u (i + 1))) (A (u i) - B (u i))
      ≤ ∑ i ∈ Finset.range n,
          (edist (A (u (i + 1))) (A (u i)) + edist (B (u (i + 1))) (B (u i))) :=
        Finset.sum_le_sum fun i _ => by
          rw [sub_eq_add_neg, sub_eq_add_neg, ← edist_neg_neg (B (u (i + 1)))]
          exact edist_add_add_le _ _ _ _
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le hu us) (eVariationOn.sum_le hu us)

/-- **`h_θ` has bounded variation on the circle** (its lift, on a period), the hypothesis of
conze2000marches Cor. 5.8; `θ` any real number. -/
theorem boundedVariationOn_cgH_halfP (θ : ℝ) :
    BoundedVariationOn (fun t : ℝ => cgH (circleRot θ) halfP (t : UnitAddCircle)) (Icc 0 1) := by
  set A : ℝ → ℝ := fun t => (⌊t⌋ : ℝ) + ⌊t + θ⌋ + 2 with hA
  set B : ℝ → ℝ := fun t => (⌊t + 1 / 2⌋ : ℝ) + ⌊t + θ + 1 / 2⌋ with hB
  have hAm : Monotone A := fun s t h => by
    simp only [hA]
    have h1 : (⌊s⌋ : ℝ) ≤ ⌊t⌋ := by exact_mod_cast Int.floor_le_floor h
    have h2 : (⌊s + θ⌋ : ℝ) ≤ ⌊t + θ⌋ := by
      exact_mod_cast Int.floor_le_floor (by linarith : s + θ ≤ t + θ)
    linarith
  have hBm : Monotone B := fun s t h => by
    simp only [hB]
    have h1 : (⌊s + 1 / 2⌋ : ℝ) ≤ ⌊t + 1 / 2⌋ := by
      exact_mod_cast Int.floor_le_floor (by linarith : s + 1 / 2 ≤ t + 1 / 2)
    have h2 : (⌊s + θ + 1 / 2⌋ : ℝ) ≤ ⌊t + θ + 1 / 2⌋ := by
      exact_mod_cast Int.floor_le_floor (by linarith : s + θ + 1 / 2 ≤ t + θ + 1 / 2)
    linarith
  have hfl : ∀ t : ℝ, (⌊t⌋ : ℝ) - ⌊t + 1 / 2⌋ = if Int.fract t < 1 / 2 then 0 else -1 := by
    intro t
    have h0 := Int.fract_nonneg t
    have h1 := Int.fract_lt_one t
    have h2 := Int.self_sub_floor t
    split_ifs with h
    · have : ⌊t + 1 / 2⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      rw [this, sub_self]
    · have : ⌊t + 1 / 2⌋ = ⌊t⌋ + 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [this]; push_cast; ring
  have hval : ∀ t : ℝ, A t - B t ∈ Icc (0 : ℝ) 2 ∧
      cgH (circleRot θ) halfP (t : UnitAddCircle) =
        ((A t - B t) ^ 2 + (A t - B t) + 2) / 4 := by
    intro t
    have hs : A t - B t = ((⌊t⌋ : ℝ) - ⌊t + 1 / 2⌋) + ((⌊t + θ⌋ : ℝ) - ⌊t + θ + 1 / 2⌋) + 2 := by
      simp only [hA, hB]; ring
    rw [hs, hfl, hfl, cgH, halfP, halfP, circleRot_apply, ← AddCircle.coe_add,
      coe_mem_firstHalf, coe_mem_firstHalf]
    split_ifs <;> norm_num
  have hlip : LipschitzOnWith 2 (fun s : ℝ => (s ^ 2 + s + 2) / 4) (Icc 0 2) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq,
      show (s ^ 2 + s + 2) / 4 - (t ^ 2 + t + 2) / 4 = (s + t + 1) / 4 * (s - t) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith [hs.1, ht.1])]
    norm_num
    linarith [hs.2, ht.2]
  have h := hlip.comp_boundedVariationOn (g := fun t => A t - B t) (s := Icc 0 1)
    (fun t _ => (hval t).1) (boundedVariationOn_sub_of_monotone hAm hBm)
  have he : (fun t : ℝ => cgH (circleRot θ) halfP (t : UnitAddCircle)) =
      (fun s : ℝ => (s ^ 2 + s + 2) / 4) ∘ fun t => A t - B t := funext fun t => (hval t).2
  rw [he]; exact h

/-! ## (2) The two statements of conze2000marches, as named `Prop`s, and their proofs -/

/-- **conze2000marches Cor. 5.8, at this `p`** (named `Prop`, proved: `conzeGuivarchCor58Instance`).

> « Si h = p/T q est à variation bornée, alors l'équation P ν = ν a une unique solution, qui est
> une mesure non atomique (…) Dans le cas où ∫ log h dλ = 0 et h n'est pas un cobord λ-intégrable,
> ν est singulière. »

Restricted to `p = halfP` and to the singular case. Its two standing hypotheses hold for every `θ`:
`boundedVariationOn_cgH_halfP`, `integral_log_cgH_halfP`. `T` is the rotation `x ↦ x + θ`, `T q` is
`q ∘ T`, and « cobord λ-intégrable » is read as in Thm 3.1(2)(iii): `h = φ ∘ T/φ`, `φ > 0`
`λ`-integrable. -/
def ConzeGuivarchCor58Instance : Prop :=
  ∀ θ : ℝ, Irrational θ →
    ¬ IsIntegrableMulCoboundary (circleRot θ) volume (cgH (circleRot θ) halfP) →
    ∀ ν : Measure UnitAddCircle, IsProbabilityMeasure ν → ν.bind (halfCirclePolicy θ) = ν →
      ν ⟂ₘ volume

/-- **conze2000marches §5.3** (named `Prop`, proved: `conzeGuivarchHalfCircleCocycle`).

> « Soit h défini par h(x) = 2 pour 0 ≤ x < 1/2, et h(x) = 1/2 pour 1/2 ≤ x < 1. Pour tout α
> irrationnel, le cocycle défini par log h est ergodique »

> « si la fonction log h définit un cocycle ergodique, alors elle ne peut pas être un cobord
> mesurable »

Only the consequence of the two sentences is stated: `log h_ex` is not a measurable coboundary. -/
def ConzeGuivarchHalfCircleCocycle : Prop :=
  ∀ θ : ℝ, Irrational θ →
    ¬ IsMeasurableCoboundary (circleRot θ) volume fun x => Real.log (halfH x)

/-- **`log h_ex` is not a measurable coboundary, for any irrational `θ`**, proved: with
`log h_ex = ± log 2`, `G = exp(iπψ/log 2)` would satisfy `G ∘ R_θ = −G`, hence be `R_{2θ}`-invariant,
hence constant, hence `0`. -/
theorem conzeGuivarchHalfCircleCocycle : ConzeGuivarchHalfCircleCocycle := by
  rintro θ hθ ⟨ψ, hψ, h⟩
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlC : (Real.log 2 : ℂ) ≠ 0 := by exact_mod_cast hl
  set G : UnitAddCircle → ℂ := fun x =>
    Complex.exp (((Real.pi * ψ x / Real.log 2 : ℝ) : ℂ) * Complex.I) with hG
  have hGm : Measurable G := (Complex.measurable_ofReal.comp
    ((hψ.const_mul Real.pi).div_const _) |>.mul_const _).cexp
  have hT := ergodic_circleRot hθ
  have h2θ : Irrational (θ + θ) := by
    rw [← two_mul]; exact_mod_cast hθ.ratCast_mul (q := 2) two_ne_zero
  have hneg : ∀ᵐ x, G (circleRot θ x) = -G x := by
    filter_upwards [h] with x hx
    have hx' : ψ (circleRot θ x) = ψ x + Real.log (halfH x) := by linarith
    simp only [hG, hx']
    rcases log_halfH x with h1 | h1
    · rw [h1, show ((Real.pi * (ψ x + Real.log 2) / Real.log 2 : ℝ) : ℂ) * Complex.I =
        ((Real.pi * ψ x / Real.log 2 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by
          push_cast; field_simp, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    · rw [h1, show ((Real.pi * (ψ x + -Real.log 2) / Real.log 2 : ℝ) : ℂ) * Complex.I =
        ((Real.pi * ψ x / Real.log 2 : ℝ) : ℂ) * Complex.I - Real.pi * Complex.I by
          push_cast; field_simp; ring, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have hinv : G ∘ circleRot (θ + θ) =ᵐ[volume] G := by
    filter_upwards [hneg, hT.quasiMeasurePreserving.ae hneg] with x h1 h2
    have h3 : circleRot (θ + θ) x = circleRot θ (circleRot θ x) := by
      simp only [circleRot_apply, AddCircle.coe_add, add_assoc]
    rw [Function.comp_apply, h3, h2, h1, neg_neg]
  obtain ⟨c, hc⟩ := (ergodic_circleRot h2θ).ae_eq_const_of_ae_eq_comp₀ hGm.nullMeasurable hinv
  obtain ⟨x, h1, h2, h3⟩ := (hneg.and (hc.and (hT.quasiMeasurePreserving.ae hc))).exists
  simp only [Function.const_apply] at h2 h3
  rw [h2, h3] at h1
  have hc0 : c = 0 := self_eq_neg.1 h1
  exact Complex.exp_ne_zero _ (h2.trans hc0)

/-- **Cor. 5.8 at this `p`, proved** (from `mutuallySingular_of_not_coboundary`; the zero drift is
`integral_log_halfH`). -/
theorem conzeGuivarchCor58Instance : ConzeGuivarchCor58Instance := fun _ hθ hcob _ _ hinv =>
  mutuallySingular_of_not_coboundary (ergodic_circleRot hθ) (isEGFPolicy_halfCirclePolicy _)
    halfP_pos halfP_lt_one (by simpa only [halfH_eq] using integrable_log_halfH)
    (by simpa only [halfH_eq] using integral_log_halfH) hcob hinv

/-! ## (3) The link, and the consequences -/

/-- **The link at `θ`**: if `log h_ex` is not a measurable coboundary, `h_θ` is not a measurable
multiplicative coboundary (a fortiori not an integrable one). -/
theorem not_isMulCoboundary_cgH_halfP (hC : ConzeGuivarchHalfCircleCocycle) {θ : ℝ}
    (hθ : Irrational θ) : ¬ IsMulCoboundary (circleRot θ) volume (cgH (circleRot θ) halfP) :=
  fun h => hC θ hθ (by simpa only [halfH_eq] using h.log measurable_halfP halfP_lt_one)

/-- **The planned conditional form**: under the two `Prop`s, every invariant probability of the
half-circle policy is singular. Both hypotheses are discharged in
`halfCirclePolicy_mutuallySingular`. -/
theorem halfCirclePolicy_mutuallySingular_of_cited (h58 : ConzeGuivarchCor58Instance)
    (hC : ConzeGuivarchHalfCircleCocycle) {θ : ℝ} (hθ : Irrational θ) (ν : Measure UnitAddCircle)
    [IsProbabilityMeasure ν] (hinv : ν.bind (halfCirclePolicy θ) = ν) : ν ⟂ₘ volume :=
  h58 θ hθ (fun h => not_isMulCoboundary_cgH_halfP hC hθ h.isMulCoboundary) ν inferInstance hinv

/-- **Every finite invariant measure of the half-circle policy is singular to Lebesgue measure, for
every irrational `θ`.** Unconditional. -/
theorem halfCirclePolicy_mutuallySingular {θ : ℝ} (hθ : Irrational θ) (ν : Measure UnitAddCircle)
    [IsFiniteMeasure ν] (hinv : ν.bind (halfCirclePolicy θ) = ν) : ν ⟂ₘ volume :=
  mutuallySingular_of_not_coboundary (ergodic_circleRot hθ) (isEGFPolicy_halfCirclePolicy _)
    halfP_pos halfP_lt_one (by simpa only [halfH_eq] using integrable_log_halfH)
    (by simpa only [halfH_eq] using integral_log_halfH)
    (fun h => not_isMulCoboundary_cgH_halfP conzeGuivarchHalfCircleCocycle hθ h.isMulCoboundary) hinv

/-- **No σ-finite invariant measure `≪ λ` other than `0`** (in particular no finite one). -/
theorem halfCirclePolicy_eq_zero_of_ac {θ : ℝ} (hθ : Irrational θ) (ν : Measure UnitAddCircle)
    [SigmaFinite ν] (hinv : ν.bind (halfCirclePolicy θ) = ν) (hac : ν ≪ volume) : ν = 0 := by
  by_contra hne
  exact not_isMulCoboundary_cgH_halfP conzeGuivarchHalfCircleCocycle hθ
    (isMulCoboundary_of_invariant_ac (ergodic_circleRot hθ) (isEGFPolicy_halfCirclePolicy _)
      halfP_pos halfP_lt_one (by simpa only [halfH_eq] using integrable_log_halfH)
      (by simpa only [halfH_eq] using integral_log_halfH) hinv hac hne)

/-- Lebesgue measure is not invariant under the half-circle policy. -/
theorem not_invariant_volume_halfCirclePolicy {θ : ℝ} (hθ : Irrational θ) :
    ¬ Kernel.Invariant (halfCirclePolicy θ) volume := fun h =>
  IsProbabilityMeasure.ne_zero (volume : Measure UnitAddCircle)
    (halfCirclePolicy_eq_zero_of_ac hθ volume h Measure.AbsolutelyContinuous.rfl)

/-- **`S_α(x) = p(x − θ) + q(x + θ)` differs from `1` on a set of positive measure.** -/
theorem halfCircle_weightPushSum_ne_one {θ : ℝ} (hθ : Irrational θ) :
    0 < volume {x | halfP (x - (θ : UnitAddCircle)) + (1 - halfP (x + (θ : UnitAddCircle))) ≠ 1} := by
  rw [pos_iff_ne_zero]
  intro h
  refine not_invariant_volume_halfCirclePolicy hθ
    ((isEGFPolicy_halfCirclePolicy θ).invariant_of_isLambdaPreserving
      (measurePreserving_halfMoves θ) ?_)
  have h' : ∀ᵐ x : UnitAddCircle,
      halfP (x - (θ : UnitAddCircle)) + (1 - halfP (x + (θ : UnitAddCircle))) = 1 := h
  filter_upwards [h'] with x hx
  rw [weightPushSum_eq_transferFun_one, transferFun_stepMoves]
  simpa using hx

/-- **The hypothesis of Theorem B.1 fails** (v2 l.903, « admits a finite invariant measure `λ̂`
equivalent to `λ` »). -/
theorem halfCirclePolicy_not_exists_equivalent {θ : ℝ} (hθ : Irrational θ) :
    ¬ ∃ lamHat : Measure UnitAddCircle, IsFiniteMeasure lamHat ∧
      lamHat.bind (halfCirclePolicy θ) = lamHat ∧ lamHat ≪ volume ∧ volume ≪ lamHat := by
  rintro ⟨lamHat, hf, hinv, hac, hac'⟩
  rw [halfCirclePolicy_eq_zero_of_ac hθ lamHat hinv hac] at hac'
  exact IsProbabilityMeasure.ne_zero (volume : Measure UnitAddCircle)
    (Measure.absolutelyContinuous_zero_iff.1 hac')

/-- Both halves of the circle have positive measure. -/
theorem volume_firstHalf_ne_zero : volume firstHalf ≠ 0 ∧ volume firstHalfᶜ ≠ 0 := by
  have h : volume firstHalfᶜ = volume firstHalf := by
    have h1 := (measurePreserving_halfMoves (1 / 2) 0).measure_preimage
      measurableSet_firstHalf.nullMeasurableSet
    rw [← h1]; congr 1
    ext x; exact (add_half_mem_firstHalf x).symm
  have h2 := measure_add_measure_compl (μ := volume) measurableSet_firstHalf
  rw [measure_univ, h] at h2
  have h3 : volume firstHalf ≠ 0 := fun h0 => by rw [h0] at h2; simp at h2
  exact ⟨h3, h ▸ h3⟩

/-- **The half-circle policy is not summably `L²`-mixing** (`def:summably_mixing`, whose `λ̂` is any
equivalent invariant measure, not assumed finite). -/
theorem halfCirclePolicy_not_isSummablyL2Mixing {θ : ℝ} (hθ : Irrational θ) :
    ¬ IsSummablyL2Mixing (halfCirclePolicy θ) volume := by
  rintro ⟨lamHat, hinv, hac, hac', hsum⟩
  haveI := (isEGFPolicy_halfCirclePolicy θ).isMarkovKernel
  by_cases htop : lamHat Set.univ = ∞
  · rcases trivial_of_lamHat_univ_eq_top (halfCirclePolicy θ) volume lamHat hac hsum htop
      measurableSet_firstHalf with h | h
    · exact volume_firstHalf_ne_zero.1 h
    · exact volume_firstHalf_ne_zero.2 h
  · exact halfCirclePolicy_not_exists_equivalent hθ
      ⟨lamHat, ⟨lt_top_iff_ne_top.2 htop⟩, hinv, hac, hac'⟩

/-- **`∞ · λ` is invariant and equivalent to `λ`** (every `θ`): « finite » cannot be dropped in
`halfCirclePolicy_not_exists_equivalent`. -/
theorem halfCirclePolicy_invariant_top_smul (θ : ℝ) :
    Kernel.Invariant (halfCirclePolicy θ) ((∞ : ℝ≥0∞) • (volume : Measure UnitAddCircle)) ∧
      (∞ : ℝ≥0∞) • (volume : Measure UnitAddCircle) ≪ volume ∧
      (volume : Measure UnitAddCircle) ≪ (∞ : ℝ≥0∞) • volume := by
  refine ⟨?_, Measure.AbsolutelyContinuous.rfl.smul_left ∞,
    Measure.absolutelyContinuous_smul ENNReal.top_ne_zero⟩
  have hpos : ∀ x, 0 < weightPushSum (stepMoves (circleRot θ)) (stepWeights halfP) x := fun x =>
    Finset.sum_pos (fun i _ => stepWeights_pos halfP_pos halfP_lt_one i _) Finset.univ_nonempty
  change ((∞ : ℝ≥0∞) • (volume : Measure UnitAddCircle)).bind (halfCirclePolicy θ) = _
  rw [Measure.bind_smul, (isEGFPolicy_halfCirclePolicy θ).bind_eq_withDensity_weightPushSum
    (measurePreserving_halfMoves θ), ← withDensity_smul _ (measurable_weightPushSum
      (measurable_stepWeights measurable_halfP)).ennreal_ofReal, ← withDensity_const]
  congr 1
  funext x
  exact ENNReal.top_mul (ENNReal.ofReal_pos.2 (hpos x)).ne'

/-- **Positive weights do not give a finite (nor a σ-finite) invariant `λ̂ ~ λ`** (assembly of (1) and (3), unconditional). For every
irrational `θ` the half-circle walk is an EGF of record, with weights in `[1/3, 2/3]`, whose kernel
is ergodic for `λ`; `λ` is not invariant; every finite invariant measure is singular; no finite
invariant measure is equivalent to `λ` (the hypothesis of Theorem B.1 fails); and it is not
summably `L²`-mixing. -/
theorem halfCircle_limits {θ : ℝ} (hθ : Irrational θ) :
    IsEGFErgodic volume (halfCircleFlow θ) (stepMoves (circleRot θ)) (stepWeights halfP) ∧
      (∀ i x, 1 / 3 ≤ stepWeights halfP i x ∧ stepWeights halfP i x ≤ 2 / 3) ∧
      IsKernelErgodic (halfCircleFlow θ).policy volume ∧
      ¬ Kernel.Invariant (halfCircleFlow θ).policy volume ∧
      (∀ ν : Measure UnitAddCircle, IsFiniteMeasure ν → ν.bind (halfCircleFlow θ).policy = ν →
        ν ⟂ₘ volume) ∧
      (∀ ν : Measure UnitAddCircle, SigmaFinite ν → ν.bind (halfCircleFlow θ).policy = ν →
        ν ≪ volume → ν = 0) ∧
      (¬ ∃ lamHat : Measure UnitAddCircle, IsFiniteMeasure lamHat ∧
        lamHat.bind (halfCircleFlow θ).policy = lamHat ∧ lamHat ≪ volume ∧ volume ≪ lamHat) ∧
      ¬ IsSummablyL2Mixing (halfCircleFlow θ).policy volume :=
  ⟨isEGFErgodic_halfCircleFlow hθ, halfWeights_mem,
    (isEGFErgodic_halfCircleFlow hθ).isKernelErgodic (stepWeights_pos halfP_pos halfP_lt_one),
    not_invariant_volume_halfCirclePolicy hθ,
    fun ν _ hinv => halfCirclePolicy_mutuallySingular hθ ν hinv,
    fun ν _ hinv hac => halfCirclePolicy_eq_zero_of_ac hθ ν hinv hac,
    halfCirclePolicy_not_exists_equivalent hθ, halfCirclePolicy_not_isSummablyL2Mixing hθ⟩

/-- The instance `θ = √2`: `halfCircle_limits` is not vacuous. -/
theorem halfCircle_limits_sqrt_two :
    ¬ ∃ lamHat : Measure UnitAddCircle, IsFiniteMeasure lamHat ∧
      lamHat.bind (halfCirclePolicy (√2)) = lamHat ∧ lamHat ≪ volume ∧ volume ≪ lamHat :=
  halfCirclePolicy_not_exists_equivalent irrational_sqrt_two

/-- **Irrationality is needed in both `Prop`s**: at `θ = ½`, `log h_ex` is a measurable coboundary;
at `θ = 0`, `h_0 = p/q` is not an integrable multiplicative coboundary, so the premise of
`ConzeGuivarchCor58Instance` holds, and Lebesgue measure is invariant, so its conclusion fails. -/
theorem halfCircle_irrational_needed :
    IsMeasurableCoboundary (circleRot (1 / 2)) volume (fun x => Real.log (halfH x)) ∧
      ¬ IsIntegrableMulCoboundary (circleRot 0) volume (cgH (circleRot 0) halfP) ∧
      Kernel.Invariant (halfCirclePolicy 0) volume := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun x => -Real.log (halfH x) / 2, measurable_halfH.log.neg.div_const 2,
      ae_of_all _ fun x => ?_⟩
    simp only [log_halfH_add_half]; ring
  · rintro ⟨φ, -, hφp, -, hφ⟩
    obtain ⟨x, hx⟩ := hφ.exists
    have h0 : circleRot 0 x = x := by simp
    rw [cgH, h0, div_self (hφp x).ne', ← halfH_eq] at hx
    unfold halfH at hx
    split_ifs at hx <;> norm_num at hx
  · refine (isEGFPolicy_halfCirclePolicy 0).invariant_of_isLambdaPreserving
      (measurePreserving_halfMoves 0) (ae_of_all _ fun x => ?_)
    rw [weightPushSum_eq_transferFun_one, transferFun_stepMoves]
    simp

end HalfCircle

/-! ## Pure types for an ergodic invariant measure -/

section PureTypes

variable {S : Type*} [MeasurableSpace S] {p : ℕ}

/-- **An ergodic invariant measure is of pure type**: `ν ≪ λ` or `ν ⟂ λ`, as soon as the moves map
`λ`-null sets to `λ`-null sets. Any weights. -/
theorem IsEGFPolicy.ac_or_mutuallySingular {lam : Measure S} [SigmaFinite lam] {π : Kernel S S}
    {Φ : Fin p → S ≃ᵐ S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π (fun i => Φ i) α)
    (hns : ∀ i, lam.map (Φ i).symm ≪ lam) {ν : Measure S} [IsFiniteMeasure ν]
    (hinv : ν.bind π = ν) (herg : IsKernelErgodic π ν) : ν ≪ lam ∨ ν ⟂ₘ lam := by
  haveI := hπ.isMarkovKernel
  obtain ⟨hs, ha⟩ := hπ.bind_lebesgue_parts hns hinv
  have hdec := Measure.haveLebesgueDecomposition_add ν lam
  obtain ⟨N, hN, hN0, hNc⟩ := Measure.mutuallySingular_singularPart ν lam
  set s := ν.singularPart lam with hsdef
  set a := lam.withDensity (ν.rnDeriv lam) with hadef
  have haN : a Nᶜ = 0 := withDensity_absolutelyContinuous _ _ hNc
  have hzero : ∀ {μ : Measure S} {B : Set S}, μ.bind π = μ → MeasurableSet B → μ B = 0 →
      ∀ᵐ x ∂μ, π x B = 0 := by
    intro μ B hμ hB h0
    rw [← hμ, Measure.bind_apply hB π.aemeasurable] at h0
    exact (lintegral_eq_zero_iff (π.measurable_coe hB)).1 h0
  have hsN : ∀ᵐ x ∂s, π x N = N.indicator 1 x := by
    filter_upwards [hzero hs hN hN0, measure_eq_zero_iff_ae_notMem.1 hN0] with x h1 h2
    rw [h1, indicator_of_notMem h2]
  have haN' : ∀ᵐ x ∂a, π x N = N.indicator 1 x := by
    filter_upwards [hzero ha hN.compl haN, measure_eq_zero_iff_ae_notMem.1 haN] with x h1 h2
    rw [indicator_of_mem (not_not.1 h2), Pi.one_apply]
    rwa [prob_compl_eq_zero_iff hN] at h1
  have hall : ∀ᵐ x ∂ν, π x N = N.indicator 1 x := by
    rw [hdec]; exact ae_add_measure_iff.2 ⟨hsN, haN'⟩
  rcases herg N hN hall with h | h
  · right
    refine ⟨N, hN, h, hNc⟩
  · left
    have h1 : s Nᶜ = 0 :=
      le_antisymm ((Measure.singularPart_le ν lam Nᶜ).trans_eq h) (zero_le)
    have h2 : s = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← union_compl_self N]
      exact measure_union_null hN0 h1
    rw [hdec, h2, zero_add]
    exact withDensity_absolutelyContinuous _ _

end PureTypes

/-! ## (4) Smooth weights on `𝕋ᵈ`, `d ≥ 2` (one cited `Prop`) -/

section Czudek

open scoped ContDiff

/-- The rotation `x ↦ x + θ` of `𝕋ᵈ`. -/
def torusRot {d : ℕ} (θ : UnitAddTorus (Fin d)) : UnitAddTorus (Fin d) ≃ᵐ UnitAddTorus (Fin d) :=
  MeasurableEquiv.addRight θ

/-- `θ₁, …, θ_d, 1` are rationally independent, for `θ ∈ 𝕋ᵈ = ℝᵈ/ℤᵈ`: no non-zero integer vector
`k` has `∑ kᵢ θᵢ ∈ ℤ`. -/
def IsRationallyIndependent {d : ℕ} (θ : UnitAddTorus (Fin d)) : Prop :=
  ∀ k : Fin d → ℤ, k ≠ 0 → ∑ i, k i • θ i ≠ 0

/-- A rationally independent rotation of `𝕋ᵈ` is ergodic. -/
theorem ergodic_torusRot {d : ℕ} {θ : UnitAddTorus (Fin d)} (hθ : IsRationallyIndependent θ) :
    Ergodic (torusRot θ) volume := by
  have h : ⇑(torusRot θ) = torusAffine 1 θ := by
    funext x
    change x + θ = torusLin 1 x + θ
    rw [torusLin_one]
  rw [h]
  refine ergodic_torusAffine_one_of_mFourier_ne_one fun k hk h1 => hθ k hk ?_
  rw [mFourier_apply_eq_toCircle, ← Circle.coe_one, ← AddCircle.toCircle_zero, Circle.coe_inj] at h1
  exact AddCircle.injective_toCircle one_ne_zero h1

/-- **czudek2025simple Thm 1(2)** (named `Prop`, cited, not proved here).

> « For every d ≥ 2 there exist α = (α1 , · · · , αd ) and p, q ∈ C ω (Td ) (symmetric) such that
> α1 , · · · , αd , 1 are rationally independent and the random walk in (1) possesses at least two
> different ergodic stationary measures. »

`C^ω(𝕋ᵈ)` is analyticity of the lift to `ℝᵈ`; « symmetric » is the source's (4),
`∫ log(p/q) = 0`; the walk goes from `z` to `z ± α` with probabilities `p(z)`, `q(z) = 1 − p(z)`. -/
def CzudekNonUniqueness : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ (θ : UnitAddTorus (Fin d)) (p : UnitAddTorus (Fin d) → ℝ) (hp : Measurable p),
    IsRationallyIndependent θ ∧
    ContDiff ℝ ω (fun x : Fin d → ℝ => p fun i => (x i : UnitAddCircle)) ∧
    (∀ x, 0 < p x) ∧ (∀ x, p x < 1) ∧ ∫ x, Real.log (p x / (1 - p x)) = 0 ∧
    ∃ μ ν : Measure (UnitAddTorus (Fin d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.bind (stepKernel (torusRot θ) p hp) = μ ∧ ν.bind (stepKernel (torusRot θ) p hp) = ν ∧
      IsKernelErgodic (stepKernel (torusRot θ) p hp) μ ∧
      IsKernelErgodic (stepKernel (torusRot θ) p hp) ν ∧ μ ≠ ν

/-- **Under `CzudekNonUniqueness`, a positive analytic policy with ergodic moves can have an ergodic
invariant probability singular to `λ`**, for every `d ≥ 2`. -/
theorem exists_singular_ergodic_of_czudek (hCz : CzudekNonUniqueness) {d : ℕ} (hd : 2 ≤ d) :
    ∃ (θ : UnitAddTorus (Fin d)) (p : UnitAddTorus (Fin d) → ℝ) (hp : Measurable p),
      Ergodic (torusRot θ) volume ∧
      ContDiff ℝ ω (fun x : Fin d → ℝ => p fun i => (x i : UnitAddCircle)) ∧
      (∀ x, 0 < p x) ∧ (∀ x, p x < 1) ∧
      ∃ ν : Measure (UnitAddTorus (Fin d)), IsProbabilityMeasure ν ∧
        ν.bind (stepKernel (torusRot θ) p hp) = ν ∧
        IsKernelErgodic (stepKernel (torusRot θ) p hp) ν ∧ ν ⟂ₘ volume := by
  obtain ⟨θ, p, hp, hθ, hsm, hp0, hp1, -, μ, ν, hμp, hνp, hμ, hν, hμe, hνe, hne⟩ := hCz d hd
  have hT := ergodic_torusRot hθ
  have hπ := isEGFPolicy_stepKernel (torusRot θ) hp hp0 hp1
  have hmp := measurePreserving_stepMoves (lam := volume) hT.toMeasurePreserving
  have hns := fun i => (nonsingular_of_measurePreserving (hmp i)).2
  refine ⟨θ, p, hp, hT, hsm, hp0, hp1, ?_⟩
  rcases hπ.ac_or_mutuallySingular hns hμ hμe with h1 | h1
  · rcases hπ.ac_or_mutuallySingular hns hν hνe with h2 | h2
    · exact absurd (hπ.eq_of_invariant_of_isProbabilityMeasure hmp
        (fun i => ae_of_all _ (stepWeights_pos hp0 hp1 i)) (ergodic_stepMoves hT) hμ hν h1 h2) hne
    · exact ⟨ν, hνp, hν, hνe, h2⟩
  · exact ⟨μ, hμp, hμ, hμe, h1⟩

end Czudek

/-! ## (5) No contraction on average -/

section Contraction

/-- A probability without atoms is not a Dirac mass. -/
theorem ne_dirac_of_noAtoms {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (lam : Measure X) [NoAtoms lam] (x : X) : lam ≠ Measure.dirac x := fun h => by
  have h1 := measure_singleton (μ := lam) x
  rw [h, Measure.dirac_apply_of_mem (mem_singleton x)] at h1
  exact one_ne_zero h1

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {p : ℕ}

/-- **No `λ`-preserving family contracts all pairs on average** (`X` compact metric, `λ` a
probability that is not a Dirac mass, any state-dependent weights): some `x ≠ y` have
`d(x, y) ≤ ∑ᵢ αᵢ(x) d(Φᵢ x, Φᵢ y)`. The proof evaluates `D(x) = ∫ d(x, y) dλ(y)` at its minimum. -/
theorem exists_dist_le_sum_dist {lam : Measure X} [IsProbabilityMeasure lam]
    (hlam : ∀ x, lam ≠ Measure.dirac x) {Φ : Fin p → X → X} {α : Fin p → X → ℝ}
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hα0 : ∀ i x, 0 ≤ α i x)
    (hα1 : ∀ x, ∑ i, α i x = 1) :
    ∃ x y, x ≠ y ∧ dist x y ≤ ∑ i, α i x * dist (Φ i x) (Φ i y) := by
  by_contra hcon
  have hlt : ∀ x y, x ≠ y → ∑ i, α i x * dist (Φ i x) (Φ i y) < dist x y := fun x y hxy =>
    not_le.1 fun h => hcon ⟨x, y, hxy, h⟩
  have hb : ∀ x y : X, dist x y ≤ Metric.diam (univ : Set X) := fun x y =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
  have hint : ∀ x, Integrable (fun y => dist x y) lam := fun x =>
    Integrable.of_bound (continuous_const.dist continuous_id).aestronglyMeasurable _
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]; exact hb x y)
  have hintΦ : ∀ i x, Integrable (fun y => dist (Φ i x) (Φ i y)) lam := fun i x =>
    (hΦ i).integrable_comp_of_integrable (hint (Φ i x))
  have hDc : Continuous fun x => ∫ y, dist x y ∂lam :=
    continuous_of_dominated (bound := fun _ => Metric.diam (univ : Set X))
      (fun x => (hint x).aestronglyMeasurable)
      (fun x => ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]; exact hb x y)
      (integrable_const _) (ae_of_all _ fun y => continuous_id.dist continuous_const)
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure lam
  obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hDc.continuousOn
  have hmin' : ∀ x, ∫ y, dist x₀ y ∂lam ≤ ∫ y, dist x y ∂lam := fun x => hmin (mem_univ x)
  have hpush : ∀ i, ∫ y, dist (Φ i x₀) (Φ i y) ∂lam = ∫ y, dist (Φ i x₀) y ∂lam := fun i => by
    have h := integral_map (μ := lam) (hΦ i).measurable.aemeasurable
      (f := fun y => dist (Φ i x₀) y) (by rw [(hΦ i).map_eq]; exact (hint _).aestronglyMeasurable)
    rw [(hΦ i).map_eq] at h
    exact h.symm
  have hsumi : Integrable (fun y => ∑ i, α i x₀ * dist (Φ i x₀) (Φ i y)) lam :=
    integrable_finsetSum _ fun i _ => (hintΦ i x₀).const_mul _
  have hge : ∫ y, dist x₀ y ∂lam ≤ ∫ y, ∑ i, α i x₀ * dist (Φ i x₀) (Φ i y) ∂lam := by
    rw [integral_finsetSum _ fun i _ => (hintΦ i x₀).const_mul _]
    simp_rw [integral_const_mul, hpush]
    calc ∫ y, dist x₀ y ∂lam = ∑ i, α i x₀ * ∫ y, dist x₀ y ∂lam := by
          rw [← Finset.sum_mul, hα1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmin' _) (hα0 i x₀)
  have hle : ∀ y, ∑ i, α i x₀ * dist (Φ i x₀) (Φ i y) ≤ dist x₀ y := fun y => by
    rcases eq_or_ne x₀ y with rfl | h
    · simp
    · exact (hlt x₀ y h).le
  have hG0 : ∫ y, (dist x₀ y - ∑ i, α i x₀ * dist (Φ i x₀) (Φ i y)) ∂lam = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun y => sub_nonneg.2 (hle y))
    rw [integral_sub (hint x₀) hsumi]; linarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => sub_nonneg.2 (hle y))
    ((hint x₀).sub hsumi)).1 hG0
  have hx₀ : (id : X → X) =ᵐ[lam] fun _ => x₀ := by
    filter_upwards [hae] with y hy
    by_contra h
    have h1 := hlt x₀ y fun h' => h h'.symm
    simp only [Pi.zero_apply] at hy
    linarith
  refine hlam x₀ ?_
  have h : lam.map id = lam.map fun _ => x₀ := Measure.map_congr hx₀
  rwa [Measure.map_id, Measure.map_const, measure_univ, one_smul] at h

/-- **B10(a)**: no `r` with `r(t) < t` for `t > 0` satisfies `∑ᵢ αᵢ(x) d(Φᵢ x, Φᵢ y) ≤ r(d(x, y))`
for all `x, y`. The planned continuity of `r` is not needed. -/
theorem not_contracting_on_average {lam : Measure X} [IsProbabilityMeasure lam]
    (hlam : ∀ x, lam ≠ Measure.dirac x) {Φ : Fin p → X → X} {α : Fin p → X → ℝ}
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hα0 : ∀ i x, 0 ≤ α i x)
    (hα1 : ∀ x, ∑ i, α i x = 1) :
    ¬ ∃ r : ℝ → ℝ, (∀ t, 0 < t → r t < t) ∧
      ∀ x y, ∑ i, α i x * dist (Φ i x) (Φ i y) ≤ r (dist x y) := by
  rintro ⟨r, hr, h⟩
  obtain ⟨x, y, hxy, hle⟩ := exists_dist_le_sum_dist hlam hΦ hα0 hα1
  exact absurd (hle.trans (h x y)) (not_le.2 (hr _ (dist_pos.2 hxy)))

/-- **Instance on the tori**: affine toroidal moves, any weights, never contract on average. -/
theorem torusAffine_not_contracting_on_average {d : ℕ} [NeZero d]
    {A : Fin p → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i, IsUnit (A i).det)
    (b : Fin p → UnitAddTorus (Fin d)) {α : Fin p → UnitAddTorus (Fin d) → ℝ}
    (hα0 : ∀ i x, 0 ≤ α i x) (hα1 : ∀ x, ∑ i, α i x = 1) :
    ¬ ∃ r : ℝ → ℝ, (∀ t, 0 < t → r t < t) ∧
      ∀ x y, ∑ i, α i x * dist (torusAffine (A i) (b i) x) (torusAffine (A i) (b i) y) ≤
        r (dist x y) := by
  haveI := noAtoms_volume_unitAddTorus d
  exact not_contracting_on_average (ne_dirac_of_noAtoms volume)
    (fun i => measurePreserving_torusAffine (hA i) (b i)) hα0 hα1

/-- **`λ ≠ δ_x` is needed**: on `[0, 1]` the constant move `0` preserves `δ₀` and contracts. -/
theorem dirac_contracts :
    MeasurePreserving (fun _ : unitInterval => (0 : unitInterval)) (Measure.dirac 0)
        (Measure.dirac 0) ∧
      ∃ r : ℝ → ℝ, (∀ t, 0 < t → r t < t) ∧ ∀ x y : unitInterval,
        ∑ _i : Fin 1, (1 : ℝ) * dist ((fun _ : unitInterval => (0 : unitInterval)) x)
          ((fun _ : unitInterval => (0 : unitInterval)) y) ≤ r (dist x y) := by
  refine ⟨⟨measurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩, fun t => t / 2,
    fun t ht => by linarith, fun x y => ?_⟩
  simp only [dist_self, mul_zero, Finset.sum_const_zero]
  positivity

end Contraction

/-! ## (6) No irreducibility -/

section Irreducible

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {p : ℕ}

/-- **B10(b): an EGF kernel is never `λ`-irreducible for a non-zero atomless `λ`**: the chain from
`x` stays in the countable set of the images of `x` under the words
(`IsEGFPolicy.pow_apply_eq_one`, `EGF/Quant/LInfty.lean`). Any measurable moves, any weights. -/
theorem IsEGFPolicy.not_isIrreducible {lam : Measure X} [NoAtoms lam] (hlam : lam ≠ 0)
    {π : Kernel X X} {Φ : Fin p → X → X} {α : Fin p → X → ℝ} (hπ : IsEGFPolicy π Φ α) :
    ¬ Kernel.IsIrreducible lam π := by
  intro hirr
  haveI := hπ.isMarkovKernel
  obtain ⟨x⟩ : Nonempty X := by
    by_contra h
    haveI := not_nonempty_iff.1 h
    exact hlam (Measure.eq_zero_of_isEmpty lam)
  set O : Set X := ⋃ n : ℕ, range fun w : Fin n → Fin p => wordMap Φ n w x with hO
  have hOc : O.Countable := countable_iUnion fun n => countable_range _
  have hOm : MeasurableSet O := hOc.measurableSet
  have hpos : 0 < lam Oᶜ := by
    rw [pos_iff_ne_zero]
    intro h
    exact hlam (Measure.measure_univ_eq_zero.1 (by
      rw [← union_compl_self O]; exact measure_union_null (hOc.measure_zero lam) h))
  obtain ⟨n, hn⟩ := hirr.irreducible hOm.compl hpos x
  haveI := isMarkovKernel_pow π n
  have h1 : (π ^ n) x O = 1 := hπ.pow_apply_eq_one hOm n x fun w =>
    mem_iUnion.2 ⟨n, mem_range_self w⟩
  exact hn.ne' ((prob_compl_eq_zero_iff hOm).2 h1)

/-- **Instances**: the half-circle policy, and every policy on the tori with affine moves. -/
theorem not_isIrreducible_instances (θ : ℝ) {d p : ℕ} [NeZero d]
    {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
    {A : Fin p → Matrix (Fin d) (Fin d) ℤ} {b : Fin p → UnitAddTorus (Fin d)}
    {α : Fin p → UnitAddTorus (Fin d) → ℝ}
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) α) :
    ¬ Kernel.IsIrreducible volume (halfCirclePolicy θ) ∧ ¬ Kernel.IsIrreducible volume π := by
  haveI := noAtoms_volume_unitAddCircle
  haveI := noAtoms_volume_unitAddTorus d
  exact ⟨(isEGFPolicy_halfCirclePolicy θ).not_isIrreducible (IsProbabilityMeasure.ne_zero volume),
    hπ.not_isIrreducible (IsProbabilityMeasure.ne_zero volume)⟩

end Irreducible

/-! ## (7) `δ₀` is invariant for linear torus moves -/

section DiracZero

/-- A common fixed point of the moves carries an invariant Dirac mass, whatever the weights. -/
theorem IsEGFPolicy.invariant_dirac_of_fixed {X : Type*} [MeasurableSpace X] {p : ℕ}
    {π : Kernel X X} {Φ : Fin p → X → X} {α : Fin p → X → ℝ} (hπ : IsEGFPolicy π Φ α) {x : X}
    (hx : ∀ i, Φ i x = x) : Kernel.Invariant π (Measure.dirac x) := by
  change (Measure.dirac x).bind π = Measure.dirac x
  rw [Measure.dirac_bind π.measurable, hπ.apply_eq x]
  simp_rw [hx]
  rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hπ.weight_nonneg i x,
    hπ.weight_sum x, ENNReal.ofReal_one, one_smul]

/-- Every kernel is ergodic for a Dirac mass. -/
theorem isKernelErgodic_dirac {X : Type*} [MeasurableSpace X] (π : Kernel X X) (x : X) :
    IsKernelErgodic π (Measure.dirac x) := by
  intro A hA _
  by_cases h : x ∈ A
  · right; rw [Measure.dirac_apply' _ hA.compl]; simp [h]
  · left; rw [Measure.dirac_apply' _ hA]; simp [h]

variable {d p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ}
  {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
  {α : Fin p → UnitAddTorus (Fin d) → ℝ}

/-- **B10(c)**: for linear torus moves (`b = 0`), `δ₀` is invariant whatever the weights. -/
theorem invariant_dirac_zero_of_linear
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) 0) α) :
    Kernel.Invariant π (Measure.dirac 0) :=
  hπ.invariant_dirac_of_fixed fun i => by
    rw [torusAffine_eq]; simp only [map_zero, add_zero]

/-- **Uniqueness among all invariant probabilities fails for linear torus moves**, as soon as one
invariant probability is `≪ λ` (`d ≥ 1`). -/
theorem not_existsUnique_invariant_of_linear [NeZero d]
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) 0) α) {ν : Measure (UnitAddTorus (Fin d))}
    [IsProbabilityMeasure ν] (hinv : Kernel.Invariant π ν) (hac : ν ≪ volume) :
    ¬ ∃! μ : Measure (UnitAddTorus (Fin d)), IsProbabilityMeasure μ ∧ Kernel.Invariant π μ := by
  intro h
  haveI := noAtoms_volume_unitAddTorus d
  have heq : ν = Measure.dirac 0 := h.unique ⟨inferInstance, hinv⟩
    ⟨inferInstance, invariant_dirac_zero_of_linear hπ⟩
  have h0 : ν {0} = 0 := hac (measure_singleton 0)
  rw [heq, Measure.dirac_apply_of_mem (mem_singleton _)] at h0
  exact one_ne_zero h0

/-- **Instance**: the minimal four moves on `𝕋²` with `b = 0` and uniform weights have two distinct
ergodic invariant probabilities, `λ` and `δ₀`. -/
theorem minimalMoves_two_ergodic_invariant :
    let π := torusUniformKernel minimalMoves (fun _ => (0 : UnitAddTorus (Fin 2)))
    Kernel.Invariant π volume ∧ IsKernelErgodic π volume ∧ Kernel.Invariant π (Measure.dirac 0) ∧
      IsKernelErgodic π (Measure.dirac 0) ∧
      (volume : Measure (UnitAddTorus (Fin 2))) ≠ Measure.dirac 0 := by
  intro π
  haveI := noAtoms_volume_unitAddTorus 2
  refine ⟨bind_torusUniformKernel isUnit_det_minimalMoves _, ?_,
    invariant_dirac_zero_of_linear (isEGFPolicy_torusUniformKernel (by norm_num) _ _),
    isKernelErgodic_dirac _ _, ne_dirac_of_noAtoms _ _⟩
  refine (isKernelErgodic_torusUniformKernel_iff (by norm_num) _ isUnit_det_minimalMoves _).2 ?_
  obtain ⟨hmem, c, hc⟩ := mem_torusAffineGroup_commutator minimalMoves isUnit_det_minimalMoves
    (fun _ => 0) (i := 0) (j := 2) rfl rfl
  refine isGroupErgodic_of_ergodic_mem hmem ?_
  rw [hc]
  exact ergodic_torusAffine_of_noPeriodic (by rw [det_catMat]; exact isUnit_one)
    noPeriodicVector_catMat c

end DiracZero

end EGF
