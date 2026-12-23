import EGF.Alpha.LambdaPreserving
import EGF.Alpha.NearConstant
import EGF.Alpha.Conductance
import EGF.SpectralGap.BurgerTorus
import EGF.SpectralGap.GabberGalilTorus

/-!
# The 𝕋² instances for state-dependent weights: explicit constants from `‖P_u|L²₀‖ ≤ 1 − 23/2640` for the moves `S^{±1}x + b`, `T^{±1}x + b`

`theo:universality_tori` — `main.tex:291` (not marked: its corrected form of record is
`EGF.universality_tori_of_record`, at the uniform policy; this file proves conclusions of the same
grade at state-dependent policies, see SCOPE)

> Any affine toroidal family is a universal EGF family provided mild technical assumptions on the
> $(\Phi_i)_{i=1}^p$. (`main.tex:291`)

> [...] a continuous family of generative flows using equation \eqref{equ:forward_policy}, which is
> then parameterized by the translation part of each $\Phi_i$ together with  a model having a softmax
> head $\forwardalpha$ and a scalar head $\foutstar$. (`main.tex:288`)

Target `T-egf-alpha-torus` (DEC-305 (1); SYNTHESIS "Q5–Q8", "The 𝕋² instance"). Notation:
`Φᵢx = Aᵢx + bᵢ`, `λ = volume`, `π(x) = ∑ᵢ αᵢ(x) δ_{Φᵢx}`, `T_α = transferOp₀ π λ̂ _`,
`P_u` the uniform-weight operator on `L²₀(λ)`, `‖P_u‖ ≤ 1 − g` for every `b` (`HasUniformTorusGap`).

## What is proved (no `sorry`)

| class, at `S^{±1}, T^{±1}` (`g = 23/2640`) | conclusion |
|---|---|
| (1) `TorusPreservingClass`: `∑αᵢ∘Φᵢ⁻¹ = 1` a.e., `αᵢ ≥ a > 0`; any `b` | `minimalMoves_lambdaPreserving`: `a ≤ 1/4`, `‖T_α‖ ≤ 1 − 23a/660` on `L²₀(λ)`, `γₙ ≤ (1 − 23a/660)^{2n}`, summable mixing, exponential decay, universal |
| (2) `TorusEdgeLogits`: softmax of `s`, `s_ī(Φᵢx) = sᵢ(x)`, `\|sᵢ\| ≤ B`; `b_ī = −Aᵢ⁻¹bᵢ` | `minimalMoves_edgeLogits`: `λ̂ = condMeasure λ (exp s)`, density in `[e^{−2B}, e^{2B}]`, `‖T_α‖ ≤ 1 − e^{−2B}·23/2640` on `L²₀(λ̂)`, `γₙ ≤ e^{4B}(1 − e^{−2B}·23/2640)^{2n}`, summable mixing, universal |
| (3) `TorusNearUniform`: `\|αᵢ − 1/4\| ≤ δᵢ` a.e., `δ = ∑δᵢ < 23/2640`; any `b` | `minimalMoves_nearUniform`: unique invariant probability `λ̂ = hλ ≪ λ`, `~ λ`, `‖h − 1‖₂ ≤ δ/(23/2640 − δ)`, `L²(λ)` decay at rate `1 − 23/2640 + δ`, ergodic, universal |

| | |
|---|---|
| `…mixing_universal` (two), `TorusNearUniform.invariant_universal` | (1)–(3) for any `d`, `p`, moves with a gap `g`: `1 − pag`, `1 − e^{−2B}g`, `δ/(g − δ)` |
| `isPairedTranslation_iff`, `isPairedTranslation_minimalMoves_iff` | paired translations = inverse moves; at the minimal moves, a bijection with two free translations `b₀, b₂` |
| `minimalMoves_nearUniform_of_logits` | logits `\|sᵢ\| ≤ 1/240` suffice for class 3, no symmetry |
| **`affineToroidalFamily_minimalMoves_alpha`** | (4) for every parameter of a model whose head lies in one of the classes, the conclusions of that class |
| `InTorusAlphaClass.isUniversalFamilyEps` | Theorem 3.5 with a head of the three classes in place of the uniform one |
| `hasUniformTorusGap_burgerMoves`, `…_sqrt_three`, `burgerMoves_alpha_universal` | the shears: `g = (3 − 2√2)/8`, and `1 − √3/2` if `\|mm'\| ≥ 4` |
| `exists_nonconstant_preserving`, `…_edgeLogits`, `…_nearUniform` | non-constant members of each class, at every `b` (every paired `b`; every `B > 0`; every `0 < δ < 23/2640`); in (2), (3) `λπ ≠ λ` |

**Class 3 is small**: `23/2640 ≈ 0.0087` bounds the *sum* of the four deviations; equal ones are
below `0.0022`, i.e. each weight within `0.9 %` of `1/4`. In class 1, `a ≤ 1/4`: the norm bound is
never below `1 − 23/2640 ≈ 0.991`. At the gap `1807/94400 ≈ 0.0191` (`EGF.Quant.SharpConstants`:
`minimalMoves_alpha_gaps_sharp`, `exists_nonconstant_nearUniform_sharp`) class 3 is
`δ < 1807/94400`, and logits `|sᵢ| ≤ 1/107` suffice.

## Hypothesis checklist

| paper (`:288–291`) | here |
|---|---|
| `Aᵢ ∈ SL_d(ℤ)`, `p` moves | ⚠ strengthened in the headline: `d = 2`, `p = 4`, `S^{±1}, T^{±1}` (the example of `:293`, `:1022`) |
| translation parts are parameters | ✓ classes 1 and 3: any `b`; ⚠ strengthened in class 2: paired (two free translations of four) |
| softmax head `α` | ⚠ strengthened: `α_θ` in one of the three classes |
| "universal" | for the policy: `IsUniversalPolicy` (ε, bounded outflows); for the family: `IsUniversalFamilyEps`, if the model realizes that head with outflows dense in the `L²` cone (C-31's hypothesis, at `α_{θ₀}` instead of `1/p`) |

## SCOPE (disclosed)

No `sorry`, no cited input. `theo:universality_tori` is not marked: nothing here says a trained
model lies in one of the classes, and a general `α(x)` is in none; a floor alone does not suffice:
at the minimal four moves with a common fixed point, some measurable weights `≥ a` give a policy
which is not universal, for every `a < 1/11`
(`EGF.not_torusWeightFloorUniversal`, `EGF/Alpha/TorusSink.lean`).
A strengthening for the new
iteration (DEC-303); it anchors no corrections entry. In class 3 summable `L²`-mixing is proved only
if `h` is bounded (last clause), which is neither proved nor refuted; the gap gives `h ∈ L^q(λ)` for
some `q > 2` (`EGF.IsEGFPolicy.nearConst_moments`, `EGF/Alpha/DensityTails.lean`).
Continuity of the family is not
encoded (`AffineToroidalModel`). The constants are upper bounds on norms, not claimed sharp. The
constants of SYNTHESIS are `[D]` items, proved here. Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-alpha-torus` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

/-! ## The moves, and the uniform gap at every translation -/

section Classes

variable {d p : ℕ} {A : Fin p → Matrix (Fin d) (Fin d) ℤ}

/-- The moves `x ↦ Aᵢx + bᵢ` of `𝕋^d` as measurable equivalences. -/
abbrev torusMoves (hA : ∀ i, IsUnit (A i).det) (b : Fin p → UnitAddTorus (Fin d)) :
    Fin p → UnitAddTorus (Fin d) ≃ᵐ UnitAddTorus (Fin d) :=
  fun i => torusAffineMEquiv (A i) (b i) (hA i)

/-- **The input**: `‖P_u|L²₀(λ; ℝ)‖ ≤ 1 − g` for the uniform weights `u = (1/p, …, 1/p)` and
**every** choice of the translations. -/
def HasUniformTorusGap (hA : ∀ i, IsUnit (A i).det) (g : ℝ) : Prop :=
  ∀ b : Fin p → UnitAddTorus (Fin d), NormGap (markovOp₀ ℝ (fun _ : Fin p => (1 / p : ℝ))
    (measurePreserving_torusAffineMEquiv hA b)) (1 - g)

/-- **Class 1, `λ`-preserving weights bounded below**: `αᵢ ≥ a > 0` and `∑ᵢ αᵢ ∘ Φᵢ⁻¹ = 1` a.e. -/
structure TorusPreservingClass (hA : ∀ i, IsUnit (A i).det) (b : Fin p → UnitAddTorus (Fin d))
    (a : ℝ) (α : Fin p → UnitAddTorus (Fin d) → ℝ) : Prop where
  pos : 0 < a
  le : ∀ i x, a ≤ α i x
  preserving : IsLambdaPreserving volume (torusMoves hA b) α

/-- The softmax weights `exp sᵢ / ∑ⱼ exp sⱼ` of the logits `s`. -/
def softmaxWeights {X : Type*} (s : Fin p → X → ℝ) : Fin p → X → ℝ :=
  fun i x => Real.exp (s i x) / ∑ j, Real.exp (s j x)

/-- **Paired translations** `b_{bar i} = −Aᵢ⁻¹bᵢ`: with `A_{bar i} = Aᵢ⁻¹`, the moves `bar i` and
`i` are inverse to each other (`isPairedTranslation_iff`). -/
def IsPairedTranslation (A : Fin p → Matrix (Fin d) (Fin d) ℤ) (bar : Fin p → Fin p)
    (b : Fin p → UnitAddTorus (Fin d)) : Prop :=
  ∀ i, b (bar i) = -torusLin (A i)⁻¹ (b i)

/-- **Class 2, edge-symmetric logits**: moves closed under inversion (`A_{bar i}Aᵢ = 1`, paired
translations), measurable logits with `s_{bar i}(Φᵢ x) = sᵢ(x)` and `|sᵢ| ≤ B`. The weights are
`softmaxWeights s`. -/
structure TorusEdgeLogits (A : Fin p → Matrix (Fin d) (Fin d) ℤ) (b : Fin p → UnitAddTorus (Fin d))
    (bar : Fin p → Fin p) (B : ℝ) (s : Fin p → UnitAddTorus (Fin d) → ℝ) : Prop where
  involutive : Function.Involutive bar
  pairing : ∀ i, A (bar i) * A i = 1
  paired : IsPairedTranslation A bar b
  measurable : ∀ i, Measurable (s i)
  edge_symm : ∀ i x, s (bar i) (torusAffine (A i) (b i) x) = s i x
  bound : ∀ i x, |s i x| ≤ B

/-- **Class 3, near-uniform weights**: `|αᵢ − 1/p| ≤ δᵢ` a.e., with `∑ᵢ δᵢ < g`. -/
structure TorusNearUniform (g : ℝ) (dev : Fin p → ℝ) (α : Fin p → UnitAddTorus (Fin d) → ℝ) :
    Prop where
  dev_ae : ∀ i, ∀ᵐ x, |α i x - 1 / p| ≤ dev i
  sum_lt : ∑ i, dev i < g

/-! ### The pairing of the translations -/

/-- **Paired translations are exactly those for which the paired moves are inverse.** -/
theorem isPairedTranslation_iff (hA : ∀ i, IsUnit (A i).det) {bar : Fin p → Fin p}
    (hbar : ∀ i, A (bar i) * A i = 1) (b : Fin p → UnitAddTorus (Fin d)) :
    IsPairedTranslation A bar b ↔
      ∀ i x, torusMoves hA b (bar i) x = (torusMoves hA b i).symm x := by
  have hinv : ∀ i, (A i)⁻¹ = A (bar i) := fun i => Matrix.inv_eq_left_inv (hbar i)
  have e1 : ∀ i x, torusMoves hA b (bar i) x = torusLin (A (bar i)) x + b (bar i) := fun _ _ => rfl
  have e2 : ∀ i x, (torusMoves hA b i).symm x =
      torusLin (A i)⁻¹ x + -torusLin (A i)⁻¹ (b i) := fun _ _ => rfl
  refine ⟨fun h i x => ?_, fun h i => ?_⟩
  · rw [e1, e2, h i, hinv]
  · have h0 := h i 0
    rwa [e1, e2, map_zero, map_zero, zero_add, zero_add] at h0

/-! ### (1) The `λ`-preserving class -/

/-- **(1) `λ`-preserving weights `αᵢ ≥ a`**: `pa ≤ 1`, `λπ = λ`,
**`‖T_α|L²₀(λ)‖ ≤ 1 − p a g`**, `γₙ ≤ (1 − p a g)^{2n}`, summable `L²`-mixing with `λ̂ = λ`,
exponential decay, universality and ergodicity. -/
theorem TorusPreservingClass.mixing_universal {hA : ∀ i, IsUnit (A i).det}
    {b : Fin p → UnitAddTorus (Fin d)} {a : ℝ} {α : Fin p → UnitAddTorus (Fin d) → ℝ}
    (h : TorusPreservingClass hA b a α) {g : ℝ} (hg0 : 0 < g) (hg : HasUniformTorusGap hA g)
    {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))} [IsMarkovKernel π]
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) α) :
    p * a ≤ 1 ∧ ∃ hinv : (volume : Measure (UnitAddTorus (Fin d))).bind π = volume,
      NormGap (transferOp₀ π volume hinv) (1 - p * a * g) ∧
      (∀ n, mixingCoeff π volume volume n ≤ ENNReal.ofReal ((1 - p * a * g) ^ (2 * n))) ∧
      IsSummablyL2Mixing π volume ∧ HasExponentialL2Decay π volume ∧
      IsUniversalPolicy volume π ∧ IsKernelErgodic π volume := by
  have hπ' : IsEGFPolicy π (fun i => ⇑(torusMoves hA b i)) α := hπ
  have hΦ := measurePreserving_torusAffineMEquiv hA b
  have hp : p ≠ 0 := by
    rintro rfl
    simpa using hπ.weight_sum 0
  haveI : NeZero p := ⟨hp⟩
  have hp0 : (0 : ℝ) < p := by positivity
  have hc0 : (0 : ℝ) < p * a := mul_pos hp0 h.pos
  have hc1 : p * a ≤ 1 := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => α i 0) a fun i _ => h.le i 0
    rwa [hπ.weight_sum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hc : ∀ i x, p * a * (fun _ : Fin p => (1 / p : ℝ)) i ≤ α i x := fun i x => by
    have e : p * a * (1 / p) = a := by field_simp
    simp only [e]; exact h.le i x
  have hw0 := burgerTorus_uniformWeight_nonneg (p := p)
  have hw1 := burgerTorus_sum_uniformWeight (p := p)
  have hinv : (volume : Measure (UnitAddTorus (Fin d))).bind π = volume :=
    hπ'.invariant_of_isLambdaPreserving hΦ h.preserving
  have hP := (hg b).powContraction_one
  have hT := hπ'.normGap_transferOp₀_of_normGap hΦ hinv hw0 hw1 hc0.le hc1 hc (hg b)
  have hm := hπ'.isSummablyL2Mixing_of_constPowContraction hΦ hinv hw0 hw1 hc0 hc1 hc one_pos
    (by linarith) hP
  have hu := hπ'.isUniversalPolicy_of_constPowContraction hΦ hinv hw0 hw1 hc0 hc1 hc one_pos
    (by linarith) hP
  refine ⟨hc1, hinv, ?_, fun n => ?_, hm.1, hm.2, hu.1, hu.2⟩
  · have e : p * a * (1 - g) + (1 - p * a) = 1 - p * a * g := by ring
    rwa [e] at hT
  · have h1 := hπ'.mixingCoeff_le_of_powContraction hΦ hinv hw0 hw1 hc0.le hc1 hc hP n
    have e : 1 - (p * a) ^ 1 * (1 - (1 - g)) = 1 - p * a * g := by ring
    rwa [e, Nat.div_one] at h1

/-! ### (2) The conductance class -/

/-- The weights `softmaxWeights s` are positive. -/
theorem softmaxWeights_pos {X : Type*} (s : Fin p → X → ℝ) (i : Fin p) (x : X) :
    0 < softmaxWeights s i x :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)

/-- The weights `softmaxWeights s` sum to `1`. -/
theorem sum_softmaxWeights [NeZero p] {X : Type*} (s : Fin p → X → ℝ) (x : X) :
    ∑ i, softmaxWeights s i x = 1 := by
  simp only [softmaxWeights]
  rw [← Finset.sum_div, div_self]
  exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

/-- The weights `softmaxWeights s` are measurable. -/
theorem measurable_softmaxWeights {X : Type*} [MeasurableSpace X] {s : Fin p → X → ℝ}
    (hs : ∀ i, Measurable (s i)) (i : Fin p) : Measurable (softmaxWeights s i) :=
  (hs i).exp.div (Finset.measurable_sum _ fun j _ => (hs j).exp)

/-- **(2) Edge-symmetric softmax logits in `[−B, B]`**, paired translations: the explicit
`λ̂ = (∑ exp sⱼ/∫∑ exp sⱼ) λ` is an invariant probability with density in `[e^{−2B}, e^{2B}]`,
**`‖T_α|L²₀(λ̂)‖ ≤ 1 − e^{−2B} g`**, `γₙ ≤ e^{4B}(1 − e^{−2B} g)^{2n}`, summable `L²`-mixing,
universality and ergodicity. -/
theorem TorusEdgeLogits.mixing_universal (hA : ∀ i, IsUnit (A i).det)
    {b : Fin p → UnitAddTorus (Fin d)} {bar : Fin p → Fin p} {B : ℝ}
    {s : Fin p → UnitAddTorus (Fin d) → ℝ} (h : TorusEdgeLogits A b bar B s) {g : ℝ} (hg0 : 0 < g)
    (hg : HasUniformTorusGap hA g)
    {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))} [IsMarkovKernel π]
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) (softmaxWeights s)) :
    IsProbabilityMeasure (condMeasure volume fun i x => Real.exp (s i x)) ∧
      (∀ x, Real.exp (-(2 * B)) ≤ condDensity volume (fun i x => Real.exp (s i x)) x ∧
        condDensity volume (fun i x => Real.exp (s i x)) x ≤ Real.exp (2 * B)) ∧
      condMeasure volume (fun i x => Real.exp (s i x)) ≪ volume ∧
      volume ≪ condMeasure volume (fun i x => Real.exp (s i x)) ∧
      ∃ hinv : (condMeasure volume fun i x => Real.exp (s i x)).bind π
          = condMeasure volume fun i x => Real.exp (s i x),
        NormGap (transferOp₀ π (condMeasure volume fun i x => Real.exp (s i x)) hinv)
          (1 - Real.exp (-(2 * B)) * g) ∧
        (∀ n, mixingCoeff π volume (condMeasure volume fun i x => Real.exp (s i x)) n
          ≤ ENNReal.ofReal (Real.exp (4 * B) * (1 - Real.exp (-(2 * B)) * g) ^ (2 * n))) ∧
        IsSummablyL2Mixing π volume ∧ IsUniversalPolicy volume π ∧ IsKernelErgodic π volume := by
  haveI : NeZero p := ⟨by
    rintro rfl
    simpa using hπ.weight_sum 0⟩
  have hsymm := (isPairedTranslation_iff hA h.pairing b).1 h.paired
  have hΦ := measurePreserving_torusAffineMEquiv hA b
  have hc := isConductanceFamily_exp (Φ := torusMoves hA b) h.involutive hsymm h.measurable
    h.edge_symm
  have h1 : ∀ i x, Real.exp (-B) ≤ Real.exp (s i x) := fun i x =>
    Real.exp_le_exp.2 (abs_le.1 (h.bound i x)).1
  have h2 : ∀ i x, Real.exp (s i x) ≤ Real.exp B := fun i x =>
    Real.exp_le_exp.2 (abs_le.1 (h.bound i x)).2
  have e : Real.exp (-B) / Real.exp B = Real.exp (-(2 * B)) := by
    rw [← Real.exp_sub]; congr 1; ring
  have e' : Real.exp B / Real.exp (-B) = Real.exp (2 * B) := by
    rw [← Real.exp_sub]; congr 1; ring
  obtain ⟨b1, -, -, b2, b3, -⟩ :=
    mixing_universal_condKernel hc hΦ (Real.exp_pos _) h1 h2 (by linarith) (hg b)
  have hd := fun x => condDensity_mem (lam := volume) hc (Real.exp_pos (-B)) h1 h2 x
  simp only [e, e'] at hd
  obtain ⟨hinv, k1, k2, k3⟩ := mixing_universal_softmax (Φ := torusMoves hA b) h.involutive hsymm
    h.measurable h.edge_symm h.bound hπ hΦ (by linarith) (hg b)
  rw [sub_sub_cancel] at k1 k2
  exact ⟨b1, hd, b2, b3, hinv, k1, k2, k3⟩

/-! ### (3) The near-uniform class -/

/-- `δᵢ < g ≤ 1/p`: the weights of the near-uniform class are positive a.e. -/
theorem TorusNearUniform.pos {g : ℝ} {dev : Fin p → ℝ} {α : Fin p → UnitAddTorus (Fin d) → ℝ}
    (h : TorusNearUniform g dev α) (hgp : g ≤ 1 / p) (i : Fin p) : ∀ᵐ x, 0 < α i x := by
  refine nearConst_pos_of_lt (w := fun _ => (1 / p : ℝ)) h.dev_ae (fun i => ?_) i
  have h0 := nearConst_dev_nonneg (w := fun _ : Fin p => (1 / p : ℝ)) h.dev_ae
  exact ((Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans_lt h.sum_lt).trans_le
    hgp

/-- **(3) Near-uniform weights, `δ = ∑ᵢ δᵢ < g`** (`g ≤ 1/p`): there is a density `h ≥ 0` with
`∫h dλ = 1` and **`‖h − 1‖₂ ≤ δ/(g − δ)`** such that `λ̂ = hλ` is an invariant probability, the only
one `≪ λ`, equivalent to `λ`; `π` is ergodic for it and universal; `φπⁿ → (∫φ dλ) h` in `L²(λ)` at
rate `1 − g + δ`; and if `h ≤ M` a.e., `γₙ ≤ M(1 − g + δ)^{2n}` and `π` is summably `L²`-mixing. -/
theorem TorusNearUniform.invariant_universal (hA : ∀ i, IsUnit (A i).det)
    {b : Fin p → UnitAddTorus (Fin d)} {g : ℝ} {dev : Fin p → ℝ}
    {α : Fin p → UnitAddTorus (Fin d) → ℝ} (h : TorusNearUniform g dev α) (hgp : g ≤ 1 / p)
    (hg : HasUniformTorusGap hA g)
    {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) α) :
    ∃ h : UnitAddTorus (Fin d) → ℝ, Measurable h ∧ (∀ x, 0 ≤ h x) ∧ MemLp h 2 volume ∧
      ∫ x, h x = 1 ∧
      eLpNorm (fun x => h x - 1) 2 volume ≤ ENNReal.ofReal ((∑ i, dev i) / (g - ∑ i, dev i)) ∧
      IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
      (volume.withDensity fun x => ENNReal.ofReal (h x)).bind π
        = volume.withDensity (fun x => ENNReal.ofReal (h x)) ∧
      (∀ μ : Measure (UnitAddTorus (Fin d)), IsProbabilityMeasure μ → μ.bind π = μ →
        μ ≪ volume → μ = volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
      volume ≪ (volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
      IsKernelErgodic π (volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
      IsUniversalPolicy volume π ∧
      (∀ φ : UnitAddTorus (Fin d) → ℝ, MemLp φ 2 volume → ∀ n : ℕ,
        eLpNorm (fun x => transfer π volume n φ x - (∫ y, φ y) * h x) 2 volume ≤
          ENNReal.ofReal ((1 - g + ∑ i, dev i) ^ n) *
            eLpNorm (fun x => φ x - (∫ y, φ y) * h x) 2 volume) ∧
      ∀ M : ℝ, (∀ᵐ x, h x ≤ M) →
        (∀ n, mixingCoeff π volume (volume.withDensity fun x => ENNReal.ofReal (h x)) n ≤
          ENNReal.ofReal (M * (1 - g + ∑ i, dev i) ^ (2 * n))) ∧ IsSummablyL2Mixing π volume := by
  haveI : NeZero p := ⟨by
    rintro rfl
    simpa using hπ.weight_sum 0⟩
  have hπ' : IsEGFPolicy π (fun i => ⇑(torusMoves hA b i)) α := hπ
  have hΦ := measurePreserving_torusAffineMEquiv hA b
  have hw1 := burgerTorus_sum_uniformWeight (p := p)
  have hlt : 1 - g + ∑ i, dev i < 1 := by linarith [h.sum_lt]
  obtain ⟨f, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hπ'.nearConst_invariant hΦ
    (w := fun _ => (1 / p : ℝ)) hw1 h.dev_ae (hg b) hlt
  obtain ⟨-, u2, u3⟩ := hπ'.nearConst_universal hΦ (w := fun _ => (1 / p : ℝ)) hw1 h.dev_ae (hg b)
    hlt (h.pos hgp)
  rw [sub_sub_cancel] at f5
  obtain ⟨u4, u5⟩ := u2 _ f6 f7 (withDensity_absolutelyContinuous _ _)
  refine ⟨f, f1, f2, f3, f4, f5, f6, f7, f8, u4, u5, u3, f9, fun M hM => ?_⟩
  obtain ⟨m1, m2⟩ := hπ'.nearConst_mixing hΦ (w := fun _ => (1 / p : ℝ)) h.dev_ae (hg b) hM
  exact ⟨m1, m2 hlt (h.pos hgp) f6 f7⟩

/-- **Small logits are near uniform**, with no symmetry of the logits or of the translations: if
`|sᵢ| ≤ B` then `|αᵢ − 1/p| ≤ (e^{2B} − 1)/p`, so `δ ≤ e^{2B} − 1`, and `e^{2B} − 1 < g` puts the
softmax weights in class 3. -/
theorem torusNearUniform_softmaxWeights [NeZero p] {s : Fin p → UnitAddTorus (Fin d) → ℝ}
    {B g : ℝ} (hB : ∀ i x, |s i x| ≤ B) (hBg : Real.exp (2 * B) - 1 < g) :
    TorusNearUniform g (fun _ => (Real.exp (2 * B) - 1) / p) (softmaxWeights s) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  refine ⟨fun i => ae_of_all _ fun x => ?_, ?_⟩
  · have h1 : ∀ i, Real.exp (-B) ≤ Real.exp (s i x) := fun i =>
      Real.exp_le_exp.2 (abs_le.1 (hB i x)).1
    have h2 : ∀ i, Real.exp (s i x) ≤ Real.exp B := fun i =>
      Real.exp_le_exp.2 (abs_le.1 (hB i x)).2
    have l1 : p * Real.exp (-B) ≤ ∑ j, Real.exp (s j x) := by
      simpa using Finset.card_nsmul_le_sum Finset.univ (fun j => Real.exp (s j x)) _
        fun j _ => h1 j
    have l2 : ∑ j, Real.exp (s j x) ≤ p * Real.exp B := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => Real.exp (s j x)) _
        fun j _ => h2 j
    have hS : 0 < ∑ j, Real.exp (s j x) := (mul_pos hp (Real.exp_pos _)).trans_le l1
    have e2 : Real.exp B = Real.exp (2 * B) * Real.exp (-B) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (2 * B) * Real.exp (-(2 * B)) = 1 := by
      rw [← Real.exp_add]; simp
    have e4 : Real.exp (-B) = Real.exp (-(2 * B)) * Real.exp B := by
      rw [← Real.exp_add]; congr 1; ring
    have up : softmaxWeights s i x ≤ Real.exp (2 * B) / p := by
      rw [softmaxWeights, div_le_div_iff₀ hS hp]
      calc Real.exp (s i x) * p ≤ Real.exp B * p := mul_le_mul_of_nonneg_right (h2 i) hp.le
        _ = Real.exp (2 * B) * (p * Real.exp (-B)) := by rw [e2]; ring
        _ ≤ _ := by gcongr
    have lo : Real.exp (-(2 * B)) / p ≤ softmaxWeights s i x := by
      rw [softmaxWeights, div_le_div_iff₀ hp hS]
      calc Real.exp (-(2 * B)) * ∑ j, Real.exp (s j x)
          ≤ Real.exp (-(2 * B)) * (p * Real.exp B) := by gcongr
        _ = Real.exp (-B) * p := by rw [e4]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (h1 i) hp.le
    have hmid : 1 - Real.exp (-(2 * B)) ≤ Real.exp (2 * B) - 1 := by
      nlinarith [sq_nonneg (Real.exp (2 * B) - 1), Real.exp_pos (2 * B), Real.exp_pos (-(2 * B))]
    have hmid' := div_le_div_of_nonneg_right hmid hp.le
    rw [sub_div] at hmid'
    rw [abs_le, sub_div]
    rw [sub_div] at hmid'
    constructor <;> linarith
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hp.ne']
    exact hBg

/-! ### The three classes together, and families -/

/-- **The union of the three classes**, at the constant `g`. -/
def InTorusAlphaClass (hA : ∀ i, IsUnit (A i).det) (g : ℝ) (b : Fin p → UnitAddTorus (Fin d))
    (α : Fin p → UnitAddTorus (Fin d) → ℝ) : Prop :=
  (∃ a, TorusPreservingClass hA b a α) ∨
    (∃ bar B s, TorusEdgeLogits A b bar B s ∧ α = softmaxWeights s) ∨
    ∃ dev, TorusNearUniform g dev α

/-- **Every EGF policy with weights in one of the three classes is universal.** -/
theorem InTorusAlphaClass.isUniversalPolicy {hA : ∀ i, IsUnit (A i).det} {g : ℝ}
    {b : Fin p → UnitAddTorus (Fin d)} {α : Fin p → UnitAddTorus (Fin d) → ℝ}
    (h : InTorusAlphaClass hA g b α) (hg0 : 0 < g) (hgp : g ≤ 1 / p) (hg : HasUniformTorusGap hA g)
    {π : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))} [IsMarkovKernel π]
    (hπ : IsEGFPolicy π (fun i => torusAffine (A i) (b i)) α) : IsUniversalPolicy volume π := by
  rcases h with ⟨a, h⟩ | ⟨bar, B, s, h, rfl⟩ | ⟨dev, h⟩
  · obtain ⟨-, -, -, -, -, -, hu, -⟩ := h.mixing_universal hg0 hg hπ
    exact hu
  · obtain ⟨-, -, -, -, -, -, -, -, hu, -⟩ := h.mixing_universal hA hg0 hg hπ
    exact hu
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := h.invariant_universal hA hgp hg hπ
    exact hu

/-- **Theorem 3.5 with a state-dependent policy in place of the uniform one** (C-31's richness, at
the policy of a parameter `θ₀`): if the weights `α_{θ₀}` lie in one of the three classes at the
translations `b_{θ₀}`, and the model realizes this very head with a set `D` of outflows dense in the
non-negative cone of `L²(λ)`, the affine toroidal family is ε-universal. -/
theorem InTorusAlphaClass.isUniversalFamilyEps {hA : ∀ i, IsUnit (A i).det} {g : ℝ} (hg0 : 0 < g)
    (hgp : g ≤ 1 / p) (hg : HasUniformTorusGap hA g) (M : AffineToroidalModel d p) (θ₀ : M.Θ)
    (h : InTorusAlphaClass hA g (M.b θ₀) (M.α θ₀)) (D : Set (UnitAddTorus (Fin d) → ℝ))
    (hdense : IsDenseNonnegConeL2 volume D)
    (hD : ∀ f ∈ D, ∃ θ, M.b θ = M.b θ₀ ∧ M.α θ = M.α θ₀ ∧ M.f θ = f) :
    IsUniversalFamilyEps volume (affineToroidalFamily A M) := by
  refine isUniversalFamilyEps_of_policy_of_isDenseNonnegConeL2 volume _ (M.flow A θ₀).policy
    (h.isUniversalPolicy hg0 hgp hg (isEGFPolicy_flow M A θ₀)) D (fun f hf => ?_) hdense
  obtain ⟨θ, h1, h2, h3⟩ := hD f hf
  refine ⟨M.flow A θ, ⟨θ, rfl⟩, ?_, ?_⟩
  · simp only [AffineToroidalModel.flow, h1, h2]
  · simp only [AffineToroidalModel.flow, h3]

/-- **The model with one state-dependent head**: translations `b`, softmax head `α`, and every
scalar head `f ≥ 0` in `L²(λ)` (`l2ToroidalModel` is the case `α = 1/p`). -/
def fixedHeadModel (b : Fin p → UnitAddTorus (Fin d)) (α : Fin p → UnitAddTorus (Fin d) → ℝ)
    (hm : ∀ i, Measurable (α i)) (h0 : ∀ i x, 0 < α i x) (h1 : ∀ x, ∑ i, α i x = 1) :
    AffineToroidalModel d p where
  Θ := {f : UnitAddTorus (Fin d) → ℝ // MemLp f 2 volume ∧ ∀ s, 0 ≤ f s}
  nonempty := ⟨⟨0, MemLp.zero, fun _ => le_rfl⟩⟩
  b _ := b
  α _ := α
  f θ := θ.1
  measurable_α _ := hm
  α_pos _ := h0
  α_sum _ := h1
  lintegral_f_ne_top θ := Markov.lintegral_ofReal_ne_top (θ.2.1.integrable one_le_two)

/-- The family of the model with one head in one of the three classes is ε-universal. -/
theorem InTorusAlphaClass.isUniversalFamilyEps_fixedHeadModel {hA : ∀ i, IsUnit (A i).det} {g : ℝ}
    (hg0 : 0 < g) (hgp : g ≤ 1 / p) (hg : HasUniformTorusGap hA g)
    {b : Fin p → UnitAddTorus (Fin d)} {α : Fin p → UnitAddTorus (Fin d) → ℝ}
    (h : InTorusAlphaClass hA g b α)
    (hm : ∀ i, Measurable (α i)) (h0 : ∀ i x, 0 < α i x) (h1 : ∀ x, ∑ i, α i x = 1) :
    IsUniversalFamilyEps volume (affineToroidalFamily A (fixedHeadModel b α hm h0 h1)) :=
  h.isUniversalFamilyEps hg0 hgp hg (fixedHeadModel b α hm h0 h1)
    ⟨0, MemLp.zero, fun _ => le_rfl⟩ {f | MemLp f 2 volume ∧ ∀ s, 0 ≤ f s}
    (fun f hf hfnn η hη => ⟨f, ⟨hf, hfnn⟩, hf.1, by simpa using hη⟩)
    fun f hf => ⟨⟨f, hf⟩, rfl, rfl, rfl⟩

end Classes

/-! ## EGF's minimal four moves: `g = 23/2640` -/

section Minimal

/-- **The input for `S^{±1}x + b, T^{±1}x + b`**: `g = 23/2640`, every translation
(`minimalMoves_gaps`). -/
theorem hasUniformTorusGap_minimalMoves :
    HasUniformTorusGap isUnit_det_minimalMoves (23 / 2640) :=
  fun b => (minimalMoves_gaps b).1

/-- `23/2640 ≤ 1/4`. -/
theorem minimalGap_le : (23 / 2640 : ℝ) ≤ 1 / (4 : ℕ) := by norm_num

/-- **(1) at the minimal four moves**: `λ`-preserving weights `αᵢ ≥ a` have `a ≤ 1/4` and
**`‖T_α|L²₀(λ)‖ ≤ 1 − 23a/660`** (`4a · 23/2640 = 23a/660`), with every conclusion of
`TorusPreservingClass.mixing_universal`; every translation. -/
theorem minimalMoves_lambdaPreserving {b : Fin 4 → UnitAddTorus (Fin 2)} {a : ℝ}
    {α : Fin 4 → UnitAddTorus (Fin 2) → ℝ}
    (h : TorusPreservingClass isUnit_det_minimalMoves b a α)
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))} [IsMarkovKernel π]
    (hπ : IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) α) :
    a ≤ 1 / 4 ∧ ∃ hinv : (volume : Measure (UnitAddTorus (Fin 2))).bind π = volume,
      NormGap (transferOp₀ π volume hinv) (1 - 23 * a / 660) ∧
      (∀ n, mixingCoeff π volume volume n ≤ ENNReal.ofReal ((1 - 23 * a / 660) ^ (2 * n))) ∧
      IsSummablyL2Mixing π volume ∧ HasExponentialL2Decay π volume ∧
      IsUniversalPolicy volume π ∧ IsKernelErgodic π volume := by
  obtain ⟨h1, h2⟩ := h.mixing_universal (by norm_num) hasUniformTorusGap_minimalMoves hπ
  have e : (1 : ℝ) - (4 : ℕ) * a * (23 / 2640) = 1 - 23 * a / 660 := by push_cast; ring
  rw [e] at h2
  push_cast at h1
  exact ⟨by linarith, h2⟩

/-- **(2) at the minimal four moves**: edge-symmetric logits in `[−B, B]`, paired translations:
**`‖T_α|L²₀(λ̂)‖ ≤ 1 − e^{−2B} · 23/2640`** for the explicit `λ̂`. -/
theorem minimalMoves_edgeLogits {b : Fin 4 → UnitAddTorus (Fin 2)} {B : ℝ}
    {s : Fin 4 → UnitAddTorus (Fin 2) → ℝ} (h : TorusEdgeLogits minimalMoves b burgerPairing B s)
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))} [IsMarkovKernel π]
    (hπ : IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) (softmaxWeights s)) :
    IsProbabilityMeasure (condMeasure volume fun i x => Real.exp (s i x)) ∧
      (∀ x, Real.exp (-(2 * B)) ≤ condDensity volume (fun i x => Real.exp (s i x)) x ∧
        condDensity volume (fun i x => Real.exp (s i x)) x ≤ Real.exp (2 * B)) ∧
      condMeasure volume (fun i x => Real.exp (s i x)) ≪ volume ∧
      volume ≪ condMeasure volume (fun i x => Real.exp (s i x)) ∧
      ∃ hinv : (condMeasure volume fun i x => Real.exp (s i x)).bind π
          = condMeasure volume fun i x => Real.exp (s i x),
        NormGap (transferOp₀ π (condMeasure volume fun i x => Real.exp (s i x)) hinv)
          (1 - Real.exp (-(2 * B)) * (23 / 2640)) ∧
        (∀ n, mixingCoeff π volume (condMeasure volume fun i x => Real.exp (s i x)) n
          ≤ ENNReal.ofReal
            (Real.exp (4 * B) * (1 - Real.exp (-(2 * B)) * (23 / 2640)) ^ (2 * n))) ∧
        IsSummablyL2Mixing π volume ∧ IsUniversalPolicy volume π ∧ IsKernelErgodic π volume :=
  h.mixing_universal isUnit_det_minimalMoves (by norm_num) hasUniformTorusGap_minimalMoves hπ

/-- **(3) at the minimal four moves**: `|αᵢ − 1/4| ≤ δᵢ` a.e. and `δ = ∑ᵢ δᵢ < 23/2640` give the
invariant `λ̂ = hλ ~ λ`, unique, **`‖h − 1‖₂ ≤ δ/(23/2640 − δ)`**, decay in `L²(λ)` at rate
`1 − 23/2640 + δ`, ergodicity and universality; every translation. -/
theorem minimalMoves_nearUniform {b : Fin 4 → UnitAddTorus (Fin 2)} {dev : Fin 4 → ℝ}
    {α : Fin 4 → UnitAddTorus (Fin 2) → ℝ} (h : TorusNearUniform (23 / 2640) dev α)
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))}
    (hπ : IsEGFPolicy π (fun i => torusAffine (minimalMoves i) (b i)) α) :
    ∃ h : UnitAddTorus (Fin 2) → ℝ, Measurable h ∧ (∀ x, 0 ≤ h x) ∧ MemLp h 2 volume ∧
      ∫ x, h x = 1 ∧
      eLpNorm (fun x => h x - 1) 2 volume
        ≤ ENNReal.ofReal ((∑ i, dev i) / (23 / 2640 - ∑ i, dev i)) ∧
      IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
      (volume.withDensity fun x => ENNReal.ofReal (h x)).bind π
        = volume.withDensity (fun x => ENNReal.ofReal (h x)) ∧
      (∀ μ : Measure (UnitAddTorus (Fin 2)), IsProbabilityMeasure μ → μ.bind π = μ →
        μ ≪ volume → μ = volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
      volume ≪ (volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
      IsKernelErgodic π (volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
      IsUniversalPolicy volume π ∧
      (∀ φ : UnitAddTorus (Fin 2) → ℝ, MemLp φ 2 volume → ∀ n : ℕ,
        eLpNorm (fun x => transfer π volume n φ x - (∫ y, φ y) * h x) 2 volume ≤
          ENNReal.ofReal ((1 - 23 / 2640 + ∑ i, dev i) ^ n) *
            eLpNorm (fun x => φ x - (∫ y, φ y) * h x) 2 volume) ∧
      ∀ M : ℝ, (∀ᵐ x, h x ≤ M) →
        (∀ n, mixingCoeff π volume (volume.withDensity fun x => ENNReal.ofReal (h x)) n ≤
          ENNReal.ofReal (M * (1 - 23 / 2640 + ∑ i, dev i) ^ (2 * n))) ∧
        IsSummablyL2Mixing π volume :=
  h.invariant_universal isUnit_det_minimalMoves minimalGap_le hasUniformTorusGap_minimalMoves hπ

/-- **How small class 3 is, in logits**: any measurable softmax head with `|sᵢ| ≤ 1/240` on the
minimal four moves is in class 3 (`e^{1/120} − 1 < 23/2640`); no edge symmetry, any translations. -/
theorem minimalMoves_nearUniform_of_logits {s : Fin 4 → UnitAddTorus (Fin 2) → ℝ}
    (hs : ∀ i x, |s i x| ≤ 1 / 240) :
    TorusNearUniform (23 / 2640) (fun _ => (Real.exp (2 * (1 / 240)) - 1) / (4 : ℕ))
      (softmaxWeights s) := by
  refine torusNearUniform_softmaxWeights hs ?_
  have h := Real.exp_bound_div_one_sub_of_interval (x := 2 * (1 / 240)) (by norm_num) (by norm_num)
  have e : (1 : ℝ) / (1 - 2 * (1 / 240)) - 1 < 23 / 2640 := by norm_num
  linarith

/-! ### The paired translations leave two free -/

/-- The paired translations `(c₀, −S⁻¹c₀, c₁, −T⁻¹c₁)` of two free translations. -/
def pairedTranslations (c : Fin 2 → UnitAddTorus (Fin 2)) : Fin 4 → UnitAddTorus (Fin 2) :=
  ![c 0, -torusLin matS⁻¹ (c 0), c 1, -torusLin matT⁻¹ (c 1)]

/-- **The paired translations of the minimal moves are parametrized by two free translations**
`c₀, c₁ ∈ 𝕋²` (`b₀ = c₀`, `b₂ = c₁`), bijectively. -/
theorem isPairedTranslation_minimalMoves_iff (b : Fin 4 → UnitAddTorus (Fin 2)) :
    IsPairedTranslation minimalMoves burgerPairing b ↔ ∃! c, pairedTranslations c = b := by
  have hS : IsUnit matS.det := by rw [det_matS]; exact isUnit_one
  have hT : IsUnit matT.det := by rw [det_matT]; exact isUnit_one
  constructor
  · intro h
    refine ⟨![b 0, b 2], ?_, fun c hc => ?_⟩
    · funext i
      fin_cases i
      · rfl
      · exact (h 0).symm
      · rfl
      · exact (h 2).symm
    · funext j
      fin_cases j
      · exact congrFun hc 0
      · exact congrFun hc 2
  · rintro ⟨c, rfl, -⟩ i
    fin_cases i
    · rfl
    · change c 0 = -torusLin (matS⁻¹)⁻¹ (-torusLin matS⁻¹ (c 0))
      rw [map_neg, neg_neg, ← torusLin_mul, Matrix.nonsing_inv_nonsing_inv _ hS,
        Matrix.mul_nonsing_inv _ hS, torusLin_one]
    · rfl
    · change c 1 = -torusLin (matT⁻¹)⁻¹ (-torusLin matT⁻¹ (c 1))
      rw [map_neg, neg_neg, ← torusLin_mul, Matrix.nonsing_inv_nonsing_inv _ hT,
        Matrix.mul_nonsing_inv _ hT, torusLin_one]

/-- The translations of two free ones are paired. -/
theorem isPairedTranslation_pairedTranslations (c : Fin 2 → UnitAddTorus (Fin 2)) :
    IsPairedTranslation minimalMoves burgerPairing (pairedTranslations c) :=
  (isPairedTranslation_minimalMoves_iff _).2 ⟨c, rfl, fun c' hc => by
    funext j
    fin_cases j
    · exact congrFun hc 0
    · exact congrFun hc 2⟩

/-! ### (4) The affine toroidal family -/

/-- **(4) The affine toroidal family with a softmax head, at the minimal four moves**: for
**every** parameter `θ` of a model `M`, with the translations `b_θ` and the weights `α_θ`, the
policy of the flow of `θ` satisfies:
* class 1 (`α_θ` `λ`-preserving, `≥ a`): summably `L²`-mixing with `λ̂ = λ`,
  `γₙ ≤ (1 − 23a/660)^{2n}`;
* class 2 (`b_θ` paired, `α_θ` the softmax of edge-symmetric logits in `[−B, B]`): summably
  `L²`-mixing, with the explicit `λ̂` of density in `[e^{−2B}, e^{2B}]` and
  `γₙ ≤ e^{4B}(1 − e^{−2B} · 23/2640)^{2n}`;
* class 3 (`|α_θ − 1/4| ≤ δᵢ`, `δ = ∑δᵢ < 23/2640`): an invariant probability `λ̂ = hλ ~ λ`,
  `‖h − 1‖₂ ≤ δ/(23/2640 − δ)`, for which the policy is ergodic.
In each class the policy is universal for `λ`. -/
theorem affineToroidalFamily_minimalMoves_alpha (M : AffineToroidalModel 2 4) :
    ∀ θ : M.Θ,
      (∀ a, TorusPreservingClass isUnit_det_minimalMoves (M.b θ) a (M.α θ) →
        volume.bind (M.flow minimalMoves θ).policy = volume ∧
        (∀ n, mixingCoeff (M.flow minimalMoves θ).policy volume volume n
          ≤ ENNReal.ofReal ((1 - 23 * a / 660) ^ (2 * n))) ∧
        IsSummablyL2Mixing (M.flow minimalMoves θ).policy volume ∧
        IsUniversalPolicy volume (M.flow minimalMoves θ).policy) ∧
      (∀ B s, TorusEdgeLogits minimalMoves (M.b θ) burgerPairing B s → M.α θ = softmaxWeights s →
        (condMeasure volume fun i x => Real.exp (s i x)).bind (M.flow minimalMoves θ).policy
          = condMeasure volume (fun i x => Real.exp (s i x)) ∧
        (∀ x, Real.exp (-(2 * B)) ≤ condDensity volume (fun i x => Real.exp (s i x)) x ∧
          condDensity volume (fun i x => Real.exp (s i x)) x ≤ Real.exp (2 * B)) ∧
        (∀ n, mixingCoeff (M.flow minimalMoves θ).policy volume
            (condMeasure volume fun i x => Real.exp (s i x)) n
          ≤ ENNReal.ofReal
            (Real.exp (4 * B) * (1 - Real.exp (-(2 * B)) * (23 / 2640)) ^ (2 * n))) ∧
        IsSummablyL2Mixing (M.flow minimalMoves θ).policy volume ∧
        IsUniversalPolicy volume (M.flow minimalMoves θ).policy) ∧
      (∀ dev, TorusNearUniform (23 / 2640) dev (M.α θ) →
        (∃ h : UnitAddTorus (Fin 2) → ℝ, Measurable h ∧ (∀ x, 0 ≤ h x) ∧
          eLpNorm (fun x => h x - 1) 2 volume
            ≤ ENNReal.ofReal ((∑ i, dev i) / (23 / 2640 - ∑ i, dev i)) ∧
          IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
          (volume.withDensity fun x => ENNReal.ofReal (h x)).bind (M.flow minimalMoves θ).policy
            = volume.withDensity (fun x => ENNReal.ofReal (h x)) ∧
          volume ≪ (volume.withDensity fun x => ENNReal.ofReal (h x)) ∧
          IsKernelErgodic (M.flow minimalMoves θ).policy
            (volume.withDensity fun x => ENNReal.ofReal (h x))) ∧
        IsUniversalPolicy volume (M.flow minimalMoves θ).policy) := by
  intro θ
  have hπ := isEGFPolicy_flow M minimalMoves θ
  refine ⟨fun a h => ?_, fun B s h hs => ?_, fun dev h => ?_⟩
  · obtain ⟨-, h1, -, h2, h3, -, h4, -⟩ := minimalMoves_lambdaPreserving h hπ
    exact ⟨h1, h2, h3, h4⟩
  · rw [hs] at hπ
    obtain ⟨-, h1, -, -, h2, -, h3, h4, h5, -⟩ := minimalMoves_edgeLogits h hπ
    exact ⟨h2, h1, h3, h4, h5⟩
  · obtain ⟨f, f1, f2, -, -, f5, f6, f7, -, f9, f10, f11, -⟩ := minimalMoves_nearUniform h hπ
    exact ⟨⟨f, f1, f2, f5, f6, f7, f9, f10⟩, f11⟩

end Minimal

/-! ## The Burger families: `g = (3 − 2√2)/8`, and `g = 1 − √3/2` for `|m m'| ≥ 4` -/

section Burger

/-- A complex norm gap of the uniform weights `1/4` at every translation is a
`HasUniformTorusGap`. -/
theorem hasUniformTorusGap_of_complex {A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ}
    (hA : ∀ i, IsUnit (A i).det) {c g : ℝ} (hc1 : c < 1) (hcg : c = 1 - g)
    (h : ∀ b : Fin 4 → UnitAddTorus (Fin 2), NormGap (markovOp₀ ℂ (fun _ : Fin 4 => (1 / 4 : ℝ))
      (fun i => measurePreserving_torusAffine (hA i) (b i))) c) : HasUniformTorusGap hA g :=
  fun b => hcg ▸ (torusUniformKernel_gaps_of_normGap hA b hc1
    (by rw [burgerTorus_uniformWeight_four]; exact h b)).1

/-- **Burger's families** (`m, m' ≥ 1`): `g = (3 − 2√2)/8 ≈ 1/46.6`, every translation. -/
theorem hasUniformTorusGap_burgerMoves {m m' : ℤ} (hm : 1 ≤ m) (hm' : 1 ≤ m') :
    HasUniformTorusGap (isUnit_det_burgerMoves m m') ((3 - 2 * Real.sqrt 2) / 8) :=
  fun b => (burgerMoves_gaps hm hm' b).1

/-- **Shears with `|m m'| ≥ 4`** (Sanov's at `m = m' = 2`): `g = 1 − √3/2 ≈ 0.134`, every
translation (`burgerMoves_normGap_sqrt_three`). -/
theorem hasUniformTorusGap_burgerMoves_sqrt_three {m m' : ℤ} (hmm : 4 ≤ |m * m'|) :
    HasUniformTorusGap (isUnit_det_burgerMoves m m') (1 - Real.sqrt 3 / 2) :=
  hasUniformTorusGap_of_complex _ (c := Real.sqrt 3 / 2) (by linarith [sqrt_three_bounds.2])
    (by ring) (burgerMoves_normGap_sqrt_three hmm)

/-- `0 < (3 − 2√2)/8 ≤ 1/4` and `0 < 1 − √3/2 ≤ 1/4`: both constants meet the hypotheses of the
three classes at `p = 4`. -/
theorem burgerGap_mem :
    (0 < (3 - 2 * Real.sqrt 2) / 8 ∧ (3 - 2 * Real.sqrt 2) / 8 ≤ 1 / (4 : ℕ)) ∧
      0 < 1 - Real.sqrt 3 / 2 ∧ 1 - Real.sqrt 3 / 2 ≤ 1 / (4 : ℕ) := by
  have h3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 := Real.one_lt_sqrt_two
  have := one_sixth_le_three_sub_two_sqrt_two
  have := sqrt_three_bounds.2
  push_cast
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **The three classes for the shear families**, both constants: weights in one of the classes at
`g` give a universal policy. The gaps `1 − 4a g`, `1 − e^{−2B} g` and `δ/(g − δ)` are
`TorusPreservingClass.mixing_universal`, `TorusEdgeLogits.mixing_universal` and
`TorusNearUniform.invariant_universal` at these `g`. -/
theorem burgerMoves_alpha_universal {m m' : ℤ} {b : Fin 4 → UnitAddTorus (Fin 2)}
    {α : Fin 4 → UnitAddTorus (Fin 2) → ℝ}
    {π : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))} [IsMarkovKernel π]
    (hπ : IsEGFPolicy π (fun i => torusAffine (burgerMoves m m' i) (b i)) α) :
    (1 ≤ m → 1 ≤ m' →
      InTorusAlphaClass (isUnit_det_burgerMoves m m') ((3 - 2 * Real.sqrt 2) / 8) b α →
        IsUniversalPolicy volume π) ∧
      (4 ≤ |m * m'| →
        InTorusAlphaClass (isUnit_det_burgerMoves m m') (1 - Real.sqrt 3 / 2) b α →
          IsUniversalPolicy volume π) :=
  ⟨fun hm hm' h => h.isUniversalPolicy burgerGap_mem.1.1 burgerGap_mem.1.2
      (hasUniformTorusGap_burgerMoves hm hm') hπ,
    fun hmm h => h.isUniversalPolicy burgerGap_mem.2.1 burgerGap_mem.2.2
      (hasUniformTorusGap_burgerMoves_sqrt_three hmm) hπ⟩

end Burger

/-! ## Non-constant policies in each class -/

section Witnesses

/-- **Non-constant weights**: no constant vector `w` has `αᵢ = wᵢ` a.e. for every `i`. -/
def IsNonconstantHead (α : Fin 4 → UnitAddTorus (Fin 2) → ℝ) : Prop :=
  ¬ ∃ w : Fin 4 → ℝ, ∀ i, α i =ᵐ[volume] fun _ => w i

/-- A continuous weight taking two values makes the head non-constant. -/
theorem isNonconstantHead_of_continuous {α : Fin 4 → UnitAddTorus (Fin 2) → ℝ} {i : Fin 4}
    (hc : Continuous (α i)) {x y : UnitAddTorus (Fin 2)} (hxy : α i x ≠ α i y) :
    IsNonconstantHead α := by
  rintro ⟨w, hw⟩
  have h := (hc.ae_eq_iff_eq volume continuous_const).1 (hw i)
  exact hxy ((congrFun h x).trans (congrFun h y).symm)

/-- Every point of `𝕋²` is a double. -/
theorem exists_two_nsmul_eq (y : UnitAddTorus (Fin 2)) : ∃ x, (2 : ℕ) • x = y :=
  ⟨DivisibleBy.div y (2 : ℤ), by
    rw [← natCast_zsmul]; exact DivisibleBy.div_cancel y two_ne_zero⟩

/-- The norm of `𝕋²` (the sup of the distances to `0` on the two circles) is at most `1/2`. -/
theorem norm_torus_le (x : UnitAddTorus (Fin 2)) : ‖x‖ ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := x i) one_ne_zero

/-- `𝕋²` is not a point. -/
theorem exists_torus_ne_zero : ∃ q : UnitAddTorus (Fin 2), q ≠ 0 := by
  refine ⟨fun _ => ((1 / 2 : ℝ) : UnitAddCircle), fun h => ?_⟩
  have h0 := congrFun h 0
  have : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (1 : ℝ)
  rw [show ((1 / 2 : ℝ) : UnitAddCircle) = 0 from h0, norm_zero] at this
  norm_num at this

/-- The weights `(1/4 + t u, 1/4 − t u, 1/4, 1/4)`: a tilt between the paired moves `0` and `1`. -/
def tiltWeights (t : ℝ) (u : UnitAddTorus (Fin 2) → ℝ) : Fin 4 → UnitAddTorus (Fin 2) → ℝ :=
  ![fun x => 1 / 4 + t * u x, fun x => 1 / 4 - t * u x, fun _ => 1 / 4, fun _ => 1 / 4]

theorem continuous_tiltWeights (t : ℝ) {u : UnitAddTorus (Fin 2) → ℝ} (hu : Continuous u)
    (i : Fin 4) : Continuous (tiltWeights t u i) := by
  fin_cases i
  · exact continuous_const.add (continuous_const.mul hu)
  · exact continuous_const.sub (continuous_const.mul hu)
  · exact continuous_const
  · exact continuous_const

theorem sum_tiltWeights (t : ℝ) (u : UnitAddTorus (Fin 2) → ℝ) (x : UnitAddTorus (Fin 2)) :
    ∑ i, tiltWeights t u i x = 1 := by
  rw [Fin.sum_univ_four]
  change (1 / 4 + t * u x) + (1 / 4 - t * u x) + 1 / 4 + 1 / 4 = 1
  ring

/-- `|αᵢ − 1/4| ≤ t/2` on the two tilted moves and `0` on the others, for `0 ≤ u ≤ 1/2`. -/
theorem abs_tiltWeights_sub_le {t : ℝ} (ht : 0 ≤ t) {u : UnitAddTorus (Fin 2) → ℝ}
    (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1 / 2) (i : Fin 4) (x : UnitAddTorus (Fin 2)) :
    |tiltWeights t u i x - 1 / 4| ≤ ![t / 2, t / 2, 0, 0] i := by
  have h2 := mul_nonneg ht (h0 x)
  have h3 := mul_le_mul_of_nonneg_left (h1 x) ht
  fin_cases i
  · change |1 / 4 + t * u x - 1 / 4| ≤ t / 2
    rw [abs_le]; constructor <;> linarith
  · change |1 / 4 - t * u x - 1 / 4| ≤ t / 2
    rw [abs_le]; constructor <;> linarith
  · change |(1 / 4 : ℝ) - 1 / 4| ≤ 0
    simp
  · change |(1 / 4 : ℝ) - 1 / 4| ≤ 0
    simp

/-- `S_α − 1 = t (u ∘ Φ₀⁻¹ − u ∘ Φ₁⁻¹)` for the tilted weights. -/
theorem weightPushSum_tiltWeights (b : Fin 4 → UnitAddTorus (Fin 2)) (t : ℝ)
    (u : UnitAddTorus (Fin 2) → ℝ) (y : UnitAddTorus (Fin 2)) :
    weightPushSum (torusMoves isUnit_det_minimalMoves b) (tiltWeights t u) y =
      1 + t * (u ((torusMoves isUnit_det_minimalMoves b 0).symm y)
        - u ((torusMoves isUnit_det_minimalMoves b 1).symm y)) := by
  rw [weightPushSum, Fin.sum_univ_four]
  change (1 / 4 + t * u _) + (1 / 4 - t * u _) + 1 / 4 + 1 / 4 = _
  ring

/-- **The involution between the moves `0` and `1`**: `Φ₁⁻¹y = e − Φ₀⁻¹y` for a fixed `e = e(b)`
(because `S² = −1`). -/
theorem exists_symm_one_eq_sub (b : Fin 4 → UnitAddTorus (Fin 2)) :
    ∃ e : UnitAddTorus (Fin 2), ∀ y, (torusMoves isUnit_det_minimalMoves b 1).symm y =
      e - (torusMoves isUnit_det_minimalMoves b 0).symm y := by
  have hS : IsUnit matS.det := by rw [det_matS]; exact isUnit_one
  refine ⟨-torusLin matS (b 1) - torusLin matS⁻¹ (b 0), fun y => ?_⟩
  have h1 : (torusMoves isUnit_det_minimalMoves b 1).symm y =
      torusLin (matS⁻¹)⁻¹ y + -torusLin (matS⁻¹)⁻¹ (b 1) := rfl
  have h0 : (torusMoves isUnit_det_minimalMoves b 0).symm y =
      torusLin matS⁻¹ y + -torusLin matS⁻¹ (b 0) := rfl
  have hneg : torusLin matS y = -torusLin matS⁻¹ y := by
    rw [matS_inv]
    funext i
    rw [Pi.neg_apply, torusLin_apply, torusLin_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> simp [matS]
  rw [h1, h0, Matrix.nonsing_inv_nonsing_inv _ hS, hneg]
  abel

/-- **Class 1 is inhabited by a non-constant policy at every choice of the four translations**: for
some `e ∈ 𝕋²` (depending on `b`), the weights `α = (1/4 + u/4, 1/4 − u/4, 1/4, 1/4)`,
`u(x) = ‖2x − e‖`, are continuous, positive, of sum `1`, non-constant, `λ`-preserving and
`≥ 1/8` (so `‖T_α‖ ≤ 1 − 23/5280`), and the family of the model with this head is ε-universal and
made of summably `L²`-mixing policies. -/
theorem exists_nonconstant_preserving (b : Fin 4 → UnitAddTorus (Fin 2)) :
    ∃ (α : Fin 4 → UnitAddTorus (Fin 2) → ℝ) (hm : ∀ i, Measurable (α i))
      (h0 : ∀ i x, 0 < α i x) (h1 : ∀ x, ∑ i, α i x = 1),
      (∃ e, α = tiltWeights (1 / 4) fun x => ‖(2 : ℕ) • x - e‖) ∧
      (∀ i, Continuous (α i)) ∧ IsNonconstantHead α ∧
      TorusPreservingClass isUnit_det_minimalMoves b (1 / 8) α ∧
      IsUniversalFamilyEps volume
        (affineToroidalFamily minimalMoves (fixedHeadModel b α hm h0 h1)) ∧
      ∀ F ∈ affineToroidalFamily minimalMoves (fixedHeadModel b α hm h0 h1),
        IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (b i)) α ∧
        (∀ n, mixingCoeff F.policy volume volume n
          ≤ ENNReal.ofReal ((1 - 23 / 5280) ^ (2 * n))) ∧
        IsSummablyL2Mixing F.policy volume := by
  obtain ⟨e, he⟩ := exists_symm_one_eq_sub b
  set u : UnitAddTorus (Fin 2) → ℝ := fun x => ‖(2 : ℕ) • x - e‖ with hu
  have huc : Continuous u := ((continuous_id.nsmul 2).sub continuous_const).norm
  have hu0 : ∀ x, 0 ≤ u x := fun _ => norm_nonneg _
  have hu1 : ∀ x, u x ≤ 1 / 2 := fun _ => norm_torus_le _
  have hc := continuous_tiltWeights (1 / 4) huc
  have hle : ∀ i x, (1 / 8 : ℝ) ≤ tiltWeights (1 / 4) u i x := fun i x => by
    have h := abs_le.1 (abs_tiltWeights_sub_le (t := 1 / 4) (by norm_num) hu0 hu1 i x)
    have h' : (![(1 / 4 : ℝ) / 2, (1 / 4 : ℝ) / 2, 0, 0] : Fin 4 → ℝ) i ≤ 1 / 8 := by
      fin_cases i <;> norm_num
    linarith [h.1]
  have hpos : ∀ i x, 0 < tiltWeights (1 / 4) u i x := fun i x => by linarith [hle i x]
  have hclass : TorusPreservingClass isUnit_det_minimalMoves b (1 / 8) (tiltWeights (1 / 4) u) := by
    refine ⟨by norm_num, hle, ae_of_all _ fun y => ?_⟩
    rw [weightPushSum_tiltWeights, he y]
    have : u (e - (torusMoves isUnit_det_minimalMoves b 0).symm y) =
        u ((torusMoves isUnit_det_minimalMoves b 0).symm y) := by
      simp only [hu]
      rw [← norm_neg]
      congr 1
      rw [nsmul_sub, two_nsmul e]
      abel
    rw [this, sub_self, mul_zero, add_zero, Pi.one_apply]
  have hncst : IsNonconstantHead (tiltWeights (1 / 4) u) := by
    obtain ⟨q, hq⟩ := exists_torus_ne_zero
    obtain ⟨x, hx⟩ := exists_two_nsmul_eq (q + e)
    obtain ⟨y, hy⟩ := exists_two_nsmul_eq e
    refine isNonconstantHead_of_continuous (hc 0) (x := x) (y := y) ?_
    change 1 / 4 + 1 / 4 * ‖(2 : ℕ) • x - e‖ ≠ 1 / 4 + 1 / 4 * ‖(2 : ℕ) • y - e‖
    rw [hx, hy, add_sub_cancel_right, sub_self, norm_zero]
    have := norm_pos_iff.2 hq
    intro h
    linarith
  refine ⟨tiltWeights (1 / 4) u, fun i => (hc i).measurable, hpos, sum_tiltWeights _ _, ⟨e, rfl⟩,
    hc, hncst, hclass, ?_, ?_⟩
  · exact InTorusAlphaClass.isUniversalFamilyEps_fixedHeadModel (by norm_num) minimalGap_le
      hasUniformTorusGap_minimalMoves (Or.inl ⟨_, hclass⟩) _ _ _
  · rintro F ⟨θ, rfl⟩
    have hπ := isEGFPolicy_flow (fixedHeadModel b (tiltWeights (1 / 4) u)
      (fun i => (hc i).measurable) hpos (sum_tiltWeights _ _)) minimalMoves θ
    obtain ⟨-, -, -, h2, h3, -⟩ := minimalMoves_lambdaPreserving hclass hπ
    have e8 : (1 : ℝ) - 23 * (1 / 8) / 660 = 1 - 23 / 5280 := by norm_num
    rw [e8] at h2
    exact ⟨hπ, h2, h3⟩

/-- **Class 3 is inhabited by a non-constant policy that does not preserve `λ`, at every choice of
the four translations and every size `0 < t < 23/2640`**: `α = (1/4 + t u, 1/4 − t u, 1/4, 1/4)`,
`u(x) = ‖x − q‖` for some `q ∈ 𝕋²`, has `δ = (t/2, t/2, 0, 0)` of sum `t`; `λπ ≠ λ`, so the
invariant `λ̂ ~ λ` is not `λ`; and the family of the model with this head is ε-universal. -/
theorem exists_nonconstant_nearUniform (b : Fin 4 → UnitAddTorus (Fin 2)) {t : ℝ} (ht0 : 0 < t)
    (ht : t < 23 / 2640) :
    ∃ (α : Fin 4 → UnitAddTorus (Fin 2) → ℝ) (hm : ∀ i, Measurable (α i))
      (h0 : ∀ i x, 0 < α i x) (h1 : ∀ x, ∑ i, α i x = 1),
      (∃ q, α = tiltWeights t fun x => ‖x - q‖) ∧
      (∀ i, Continuous (α i)) ∧ IsNonconstantHead α ∧
      TorusNearUniform (23 / 2640) ![t / 2, t / 2, 0, 0] α ∧
      ∑ i, (![t / 2, t / 2, 0, 0] : Fin 4 → ℝ) i = t ∧
      IsUniversalFamilyEps volume
        (affineToroidalFamily minimalMoves (fixedHeadModel b α hm h0 h1)) ∧
      ∀ F ∈ affineToroidalFamily minimalMoves (fixedHeadModel b α hm h0 h1),
        IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (b i)) α ∧
        volume.bind F.policy ≠ volume := by
  obtain ⟨e, he⟩ := exists_symm_one_eq_sub b
  obtain ⟨r, hr⟩ := exists_torus_ne_zero
  obtain ⟨q, hq⟩ := exists_two_nsmul_eq (e - r)
  set u : UnitAddTorus (Fin 2) → ℝ := fun x => ‖x - q‖ with hu
  have huc : Continuous u := (continuous_id.sub continuous_const).norm
  have hu0 : ∀ x, 0 ≤ u x := fun _ => norm_nonneg _
  have hu1 : ∀ x, u x ≤ 1 / 2 := fun _ => norm_torus_le _
  have hc := continuous_tiltWeights t huc
  -- `u(q) = 0` and `u(e − q) = ‖r‖ > 0`
  have huq : u q = 0 := by simp [hu]
  have hueq : 0 < u (e - q) := by
    have e1 : e - q - q = r := by
      rw [sub_sub, ← two_nsmul, hq, sub_sub_cancel]
    simp only [hu]
    rw [e1]
    exact norm_pos_iff.2 hr
  have hsum : ∑ i, (![t / 2, t / 2, 0, 0] : Fin 4 → ℝ) i = t := by
    rw [Fin.sum_univ_four]
    change t / 2 + t / 2 + 0 + 0 = t
    ring
  have hab := abs_tiltWeights_sub_le ht0.le hu0 hu1
  have hpos : ∀ i x, 0 < tiltWeights t u i x := fun i x => by
    have h := abs_le.1 (hab i x)
    have h' : (![t / 2, t / 2, 0, 0] : Fin 4 → ℝ) i ≤ t / 2 := by
      fin_cases i
      · exact le_rfl
      · exact le_rfl
      · change (0 : ℝ) ≤ t / 2; linarith
      · change (0 : ℝ) ≤ t / 2; linarith
    linarith [h.1]
  have hclass : TorusNearUniform (23 / 2640) ![t / 2, t / 2, 0, 0] (tiltWeights t u) :=
    ⟨fun i => ae_of_all _ fun x => by exact_mod_cast hab i x, hsum.trans_lt ht⟩
  have hncst : IsNonconstantHead (tiltWeights t u) := by
    refine isNonconstantHead_of_continuous (hc 0) (x := e - q) (y := q) ?_
    change 1 / 4 + t * u (e - q) ≠ 1 / 4 + t * u q
    rw [huq]
    have := mul_pos ht0 hueq
    intro h
    linarith
  refine ⟨tiltWeights t u, fun i => (hc i).measurable, hpos, sum_tiltWeights _ _, ⟨q, rfl⟩,
    hc, hncst, hclass, hsum, ?_, ?_⟩
  · exact InTorusAlphaClass.isUniversalFamilyEps_fixedHeadModel (by norm_num) minimalGap_le
      hasUniformTorusGap_minimalMoves (Or.inr (Or.inr ⟨_, hclass⟩)) _ _ _
  · rintro F ⟨θ, rfl⟩
    have hπ := isEGFPolicy_flow (fixedHeadModel b (tiltWeights t u)
      (fun i => (hc i).measurable) hpos (sum_tiltWeights _ _)) minimalMoves θ
    refine ⟨hπ, fun hinv => ?_⟩
    have hπ' : IsEGFPolicy _ (fun i => ⇑(torusMoves isUnit_det_minimalMoves b i)) _ := hπ
    have hpr := (hπ'.invariant_iff_isLambdaPreserving
      (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b)).1 hinv
    -- by continuity `S_α = 1` everywhere; at `y = Φ₀ q` it is `1 − t u(e − q)`
    have hcont : Continuous fun y => 1 + t * (u ((torusMoves isUnit_det_minimalMoves b 0).symm y)
        - u (e - (torusMoves isUnit_det_minimalMoves b 0).symm y)) := by
      have hs : Continuous fun y => (torusMoves isUnit_det_minimalMoves b 0).symm y :=
        continuous_torusAffine _ _
      fun_prop
    have hae : (fun y => 1 + t * (u ((torusMoves isUnit_det_minimalMoves b 0).symm y)
        - u (e - (torusMoves isUnit_det_minimalMoves b 0).symm y))) =ᵐ[volume] fun _ => 1 := by
      filter_upwards [hpr] with y hy
      rw [← he y, ← weightPushSum_tiltWeights b t u y]
      exact hy
    have h := congrFun ((hcont.ae_eq_iff_eq volume continuous_const).1 hae)
      (torusMoves isUnit_det_minimalMoves b 0 q)
    simp only [MeasurableEquiv.symm_apply_apply, huq] at h
    have := mul_pos ht0 hueq
    linarith

/-- The logits `(v, v ∘ Φ₀⁻¹, 0, 0)`: edge-symmetric for any `v`. -/
def edgeLogits (b : Fin 4 → UnitAddTorus (Fin 2)) (v : UnitAddTorus (Fin 2) → ℝ) :
    Fin 4 → UnitAddTorus (Fin 2) → ℝ :=
  ![v, fun x => v ((torusMoves isUnit_det_minimalMoves b 0).symm x), fun _ => 0, fun _ => 0]

/-- **The logits `(v, v ∘ Φ₀⁻¹, 0, 0)` are in class 2** at paired translations, for every measurable
`v` with `|v| ≤ B`. -/
theorem torusEdgeLogits_edgeLogits (c : Fin 2 → UnitAddTorus (Fin 2))
    {v : UnitAddTorus (Fin 2) → ℝ} (hv : Measurable v) {B : ℝ} (hB : ∀ x, |v x| ≤ B) :
    TorusEdgeLogits minimalMoves (pairedTranslations c) burgerPairing B
      (edgeLogits (pairedTranslations c) v) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hpair := isPairedTranslation_pairedTranslations c
  have hsymm := (isPairedTranslation_iff isUnit_det_minimalMoves minimalMoves_pairing _).1 hpair
  refine ⟨fun i => by fin_cases i <;> rfl, minimalMoves_pairing, hpair,
    fun i => ?_, fun i x => ?_, fun i x => ?_⟩
  · fin_cases i
    · exact hv
    · exact hv.comp (torusMoves isUnit_det_minimalMoves _ 0).symm.measurable
    · exact measurable_const
    · exact measurable_const
  · fin_cases i
    · change v ((torusMoves isUnit_det_minimalMoves _ 0).symm
        (torusMoves isUnit_det_minimalMoves _ 0 x)) = v x
      rw [MeasurableEquiv.symm_apply_apply]
    · exact congrArg v (hsymm 0 x)
    · rfl
    · rfl
  · fin_cases i
    · exact hB x
    · exact hB _
    · simpa [edgeLogits] using hB0
    · simpa [edgeLogits] using hB0

/-- **Class 2 is inhabited by a non-constant policy that does not preserve `λ`, at every choice of
the two free translations and every size `B > 0`**: the logits `s = (v, v ∘ Φ₀⁻¹, 0, 0)`,
`v(x) = 2B‖x − q‖`, `q` a fixed point of `Φ₀`, are edge-symmetric with `|s| ≤ B`; the explicit `λ̂`
is not `λ` and `λπ ≠ λ`; the family of the model with this head is ε-universal and made of summably
`L²`-mixing policies. -/
theorem exists_nonconstant_edgeLogits (c : Fin 2 → UnitAddTorus (Fin 2)) {B : ℝ} (hB0 : 0 < B) :
    ∃ (s : Fin 4 → UnitAddTorus (Fin 2) → ℝ) (hm : ∀ i, Measurable (softmaxWeights s i))
      (h0 : ∀ i x, 0 < softmaxWeights s i x) (h1 : ∀ x, ∑ i, softmaxWeights s i x = 1),
      (∃ q, torusAffine matS (c 0) q = q ∧
        s = edgeLogits (pairedTranslations c) fun x => 2 * B * ‖x - q‖) ∧
      (∀ i, Continuous (s i)) ∧ IsNonconstantHead (softmaxWeights s) ∧
      TorusEdgeLogits minimalMoves (pairedTranslations c) burgerPairing B s ∧
      condMeasure volume (fun i x => Real.exp (s i x)) ≠ volume ∧
      IsUniversalFamilyEps volume (affineToroidalFamily minimalMoves
        (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1)) ∧
      ∀ F ∈ affineToroidalFamily minimalMoves
          (fixedHeadModel (pairedTranslations c) (softmaxWeights s) hm h0 h1),
        IsEGFPolicy F.policy (fun i => torusAffine (minimalMoves i) (pairedTranslations c i))
          (softmaxWeights s) ∧
        IsSummablyL2Mixing F.policy volume ∧ volume.bind F.policy ≠ volume := by
  -- a fixed point `q = (q₀, q₁)` of `x ↦ Sx + c₀`: `2 q₀ = c₀₀ − c₀₁`, `q₁ = q₀ + c₀₁`
  obtain ⟨r, hr⟩ := exists_two_nsmul_eq fun _ => c 0 0 - c 0 1
  set q : UnitAddTorus (Fin 2) := ![r 0, r 0 + c 0 1] with hq
  have hfix : torusAffine matS (c 0) q = q := by
    have hr0 : (2 : ℕ) • r 0 = c 0 0 - c 0 1 := congrFun hr 0
    funext i
    rw [torusAffine_eq]
    simp only [Pi.add_apply, torusLin_apply, Fin.sum_univ_two]
    fin_cases i
    · simp only [matS, hq, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_smul, neg_smul, one_smul, zero_add]
      have : c 0 0 = r 0 + r 0 + c 0 1 := by rw [← two_nsmul, hr0]; abel
      rw [this]; abel
    · simp [matS, hq]
  set v : UnitAddTorus (Fin 2) → ℝ := fun x => 2 * B * ‖x - q‖ with hv
  have hvc : Continuous v := continuous_const.mul (continuous_id.sub continuous_const).norm
  have hv0 : ∀ x, 0 ≤ v x := fun x => by positivity
  have hvB : ∀ x, |v x| ≤ B := fun x => by
    rw [abs_of_nonneg (hv0 x)]
    have := mul_le_mul_of_nonneg_left (norm_torus_le (x - q)) (by positivity : 0 ≤ 2 * B)
    simp only [hv]; linarith
  have hvq : v q = 0 := by simp [hv]
  obtain ⟨r', hr'⟩ := exists_torus_ne_zero
  have hvpos : 0 < v (r' + q) := by
    simp only [hv, add_sub_cancel_right]
    have := norm_pos_iff.2 hr'
    positivity
  set b := pairedTranslations c with hb
  set s := edgeLogits b v with hs
  have hclass : TorusEdgeLogits minimalMoves b burgerPairing B s :=
    torusEdgeLogits_edgeLogits c hvc.measurable hvB
  have hsymmc : Continuous fun y => (torusMoves isUnit_det_minimalMoves b 0).symm y :=
    continuous_torusAffine _ _
  have hsc : ∀ i, Continuous (s i) := fun i => by
    fin_cases i
    · exact hvc
    · exact hvc.comp hsymmc
    · exact continuous_const
    · exact continuous_const
  have hsumc : Continuous fun x => ∑ j, Real.exp (s j x) :=
    continuous_finsetSum _ fun j _ => (hsc j).rexp
  have hsumpos : ∀ x, 0 < ∑ j, Real.exp (s j x) := fun x =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hwc : ∀ i, Continuous (softmaxWeights s i) := fun i =>
    (hsc i).rexp.div hsumc fun x => (hsumpos x).ne'
  have hqs : (torusMoves isUnit_det_minimalMoves b 0).symm q = q := by
    have h : torusMoves isUnit_det_minimalMoves b 0 q = q := hfix
    conv_lhs => rw [← h]
    exact MeasurableEquiv.symm_apply_apply _ _
  have hsum : ∀ x, ∑ j, Real.exp (s j x) =
      Real.exp (v x) + Real.exp (v ((torusMoves isUnit_det_minimalMoves b 0).symm x)) + 1 + 1 :=
    fun x => by
      rw [Fin.sum_univ_four]
      change Real.exp (v x) + Real.exp (v _) + Real.exp 0 + Real.exp 0 = _
      rw [Real.exp_zero]
  have hSq : ∑ j, Real.exp (s j q) = 4 := by
    rw [hsum, hqs, hvq, Real.exp_zero]; norm_num
  have hSx : 4 < ∑ j, Real.exp (s j (r' + q)) := by
    rw [hsum]
    have h1 := Real.one_lt_exp_iff.2 hvpos
    have h2 := Real.one_le_exp (hv0 ((torusMoves isUnit_det_minimalMoves b 0).symm (r' + q)))
    linarith
  -- the third weight is `1/∑ exp s`, not constant
  have hncst : IsNonconstantHead (softmaxWeights s) := by
    refine isNonconstantHead_of_continuous (hwc 2) (x := r' + q) (y := q) ?_
    change Real.exp 0 / _ ≠ Real.exp 0 / _
    rw [hSq, Real.exp_zero]
    exact (one_div_lt_one_div_of_lt (by norm_num) hSx).ne
  have hc' := isConductanceFamily_exp (Φ := torusMoves isUnit_det_minimalMoves b)
    hclass.involutive ((isPairedTranslation_iff isUnit_det_minimalMoves hclass.pairing b).1
      hclass.paired) hclass.measurable hclass.edge_symm
  have hne : condMeasure volume (fun i x => Real.exp (s i x)) ≠ volume := by
    intro h
    rw [condMeasure] at h
    conv_rhs at h => rw [← withDensity_one (μ := (volume : Measure (UnitAddTorus (Fin 2))))]
    have h' := (withDensity_eq_iff_of_sigmaFinite (g := 1)
      (hc'.measurable_condDensity volume).ennreal_ofReal.aemeasurable aemeasurable_const).1 h
    have hae : condDensity volume (fun i x => Real.exp (s i x)) =ᵐ[volume] fun _ => 1 := by
      filter_upwards [h'] with x hx
      exact ENNReal.ofReal_eq_one.1 hx
    have hdc : Continuous (condDensity volume fun i x => Real.exp (s i x)) :=
      hsumc.div_const _
    have hall := (hdc.ae_eq_iff_eq volume continuous_const).1 hae
    have k1 := congrFun hall q
    have k2 := congrFun hall (r' + q)
    simp only [condDensity] at k1 k2
    have hZ : (∫ y, ∑ j, Real.exp (s j y)) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at k1
      exact zero_ne_one k1
    rw [div_eq_one_iff_eq hZ] at k1 k2
    linarith
  haveI : NeZero 4 := ⟨by norm_num⟩
  refine ⟨s, fun i => (hwc i).measurable, softmaxWeights_pos s, sum_softmaxWeights s,
    ⟨q, hfix, rfl⟩, hsc, hncst, hclass, hne, ?_, ?_⟩
  · exact InTorusAlphaClass.isUniversalFamilyEps_fixedHeadModel (by norm_num) minimalGap_le
      hasUniformTorusGap_minimalMoves (Or.inr (Or.inl ⟨_, _, _, hclass, rfl⟩)) _ _ _
  · rintro F ⟨θ, rfl⟩
    have hπ := isEGFPolicy_flow (fixedHeadModel b (softmaxWeights s)
      (fun i => (hwc i).measurable) (softmaxWeights_pos s) (sum_softmaxWeights s)) minimalMoves θ
    obtain ⟨hP, -, hac, -, hinv, -, -, hmix, -⟩ := minimalMoves_edgeLogits hclass hπ
    refine ⟨hπ, hmix, fun hvol => hne ?_⟩
    have herg := (isGroupErgodic_torusAffineGroup_iff minimalMoves isUnit_det_minimalMoves b).1
      (isGroupErgodic_minimalMoves b)
    exact IsEGFPolicy.eq_of_invariant_of_isProbabilityMeasure hπ
      (fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i) (b i))
      (fun i => ae_of_all _ fun x => softmaxWeights_pos s i x) herg hinv hvol hac
      Measure.AbsolutelyContinuous.rfl

end Witnesses

end

end EGF
