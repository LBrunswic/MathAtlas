import Lorentz.OsgoodClassical.Modulus
import Lorentz.OsgoodClassical.Mollify
import Lorentz.OsgoodDuality.Scale
import Lorentz.QuasilinearCones.Energy

/-!
# The energy lemma for coefficients of Osgood modulus

Programme target `T-lor-osgood-classical` (`programme/roadmap.toml`). **No label is marked**: there is no paper and no ledger. The proof by hand is
`campaign/T-lor-osgood-classical/HAND.md`.

`V` is a real normed space of finite dimension and `u : V → Z` has its values in a space `Z` of finite dimension.

* `eq_zero_of_lt`: a function `u` of class `C²` with compact support in `{s ≥ 0}` vanishes where `s < σ₀`, if `‖∑ G^{ij} ∂_i ∂_j u‖ ≤ B (‖du‖ + ‖u‖)` there and `G` has a modulus of
  continuity which satisfies Osgood's condition.
* **`eventuallyEq_zero_of_norm_contract_le`**: if `‖∑ G^{ij} ∂_i ∂_j w‖ ≤ B (‖dw‖ + ‖w‖)` near `p`, `w = 0` where `φ < φ(p)`, near `p`, and `dφ` is timelike at `p`, then `w = 0` near `p`.
  It is the statement of `Lorentz.WaveSystem.eventuallyEq_zero_of_norm_contract_le`, where `G` was of class `C¹`.

`G` is mollified at the scale `δ(s)`, `δ' ≥ K ω(δ)`, which tends to `0` with a parameter, by Osgood's condition. The energy current of the mollified coefficients has the weight
`e^{-Λ s} / δ(s)`. The derivatives of the mollified coefficients, of size `ω(δ)/δ`, are absorbed by the derivative of `1/δ(s)`, for `K` large; the error, of size `ω(δ) ‖∂²u‖`, contributes at most
`C ω(δ)` with this weight, because `∂²u` is bounded.

## Hypothesis checklist (`eventuallyEq_zero_of_norm_contract_le`)

| the target | here |
|---|---|
| `a^{ij}` continuous, of modulus `C ω` in all the variables, `∫₀ ds/ω = ∞` | ✓ `OsgoodAt G p`: near `p` |
| symmetric, of Lorentzian type near `p`, `dt` and `∂_t` timelike | ⚠ weakened: symmetric near `p`; the signature at `p` only, as `htime` and `hL`; no coordinates |
| `u` of class `C²`, with values in `ℝ` or in a space of finite dimension | ✓ |
| `|a^{ij} ∂_i ∂_j u| ≤ B (|u| + |du|)` near `p` | ✓ |
| `u = 0` for `t < 0`, and the support in `{t ≤ T₀}` compact in `x` | ⚠ weakened: `u = 0` where `φ < φ(p)`, near `p`, `φ` of class `C¹`, `dφ_p` timelike; no condition of compactness |

## SCOPE (disclosed)

* The neighbourhood on which `w = 0` may depend on `w` here; `exists_nhds_forall_eq_zero` (`Uniform`) gives one for all the `w`. No estimate is stated.
* `maxHeartbeats` is 400000 for one theorem, `eq_zero_of_lt`.
* `w` is of class `C²`: nothing for solutions in `H¹`, or in `H²`. Not in divergence form.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module MeasureTheory WaveUniqueness
open Lorentz.WaveSystem (contract waveEnergy waveEnergy_apply scalarEnergy_apply jetComp dualForm symmHypAt_waveEnergy contDiff_waveEnergy traceL_waveEnergy contract_sub_left
  exists_norm_contract_le)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodClassical

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-! ### The energy form of tensors near a Lorentzian one -/

/-- **Coercivity, for the tensors and the covectors near a Lorentzian tensor and a timelike covector.** -/
theorem exists_coercive_near {G₀ : (V →L[ℝ] ℝ) →L[ℝ] V} {σ : V →L[ℝ] ℝ} (hsymm : ∀ q q' : V →L[ℝ] ℝ, q (G₀ q') = q' (G₀ q)) (htime : σ (G₀ σ) < 0)
    (hL : ∀ q : V →L[ℝ] ℝ, q (G₀ σ) = 0 → q ≠ 0 → 0 < q (G₀ q)) : ∃ c > 0, ∃ ρ > 0, ∀ (G' : (V →L[ℝ] ℝ) →L[ℝ] V) (σ' : V →L[ℝ] ℝ), ‖G' - G₀‖ < ρ → ‖σ' - σ‖ < ρ →
      ∀ q : (V →L[ℝ] Z) × Z, c * ‖q‖ ^ 2 ≤ σ' (waveEnergy G' (G₀ σ) q q) := by
  obtain ⟨c, hc, h1⟩ := (symmHypAt_waveEnergy (Z := Z) (G := fun _ : V ↦ G₀) (p := 0) contDiffAt_const (Eventually.of_forall fun _ ↦ hsymm) htime hL).coercive
  let W := (V →L[ℝ] Z) × Z
  let B : ((V →L[ℝ] ℝ) →L[ℝ] V) × (V →L[ℝ] ℝ) → W →L[ℝ] W →L[ℝ] ℝ := fun z ↦ (ContinuousLinearMap.compL ℝ W V ℝ z.2) ∘L waveEnergy z.1 (G₀ σ)
  have hB : Continuous B := ((ContinuousLinearMap.compL ℝ W V ℝ).continuous.comp continuous_snd).clm_comp ((contDiff_waveEnergy (Z := Z) (G₀ σ)).continuous.comp continuous_fst)
  obtain ⟨ρ, hρ, h2⟩ := Metric.continuousAt_iff.1 (hB.continuousAt (x := (G₀, σ))) (c / 2) (by positivity)
  refine ⟨c / 2, by positivity, ρ, hρ, fun G' σ' h3 h4 q ↦ ?_⟩
  have h5 : ‖B (G', σ') - B (G₀, σ)‖ < c / 2 := by
    rw [← dist_eq_norm]
    exact h2 (by rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt h3 h4)
  have h6 : |(B (G', σ') - B (G₀, σ)) q q| ≤ c / 2 * ‖q‖ ^ 2 := by
    refine ((B (G', σ') - B (G₀, σ)).le_opNorm₂ q q).trans ?_
    rw [mul_assoc, ← sq]
    gcongr
  have h7 : (B (G', σ') - B (G₀, σ)) q q = σ' (waveEnergy G' (G₀ σ) q q) - σ (waveEnergy G₀ (G₀ σ) q q) := rfl
  rw [h7] at h6
  have := (abs_le.1 h6).1
  linarith [h1 q]

omit [FiniteDimensional ℝ V] in
theorem waveEnergy_symm {G : (V →L[ℝ] ℝ) →L[ℝ] V} (hsymm : ∀ q q' : V →L[ℝ] ℝ, q (G q') = q' (G q)) (X : V) (q q' : (V →L[ℝ] Z) × Z) :
    waveEnergy G X q q' = waveEnergy G X q' q := by
  rw [waveEnergy_apply, waveEnergy_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalarEnergy_apply, scalarEnergy_apply, hsymm (jetComp V Z i q').1, mul_comm (jetComp V Z i q).2]
  abel

/-- The derivative of the energy form in the tensor is bounded on a ball. -/
theorem exists_norm_fderiv_waveEnergy_le (X : V) (G₀ : (V →L[ℝ] ℝ) →L[ℝ] V) (ρ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ G', ‖G' - G₀‖ ≤ ρ →
    ‖fderiv ℝ (fun G : (V →L[ℝ] ℝ) →L[ℝ] V ↦ waveEnergy (Z := Z) G X) G'‖ ≤ C := by
  haveI : ProperSpace ((V →L[ℝ] ℝ) →L[ℝ] V) := FiniteDimensional.proper_real _
  obtain ⟨C, hC⟩ := (isCompact_closedBall G₀ ρ).exists_bound_of_continuousOn ((contDiff_waveEnergy (Z := Z) X).continuous_fderiv one_ne_zero).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun G' h ↦ (hC G' (by rwa [Metric.mem_closedBall, dist_eq_norm])).trans (le_max_left _ _)⟩

variable (V Z) in
/-- **The second derivatives enter the divergence by `∑ G^{ij} ∂_i ∂_j u` only.** -/
theorem exists_abs_traceL_waveEnergy_le : ∃ C, 0 ≤ C ∧ ∀ (G : (V →L[ℝ] ℝ) →L[ℝ] V) (X : V) (T : V →L[ℝ] V →L[ℝ] Z) (q : (V →L[ℝ] Z) × Z),
    (∀ q q' : V →L[ℝ] ℝ, q (G q') = q' (G q)) → (∀ v v', T v v' = T v' v) →
      |traceL V ((waveEnergy G X).flip q ∘L T.prod q.1)| ≤ C * ‖X‖ * ‖q‖ * (‖contract G T‖ + ‖q‖) := by
  let l := dualForm (finBasis ℝ Z)
  refine ⟨∑ i, ‖l i‖ * ‖l i‖, by positivity, fun G X T q hG hT ↦ ?_⟩
  rw [traceL_waveEnergy X hG hT]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have n1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
  have n2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
  have b1 : |l i (q.1 X)| ≤ ‖l i‖ * (‖q‖ * ‖X‖) := ((l i).le_opNorm _).trans (by gcongr; exact (q.1.le_opNorm X).trans (by gcongr))
  have b2 : |l i (contract G T)| ≤ ‖l i‖ * ‖contract G T‖ := (l i).le_opNorm _
  have b3 : |l i q.2| ≤ ‖l i‖ * ‖q‖ := ((l i).le_opNorm _).trans (by gcongr)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul b1 b2 (abs_nonneg _) (by positivity)) (mul_le_mul b3 b1 (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

/-! ### The inequality at a point -/

/-- **The absorption.** `n = ‖(du, u)‖`, `a = ds(A(U,U))`, `w = ω(δ)`, `D = δ'`. -/
theorem absorb {n a t t' w d D κ Λ c C₁ C₄ b : ℝ} (hd : 0 < d) (hw : 0 ≤ w) (hc : 0 < c) (hΛ : 0 ≤ Λ) (ha : c * n ^ 2 ≤ a) (hκ : C₁ + 1 ≤ κ * c) (hD : κ * w ≤ D)
    (hκ0 : 0 ≤ κ) (hΛ' : C₄ + 1 ≤ Λ * c) (ht : t ≤ C₄ * n ^ 2 + b * w * n) (ht' : t' ≤ C₁ * (w / d) * n ^ 2) :
    -((D / d + Λ) * a) + t + t' ≤ -n ^ 2 + b ^ 2 / 4 * (w * d) := by
  have h0 : 0 ≤ w / d := by positivity
  have h1 : κ * (w / d) ≤ D / d := by rw [← mul_div_assoc]; gcongr
  have hn : 0 ≤ n ^ 2 := sq_nonneg n
  have h2 : (κ * (w / d) + Λ) * (c * n ^ 2) ≤ (D / d + Λ) * a :=
    mul_le_mul (by linarith) ha (by positivity) (by have := mul_nonneg hκ0 h0; linarith)
  have h3 : (C₁ + 1) * ((w / d) * n ^ 2) ≤ κ * c * ((w / d) * n ^ 2) := mul_le_mul_of_nonneg_right hκ (by positivity)
  have h4 : (C₄ + 1) * n ^ 2 ≤ Λ * c * n ^ 2 := mul_le_mul_of_nonneg_right hΛ' hn
  have h5 : w / d * n ^ 2 - b * w * n + b ^ 2 / 4 * (w * d) = w / d * (n - b * d / 2) ^ 2 := by field_simp; ring
  have h6 : 0 ≤ w / d * (n - b * d / 2) ^ 2 := by positivity
  nlinarith

/-- The same where nothing is known of the equation. -/
theorem absorb_far {n a t t' w d D κ Λ c C₁ E : ℝ} (hd : 0 < d) (hw : 0 ≤ w) (hc : 0 < c) (hΛ : 0 ≤ Λ) (ha : c * n ^ 2 ≤ a) (hκ : C₁ + 1 ≤ κ * c) (hD : κ * w ≤ D)
    (hκ0 : 0 ≤ κ) (ht : t ≤ E) (ht' : t' ≤ C₁ * (w / d) * n ^ 2) : -((D / d + Λ) * a) + t + t' ≤ E := by
  have h0 : 0 ≤ w / d := by positivity
  have h1 : κ * (w / d) ≤ D / d := by rw [← mul_div_assoc]; gcongr
  have h2 : (κ * (w / d) + Λ) * (c * n ^ 2) ≤ (D / d + Λ) * a :=
    mul_le_mul (by linarith) ha (by positivity) (by have := mul_nonneg hκ0 h0; linarith)
  have h3 : (C₁ + 1) * ((w / d) * n ^ 2) ≤ κ * c * ((w / d) * n ^ 2) := mul_le_mul_of_nonneg_right hκ (by positivity)
  have h4 : 0 ≤ Λ * (c * n ^ 2) := by positivity
  have h5 : 0 ≤ (w / d) * n ^ 2 := by positivity
  nlinarith

/-- **The weight, where the equation holds**: `W = (d₀ / d) e`, `e = e^{Λ (σ₀ - s)}`. -/
theorem weight_near {n β w w' d d₀ e e' B : ℝ} (hd : 0 < d) (hdd : d ≤ d₀) (hd₀ : d₀ ≤ 1) (hw : 0 ≤ w) (hww : w ≤ w') (he : 0 < e) (hee : e ≤ e') (hβ : 0 ≤ β)
    (hsmall : β * e' * w' ≤ 1) (h : B ≤ -n ^ 2 + β * (w * d)) : d₀ / d * e * B ≤ 1 - e * n ^ 2 := by
  have h6 : 1 ≤ d₀ / d := (one_le_div hd).2 hdd
  have h8 : d₀ / d * e * (β * (w * d)) = β * e * w * d₀ := by field_simp
  have h9 : β * e * w ≤ β * e' * w' := mul_le_mul (mul_le_mul_of_nonneg_left hee hβ) hww hw (mul_nonneg hβ (he.le.trans hee))
  have h10 : 0 ≤ β * e * w := by positivity
  have h11 : β * e * w * d₀ ≤ 1 := (mul_le_mul_of_nonneg_left hd₀ h10).trans (by linarith)
  have h12 : d₀ / d * e * B ≤ d₀ / d * e * (-n ^ 2 + β * (w * d)) := mul_le_mul_of_nonneg_left h (by positivity)
  have h13 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ e * n ^ 2 by positivity)
  linarith

/-- The weight, where nothing is known of the equation. -/
theorem weight_far {d d₀ e B E : ℝ} (hd : 0 < d) (hd₀ : 0 < d₀) (hdd : d₀ ≤ d) (he : 0 < e) (he1 : e ≤ 1) (hE : 0 ≤ E) (h : B ≤ E) : d₀ / d * e * B ≤ E + 1 := by
  have h8 : d₀ / d * e ≤ 1 := mul_le_one₀ ((div_le_one hd).2 hdd) he.le he1
  have h9 : 0 ≤ d₀ / d * e := by positivity
  linarith [mul_le_mul_of_nonneg_left h h9, mul_le_mul_of_nonneg_right h8 hE]

/-! ### The coefficients at the scale `δ(s)` -/

/-- **The derivative of the coefficients mollified at the scale `δ(s(x))`.** -/
theorem norm_fderiv_mollify_comp_le [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : V → E} (hint : LocallyIntegrable G μ) {g : V → ℝ} {g' : V →L[ℝ] ℝ} {y : V} (hg : HasFDerivAt g g' y) (h0 : 0 < g y) (h1 : g y < 1) {P M : ℝ}
    (hg' : ‖g'‖ ≤ M) (hP : ‖fderiv ℝ (fun q : ℝ × V ↦ mollify μ G q.1 q.2) (g y, y)‖ ≤ P) : ‖fderiv ℝ (fun y ↦ mollify μ G (g y) y) y‖ ≤ P * (1 + M) := by
  have hM := (norm_nonneg _).trans hg'
  have a1 : HasFDerivAt (fun q : ℝ × V ↦ mollify μ G q.1 q.2) (fderiv ℝ (fun q : ℝ × V ↦ mollify μ G q.1 q.2) (g y, y)) (g y, y) :=
    (((contDiffOn_mollify μ hint).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨h0, h1⟩, mem_univ _⟩)).differentiableAt one_ne_zero).hasFDerivAt
  have a2 := HasFDerivAt.comp (f := fun y ↦ (g y, y)) y a1 (hg.prodMk (hasFDerivAt_id y))
  have a3 : ‖g'.prod (ContinuousLinearMap.id ℝ V)‖ ≤ 1 + M := by
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_mk]
    exact max_le (by linarith) (ContinuousLinearMap.norm_id_le.trans (by linarith))
  have a4 : fderiv ℝ (fun y ↦ mollify μ G (g y) y) y = _ := a2.fderiv
  rw [a4]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hP a3 (norm_nonneg _) ((norm_nonneg _).trans hP))

/-- **The divergence of the energy current with the weight `e^{Λ (σ₀ - s)} d₀ / g`**, where `dg = D ds`. -/
theorem traceL_fderiv_current_scale {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {A : V → W →L[ℝ] W →L[ℝ] V} {s g : V → ℝ} {s' : V →L[ℝ] ℝ} {U : V → W} {y : V} {D : ℝ}
    (hA : DifferentiableAt ℝ A y) (hs : HasFDerivAt s s' y) (hg : HasFDerivAt g (D • s') y) (hg0 : 0 < g y) (hU : DifferentiableAt ℝ U y)
    (hsymm : ∀ w w', A y w w' = A y w' w) (Λ σ₀ d₀ : ℝ) :
    Real.exp (Λ * σ₀) * d₀ * traceL V (fderiv ℝ (SymmetricHyperbolic.current A (fun y ↦ Real.log (g y) + Λ * s y) 1 U) y) = d₀ / g y * Real.exp (Λ * (σ₀ - s y)) *
      (-((D / g y + Λ) * s' (A y (U y) (U y))) + 2 * traceL V ((A y).flip (U y) ∘L fderiv ℝ U y) + traceL V (((fderiv ℝ A y).flip (U y)).flip (U y))) := by
  have h1 : HasFDerivAt (fun y ↦ Real.log (g y) + Λ * s y) ((g y)⁻¹ • D • s' + Λ • s') y := (hg.log hg0.ne').add (hs.const_mul Λ)
  have h2 : fderiv ℝ (fun y ↦ Real.log (g y) + Λ * s y) y = (D / g y + Λ) • s' := by
    refine h1.fderiv.trans ?_
    rw [smul_smul, ← add_smul]; congr 1; ring
  rw [SymmetricHyperbolic.traceL_fderiv_current hA h1.differentiableAt hU hsymm, h2, smul_apply, smul_eq_mul, show -1 * (Real.log (g y) + Λ * s y) = -Real.log (g y) + -(Λ * s y) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log hg0, show Λ * (σ₀ - s y) = Λ * σ₀ + -(Λ * s y) by ring, Real.exp_add]
  ring

/-! ### A function with compact support -/

/-- A field with compact support, whose divergence is at most `a` on `K` and at most `a - b` on a ball: then `b vol(ball) ≤ a vol(K)`. -/
theorem mass_le [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] {J : V → V} (hJ1 : ContDiff ℝ 1 J) (hJ2 : HasCompactSupport J) {K : Set V} (hK : IsCompact K)
    (hK' : IsClosed K) {k a b r : ℝ} {x : V} (h : ∀ y, k * traceL V (fderiv ℝ J y) ≤ K.indicator (fun _ ↦ a) y - (Metric.ball x r).indicator (fun _ ↦ b) y) :
    μ.real (Metric.ball x r) * b ≤ μ.real K * a := by
  have hJi : Integrable (fun y ↦ traceL V (fderiv ℝ J y)) μ :=
    Continuous.integrable_of_hasCompactSupport ((traceL V).continuous.comp (hJ1.continuous_fderiv one_ne_zero)) ((hJ2.fderiv ℝ).comp_left (map_zero _))
  have i1 : Integrable (K.indicator fun _ ↦ a) μ := (integrable_indicator_iff hK'.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  have i2 : Integrable ((Metric.ball x r).indicator fun _ ↦ b) μ := (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  have h1 := integral_mono (hJi.const_mul k) (i1.sub i2) h
  simp only [Pi.sub_apply] at h1
  rw [integral_const_mul, integral_traceL_fderiv_eq_zero μ hJ1 hJ2, mul_zero, integral_sub i1 i2, integral_indicator hK'.measurableSet,
    integral_indicator measurableSet_ball, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at h1
  linarith

variable {ω : ℝ → ℝ}

set_option maxHeartbeats 400000 in
/-- **Vanishing from the energy inequality, for coefficients of Osgood modulus.** `u` is of class `C²` with compact support `K` in the open set `O`, `s ≥ 0` on `K`, `s` of class `C¹` on `O`. Near
`K` the coefficients `G` are symmetric, of modulus `C ω`, `∫₀ ds/ω = ∞`, and near `G₀`; the energy current of the tensors near `G₀` is coercive for `ds`. If
`‖∑ G^{ij} ∂_i ∂_j u‖ ≤ B (‖du‖ + ‖u‖)` where `s < σ₀`, then `u = 0` where `s < σ₀`. -/
theorem eq_zero_of_lt [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] {O : Set V} (hO : IsOpen O) {s : V → ℝ} (hs : ContDiffOn ℝ 1 s O) {u : V → Z}
    (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u) (hsO : tsupport u ⊆ O) {G : V → (V →L[ℝ] ℝ) →L[ℝ] V} {G₀ : (V →L[ℝ] ℝ) →L[ℝ] V} {X : V} {c ρ C B σ₀ R : ℝ}
    (hω : IsModulus ω) (hOs : Osgood ω) (hc0 : 0 < c) (hρ : 0 < ρ) (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 ≤ B) (hσ₀ : 0 < σ₀) (hint : LocallyIntegrable G μ)
    (hpos : ∀ x ∈ tsupport u, ∀ G', ‖G' - G₀‖ < ρ → ∀ q : (V →L[ℝ] Z) × Z, c * ‖q‖ ^ 2 ≤ fderiv ℝ s x (waveEnergy G' X q q))
    (hG : ∀ x ∈ tsupport u, ‖G x - G₀‖ ≤ ρ / 2) (hmod : ∀ x ∈ tsupport u, ∀ y, ‖y - x‖ < R → ‖G y - G x‖ ≤ C * ω ‖y - x‖)
    (hsymm : ∀ x ∈ tsupport u, ∀ y, ‖y - x‖ < R → ∀ q q' : V →L[ℝ] ℝ, q (G y q') = q' (G y q)) (hs0 : ∀ x ∈ tsupport u, 0 ≤ s x)
    (hL : ∀ x ∈ tsupport u, σ₀ ≤ s x ∨ ‖contract (G x) (fderiv ℝ (fderiv ℝ u) x)‖ ≤ B * (‖fderiv ℝ u x‖ + ‖u x‖)) {x : V} (hx : s x < σ₀) : u x = 0 := by
  by_contra hux
  have hxs : x ∈ tsupport u := subset_tsupport u hux
  have hdu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hd2 : Continuous (fderiv ℝ (fderiv ℝ u)) := hdu.continuous_fderiv one_ne_zero
  set U : V → (V →L[ℝ] Z) × Z := fun y ↦ (fderiv ℝ u y, u y) with hU
  have hU1 : ContDiff ℝ 1 U := hdu.prodMk (hu.of_le (by norm_num))
  have hUc := hU1.continuous
  have hoff : ∀ y ∉ tsupport u, U =ᶠ[𝓝 y] 0 := fun y hy ↦ by
    have h1 := notMem_tsupport_iff_eventuallyEq.1 hy
    have h2 : fderiv ℝ u =ᶠ[𝓝 y] 0 := by simpa using h1.fderiv (𝕜 := ℝ)
    filter_upwards [h1, h2] with z h3 h4
    exact Prod.ext h4 h3
  have hdU : ∀ y, fderiv ℝ U y = (fderiv ℝ (fderiv ℝ u) y).prod (fderiv ℝ u y) := fun y ↦
    ((hdu.differentiable one_ne_zero y).hasFDerivAt.prodMk (hu.differentiable two_ne_zero y).hasFDerivAt).fderiv
  -- the constants
  have hKc : IsCompact (tsupport u) := hc
  obtain ⟨M₁, hM₁⟩ := hKc.exists_bound_of_continuousOn ((hs.continuousOn_fderiv_of_isOpen hO le_rfl).mono hsO)
  obtain ⟨T₀, hT₀⟩ := hKc.exists_bound_of_continuousOn (hs.continuousOn.mono hsO)
  obtain ⟨N₁, hN₁⟩ := hKc.exists_bound_of_continuousOn hUc.continuousOn
  obtain ⟨N₂, hN₂⟩ := hKc.exists_bound_of_continuousOn hd2.continuousOn
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ x hxs)
  have hN₁0 : 0 ≤ N₁ := (norm_nonneg _).trans (hN₁ x hxs)
  have hN₂0 : 0 ≤ N₂ := (norm_nonneg _).trans (hN₂ x hxs)
  obtain ⟨CM, hCM0, hCM⟩ := exists_norm_fderiv_mollify_le V μ
  obtain ⟨CF, hCF0, hCF⟩ := exists_norm_fderiv_waveEnergy_le (Z := Z) X G₀ ρ
  obtain ⟨Kc, hKc0, hKc'⟩ := exists_norm_contract_le V Z
  obtain ⟨CZ, hCZ0, hCZ⟩ := exists_abs_traceL_waveEnergy_le V Z
  obtain ⟨C₁, hC₁⟩ : ∃ t, t = ‖traceL V‖ * (CF * (CM * C * (1 + M₁))) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨κ, hκ⟩ : ∃ t, t = (C₁ + 1) / c := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκc : C₁ + 1 ≤ κ * c := by rw [hκ]; exact (div_mul_cancel₀ _ hc0.ne').ge
  obtain ⟨C₄, hC₄⟩ : ∃ t, t = 2 * (CZ * ‖X‖ * (2 * B + 1)) := ⟨_, rfl⟩
  have hC₄0 : 0 ≤ C₄ := by rw [hC₄]; positivity
  obtain ⟨b, hb⟩ : ∃ t, t = 2 * (CZ * ‖X‖ * (Kc * (C * N₂))) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ t, t = 2 * (CZ * ‖X‖ * N₁ * (Kc * ((‖G₀‖ + ρ) * N₂) + N₁)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  -- a ball around `x` where `U ≠ 0`
  have hqx : 0 < ‖U x‖ ^ 2 := by
    have : U x ≠ 0 := fun h ↦ hux (congrArg Prod.snd h)
    positivity
  set η := min (‖U x‖ ^ 2) (σ₀ - s x) / 2 with hη
  have hη0 : 0 < η := by have := lt_min hqx (sub_pos.2 hx); positivity
  have hev : ∀ᶠ y in 𝓝 x, η ≤ ‖U y‖ ^ 2 ∧ η ≤ σ₀ - s y := by
    have g2 : ContinuousAt s x := hs.continuousOn.continuousAt (hO.mem_nhds (hsO hxs))
    have h1 : η < ‖U x‖ ^ 2 := (half_lt_self (lt_min hqx (sub_pos.2 hx))).trans_le (min_le_left _ _)
    have h2 : η < σ₀ - s x := (half_lt_self (lt_min hqx (sub_pos.2 hx))).trans_le (min_le_right _ _)
    exact (((hUc.norm.pow 2).continuousAt.eventually_const_lt h1).mono fun _ ↦ le_of_lt).and
      (((continuousAt_const.sub g2).eventually_const_lt h2).mono fun _ ↦ le_of_lt)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hm : 0 < μ.real (Metric.ball x r₁) := ENNReal.toReal_pos (Metric.measure_ball_pos μ x hr₁).ne' measure_ball_lt_top.ne
  set m := μ.real (Metric.ball x r₁)
  set vol := μ.real (tsupport u)
  have hvol : 0 ≤ vol := measureReal_nonneg
  -- `Λ`, which absorbs the lower order terms and concludes
  obtain ⟨Λ, hΛ⟩ : ∃ t, t = max ((C₄ + 1) / c) (((E + 1) * vol + 1) / (η * η * m)) := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hΛc : C₄ + 1 ≤ Λ * c := by rw [← div_le_iff₀ hc0, hΛ]; exact le_max_left _ _
  have hΛm : (E + 1) * vol + 1 ≤ Λ * (η * η * m) := by rw [← div_le_iff₀ (by positivity), hΛ]; exact le_max_right _ _
  obtain ⟨T, hT⟩ : ∃ t, t = max T₀ σ₀ := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; exact hσ₀.trans_le (le_max_right _ _)
  have hsT : ∀ y ∈ tsupport u, s y ∈ Icc 0 T := fun y hy ↦ ⟨hs0 y hy, by rw [hT]; exact ((le_abs_self _).trans (hT₀ y hy)).trans (le_max_left _ _)⟩
  -- the size of the scale
  obtain ⟨r, hr0, hr1, hrR, hrκ, hrρ, hrb⟩ : ∃ r, 0 < r ∧ r < 1 / 2 ∧ r < R ∧ κ * ω r < 1 / 2 ∧ C * ω r < ρ / 2 ∧ b ^ 2 / 4 * Real.exp (Λ * σ₀) * ω r < 1 := by
    have h1 : ∀ A ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), A * ω r < ε := fun A ε hε ↦ by
      have h2 : Tendsto (fun r ↦ A * ω |r|) (𝓝 0) (𝓝 0) := by simpa [hω.zero] using (hω.continuous_abs.const_mul A).tendsto 0
      filter_upwards [(h2.mono_left nhdsWithin_le_nhds).eventually_lt_const hε, self_mem_nhdsWithin] with r h3 h4
      rwa [abs_of_pos h4] at h3
    have h2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε := fun ε hε ↦ nhdsWithin_le_nhds (gt_mem_nhds hε)
    obtain ⟨r, a1, a2, a3, a4, a5, a6⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and ((h2 (1 / 2) (by norm_num)).and ((h2 R hR).and
      ((h1 κ (1 / 2) (by norm_num)).and ((h1 C (ρ / 2) (by positivity)).and (h1 (b ^ 2 / 4 * Real.exp (Λ * σ₀)) 1 one_pos)))))).exists
    exact ⟨r, a1, a2, a3, a4, a5, a6⟩
  obtain ⟨δ, hδ1, hδ0, hδ⟩ := OsgoodDuality.exists_scale hω hOs hκ0 hT0.le hr0
  have hδd : ∀ t, HasDerivAt δ (deriv δ t) t := fun t ↦ (hδ1.differentiable one_ne_zero t).hasDerivAt
  have hδm : MonotoneOn δ (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hδ1.continuous.continuousOn (hδ1.differentiable one_ne_zero).differentiableOn fun t ht ↦ ?_
    exact (mul_nonneg hκ0.le (hω.nonneg (hδ0 t).le)).trans (hδ t (interior_subset ht)).2.1
  -- the open set where the scale is small
  set O' := O ∩ (fun y ↦ δ (s y)) ⁻¹' Iio 1 with hO'
  have hO'o : IsOpen O' := (hδ1.continuous.comp_continuousOn hs.continuousOn).isOpen_inter_preimage hO isOpen_Iio
  have hsO' : tsupport u ⊆ O' := fun y hy ↦ ⟨hsO hy, show δ (s y) < 1 by linarith [(hδ _ (hsT y hy)).1]⟩
  have hsC : ContDiffOn ℝ 1 s O' := hs.mono inter_subset_left
  have hdC : ContDiffOn ℝ 1 (fun y ↦ δ (s y)) O' := hδ1.comp_contDiffOn hsC
  set Gm : V → (V →L[ℝ] ℝ) →L[ℝ] V := fun y ↦ mollify μ G (δ (s y)) y with hGm
  have hGmC : ContDiffOn ℝ 1 Gm O' := (contDiffOn_mollify μ hint).comp (hdC.prodMk contDiffOn_id) fun y hy ↦ ⟨⟨hδ0 _, hy.2⟩, mem_univ _⟩
  set A : V → ((V →L[ℝ] Z) × Z) →L[ℝ] ((V →L[ℝ] Z) × Z) →L[ℝ] V := fun y ↦ waveEnergy (Gm y) X with hA
  have hAC : ContDiffOn ℝ 1 A O' := (contDiff_waveEnergy X).comp_contDiffOn hGmC
  set S : V → ℝ := fun y ↦ Real.log (δ (s y)) + Λ * s y with hS
  have hSC : ContDiffOn ℝ 1 S O' := (hdC.log fun y _ ↦ (hδ0 _).ne').add (contDiffOn_const.mul hsC)
  -- the current
  set J := SymmetricHyperbolic.current A S 1 U with hJ
  have hJs : ∀ y ∉ tsupport u, J =ᶠ[𝓝 y] 0 := fun y hy ↦ by
    filter_upwards [hoff y hy] with z h1
    simp [J, SymmetricHyperbolic.current, h1]
  have hJ1 : ContDiff ℝ 1 J := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y ∈ tsupport u
    · have g1 := hAC.contDiffAt (hO'o.mem_nhds (hsO' hy))
      have g2 := hSC.contDiffAt (hO'o.mem_nhds (hsO' hy))
      have g3 := hU1.contDiffAt (x := y)
      exact ((contDiffAt_const.mul g2).exp).smul ((g1.clm_apply g3).clm_apply g3)
    · exact contDiffAt_const.congr_of_eventuallyEq (hJs y hy)
  have hJ2 : HasCompactSupport J := hc.mono' fun y hy ↦ by
    by_contra h
    exact hy (hJs y h).eq_of_nhds
  -- the inequality at each point
  set d₀ := δ σ₀ with hd₀
  have hσT : σ₀ ∈ Icc 0 T := ⟨hσ₀.le, by rw [hT]; exact le_max_right _ _⟩
  have hd₀r : d₀ ≤ r := (hδ _ hσT).1
  have hd₀0 : 0 < d₀ := hδ0 _
  have hpt : ∀ y, Real.exp (Λ * σ₀) * d₀ * traceL V (fderiv ℝ J y) ≤
      (tsupport u).indicator (fun _ ↦ E + 1) y - (Metric.ball x r₁).indicator (fun _ ↦ Real.exp (Λ * η) * η) y := fun y ↦ by
    by_cases hy : y ∈ tsupport u
    · have hyO := hO'o.mem_nhds (hsO' hy)
      have hsy := hsT y hy
      obtain ⟨e1, e2, e3⟩ := hδ _ hsy
      set d := δ (s y) with hd
      have hd0 : 0 < d := hδ0 _
      set w := ω d with hw
      have hw0 : 0 ≤ w := hω.nonneg hd0.le
      have hwr : w ≤ ω r := hω.monotoneOn hd0.le hr0.le e1
      have hD1 : deriv δ (s y) ≤ 1 := by have := mul_le_mul_of_nonneg_left hwr hκ0.le; linarith
      have hD0 : 0 ≤ deriv δ (s y) := (mul_nonneg hκ0.le hw0).trans e2
      -- the mollified coefficients
      have hvar : ∀ z ∈ Metric.ball y d, ‖G z - G y‖ ≤ C * w := fun z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        exact (hmod y hy z (by linarith)).trans (mul_le_mul_of_nonneg_left (hω.monotoneOn (mem_Ici.2 (norm_nonneg _)) hd0.le hz.le) hC)
      have g1 : ‖Gm y - G y‖ ≤ C * w := norm_mollify_sub_le μ hint hd0 hvar
      have g3 : ‖Gm y - G₀‖ < ρ := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub (Gm y) (G y) G₀
        have h2 := mul_le_mul_of_nonneg_left hwr hC
        linarith [hG y hy]
      have g4 : ∀ q q' : V →L[ℝ] ℝ, q (Gm y q') = q' (Gm y q) := fun q q' ↦ by
        have := map_mollify_eq_zero μ (q ∘L ContinuousLinearMap.apply ℝ V q' - q' ∘L ContinuousLinearMap.apply ℝ V q) hint hd0 (x := y) fun z hz ↦ by
          rw [Metric.mem_ball, dist_eq_norm] at hz
          change q (G z q') - q' (G z q) = 0
          rw [hsymm y hy z (by linarith), sub_self]
        exact sub_eq_zero.1 this
      have hsd : HasFDerivAt s (fderiv ℝ s y) y := ((hsC.contDiffAt hyO).differentiableAt one_ne_zero).hasFDerivAt
      have hdd : HasFDerivAt (fun y ↦ δ (s y)) (deriv δ (s y) • fderiv ℝ s y) y := (hδd (s y)).comp_hasFDerivAt y hsd
      have g5 : ‖fderiv ℝ Gm y‖ ≤ CM * C * (1 + M₁) * (w / d) := by
        refine (norm_fderiv_mollify_comp_le μ hint hdd hd0 (by linarith) (M := M₁) ?_ (hCM hint hd0 hvar)).trans_eq (by ring)
        rw [norm_smul, Real.norm_of_nonneg hD0]
        exact (mul_le_mul hD1 (hM₁ y hy) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have g6 : ‖fderiv ℝ A y‖ ≤ CF * (CM * C * (1 + M₁) * (w / d)) := by
        have h1 : HasFDerivAt A (fderiv ℝ (fun G : (V →L[ℝ] ℝ) →L[ℝ] V ↦ waveEnergy (Z := Z) G X) (Gm y) ∘L fderiv ℝ Gm y) y :=
          HasFDerivAt.comp (g := fun G : (V →L[ℝ] ℝ) →L[ℝ] V ↦ waveEnergy (Z := Z) G X) y
            ((contDiff_waveEnergy (Z := Z) X).differentiable one_ne_zero _).hasFDerivAt ((hGmC.contDiffAt hyO).differentiableAt one_ne_zero).hasFDerivAt
        rw [h1.fderiv]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hCF _ g3.le) g5 (norm_nonneg _) hCF0)
      -- the three terms
      set n := ‖U y‖ with hn
      have hn1 : n ≤ N₁ := hN₁ y hy
      have t0 := hpos y hy (Gm y) g3 (U y)
      have t1 : traceL V (((fderiv ℝ A y).flip (U y)).flip (U y)) ≤ C₁ * (w / d) * n ^ 2 := by
        refine ((le_abs_self _).trans ((traceL V).le_opNorm _)).trans ?_
        have h1 : ‖((fderiv ℝ A y).flip (U y)).flip (U y)‖ ≤ CF * (CM * C * (1 + M₁) * (w / d)) * n * n := by
          refine (((fderiv ℝ A y).flip (U y)).flip.le_opNorm (U y)).trans ?_
          rw [ContinuousLinearMap.opNorm_flip]
          refine mul_le_mul_of_nonneg_right (((fderiv ℝ A y).flip.le_opNorm (U y)).trans ?_) (norm_nonneg _)
          rw [ContinuousLinearMap.opNorm_flip]
          exact mul_le_mul_of_nonneg_right g6 (norm_nonneg _)
        refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq ?_
        rw [hC₁]; ring
      have t2 : 2 * traceL V ((A y).flip (U y) ∘L fderiv ℝ U y) ≤ 2 * (CZ * ‖X‖ * n * (‖contract (Gm y) (fderiv ℝ (fderiv ℝ u) y)‖ + n)) := by
        rw [hdU]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hCZ (Gm y) X _ (U y) g4 (hu.contDiffAt.isSymmSndFDerivAt (by simp)))) zero_le_two
      have hdiv := traceL_fderiv_current_scale (A := A) (U := U) ((hAC.contDiffAt hyO).differentiableAt one_ne_zero) hsd hdd hd0 (hU1.differentiable one_ne_zero y)
        (waveEnergy_symm g4 X) Λ σ₀ d₀
      rw [hdiv, indicator_of_mem hy]
      set Br := -((deriv δ (s y) / d + Λ) * fderiv ℝ s y (A y (U y) (U y))) + 2 * traceL V ((A y).flip (U y) ∘L fderiv ℝ U y) +
        traceL V (((fderiv ℝ A y).flip (U y)).flip (U y)) with hBr
      have hT' := hN₂ y hy
      rcases lt_or_ge (s y) σ₀ with hlt | hge
      · -- where the equation holds
        have h1 := (hL y hy).resolve_left (not_le.2 hlt)
        have n1 : ‖fderiv ℝ u y‖ ≤ n := norm_fst_le (U y)
        have n2 : ‖u y‖ ≤ n := norm_snd_le (U y)
        have h2 : ‖contract (Gm y) (fderiv ℝ (fderiv ℝ u) y)‖ ≤ B * (2 * n) + Kc * (C * w * N₂) := by
          have h3 : contract (Gm y) (fderiv ℝ (fderiv ℝ u) y) = contract (G y) (fderiv ℝ (fderiv ℝ u) y) + contract (Gm y - G y) (fderiv ℝ (fderiv ℝ u) y) := by
            rw [contract_sub_left]; abel
          rw [h3]
          refine (norm_add_le _ _).trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hB)) ((hKc' _ _).trans ?_))
          exact mul_le_mul_of_nonneg_left (mul_le_mul g1 hT' (norm_nonneg _) (by positivity)) hKc0
        have h4 : 2 * traceL V ((A y).flip (U y) ∘L fderiv ℝ U y) ≤ C₄ * n ^ 2 + b * w * n := by
          refine t2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left h2 n) (by positivity)) zero_le_two).trans_eq ?_)
          rw [hC₄, hb]; ring
        have h5 := absorb hd0 hw0 hc0 hΛ0.le t0 hκc e2 hκ0.le hΛc h4 t1
        rw [← hBr] at h5
        have h7 := weight_near (e := Real.exp (Λ * (σ₀ - s y))) hd0 (hδm hsy hσT hlt.le) (by linarith) hw0 hwr (Real.exp_pos _)
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hsy.1]) hΛ0.le)) (by positivity) hrb.le h5
        have h10 : (Metric.ball x r₁).indicator (fun _ ↦ Real.exp (Λ * η) * η) y ≤ Real.exp (Λ * (σ₀ - s y)) * n ^ 2 := by
          by_cases hyb : y ∈ Metric.ball x r₁
          · rw [indicator_of_mem hyb]
            obtain ⟨b1, b2⟩ := hball y hyb
            exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left b2 hΛ0.le)) b1 hη0.le (Real.exp_pos _).le
          · rw [indicator_of_notMem hyb]; positivity
        linarith
      · -- where nothing is known of the equation
        have hyb : y ∉ Metric.ball x r₁ := fun hyb ↦ by have := (hball y hyb).2; linarith
        rw [indicator_of_notMem hyb, sub_zero]
        have h2 : ‖contract (Gm y) (fderiv ℝ (fderiv ℝ u) y)‖ ≤ Kc * ((‖G₀‖ + ρ) * N₂) := by
          refine (hKc' _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ hT' (norm_nonneg _) (by positivity)) hKc0)
          have := norm_sub_norm_le (Gm y) G₀
          linarith
        have h4 : 2 * traceL V ((A y).flip (U y) ∘L fderiv ℝ U y) ≤ E := by
          refine t2.trans ?_
          rw [hE]
          gcongr
        have h5 := absorb_far hd0 hw0 hc0 hΛ0.le t0 hκc e2 hκ0.le h4 t1
        rw [← hBr] at h5
        exact weight_far hd0 hd₀0 (hδm hσT hsy hge) (Real.exp_pos _)
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hΛ0.le (by linarith))) hE0 h5
    · have hyb : y ∉ Metric.ball x r₁ := fun hyb ↦ by
        have h1 := (hball y hyb).1
        rw [(hoff y hy).eq_of_nhds] at h1
        simp at h1
        linarith
      rw [indicator_of_notMem hy, indicator_of_notMem hyb, (hJs y hy).fderiv_eq]
      simp
  -- the integral of the divergence is zero
  have h1 : m * (Real.exp (Λ * η) * η) ≤ vol * (E + 1) := mass_le μ hJ1 hJ2 hKc (isClosed_tsupport u) hpt
  have h2 : Λ * (η * η * m) ≤ m * (Real.exp (Λ * η) * η) := by
    have h3 : Λ * η ≤ Real.exp (Λ * η) := by linarith [Real.add_one_le_exp (Λ * η)]
    have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ η * m by positivity)
    linarith
  have h4 : vol * (E + 1) = (E + 1) * vol := mul_comm _ _
  linarith

/-! ### Near a point -/

/-- **Uniqueness across `{φ = φ(p)}` for a second order inequality, with coefficients of Osgood modulus and values in `Z`.** Near `p`, `G` is a field of contravariant symmetric tensors with a
modulus of continuity `C ω`, `∫₀ ds/ω = ∞`, of Lorentzian signature at `p`; `φ` is of class `C¹` near `p` and `dφ` is timelike at `p`. If `w : V → Z` is of class `C²` near `p`,
`‖∑ G^{ij} ∂_i ∂_j w‖ ≤ B (‖dw‖ + ‖w‖)` near `p`, and `w = 0` at the points near `p` where `φ < φ(p)`, then `w = 0` near `p`. -/
theorem eventuallyEq_zero_of_norm_contract_le {G : V → (V →L[ℝ] ℝ) →L[ℝ] V} {w : V → Z} {φ : V → ℝ} {p : V} {B : ℝ} (hG : OsgoodAt G p)
    (hsymm : ∀ᶠ x in 𝓝 p, ∀ q q' : V →L[ℝ] ℝ, q (G x q') = q' (G x q)) (hw : ContDiffAt ℝ 2 w p) (hφ : ContDiffAt ℝ 1 φ p)
    (htime : fderiv ℝ φ p (G p (fderiv ℝ φ p)) < 0) (hL : ∀ q : V →L[ℝ] ℝ, q (G p (fderiv ℝ φ p)) = 0 → q ≠ 0 → 0 < q (G p q))
    (heq : ∀ᶠ x in 𝓝 p, ‖contract (G x) (fderiv ℝ (fderiv ℝ w) x)‖ ≤ B * (‖fderiv ℝ w x‖ + ‖w x‖)) (hdata : ∀ᶠ x in 𝓝 p, φ x < φ p → w x = 0) :
    w =ᶠ[𝓝 p] 0 := by
  borelize V
  let μ : Measure V := Measure.addHaar
  obtain ⟨c, hc, ρ, hρ, hcoer⟩ := exists_coercive_near (Z := Z) hsymm.self_of_nhds htime hL
  have hGc := hG.continuousAt
  obtain ⟨ω, hω, hOs, C, N, hN, hC⟩ := hG
  -- the function `s = φ - φ(p) + |x - p|²`
  set L := toEuclidean (E := V)
  let ϱ : V → ℝ := fun x ↦ ‖L (x - p)‖ ^ 2
  have hϱ : ContDiff ℝ 1 ϱ := (L.contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ
  have hϱ0 : ϱ p = 0 := by simp [ϱ]
  have hϱd : fderiv ℝ ϱ p = 0 := IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y ↦ by
    simp only [hϱ0]; positivity)
  let s : V → ℝ := fun x ↦ φ x - φ p + ϱ x
  have hs : ContDiffAt ℝ 1 s p := (hφ.sub contDiffAt_const).add hϱ.contDiffAt
  have hsd : fderiv ℝ s p = fderiv ℝ φ p := by
    have : fderiv ℝ s p = fderiv ℝ (fun x ↦ φ x - φ p) p + fderiv ℝ ϱ p :=
      fderiv_add ((hφ.sub contDiffAt_const).differentiableAt one_ne_zero) (hϱ.differentiable one_ne_zero p)
    rw [this, hϱd, add_zero, fderiv_sub_const]
  have hds : ContinuousAt (fderiv ℝ s) p := (hs.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hdsn : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ s x - fderiv ℝ φ p‖ < ρ := by
    have : Tendsto (fun x ↦ ‖fderiv ℝ s x - fderiv ℝ φ p‖) (𝓝 p) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 (hsd ▸ hds)
    exact this.eventually_lt_const hρ
  have hGn : ∀ᶠ x in 𝓝 p, ‖G x - G p‖ < ρ / 2 := (tendsto_iff_norm_sub_tendsto_zero.1 hGc).eventually_lt_const (by positivity)
  -- a ball where everything holds
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hw.eventually (by simp)).and ((hφ.eventually (by simp)).and (hsymm.and (heq.and (hdata.and
    ((eventually_mem_set.2 hN).and (hdsn.and hGn)))))))
  set Q := Metric.ball p R
  have hQ : IsOpen Q := Metric.isOpen_ball
  have hQN : Q ⊆ N := fun x hx ↦ (hball x hx).2.2.2.2.2.1
  have hGQ : ContinuousOn G Q := fun x hx ↦
    (OsgoodAt.continuousAt ⟨ω, hω, hOs, C, N, mem_of_superset (hQ.mem_nhds hx) hQN, hC⟩).continuousWithinAt
  have hGi : IntegrableOn G Q μ := by
    have h1 : AEStronglyMeasurable (Q.indicator G) μ := (aestronglyMeasurable_indicator_iff hQ.measurableSet).2 (hGQ.aestronglyMeasurable hQ.measurableSet)
    refine (Measure.integrableOn_of_bounded (M := ‖G p‖ + ρ / 2) measure_ball_lt_top.ne h1 ((ae_restrict_iff' hQ.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_))).congr_fun
      (fun x hx ↦ indicator_of_mem hx G) hQ.measurableSet
    rw [indicator_of_mem hx]
    have h1 := (hball x hx).2.2.2.2.2.2.2
    have h2 := norm_sub_norm_le (G x) (G p)
    linarith
  have hint : LocallyIntegrable (Q.indicator G) μ := ((integrable_indicator_iff hQ.measurableSet).2 hGi).locallyIntegrable
  have hind : ∀ x ∈ Q, Q.indicator G x = G x := fun x hx ↦ indicator_of_mem hx G
  -- the cut-off
  let χ : ContDiffBump p := ⟨R / 4, R / 3, by positivity, by linarith⟩
  set u : V → Z := fun x ↦ χ x • w x
  have hχQ : tsupport χ ⊆ Q := by rw [χ.tsupport_eq]; exact Metric.closedBall_subset_ball (show R / 3 < R by linarith)
  have huχ : tsupport u ⊆ tsupport χ := closure_mono (Function.support_smul_subset_left _ _)
  have hu : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : x ∈ tsupport χ
    · exact χ.contDiffAt.smul (hball x (hχQ hx)).1
    · refine (contDiffAt_const (c := (0 : Z))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [u, hy]
  have hcu : HasCompactSupport u := χ.hasCompactSupport.smul_right
  have hsupp : ∀ x ∈ tsupport u, x ∈ Metric.closedBall p (R / 3) := fun x hx ↦ by
    have := huχ hx
    rwa [χ.tsupport_eq] at this
  have hnear : ∀ x ∈ tsupport u, ∀ y, ‖y - x‖ < R / 2 → y ∈ Q := fun x hx y hy ↦ by
    have h1 := Metric.mem_closedBall.1 (hsupp x hx)
    rw [Metric.mem_ball]
    rw [← dist_eq_norm] at hy
    linarith [dist_triangle y x p]
  -- `ϱ` is bounded below outside the small ball
  obtain ⟨σ₀, hσ₀, hϱσ⟩ : ∃ δ > 0, ∀ x ∈ Metric.closedBall p (R / 3) \ Metric.ball p (R / 4), δ ≤ ϱ x := by
    refine ((isCompact_closedBall p (R / 3)).diff Metric.isOpen_ball).exists_forall_le' hϱ.continuous.continuousOn ?_
    rintro x ⟨-, hx⟩
    have : x - p ≠ 0 := fun h ↦ hx (by rw [sub_eq_zero.1 h]; exact Metric.mem_ball_self (by positivity))
    have : L (x - p) ≠ 0 := (map_ne_zero_iff L L.injective).2 this
    simp only [ϱ]
    positivity
  have hφ0 : ∀ x ∈ tsupport u, 0 ≤ φ x - φ p := fun x hx ↦ by
    by_contra! h
    have hxQ := hχQ (huχ hx)
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [((hball x hxQ).2.1.continuousAt).eventually_lt_const (sub_neg.1 h), hQ.mem_nhds hxQ] with y hy hyQ
    simp [u, (hball y hyQ).2.2.2.2.1 hy]
  have hϱn : ∀ x, 0 ≤ ϱ x := fun x ↦ by simp only [ϱ]; positivity
  have key : ∀ x, s x < σ₀ → u x = 0 := fun x hx ↦ by
    refine eq_zero_of_lt (s := s) (O := Q) (G := Q.indicator G) (G₀ := G p) (X := G p (fderiv ℝ φ p)) (C := |C|) (B := |B|) (R := R / 2) μ hQ
      (fun x hx ↦ (((hball x hx).2.1.sub contDiffAt_const).add hϱ.contDiffAt).contDiffWithinAt) hu hcu (huχ.trans hχQ) hω hOs hc hρ (by positivity) (abs_nonneg C) (abs_nonneg B)
      hσ₀ hint (fun x hx G' hG' q ↦ hcoer G' _ hG' (hball x (hχQ (huχ hx))).2.2.2.2.2.2.1 q) (fun x hx ↦ ?_) (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_)
      (fun x hx ↦ add_nonneg (hφ0 x hx) (hϱn x)) (fun x hx ↦ ?_) hx
    · rw [hind x (hχQ (huχ hx))]
      exact (hball x (hχQ (huχ hx))).2.2.2.2.2.2.2.le
    · have hxQ := hχQ (huχ hx)
      have hyQ := hnear x hx y hy
      rw [hind x hxQ, hind y hyQ]
      exact (hC y (hQN hyQ) x (hQN hxQ)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hω.nonneg (norm_nonneg _)))
    · rw [hind y (hnear x hx y hy)]
      exact (hball y (hnear x hx y hy)).2.2.1
    · have hxQ := hχQ (huχ hx)
      by_cases hxr : x ∈ Metric.ball p (R / 4)
      · right
        have e0 : u =ᶠ[𝓝 x] w := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hxr] with y hy
          simp [u, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
        rw [e0.fderiv.fderiv_eq, e0.fderiv_eq, e0.eq_of_nhds, hind x hxQ]
        exact (hball x hxQ).2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
      · left
        exact (hϱσ x ⟨hsupp x hx, hxr⟩).trans (le_add_of_nonneg_left (hφ0 x hx))
  have hsp : s p < σ₀ := by simpa [s, hϱ0] using hσ₀
  filter_upwards [hs.continuousAt.eventually_lt_const hsp, Metric.ball_mem_nhds p (by positivity : 0 < R / 4)] with x hx hx'
  have h1 := key x hx
  rwa [show u x = w x by simp [u, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx')]] at h1

end Lorentz.OsgoodClassical
