import Lorentz.OsgoodClassical.Examples
import Lorentz.WaveUniqueness.Local

/-!
# A neighbourhood which does not depend on the solution, and Cauchy data on the hypersurface

Programme target `T-lor-osgood-classical` (`programme/roadmap.toml`). **No label is marked**: there is no paper and no ledger.

* `eventually_signature`: the signature at a point and a timelike covector pass to the near tensors and covectors.
* **`exists_nhds_forall_eq_zero`**: `Ω` is a neighbourhood of `p`. There is a neighbourhood `Ω'` of `p`, which depends only on `G`, `φ` and `Ω`, on which every solution `w` of class `C²` on `Ω`
  which is `0` where `φ < φ(p)` is `0`.
* `eventually_pos_imp`, **`eventuallyEq_zero_of_data`**: with `w = 0` and `dw = 0` on `{φ = 0}` only. The second derivatives vanish there too, by the inequality, so the extension by `0` is of class
  `C²`. In `eventually_pos_imp` the inequality is asked only where `φ ≥ 0`.
* **`exists_nhds_forall_eq_zero_of_coordinates`**: the first statement in coordinates, for complex functions, with complex lower order coefficients which are only bounded.
* `exists_nhds_forall_eq_zero_logWave`: the instance `-∂_t² u + (1 + ω(|t + x| / 2)) ∂_x² u + β·du + γ u = 0`, `ω` log-Lipschitz: a coefficient of `t` and `x`.

## SCOPE (disclosed)

* `w` is of class `C²` in a full neighbourhood. For a function of class `C²` on `{φ ≥ 0}` only, one-sided at the boundary, see `OneSided`.
* The principal part is real, and not in divergence form.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module MeasureTheory WaveUniqueness
open Lorentz.WaveSystem (contract contract_eq_sum dualForm dualForm_apply apply_contract_fderiv)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodClassical

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **The signature passes to the tensors and the covectors near the given ones.** -/
theorem eventually_signature {G₀ : (V →L[ℝ] ℝ) →L[ℝ] V} {σ₀ : V →L[ℝ] ℝ} (htime : σ₀ (G₀ σ₀) < 0) (hL : ∀ q : V →L[ℝ] ℝ, q (G₀ σ₀) = 0 → q ≠ 0 → 0 < q (G₀ q)) :
    ∀ᶠ z : ((V →L[ℝ] ℝ) →L[ℝ] V) × (V →L[ℝ] ℝ) in 𝓝 (G₀, σ₀), z.2 (z.1 z.2) < 0 ∧ ∀ q : V →L[ℝ] ℝ, q (z.1 z.2) = 0 → q ≠ 0 → 0 < q (z.1 q) := by
  haveI : ProperSpace (V →L[ℝ] ℝ) := FiniteDimensional.proper_real _
  have c1 : Continuous fun z : ((V →L[ℝ] ℝ) →L[ℝ] V) × (V →L[ℝ] ℝ) ↦ z.2 (z.1 z.2) := by fun_prop
  have h1 : ∀ᶠ z : ((V →L[ℝ] ℝ) →L[ℝ] V) × (V →L[ℝ] ℝ) in 𝓝 (G₀, σ₀), ∀ q ∈ Metric.sphere (0 : V →L[ℝ] ℝ) 1, q (z.1 z.2) = 0 → 0 < q (z.1 q) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun q hq ↦ ?_
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    by_cases h : q (G₀ σ₀) = 0
    · have c : Continuous fun w : (((V →L[ℝ] ℝ) →L[ℝ] V) × (V →L[ℝ] ℝ)) × (V →L[ℝ] ℝ) ↦ w.2 (w.1.1 w.2) := by fun_prop
      exact ((c.continuousAt (x := ((G₀, σ₀), q))).eventually_const_lt (show 0 < q (G₀ q) from hL q h hq0)).mono fun _ h _ ↦ h
    · have c : Continuous fun w : (((V →L[ℝ] ℝ) →L[ℝ] V) × (V →L[ℝ] ℝ)) × (V →L[ℝ] ℝ) ↦ w.2 (w.1.1 w.1.2) := by fun_prop
      exact ((c.continuousAt (x := ((G₀, σ₀), q))).eventually_ne (show q (G₀ σ₀) ≠ 0 from h)).mono fun _ h h' ↦ absurd h' h
  filter_upwards [c1.continuousAt.eventually_lt_const htime, h1] with z h2 h3
  refine ⟨h2, fun q hq hq0 ↦ ?_⟩
  have hn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have h4 := h3 (‖q‖⁻¹ • q) (by simp [norm_smul, hn.ne']) (by simp [hq])
  simp only [map_smul, smul_apply, smul_eq_mul] at h4
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h4 (by positivity)) (by positivity)

/-- **The neighbourhood does not depend on the solution.** -/
theorem exists_nhds_forall_eq_zero {G : V → (V →L[ℝ] ℝ) →L[ℝ] V} {φ : V → ℝ} {p : V} {Ω : Set V} (hΩ : Ω ∈ 𝓝 p) (hG : OsgoodAt G p)
    (hsymm : ∀ᶠ x in 𝓝 p, ∀ q q' : V →L[ℝ] ℝ, q (G x q') = q' (G x q)) (hφ : ContDiffAt ℝ 1 φ p)
    (htime : fderiv ℝ φ p (G p (fderiv ℝ φ p)) < 0) (hL : ∀ q : V →L[ℝ] ℝ, q (G p (fderiv ℝ φ p)) = 0 → q ≠ 0 → 0 < q (G p q)) :
    ∃ Ω' ∈ 𝓝 p, ∀ w : V → Z, (∀ x ∈ Ω, ContDiffAt ℝ 2 w x) →
      (∀ x ∈ Ω, ∃ B, ∀ᶠ y in 𝓝 x, ‖contract (G y) (fderiv ℝ (fderiv ℝ w) y)‖ ≤ B * (‖fderiv ℝ w y‖ + ‖w y‖)) →
      (∀ x ∈ Ω, φ x < φ p → w x = 0) → ∀ x ∈ Ω', w x = 0 := by
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  set L := toEuclidean (E := V)
  let ϱ : V → ℝ := fun x ↦ ‖L (x - p)‖ ^ 2
  have hϱ : ContDiff ℝ 1 ϱ := (L.contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ
  have hϱ0 : ϱ p = 0 := by simp [ϱ]
  have hϱn : ∀ x, 0 ≤ ϱ x := fun x ↦ by simp only [ϱ]; positivity
  have hϱd : fderiv ℝ ϱ p = 0 := IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y ↦ by simp only [hϱ0]; positivity)
  let s : V → ℝ := fun x ↦ φ x - φ p + ϱ x
  have hs : ContDiffAt ℝ 1 s p := (hφ.sub contDiffAt_const).add hϱ.contDiffAt
  have hsd : fderiv ℝ s p = fderiv ℝ φ p := by
    have : fderiv ℝ s p = fderiv ℝ (fun x ↦ φ x - φ p) p + fderiv ℝ ϱ p :=
      fderiv_add ((hφ.sub contDiffAt_const).differentiableAt one_ne_zero) (hϱ.differentiable one_ne_zero p)
    rw [this, hϱd, add_zero, fderiv_sub_const]
  have hds : ContinuousAt (fderiv ℝ s) p := (hs.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hGO : ∀ᶠ x in 𝓝 p, OsgoodAt G x := by
    obtain ⟨ω, h1, h2, C, N, hN, hC⟩ := hG
    exact (eventually_mem_nhds_iff.2 hN).mono fun x hx ↦ ⟨ω, h1, h2, C, N, hx, hC⟩
  have hsig : ∀ᶠ x in 𝓝 p, fderiv ℝ s x (G x (fderiv ℝ s x)) < 0 ∧ ∀ q : V →L[ℝ] ℝ, q (G x (fderiv ℝ s x)) = 0 → q ≠ 0 → 0 < q (G x q) :=
    (hG.continuousAt.prodMk hds).eventually (by simpa only [hsd] using eventually_signature htime hL)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hφ.eventually (by simp)).and (hsymm.eventually_nhds.and ((eventually_mem_set.2 hΩ).and (hGO.and hsig))))
  have hsub : Metric.closedBall p (R / 2) ⊆ Metric.ball p R := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨σ₀, hσ₀, hϱσ⟩ : ∃ δ > 0, ∀ x ∈ Metric.sphere p (R / 2), δ ≤ ϱ x := by
    refine (isCompact_sphere p (R / 2)).exists_forall_le' hϱ.continuous.continuousOn fun x hx ↦ ?_
    have : x - p ≠ 0 := fun h ↦ by rw [sub_eq_zero.1 h] at hx; simp at hx; linarith
    have : L (x - p) ≠ 0 := (map_ne_zero_iff L L.injective).2 this
    simp only [ϱ]; positivity
  have hsC : ∀ x ∈ Metric.ball p R, ContDiffAt ℝ 1 s x := fun x hx ↦ ((hball x hx).1.sub contDiffAt_const).add hϱ.contDiffAt
  refine ⟨{x | s x < σ₀} ∩ Metric.ball p (R / 2), inter_mem (hs.continuousAt.eventually_lt_const (by simpa [s, hϱ0] using hσ₀)) (Metric.ball_mem_nhds _ (by positivity)),
    fun w hw heq hdata x hx ↦ ?_⟩
  by_contra hwx
  have hK : IsCompact (Metric.closedBall p (R / 2) ∩ tsupport w) := (isCompact_closedBall _ _).inter_right (isClosed_tsupport w)
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn ⟨x, Metric.ball_subset_closedBall hx.2, subset_tsupport w hwx⟩
    (fun y hy ↦ (hsC y (hsub hy.1)).continuousAt.continuousWithinAt : ContinuousOn s _)
  have hqR := hsub hq.1
  have hqs : s q < σ₀ := lt_of_le_of_lt (hmin ⟨Metric.ball_subset_closedBall hx.2, subset_tsupport w hwx⟩) hx.1
  obtain ⟨b1, b2, b3, b4, b5⟩ := hball q hqR
  have hφq : 0 ≤ φ q - φ p := by
    by_contra! h
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hq.2
    filter_upwards [b1.continuousAt.eventually_lt_const (sub_neg.1 h), Metric.isOpen_ball.mem_nhds hqR] with y hy hyR
    exact hdata y (hball y hyR).2.2.1 hy
  have hqb : q ∈ Metric.ball p (R / 2) := by
    rcases (Metric.mem_closedBall.1 hq.1).lt_or_eq with h | h
    · exact h
    · have h1 := hϱσ q h
      have h2 : s q = φ q - φ p + ϱ q := rfl
      linarith
  obtain ⟨B, hB⟩ := heq q b3
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hq.2
  refine eventuallyEq_zero_of_norm_contract_le (φ := s) b4 b2 (hw q b3) (hsC q hqR) b5.1 b5.2 hB ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hqb] with y hy hlt
  by_contra hwy
  exact absurd (hmin ⟨Metric.ball_subset_closedBall hy, subset_tsupport w hwy⟩) (not_le.2 hlt)

/-- **Cauchy data on `{φ = 0}`, on the side `{φ > 0}`**: the inequality is asked where `φ ≥ 0` only. -/
theorem eventually_pos_imp {G : V → (V →L[ℝ] ℝ) →L[ℝ] V} {w : V → Z} {φ : V → ℝ} {p : V} {B : ℝ} (hG : OsgoodAt G p)
    (hsymm : ∀ᶠ x in 𝓝 p, ∀ q q' : V →L[ℝ] ℝ, q (G x q') = q' (G x q)) (hw : ContDiffAt ℝ 2 w p) (hφ : ContDiffAt ℝ 1 φ p) (h0 : φ p = 0)
    (htime : fderiv ℝ φ p (G p (fderiv ℝ φ p)) < 0) (hL : ∀ q : V →L[ℝ] ℝ, q (G p (fderiv ℝ φ p)) = 0 → q ≠ 0 → 0 < q (G p q))
    (heq : ∀ᶠ x in 𝓝 p, 0 ≤ φ x → ‖contract (G x) (fderiv ℝ (fderiv ℝ w) x)‖ ≤ B * (‖fderiv ℝ w x‖ + ‖w x‖))
    (hdata : ∀ᶠ x in 𝓝 p, φ x = 0 → w x = 0 ∧ fderiv ℝ w x = 0) : ∀ᶠ x in 𝓝 p, 0 < φ x → w x = 0 := by
  have hds : ContinuousAt (fderiv ℝ φ) p := (hφ.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hsig : ∀ᶠ x in 𝓝 p, fderiv ℝ φ x (G x (fderiv ℝ φ x)) < 0 ∧ ∀ q : V →L[ℝ] ℝ, q (G x (fderiv ℝ φ x)) = 0 → q ≠ 0 → 0 < q (G x q) :=
    (hG.continuousAt.prodMk hds).eventually (eventually_signature htime hL)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hφ.eventually (by simp)).and ((hw.eventually (by simp)).and (heq.and (hdata.eventually_nhds.and hsig))))
  have hU : IsOpen (Metric.ball p R) := Metric.isOpen_ball
  have h2 : ∀ x ∈ Metric.ball p R, φ x = 0 → fderiv ℝ (fderiv ℝ w) x = 0 := fun x hx h ↦ by
    obtain ⟨c1, c2, c3, c4, c5⟩ := hball x hx
    have d0 := c4.self_of_nhds h
    have e : contract (G x) (fderiv ℝ (fderiv ℝ w) x) = 0 := norm_le_zero_iff.1 (by simpa [d0.1, d0.2] using c3 h.ge)
    have hl : ∀ l : Z →L[ℝ] ℝ, fderiv ℝ (fderiv ℝ fun y ↦ l (w y)) x = 0 := fun l ↦
      fderiv_fderiv_eq_zero (G := G) (φ := φ) (l.contDiff.contDiffAt.comp x c2) c1 (by
        filter_upwards [c4, c2.eventually (by simp)] with y h1 h3 h4
        exact (l.hasFDerivAt.comp y (h3.differentiableAt two_ne_zero).hasFDerivAt).fderiv.trans (by rw [(h1 (h4.trans h)).2, ContinuousLinearMap.comp_zero])) c5.1.ne
        (by rw [← apply_contract_fderiv l (G x) c2, e, map_zero])
    have hl2 : ∀ l : Z →L[ℝ] ℝ, ContinuousLinearMap.compL ℝ V Z ℝ l ∘L fderiv ℝ (fderiv ℝ w) x = 0 := fun l ↦ by
      rw [← hl l]
      have h1 : fderiv ℝ (fun y ↦ l (w y)) =ᶠ[𝓝 x] fun y ↦ ContinuousLinearMap.compL ℝ V Z ℝ l (fderiv ℝ w y) := by
        filter_upwards [c2.eventually (by simp)] with y hy
        exact (l.hasFDerivAt.comp y (hy.differentiableAt two_ne_zero).hasFDerivAt).fderiv
      rw [h1.fderiv_eq]
      exact ((ContinuousLinearMap.hasFDerivAt _).comp x ((c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv.symm
    refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_
    refine (finBasis ℝ Z).ext_elem fun i ↦ ?_
    have := DFunLike.congr_fun (DFunLike.congr_fun (hl2 (dualForm (finBasis ℝ Z) i)) a) b
    simpa [dualForm_apply] using this
  obtain ⟨k1, k2, k3⟩ := contDiffOn_two_indicator_pos (φ := φ) (f := w) hU (fun x hx ↦ (hball x hx).1.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hball x hx).2.1.contDiffWithinAt) fun x hx h ↦ ⟨((hball x hx).2.2.2.1.self_of_nhds h).1, ((hball x hx).2.2.2.1.self_of_nhds h).2, h2 x hx h⟩
  have key := eventuallyEq_zero_of_norm_contract_le (B := B) hG hsymm (k1.contDiffAt (Metric.ball_mem_nhds p hR)) hφ htime hL (by
    filter_upwards [Metric.ball_mem_nhds p hR] with x hx
    rw [k2 x hx, k3 x hx]
    by_cases h : 0 < φ x
    · simpa only [indicator_of_mem (show x ∈ {y | 0 < φ y} from h)] using (hball x hx).2.2.1 h.le
    · simp [indicator_of_notMem (show x ∉ {y | 0 < φ y} from h), contract]) (Eventually.of_forall fun x hx ↦ indicator_of_notMem (by rw [h0] at hx; exact hx.not_gt) _)
  filter_upwards [key] with x hx h
  simpa [indicator_of_mem (show x ∈ {y | 0 < φ y} from h)] using hx

/-- **Cauchy data on the hypersurface `{φ = 0}` through `p`**: `w = 0` and `dw = 0` there, and no other condition. Then `w = 0` near `p`, on both sides. -/
theorem eventuallyEq_zero_of_data {G : V → (V →L[ℝ] ℝ) →L[ℝ] V} {w : V → Z} {φ : V → ℝ} {p : V} {B : ℝ} (hG : OsgoodAt G p)
    (hsymm : ∀ᶠ x in 𝓝 p, ∀ q q' : V →L[ℝ] ℝ, q (G x q') = q' (G x q)) (hw : ContDiffAt ℝ 2 w p) (hφ : ContDiffAt ℝ 1 φ p) (h0 : φ p = 0)
    (htime : fderiv ℝ φ p (G p (fderiv ℝ φ p)) < 0) (hL : ∀ q : V →L[ℝ] ℝ, q (G p (fderiv ℝ φ p)) = 0 → q ≠ 0 → 0 < q (G p q))
    (heq : ∀ᶠ x in 𝓝 p, ‖contract (G x) (fderiv ℝ (fderiv ℝ w) x)‖ ≤ B * (‖fderiv ℝ w x‖ + ‖w x‖))
    (hdata : ∀ᶠ x in 𝓝 p, φ x = 0 → w x = 0 ∧ fderiv ℝ w x = 0) : w =ᶠ[𝓝 p] 0 := by
  have h1 := eventually_pos_imp hG hsymm hw hφ h0 htime hL (heq.mono fun _ h _ ↦ h) hdata
  have h2 := eventually_pos_imp (φ := fun x ↦ -φ x) hG hsymm hw hφ.neg (by simp [h0]) (by simpa [fderiv_fun_neg] using htime)
    (fun q hq ↦ hL q (by simpa [fderiv_fun_neg] using hq)) (heq.mono fun _ h _ ↦ h) (hdata.mono fun x h hx ↦ h (neg_eq_zero.1 hx))
  filter_upwards [h1, h2, hdata] with x a1 a2 a3
  rcases lt_trichotomy (φ x) 0 with h | h | h
  exacts [a2 (neg_pos.2 h), (a3 h).1, a1 h]

section Coordinates

variable {n : ℕ}

/-- **In coordinates, for complex functions**, with bounded complex lower order coefficients: `Ω'` does not depend on `u`. -/
theorem exists_nhds_forall_eq_zero_of_coordinates (b : Basis (Fin (n + 1)) ℝ V) {a : V → Fin (n + 1) → Fin (n + 1) → ℝ} {p : V} {Ω : Set V} (hΩo : IsOpen Ω) (hp : p ∈ Ω) {ϖ : ℝ → ℝ} {C : ℝ} (hϖ : IsModulus ϖ) (hO : Osgood ϖ)
    (hmod : ∃ s ∈ 𝓝 p, ∀ y ∈ s, ∀ z ∈ s, ∀ i j, |a y i j - a z i j| ≤ C * ϖ ‖y - z‖) (hsymm : ∀ᶠ x in 𝓝 p, ∀ i j, a x i j = a x j i) (h00 : a p 0 0 < 0)
    (hpos : ∀ ξ : Fin n → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a p i.succ j.succ * (ξ i * ξ j)) {β : V → Fin (n + 1) → ℂ} {γ : V → ℂ} {B : ℝ}
    (hβ : ∀ x ∈ Ω, ∀ i, ‖β x i‖ ≤ B) (hγ : ∀ x ∈ Ω, ‖γ x‖ ≤ B) :
    ∃ Ω' ∈ 𝓝 p, ∀ u : V → ℂ, ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, ∑ i, ∑ j, a x i j • fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i) + ∑ i, β x i * fderiv ℝ u x (b i) + γ x * u x = 0) →
      (∀ x ∈ Ω, b.repr x 0 < b.repr p 0 → u x = 0) → ∀ x ∈ Ω', u x = 0 := by
  have hdτ : fderiv ℝ (fun x ↦ dualForm b 0 x) p = dualForm b 0 := (dualForm b 0).fderiv
  obtain ⟨k1, k2, k3⟩ := signature_of_coordinates b hsymm h00 hpos
  obtain ⟨Ω', h1, h2⟩ := exists_nhds_forall_eq_zero (Z := ℂ) (φ := fun x ↦ dualForm b 0 x) (hΩo.mem_nhds hp) (osgoodAt_tensorOf b hϖ hO hmod) k1 (dualForm b 0).contDiff.contDiffAt
    (by rw [hdτ]; exact k2) (by rw [hdτ]; exact k3)
  refine ⟨Ω', h1, fun u hu heq hdata ↦ h2 u (fun x hx ↦ hu.contDiffAt (hΩo.mem_nhds hx)) (fun x hx ↦ ⟨∑ i, B * ‖b i‖ + B, ?_⟩) hdata⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hγ x hx)
  filter_upwards [hΩo.mem_nhds hx] with x hx
  have hux := hu.contDiffAt (hΩo.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x := ((hux.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have h3 : ∀ i j, fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i) = fderiv ℝ (fderiv ℝ u) x (b i) (b j) := fun i j ↦ by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  have h4 : ∀ i j, dualForm b i (tensorOf b (a x) (dualForm b j)) = a x i j := fun i j ↦ by
    rw [tensorOf_apply]; simp [dualForm_basis]
  have h5 := heq x hx
  simp only [h3] at h5
  rw [contract_eq_sum b]
  simp only [h4]
  rw [add_assoc] at h5
  rw [eq_neg_of_add_eq_zero_left h5, norm_neg]
  have h6 : ‖∑ i, β x i * fderiv ℝ u x (b i)‖ ≤ (∑ i, B * ‖b i‖) * ‖fderiv ℝ u x‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hβ x hx i) (((fderiv ℝ u x).le_opNorm _).trans_eq (mul_comm _ _)) (norm_nonneg _) hB
  have h7 : ‖γ x * u x‖ ≤ B * ‖u x‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hγ x hx) (norm_nonneg _)
  have h8 : 0 ≤ ∑ i, B * ‖b i‖ := by positivity
  nlinarith [norm_add_le (∑ i, β x i * fderiv ℝ u x (b i)) (γ x * u x), norm_nonneg (u x), norm_nonneg (fderiv ℝ u x)]

/-- **An instance with a coefficient which depends on `t + x`**: `-∂_t² u + (1 + ω(|t + x| / 2)) ∂_x² u + β·du + γ u = 0` on `ℝ²`, `ω` the log-Lipschitz modulus, `β` and `γ` complex and bounded.
One neighbourhood of `0` for all the solutions of class `C²` which are `0` for `t < 0`. -/
theorem exists_nhds_forall_eq_zero_logWave {β : (Fin 2 → ℝ) → Fin 2 → ℂ} {γ : (Fin 2 → ℝ) → ℂ} {B : ℝ} (hβ : ∀ x, ∀ i, ‖β x i‖ ≤ B) (hγ : ∀ x, ‖γ x‖ ≤ B) :
    ∃ Ω' ∈ 𝓝 (0 : Fin 2 → ℝ), ∀ u : (Fin 2 → ℝ) → ℂ, ContDiff ℝ 2 u →
      (∀ x, ∑ i, ∑ j, (!![-1, 0; 0, 1 + logModulus |(x 0 + x 1) / 2|] : Matrix (Fin 2) (Fin 2) ℝ) i j •
        fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single j 1)) x (Pi.single i 1) + ∑ i, β x i * fderiv ℝ u x (Pi.single i 1) + γ x * u x = 0) →
      (∀ x, x 0 < 0 → u x = 0) → ∀ x ∈ Ω', u x = 0 := by
  have hc := isConcaveModulus_logModulus
  obtain ⟨Ω', h1, h2⟩ := exists_nhds_forall_eq_zero_of_coordinates (n := 1) (Pi.basisFun ℝ (Fin 2)) (p := 0) (a := fun x ↦ !![-1, 0; 0, 1 + logModulus |(x 0 + x 1) / 2|]) isOpen_univ (mem_univ _)
    hc.isModulus osgood_logModulus (C := 1) ⟨univ, univ_mem, fun y _ z _ i j ↦ by
      have h0 : 0 ≤ logModulus ‖y - z‖ := hc.isModulus.nonneg (norm_nonneg _)
      have h1 : abs (logModulus (abs ((y 0 + y 1) / 2)) - logModulus (abs ((z 0 + z 1) / 2))) ≤ logModulus ‖y - z‖ := by
        refine (hc.abs_sub_le _ _).trans (hc.monotoneOn (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 (norm_nonneg _)) ?_)
        have a0 := abs_le.1 (norm_le_pi_norm (y - z) 0)
        have a1 := abs_le.1 (norm_le_pi_norm (y - z) 1)
        simp only [Pi.sub_apply] at a0 a1
        exact abs_le.2 ⟨by linarith [a0.1, a1.1], by linarith [a0.2, a1.2]⟩
      fin_cases i <;> fin_cases j <;> simpa using by first | exact h0 | exact h1⟩
    (Eventually.of_forall fun x i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp) (fun ξ hξ ↦ by
      have : ξ 0 ≠ 0 := fun h ↦ hξ (funext fun i ↦ by fin_cases i; exact h)
      simp [hc.zero]; positivity) (fun x _ i ↦ hβ x i) (fun x _ ↦ hγ x)
  refine ⟨Ω', h1, fun u hu heq hdata ↦ h2 u hu.contDiffOn (fun x _ ↦ by simpa only [Pi.basisFun_apply] using heq x) fun x _ hx ↦ hdata x (by simpa using hx)⟩

end Coordinates

end Lorentz.OsgoodClassical
