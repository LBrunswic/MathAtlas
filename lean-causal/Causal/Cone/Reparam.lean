import Causal.Cone.Limit
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Causal curves near a regular point: a common Lipschitz constant

Target `T-cone-local-closedness`. No label of ETT is certified. Source for the setting: Bernard–Suhr, arXiv 1512.08410,
§ 2 (they parametrise by arc length for a Riemannian metric; there is no metric here).

* `ClosedConeField.exists_norm_le_form`: at a point where the cone is regular, a linear form `p` read in a chart satisfies
  `δ ‖w‖ ≤ p w` on the cones at all near points, for some `δ > 0`. Empty cones are allowed.
* `IsLipCurve.norm_sub_le_form`: along a causal curve of such a region, `δ ‖Δ‖ ≤ p Δ`.
* `IsLipCurve.comp_param`: a causal curve in the parameter `ψ(t)`, `ψ` Lipschitz with a Lipschitz non-decreasing
  inverse, is causal.
* `IsLipCurve.exists_reparam`: in such a region, a causal curve over `[0, 1]` has the same ends as one whose reading in
  the chart is `Λ / δ`-Lipschitz, `Λ ≥ p Δ + 1`. The parameter is `p (γ t) + t`, rescaled: it increases strictly even
  where `γ` rests.

## SCOPE (disclosed)

* The new curve is not parametrised by `p`; only its Lipschitz constant matters.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter MeasureTheory
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- **A form positive on a regular cone bounds the norm on the cones at the near points.** -/
theorem ClosedConeField.exists_norm_le_form [FiniteDimensional ℝ E] (C : ClosedConeField E M) {y : M} {q₀ : E}
    (hq₀ : q₀ ∈ (chartAt E y).target) {p : E →L[ℝ] ℝ} (hp : ∀ w ∈ C.inChart y q₀, 0 < p w) :
    ∃ δ > 0, ∀ᶠ q in 𝓝 q₀, ∀ w, chartVec y (q, w) ∈ C.withZero → δ * ‖w‖ ≤ p w := by
  have hopen : IsOpen ((chartAt E y).target ×ˢ (univ : Set E)) := (chartAt E y).open_target.prod isOpen_univ
  have key : ∃ δ > 0, ∀ᶠ q in 𝓝 q₀, ∀ w ∈ Metric.sphere (0 : E) 1, chartVec y (q, w) ∈ C.withZero → δ ≤ p w := by
    refine (isCompact_sphere (0 : E) 1).induction_on
      (p := fun s ↦ ∃ δ > 0, ∀ᶠ q in 𝓝 q₀, ∀ w ∈ s, chartVec y (q, w) ∈ C.withZero → δ ≤ p w)
      ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨δ, hδ, h⟩
      exact ⟨δ, hδ, h.mono fun q h w hw ↦ h w (hst hw)⟩
    · rintro s t ⟨δ₁, hδ₁, h₁⟩ ⟨δ₂, hδ₂, h₂⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (h₁.and h₂).mono fun q h w hw hC ↦ ?_⟩
      rcases hw with hw | hw
      exacts [(min_le_left _ _).trans (h.1 w hw hC), (min_le_right _ _).trans (h.2 w hw hC)]
    · intro w₀ hw₀
      have hw0 : w₀ ≠ 0 := fun h ↦ by simp [h] at hw₀
      by_cases hpw : 0 < p w₀
      · exact ⟨{w | p w₀ / 2 < p w}, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const p.continuous).mem_nhds (half_lt_self hpw)), p w₀ / 2, half_pos hpw,
          Eventually.of_forall fun q w hw _ ↦ le_of_lt hw⟩
      · have hC : chartVec y (q₀, w₀) ∉ C.withZero := by
          rw [C.mem_withZero_iff_inChart hq₀]
          rintro (h | h)
          exacts [hpw (hp w₀ h), hw0 h]
        have hev : ∀ᶠ z : E × E in 𝓝 (q₀, w₀), chartVec y z ∉ C.withZero :=
          ((continuousOn_chartVec y).continuousAt (hopen.mem_nhds ⟨hq₀, trivial⟩ :
            (chartAt E y).target ×ˢ (univ : Set E) ∈ 𝓝 (q₀, w₀))).preimage_mem_nhds
              (C.isClosed.isOpen_compl.mem_nhds hC)
        obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (nhds_prod_eq (x := q₀) (y := w₀) ▸ hev)
        exact ⟨{w | Q w}, mem_nhdsWithin_of_mem_nhds hQ, 1, one_pos,
          hP.mono fun q hq w hw h ↦ absurd h (hPQ hq hw)⟩
  obtain ⟨δ, hδ, h⟩ := key
  refine ⟨δ, hδ, (h.and ((chartAt E y).open_target.mem_nhds hq₀)).mono fun q ⟨h, hq⟩ w hw ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hnorm : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 := h (‖w‖⁻¹ • w) (by simp [norm_smul, hnorm.ne']) (by
    rw [C.mem_withZero_iff_inChart hq] at hw ⊢
    exact (C.inChart_isCone y q).union_zero.smul (inv_pos.2 hnorm) hw)
  rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hnorm] at h1
  exact h1

/-- Along a curve of a region where `δ ‖w‖ ≤ p w` on the velocities, `δ ‖Δ‖ ≤ p Δ`. -/
theorem IsLipCurve.norm_sub_le_form {S : Set (TangentBundle 𝓘(ℝ, E) M)} {U : Set M} {γ : ℝ → M} {a b δ : ℝ}
    (h : IsLipCurve S U γ a b) (hδ : 0 ≤ δ) {y : M} {p : E →L[ℝ] ℝ}
    (hsrc : ∀ t ∈ Icc a b, γ t ∈ (chartAt E y).source)
    (hp : ∀ t ∈ Icc a b, ∀ w, chartVec y (chartAt E y (γ t), w) ∈ S → δ * ‖w‖ ≤ p w)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    δ * ‖chartAt E y (γ t) - chartAt E y (γ s)‖ ≤ p (chartAt E y (γ t) - chartAt E y (γ s)) := by
  obtain ⟨g, hg1, hg2⟩ := exists_dual_vector'' ℝ (chartAt E y (γ t) - chartAt E y (γ s))
  have hmono := h.monotoneOn_form (p := p - δ • g) hsrc fun σ hσ w hw ↦ by
    have h1 : g w ≤ ‖w‖ := (le_abs_self _).trans ((g.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hg1))
    have h2 := hp σ hσ w hw
    have h3 := mul_le_mul_of_nonneg_left h1 hδ
    have : (p - δ • g) w = p w - δ * g w := by simp
    rw [this]; linarith
  have h4 := hmono hs ht hst
  have h5 : 0 ≤ (p - δ • g) (chartAt E y (γ t) - chartAt E y (γ s)) := by
    rw [map_sub]; exact sub_nonneg.2 h4
  have h6 : (p - δ • g) (chartAt E y (γ t) - chartAt E y (γ s)) =
      p (chartAt E y (γ t) - chartAt E y (γ s)) - δ * g (chartAt E y (γ t) - chartAt E y (γ s)) := by simp
  rw [h6, hg2] at h5
  simpa using h5

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The velocity after a change of parameter. -/
theorem vel_comp_param {γ : ℝ → M} {φ : ℝ → ℝ} {k t : ℝ} (hφ : HasDerivAt φ k t)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (φ t)) :
    vel E (γ ∘ φ) t = ⟨γ (φ t), k • (vel E γ (φ t)).2⟩ := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ φ) t (1 : ℝ) = _
  rw [mfderiv_comp t hγ hφ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (φ t) (fderiv ℝ φ t 1) = _
  have : (fderiv ℝ φ t 1 : ℝ) = k • (1 : ℝ) := by
    rw [smul_eq_mul, mul_one]; exact hφ.deriv
  rw [this]
  exact map_smul (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (φ t) : ℝ →L[ℝ] E) k (1 : ℝ)

/-- A Lipschitz image of a null set of `ℝ` is null. -/
theorem volume_image_eq_zero {ψ : ℝ → ℝ} {K : ℝ≥0} {Z : Set ℝ} (hψ : LipschitzOnWith K ψ Z) (hZ : volume Z = 0) :
    volume (ψ '' Z) = 0 := by
  have := hψ.hausdorffMeasure_image_le zero_le_one
  rw [hausdorffMeasure_real, hZ, mul_zero] at this
  exact nonpos_iff_eq_zero.1 this

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- **Change of parameter**: `φ` Lipschitz, non-decreasing, with a Lipschitz left inverse `ψ` on `[0, 1]`. -/
theorem IsLipCurve.comp_param {S : Set (TangentBundle 𝓘(ℝ, E) M)} {U : Set M} {γ : ℝ → M} {φ ψ : ℝ → ℝ} {K L : ℝ≥0}
    (hS : ∀ p ∈ S, ∀ k : ℝ, 0 ≤ k → (⟨p.1, k • p.2⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ S)
    (h : IsLipCurve S U γ 0 1) (hφ : LipschitzWith L φ) (hψ : LipschitzOnWith K ψ (Icc 0 1))
    (hm : MapsTo φ (Icc 0 1) (Icc 0 1)) (hm' : MapsTo φ (Ioo 0 1) (Ioo 0 1)) (hmono : MonotoneOn φ (Icc 0 1))
    (hinv : ∀ s ∈ Icc (0 : ℝ) 1, ψ (φ s) = s) : IsLipCurve S U (γ ∘ φ) 0 1 where
  le := zero_le_one
  mem t ht := h.mem _ (hm ht)
  lip t ht := (h.lip _ (hm ht)).comp_param hφ hm
  vel_mem := by
    set Z : Set ℝ := {t | ¬(t ∈ Ioo (0 : ℝ) 1 → MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ∧ vel E γ t ∈ S)} with hZ
    have hZ0 : volume Z = 0 := ae_iff.1 h.vel_mem
    have hZI : Z ⊆ Icc 0 1 := fun t ht ↦ by
      by_contra hc
      exact ht fun h' ↦ absurd (Ioo_subset_Icc_self h') hc
    have hae : ∀ᵐ s : ℝ, s ∉ ψ '' Z := by
      exact measure_eq_zero_iff_ae_notMem.1 (volume_image_eq_zero (hψ.mono hZI) hZ0)
    filter_upwards [hae, hφ.ae_differentiableAt_real] with s hs hd hs'
    have h1 : φ s ∉ Z := fun hc ↦ hs ⟨φ s, hc, hinv s (Ioo_subset_Icc_self hs')⟩
    obtain ⟨h2, h3⟩ := not_not.1 h1 (hm' hs')
    refine ⟨h2.comp s hd.mdifferentiableAt, ?_⟩
    rw [vel_comp_param hd.hasDerivAt h2]
    have hnh : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs'.1 hs'.2
    refine hS _ h3 _ ?_
    rw [← derivWithin_of_mem_nhds hnh]
    exact hmono.derivWithin_nonneg

/-- The velocities allowed to a causal curve are stable by non-negative multiples. -/
theorem ClosedConeField.smul_mem_withZero (C : ClosedConeField E M) :
    ∀ p ∈ C.withZero, ∀ k : ℝ, 0 ≤ k → (⟨p.1, k • p.2⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ C.withZero := by
  rintro p hp k hk
  rcases hk.eq_or_lt with rfl | hk
  · exact Or.inr (zero_smul ℝ p.2)
  · rcases hp with hp | hp
    · exact Or.inl ((C.isCone p.1).smul hk hp)
    · refine Or.inr ?_
      change k • p.2 = 0
      rw [show p.2 = 0 from hp, smul_zero]

/-- **A common Lipschitz constant.** In a region where `δ ‖w‖ ≤ p w` on the causal vectors, a causal curve over `[0, 1]`
has the ends of a causal curve over `[0, 1]`, in the same set, which is `Λ / δ`-Lipschitz in the chart. -/
theorem IsLipCurve.exists_reparam {C : ClosedConeField E M} {U : Set M} {γ : ℝ → M} {δ Λ : ℝ}
    (h : IsLipCurve C.withZero U γ 0 1) (hδ : 0 < δ) {y : M} {p : E →L[ℝ] ℝ}
    (hsrc : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (chartAt E y).source)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, chartVec y (chartAt E y (γ t), w) ∈ C.withZero → δ * ‖w‖ ≤ p w)
    (hΛ : p (chartAt E y (γ 1) - chartAt E y (γ 0)) + 1 ≤ Λ) :
    ∃ γ' : ℝ → M, IsLipCurve C.withZero U γ' 0 1 ∧ γ' 0 = γ 0 ∧ γ' 1 = γ 1 ∧
      LipschitzOnWith (Real.toNNReal (Λ / δ)) (fun t ↦ chartAt E y (γ' t)) (Icc 0 1) := by
  set c : ℝ → E := fun t ↦ chartAt E y (γ t) with hc
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hest : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → δ * ‖c t - c s‖ ≤ p (c t) - p (c s) :=
    fun s hs t ht hst ↦ by rw [← map_sub]; exact h.norm_sub_le_form hδ.le hsrc hp hs ht hst
  set L : ℝ := p (c 1) - p (c 0) + 1 with hL
  have hL1 : 1 ≤ L := by
    have := (mul_nonneg hδ.le (norm_nonneg _)).trans (hest 0 h0 1 h1 zero_le_one)
    linarith
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hLΛ : L ≤ Λ := by rw [hL, ← map_sub]; exact hΛ
  -- the new parameter
  set ψ : ℝ → ℝ := fun t ↦ (p (c t) - p (c 0) + t) / L with hψ
  have hψ0 : ψ 0 = 0 := by simp [hψ]
  have hψ1 : ψ 1 = 1 := by simp only [hψ]; rw [← hL, div_self hL0.ne']
  have hψd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      t - s ≤ L * (ψ t - ψ s) ∧ δ * ‖c t - c s‖ ≤ L * (ψ t - ψ s) := by
    intro s hs t ht hst
    have h2 := hest s hs t ht hst
    have h3 : L * (ψ t - ψ s) = p (c t) - p (c s) + (t - s) := by simp only [hψ]; field_simp; ring
    have h4 := mul_nonneg hδ.le (norm_nonneg (c t - c s))
    rw [h3]
    constructor <;> linarith
  obtain ⟨Kc, hKc⟩ := (show LocallyLipschitzOn (Icc (0 : ℝ) 1) (fun t ↦ p (c t)) from fun t ht ↦
    (h.lip t ht).comp_vec (f := fun x ↦ p (chartAt E y x)) ((contMDiffAt_iff_contDiffAt.2
      p.contDiff.contDiffAt).comp _ (contMDiffAt_chart (hsrc t ht)))).exists_lipschitzOnWith_of_compact isCompact_Icc
  have hψL : LipschitzOnWith (Kc + 1) ψ (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    have h2 := hKc.dist_le_mul s hs t ht
    rw [Real.dist_eq] at h2 ⊢
    have h3 : ψ s - ψ t = (p (c s) - p (c t) + (s - t)) / L := by simp only [hψ]; ring
    rw [h3, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have h4 := abs_add_le (p (c s) - p (c t)) (s - t)
    have h5 : 0 ≤ ((Kc + 1 : ℝ≥0) : ℝ) * dist s t := by positivity
    have h6 := mul_le_mul_of_nonneg_left hL1 h5
    rw [← Real.dist_eq s t] at h4
    push_cast at h6 ⊢
    linarith
  -- its inverse
  have hex : ∀ s : ℝ, ∃ t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 ∧ ψ t = s := fun s ↦ by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨t, ht, h2⟩ := intermediate_value_Icc zero_le_one hψL.continuousOn (by rwa [hψ0, hψ1])
      exact ⟨t, fun _ ↦ ⟨ht, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hs⟩
  choose φ₀ hφ₀ using hex
  have hφord : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → φ₀ s ≤ φ₀ t := by
    intro s hs t ht hst
    by_contra hlt
    rw [not_le] at hlt
    have h2 := (hψd _ (hφ₀ t ht).1 _ (hφ₀ s hs).1 hlt.le).1
    rw [(hφ₀ t ht).2, (hφ₀ s hs).2] at h2
    nlinarith
  have hφbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      φ₀ t - φ₀ s ≤ L * (t - s) ∧ δ * ‖c (φ₀ t) - c (φ₀ s)‖ ≤ L * (t - s) := by
    intro s hs t ht hst
    have h2 := hψd _ (hφ₀ s hs).1 _ (hφ₀ t ht).1 (hφord s hs t ht hst)
    rwa [(hφ₀ t ht).2, (hφ₀ s hs).2] at h2
  have hφL : LipschitzOnWith (Real.toNNReal L) φ₀ (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [Real.coe_toNNReal _ hL0.le, Real.dist_eq, Real.dist_eq]
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 (hφord s hs t ht hst)),
        abs_of_nonneg (sub_nonneg.2 hst)]
      exact (hφbd s hs t ht hst).1
    · rw [abs_of_nonneg (sub_nonneg.2 (hφord t ht s hs hst)), abs_of_nonneg (sub_nonneg.2 hst)]
      exact (hφbd t ht s hs hst).1
  obtain ⟨φ, hφ1, hφ2⟩ := hφL.extend_real
  have hφ00 : φ 0 = 0 := by
    rw [← hφ2 h0]
    have h2 := (hψd 0 h0 _ (hφ₀ 0 h0).1 (hφ₀ 0 h0).1.1).1
    rw [(hφ₀ 0 h0).2, hψ0] at h2
    exact le_antisymm (by linarith) (hφ₀ 0 h0).1.1
  have hφ11 : φ 1 = 1 := by
    rw [← hφ2 h1]
    have h2 := (hψd _ (hφ₀ 1 h1).1 1 h1 (hφ₀ 1 h1).1.2).1
    rw [(hφ₀ 1 h1).2, hψ1] at h2
    exact le_antisymm (hφ₀ 1 h1).1.2 (by linarith)
  have hinv : ∀ s ∈ Icc (0 : ℝ) 1, ψ (φ s) = s := fun s hs ↦ by rw [← hφ2 hs]; exact (hφ₀ s hs).2
  have hm : MapsTo φ (Icc 0 1) (Icc 0 1) := fun s hs ↦ by rw [← hφ2 hs]; exact (hφ₀ s hs).1
  refine ⟨γ ∘ φ, h.comp_param C.smul_mem_withZero hφ1 hψL hm (fun s hs ↦ ?_) (fun s hs t ht hst ↦ ?_) hinv,
    by simp [hφ00], by simp [hφ11], ?_⟩
  · have hs' := Ioo_subset_Icc_self hs
    refine ⟨(hm hs').1.lt_of_ne fun h2 ↦ ?_, (hm hs').2.lt_of_ne fun h2 ↦ ?_⟩
    · have := hinv s hs'
      rw [← h2, hψ0] at this
      exact hs.1.ne this
    · have := hinv s hs'
      rw [h2, hψ1] at this
      exact hs.2.ne' this
  · rw [← hφ2 hs, ← hφ2 ht]; exact hφord s hs t ht hst
  · have hΛ0 : 0 ≤ Λ / δ := div_nonneg (hL0.le.trans hLΛ) hδ.le
    have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → ‖c (φ t) - c (φ s)‖ ≤ Λ / δ * (t - s) := by
      intro s hs t ht hst
      rw [← hφ2 hs, ← hφ2 ht, div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
      exact (hφbd s hs t ht hst).2.trans (mul_le_mul_of_nonneg_right hLΛ (sub_nonneg.2 hst))
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [Real.coe_toNNReal _ hΛ0, dist_eq_norm, Real.dist_eq]
    rcases le_total s t with hst | hst
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      exact key s hs t ht hst
    · rw [abs_of_nonneg (sub_nonneg.2 hst)]
      exact key t ht s hs hst

end Causal
