import GX.Singular.LeafCodim

/-!
# A cone along a sheet of codimension at least three is regular, whatever the lift of its directions

For `lectures/particles/04-particle.tex`, `thm:two`. 0 `sorry`, standard axioms only. No row of a paper is claimed.

`GX.mem_support_of_cone_charts` has the charts `(r τ, z) ↦ r δ(τ) + z` where `δ` has its values in one complement `F` of the
sheet `{0} × Z`. Here `δ` has its values in the whole space `F × Z`. This is the definition of the text: for a light-like sheet of
codimension two no complement is preserved by the holonomy, so a photon is a cone only in this sense.
-/

noncomputable section

open Set Filter Topology

namespace GX

section Local

variable {G X M : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X]
  [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] [FaithfulSMul G X] [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [LocPathConnectedSpace M] [SecondCountableTopology M]

/-- **A cone along a sheet, seen direction by direction, `δ` with values in the whole space.** Near each direction `σ` there are a
map `δ` from the unit sphere of `E` to `F × Z`, continuous at `σ`, and a neighbourhood `U` of `σ`, such that near `x`, in the
directions of `U`, the map `(r τ, z) ↦ r δ(τ) + (0, z)`, `r > 0`, is a chart followed by an element of `G`. Here `dim E ≥ 3` and
`dim F ≥ 3`. Then `x` is regular. `GX.mem_support_of_cone_charts` is the case where the second component of `δ` is `0`; the proof is the same. -/
theorem mem_support_of_cone_charts_oblique {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hE : 2 < Module.rank ℝ E) {𝓜 : Set (OpenPartialHomeomorph M X)}
    (h𝓜 : IsMaximalAEAtlas G 𝓜) (hF : 2 < Module.rank ℝ F) {x : M} (h : OpenPartialHomeomorph M (E × Z))
    (hx : x ∈ h.source) (hx0 : (h x).1 = 0) (κ : OpenPartialHomeomorph X (F × Z))
    (hκ : ((0 : F), (h x).2) ∈ κ.target)
    (hcone : ∀ σ : Metric.sphere (0 : E) 1, ∃ U ∈ 𝓝 σ, ∃ δ : Metric.sphere (0 : E) 1 → F × Z, ContinuousAt δ σ ∧
      ∀ᶠ y in 𝓝 x, ∀ (r : ℝ) (τ : Metric.sphere (0 : E) 1), 0 < r → τ ∈ U → (h y).1 = r • (τ : E) →
        ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, κ.symm (directionCone δ (h y').1 + (0, (h y').2)) = g • e y') :
    x ∈ support 𝓜 := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI := simplyConnectedSpace_sphere hE
  haveI := locPathConnectedSpace_sphere (F := E)
  have hE1 : 1 < Module.rank ℝ E := lt_trans (by norm_num) hE
  -- small connected neighbourhoods of the directions, on which `δ` is bounded
  choose U₀ hU₀ δ hδ hc using hcone
  have hU₁ : ∀ σ, ∃ U ⊆ U₀ σ ∩ {τ | ‖δ σ τ‖ < ‖δ σ σ‖ + 1}, IsOpen U ∧ σ ∈ U ∧ IsConnected U := fun σ =>
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance σ _
      (inter_mem (hU₀ σ) ((hδ σ).norm.eventually (gt_mem_nhds (lt_add_one _))))
  choose U hUs hUo hσU hUc using hU₁
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun σ _ => mem_iUnion.2 ⟨σ, hσU σ⟩
  have hcov : ∀ τ, ∃ σ ∈ t, τ ∈ U σ := fun τ => by simpa using ht (mem_univ τ)
  set z₀ := (h x).2
  have hhx : h x = (0, z₀) := Prod.ext hx0 rfl
  set C := ∑ σ ∈ t, (‖δ σ σ‖ + 1)
  have hC : ∀ σ ∈ t, ∀ τ ∈ U σ, ‖δ σ τ‖ ≤ C := fun σ hσ τ hτ =>
    (le_of_lt (hUs σ hτ).2).trans (Finset.single_le_sum (f := fun σ => ‖δ σ σ‖ + 1)
      (fun _ _ => by positivity) hσ)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  clear_value C
  have hC1 : 0 < 1 + C := by linarith
  -- a ball around `(0, z₀)`
  have hN : ∀ᶠ y in 𝓝 x, ∀ σ ∈ t, ∀ (r : ℝ) (τ : Metric.sphere (0 : E) 1), 0 < r → τ ∈ U₀ σ →
      (h y).1 = r • (τ : E) → ∃ e ∈ 𝓜, y ∈ e.source ∧
        ∃ g : G, ∀ᶠ y' in 𝓝 y, κ.symm (directionCone (δ σ) (h y').1 + (0, (h y').2)) = g • e y' :=
    (Filter.eventually_all_finset t).2 fun σ _ => hc σ
  obtain ⟨r₁, hr₁, hr₁N⟩ := Metric.mem_nhds_iff.1 (κ.open_target.mem_nhds hκ)
  obtain ⟨r₂, hr₂, hr₂N⟩ := Metric.mem_nhds_iff.1 (inter_mem (h.open_target.mem_nhds (h.map_source hx))
    ((h.continuousAt_symm (h.map_source hx)) (by rw [h.left_inv hx]; exact hN)))
  set ρ := min r₂ (r₁ / (1 + C))
  have hρ : 0 < ρ := lt_min hr₂ (div_pos hr₁ hC1)
  have hρ1 : ρ ≤ r₁ := (min_le_right _ _).trans (div_le_self hr₁.le (by linarith))
  set B := Metric.ball (h x) ρ
  have hBmem : ∀ w z, ((w, z) : E × Z) ∈ B ↔ ‖w‖ < ρ ∧ z ∈ Metric.ball z₀ ρ := fun w z => by
    simp only [B]; rw [hhx, ← ball_prod_same, mem_prod, mem_ball_zero_iff]
  have hBN := (show B ⊆ Metric.ball (h x) r₂ from Metric.ball_subset_ball (min_le_left _ _)).trans hr₂N
  have hBt : B ⊆ h.target := fun q hq => (hBN hq).1
  have hκ0 : ∀ z ∈ Metric.ball z₀ ρ, ((0 : F), z) ∈ κ.target := fun z hz => hr₁N (by
    rw [← ball_prod_same, mem_prod]
    exact ⟨Metric.mem_ball_self hr₁, Metric.ball_subset_ball hρ1 hz⟩)
  set O := h.symm '' B
  have hO : IsOpen O := h.symm.isOpen_image_of_subset_source Metric.isOpen_ball hBt
  have hxO : x ∈ O := ⟨h x, Metric.mem_ball_self hρ, h.left_inv hx⟩
  have hOs : ∀ y ∈ O, y ∈ h.source ∧ h y ∈ B := by
    rintro _ ⟨q, hq, rfl⟩; exact ⟨h.map_target (hBt hq), by rwa [h.right_inv (hBt hq)]⟩
  set P : Set M := {y | (h y).1 = 0}
  set O' := h.symm '' (B \ {q | q.1 = 0})
  have hO'o : IsOpen O' := h.symm.isOpen_image_of_subset_source
    (Metric.isOpen_ball.sdiff (isClosed_eq continuous_fst continuous_const)) (sdiff_subset.trans hBt)
  have hO'eq : ∀ y, y ∈ O' ↔ y ∈ O ∧ y ∉ P := fun y => by
    constructor
    · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, by show ¬ (h (h.symm q)).1 = 0; rw [h.right_inv (hBt hq)]; exact hq0⟩
    · rintro ⟨⟨q, hq, rfl⟩, h0⟩
      refine ⟨q, ⟨hq, fun h' => h0 ?_⟩, rfl⟩
      show (h (h.symm q)).1 = 0
      rw [h.right_inv (hBt hq)]; exact h'
  -- the direction of a point outside the leaf
  have hdir : ∀ w : E, w ≠ 0 → ∃ τ : Metric.sphere (0 : E) 1, w = ‖w‖ • (τ : E) := fun w hw => by
    have h4 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    exact ⟨⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4]⟩,
      by rw [smul_smul, mul_inv_cancel₀ h4, one_smul]⟩
  have hloc : ∀ y ∈ O, ∀ σ ∈ t, ∀ (r : ℝ) (τ : Metric.sphere (0 : E) 1), 0 < r → τ ∈ U σ →
      (h y).1 = r • (τ : E) → ∃ e ∈ 𝓜, y ∈ e.source ∧
        ∃ g : G, ∀ᶠ y' in 𝓝 y, κ.symm (directionCone (δ σ) (h y').1 + (0, (h y').2)) = g • e y' := by
    rintro _ ⟨q, hq, rfl⟩ σ hσ r τ hr hτ hy
    exact (hBN hq).2 σ hσ r τ hr (hUs σ hτ).1 hy
  have hO's : O' ⊆ support 𝓜 := fun y hy => by
    obtain ⟨hyO, hy0⟩ := (hO'eq y).1 hy
    obtain ⟨τ, hτ⟩ := hdir _ hy0
    obtain ⟨σ, hσ, hτσ⟩ := hcov τ
    obtain ⟨e, he, hye, -⟩ := hloc y hyO σ hσ _ τ (norm_pos_iff.2 hy0) hτσ hτ
    exact mem_support.2 ⟨e, he, hye⟩
  -- one developing map outside the leaf
  have hsc : IsSimplyConnected (O' ∩ support 𝓜) := by
    rw [inter_eq_left.2 hO's]
    have h0 : IsSimplyConnected (B \ {q : E × Z | q.1 = 0}) := by
      simp only [B]; rw [hhx]; exact isSimplyConnected_ball_diff_leaf hE z₀ hρ
    haveI := h0.simplyConnectedSpace
    exact (h.symm.homeomorphOfImageSubsetSource (sdiff_subset.trans hBt)
      rfl).symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨D, -, hD⟩ := exists_dev_of_isSimplyConnected h𝓜 hO'o hsc
  rw [inter_eq_left.2 hO's] at hD
  -- in the directions of `U σ` it is the cone, followed by one element of `G`
  have hg : ∀ σ ∈ t, ∃ g : G, ∀ (r : ℝ) (τ : Metric.sphere (0 : E) 1) (z : Z), 0 < r → r < ρ → τ ∈ U σ →
      z ∈ Metric.ball z₀ ρ → D (h.symm (r • (τ : E), z)) = g • κ.symm (r • δ σ τ + (0, z)) := by
    intro σ hσ
    set S := (fun p : ℝ × Metric.sphere (0 : E) 1 × Z => h.symm (p.1 • (p.2.1 : E), p.2.2)) ''
      (Ioo 0 ρ ×ˢ U σ ×ˢ Metric.ball z₀ ρ)
    have hmem : ∀ p ∈ Ioo 0 ρ ×ˢ U σ ×ˢ Metric.ball z₀ ρ, (p.1 • (p.2.1 : E), p.2.2) ∈ B := fun p hp => by
      rw [hBmem, norm_smul, Real.norm_of_nonneg hp.1.1.le]
      refine ⟨?_, hp.2.2⟩
      rw [show ‖(p.2.1 : E)‖ = 1 by simp, mul_one]; exact hp.1.2
    have hS : IsPreconnected S := by
      refine (isPreconnected_Ioo.prod ((hUc σ).isPreconnected.prod
        (Metric.isConnected_ball hρ).isPreconnected)).image _ ?_
      exact h.continuousOn_symm.comp (by fun_prop) fun p hp => hBt (hmem p hp)
    have hS' : ∀ y ∈ S, ∃ (r : ℝ) (τ : Metric.sphere (0 : E) 1), 0 < r ∧ τ ∈ U σ ∧ (h y).1 = r • (τ : E) ∧
        y ∈ O' := by
      rintro _ ⟨p, hp, rfl⟩
      have h1 : h (h.symm (p.1 • (p.2.1 : E), p.2.2)) = (p.1 • (p.2.1 : E), p.2.2) := h.right_inv (hBt (hmem p hp))
      refine ⟨p.1, p.2.1, hp.1.1, hp.2.1, by rw [h1], (hO'eq _).2 ⟨⟨_, hmem p hp, rfl⟩, fun h0 => ?_⟩⟩
      have h2 : (h (h.symm (p.1 • (p.2.1 : E), p.2.2))).1 = 0 := h0
      rw [h1] at h2
      have h3 : (p.2.1 : E) = 0 := (smul_eq_zero.1 h2).resolve_left hp.1.1.ne'
      have h4 : ‖(p.2.1 : E)‖ = 1 := by simp
      rw [h3, norm_zero] at h4; exact zero_ne_one h4
    -- `D` is a local homeomorphism near `S`, and the cone is a translate of it
    obtain ⟨g, hg⟩ := exists_smul_eq_on_of_isLocalHomeomorphOn (G := G) (f := D)
      (F := fun y => κ.symm (directionCone (δ σ) (h y).1 + (0, (h y).2))) hO'o
      (IsLocalHomeomorphOn.mk _ _ fun y hy => by
        obtain ⟨e, he, hye, g, hg⟩ := hD y hy
        obtain ⟨N, hN, hNo, hyN⟩ := eventually_nhds_iff.1 hg
        exact ⟨(e.restrOpen N hNo).transHomeomorph (Homeomorph.smul g), ⟨hye, hyN⟩, fun z hz => hN z hz.2⟩)
      hS (fun y hy => (hS' y hy).choose_spec.choose_spec.2.2.2) fun y hy => by
        obtain ⟨r, τ, hr, hτ, h1, hyO'⟩ := hS' y hy
        obtain ⟨e, he, hye, g, hg⟩ := hloc y ((hO'eq y).1 hyO').1 σ hσ r τ hr hτ h1
        obtain ⟨e', he', hye', g', hg'⟩ := hD y hyO'
        obtain ⟨g'', hg''⟩ := h𝓜.1.1.eventually_smul_eq he' he hye' hye
        refine ⟨g * g'' * g'⁻¹, ?_⟩
        filter_upwards [hg, hg', hg''] with z h2 h3 h4
        rw [h2, h3, h4, mul_smul, mul_smul, inv_smul_smul]
    refine ⟨g⁻¹, fun r τ z hr hr' hτ hz => ?_⟩
    have h1 := hg _ ⟨(r, τ, z), ⟨⟨hr, hr'⟩, hτ, hz⟩, rfl⟩
    simp only at h1
    rw [h.right_inv (hBt (hmem (r, τ, z) ⟨⟨hr, hr'⟩, hτ, hz⟩)), directionCone_smul _ hr] at h1
    rw [h1, inv_smul_smul]
  choose! g hg using hg
  -- the limits at the points of the leaf do not depend on the direction
  have hlim : ∀ σ ∈ t, ∀ τ ∈ U σ, ∀ z ∈ Metric.ball z₀ ρ,
      Tendsto (fun r : ℝ => D (h.symm (r • (τ : E), z))) (𝓝[>] 0) (𝓝 (g σ • κ.symm (0, z))) := by
    intro σ hσ τ hτ z hz
    have h1 : Tendsto (fun r : ℝ => r • δ σ τ + ((0, z) : F × Z)) (𝓝[>] 0) (𝓝 (0, z)) := by
      have h2 := (show Continuous fun r : ℝ => r • δ σ τ + ((0, z) : F × Z) by fun_prop).tendsto 0
      rw [zero_smul, zero_add] at h2; exact h2.mono_left nhdsWithin_le_nhds
    refine Tendsto.congr' ?_ (((continuous_const_smul (g σ)).continuousAt.comp
      (κ.continuousAt_symm (hκ0 z hz))).tendsto.comp h1)
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    exact (hg σ hσ r τ z hr.1 hr.2 hτ hz).symm
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ ∈ t := by
    obtain ⟨τ⟩ := (inferInstance : Nonempty (Metric.sphere (0 : E) 1))
    obtain ⟨σ, hσ, -⟩ := hcov τ; exact ⟨σ, hσ⟩
  have hindep : ∀ σ ∈ t, ∀ z ∈ Metric.ball z₀ ρ, g σ • κ.symm (0, z) = g σ₀ • κ.symm (0, z) := by
    intro σ hσ z hz
    choose s hst hs using hcov
    have hlc : IsLocallyConstant fun τ => g (s τ) • κ.symm ((0 : F), z) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun τ => ?_
      filter_upwards [(hUo (s τ)).mem_nhds (hs τ)] with τ' hτ'
      exact tendsto_nhds_unique (hlim _ (hst τ') τ' (hs τ') z hz) (hlim _ (hst τ) τ' hτ' z hz)
    have hall : ∀ σ ∈ t, g σ • κ.symm ((0 : F), z) = g (s σ) • κ.symm ((0 : F), z) := fun σ hσ =>
      tendsto_nhds_unique (hlim σ hσ σ (hσU σ) z hz) (hlim _ (hst σ) σ (hs σ) z hz)
    rw [hall σ hσ, hall σ₀ hσ₀]
    exact hlc.apply_eq_of_preconnectedSpace σ σ₀
  -- the developing map, extended to the leaf
  classical
  let D' : M → X := fun y => if (h y).1 = 0 then g σ₀ • κ.symm (0, (h y).2) else D y
  have hD0 : ∀ y, (h y).1 = 0 → D' y = g σ₀ • κ.symm (0, (h y).2) := fun y hy => if_pos hy
  have hD1 : ∀ y, (h y).1 ≠ 0 → D' y = D y := fun y hy => if_neg hy
  have hD'ev : ∀ y ∈ O', D' =ᶠ[𝓝 y] D := fun y hy =>
    mem_of_superset (hO'o.mem_nhds hy) fun z hz => hD1 z ((hO'eq z).1 hz).2
  have hdev : ∀ y ∈ O \ P, ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, D' y' = g • e y' := fun y hy => by
    obtain ⟨e, he, hye, g, hg⟩ := hD y ((hO'eq y).2 hy)
    exact ⟨e, he, hye, g, (hD'ev y ((hO'eq y).2 hy)).trans hg⟩
  have hDc : ContinuousOn D' O := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hy0 : (h y).1 = 0
    swap
    · obtain ⟨e, -, hye, g, hg⟩ := hdev y ⟨hy, hy0⟩
      have hg' : D' =ᶠ[𝓝 y] fun y' => g • e y' := hg
      exact ((continuous_const_smul g).continuousAt.comp (e.continuousAt hye)).congr hg'.symm
    obtain ⟨hys, hyB⟩ := hOs y hy
    have hyz : (h y).2 ∈ Metric.ball z₀ ρ := ((hBmem (h y).1 (h y).2).1 hyB).2
    rw [ContinuousAt, hD0 y hy0]
    intro W hW
    have hh2 : Tendsto (fun y' => (h y').2) (𝓝 y) (𝓝 (h y).2) := continuous_snd.continuousAt.comp (h.continuousAt hys)
    have hh1 : Tendsto (fun y' => ‖(h y').1‖) (𝓝 y) (𝓝 0) := by
      have := (continuous_fst.norm.continuousAt (x := h y)).comp (h.continuousAt hys)
      rwa [ContinuousAt, Function.comp_apply, hy0, norm_zero] at this
    have hmain : ∀ σ ∈ t, {q : F × Z | g σ • κ.symm q ∈ W} ∈ 𝓝 ((0 : F), (h y).2) := fun σ hσ =>
      ((continuous_const_smul (g σ)).continuousAt.comp (κ.continuousAt_symm (hκ0 _ hyz))) (by
        show W ∈ 𝓝 (g σ • κ.symm (0, (h y).2)); rw [hindep σ hσ _ hyz]; exact hW)
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 ((Filter.biInter_finset_mem t).2 hmain)
    have hb : Tendsto (fun y' => ‖(h y').1‖ * C) (𝓝 y) (𝓝 0) := by simpa using hh1.mul_const C
    show ∀ᶠ y' in 𝓝 y, D' y' ∈ W
    filter_upwards [hO.mem_nhds hy, hh2 (Metric.ball_mem_nhds _ (half_pos hε)), hb (gt_mem_nhds (half_pos hε))] with y' h1 h2 h3
    have hW' : ∀ w : F × Z, ‖w‖ < ε / 2 → ∀ σ ∈ t, g σ • κ.symm (w + (0, (h y').2)) ∈ W := fun w hw σ hσ =>
      mem_iInter₂.1 (hεW (show w + (0, (h y').2) ∈ Metric.ball ((0 : F), (h y).2) ε by
        have h6 : ‖(h y').2 - (h y).2‖ < ε / 2 := by rw [← dist_eq_norm]; exact h2
        have h7 : ‖((0 : F), (h y').2 - (h y).2)‖ < ε / 2 := by
          rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]; exact h6
        have h8 : w + ((0 : F), (h y').2) - (0, (h y).2) = w + (0, (h y').2 - (h y).2) := by
          ext <;> simp [add_sub_assoc]
        rw [Metric.mem_ball, dist_eq_norm, h8]
        exact (norm_add_le _ _).trans_lt (by linarith))) σ hσ
    by_cases hy'0 : (h y').1 = 0
    · rw [hD0 y' hy'0]; have h6 := hW' 0 (by rw [norm_zero]; exact half_pos hε) σ₀ hσ₀
      rwa [zero_add] at h6
    · obtain ⟨τ, hτ⟩ := hdir _ hy'0
      obtain ⟨σ, hσ, hτσ⟩ := hcov τ
      obtain ⟨hy's, hy'B⟩ := hOs y' h1
      have hB' := (hBmem (h y').1 (h y').2).1 hy'B
      rw [hD1 y' hy'0]
      have h5 := hg σ hσ _ τ (h y').2 (norm_pos_iff.2 hy'0) hB'.1 hτσ hB'.2
      rw [← hτ, h.left_inv hy's] at h5
      rw [h5]
      refine hW' _ ?_ σ hσ
      rw [norm_smul, norm_norm]
      exact (mul_le_mul_of_nonneg_left (hC σ hσ τ hτσ) (norm_nonneg _)).trans_lt h3
  have h0 : ∀ y ∈ O, y ∉ support 𝓜 → (h y).1 = 0 := fun y hy hys => by
    by_contra hne
    exact hys (hO's ((hO'eq y).2 ⟨hy, hne⟩))
  have hκD : ∀ y ∈ O, (h y).1 = 0 → (g σ₀)⁻¹ • D' y ∈ κ.source ∧ κ ((g σ₀)⁻¹ • D' y) = (0, (h y).2) :=
    fun y hy hy0 => by
      have h1 := hκ0 _ ((hBmem (h y).1 (h y).2).1 (hOs y hy).2).2
      rw [hD0 y hy0, inv_smul_smul]; exact ⟨κ.map_target h1, κ.right_inv h1⟩
  refine mem_support_of_leaf h𝓜 hF (hO.mem_nhds hxO) hDc
    (exists_eventually_eq_smul_of_thin h𝓜 hO (T := P)
      (fun y hy N hN => thin_of_coordinates hE1 h (hOs y hy).1 hN) hDc hdev)
    ((Homeomorph.smul (g σ₀)⁻¹).toOpenPartialHomeomorph.trans κ) ?_ ?_ ?_
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨trivial, (hκD x hxO hx0).1⟩
  · intro y hy hys _
    exact congrArg Prod.fst (hκD y hy (h0 y hy hys)).2
  · intro y hy z hz hyz
    have h1 := (hκD y hy.1 (h0 y hy.1 hy.2)).2
    rw [hyz, (hκD z hz.1 (h0 z hz.1 hz.2)).2] at h1
    refine h.injOn (hOs y hy.1).1 (hOs z hz.1).1 (Prod.ext ?_ (Prod.ext_iff.1 h1).2.symm)
    rw [h0 y hy.1 hy.2, h0 z hz.1 hz.2]

end Local

end GX
