import Causal.Remarks.SingularBTZMaximal.Extension
import Causal.Remarks.BranchedMorphisms.LocalForm
import Causal.VerticalBox

/-!
# A complete vertical ray of `E₀` does not converge in an `E₀`-manifold

Programme target `T-loc-singular-btz-cauchy-maximal` (layer 3), for the example of `BTZ_HAL_1.tex:1434`. No label is marked.

`X` is mapped in `E₀` by `ι` and in an `E₀`-manifold `N` by `φ`, both injective a.e. morphisms. The vertical lines of `E₀` are the orbits
of `tauFlow`, `(τ, z) ↦ (τ + t, z)`.

* `no_regular_ray`: `φ` has no limit along the ray `tauFlow (-s) a`, `s → ∞`, off the axis. In a flat chart at a limit the ray would
  be a line run at constant speed; in a chart at a BTZ point the radius would be an affine function that tends to `0`, so would be `0`.
* `no_axis_ray`: nor along the axis, `s ↦ (s, 0)`. In a chart at a limit, a BTZ point, the ray would be the axis run at speed `1`.
* `exists_tendsto_atTop`, `exists_tendsto_atTop_dual`: a monotone family in a compact set converges.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral SingularCBG

namespace SingularBTZExample

universe u v

open SingularRowsSplitting

attribute [local instance] E0GX.singularGX

/-! ### Monotone families -/

/-- A family increasing for `≤`, closed and antisymmetric, in a compact set, converges to a point above it. -/
theorem exists_tendsto_atTop {N : Type v} [TopologicalSpace N] {D : Causality N} {I : Type*} [Nonempty I] [SemilatticeSup I]
    (hc : D.IsCausal) (hle : IsClosed {z : N × N | D.le ⊤ z.1 z.2}) {K : Set N} (hK : IsCompact K) {x : I → N}
    (hx : ∀ᶠ i in atTop, x i ∈ K) (hmono : ∀ i j, i ≤ j → D.le ⊤ (x i) (x j)) : ∃ y, Tendsto x atTop (𝓝 y) ∧ ∀ i, D.le ⊤ (x i) y := by
  have hbelow : ∀ y, MapClusterPt y atTop x → ∀ i, D.le ⊤ (x i) y := fun y hy i ↦
    (hle.preimage (Continuous.prodMk_right (x i))).mem_of_mapClusterPt hy ((eventually_ge_atTop i).mono fun j hj ↦ hmono i j hj)
  have hle' : ∀ y z, MapClusterPt y atTop x → MapClusterPt z atTop x → D.le ⊤ y z := fun y z hy hz ↦
    (hle.preimage (Continuous.prodMk_left z)).mem_of_mapClusterPt hy (Eventually.of_forall (hbelow z hz))
  obtain ⟨y, -, hy⟩ := hK.exists_mapClusterPt_of_frequently hx.frequently
  exact ⟨y, hK.tendsto_nhds_of_unique_mapClusterPt hx fun z _ hz ↦ hc (hle' z y hz hy) (hle' y z hy hz), hbelow y hy⟩

/-- The same for a decreasing family. -/
theorem exists_tendsto_atTop_dual {N : Type v} [TopologicalSpace N] {D : Causality N} {I : Type*} [Nonempty I] [SemilatticeSup I]
    (hc : D.IsCausal) (hle : IsClosed {z : N × N | D.le ⊤ z.1 z.2}) {K : Set N} (hK : IsCompact K) {x : I → N}
    (hx : ∀ᶠ i in atTop, x i ∈ K) (hmono : ∀ i j, i ≤ j → D.le ⊤ (x j) (x i)) : ∃ y, Tendsto x atTop (𝓝 y) ∧ ∀ i, D.le ⊤ y (x i) :=
  exists_tendsto_atTop (D := D.dual) (Causality.dual_isCausal.2 hc) (hle.preimage continuous_swap) hK hx hmono

/-! ### Rays -/

section Rays

variable {X : Type u} [TopologicalSpace X] [SingularGXStructure (Flat.isom 2) (Minkowski 2) X] {ι : X → E0}
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {φ : X → N}

theorem massCovered_e0 : MassCovered E0 (Ici 0) := massCovered_Ici.2 SFAManifolds.nonvacuous_e0_natural.1

/-- A singular point of an `E₀`-manifold has a chart into `E₀`. -/
theorem exists_chart_e0 (hN : MassCovered N {0}) {y : N} (hy : y ∈ Sing (Flat.isom 2) (Minkowski 2) N) :
    ∃ e : OpenPartialHomeomorph N E0, IsAEChart (Flat.isom 2) (Minkowski 2) e ∧ y ∈ e.source := by
  obtain ⟨o, ho, e, he, hye⟩ := hN y hy
  have ho' : o = none := SFALocal.angle_injective ho
  subst ho'
  exact ⟨e, he, hye⟩

/-- The vertical lines in a sector chart are straight and run at constant speed. -/
theorem sectorChart_tauFlow {a : E0} (ha : a.2 ≠ 0) (t : ℝ) :
    E0.sectorChart a ha (tauFlow t a) = E0.sectorChart a ha a + t • E0.nullToMink (2, 0, 0) := by
  have h1 : ∀ w : E0, E0.sectorChart a ha w = E0.nullToMink (E0.lift w (E0.angle a w)) := fun _ ↦ rfl
  have h2 : E0.angle a (tauFlow t a) = E0.angle a a := rfl
  have h3 : E0.rad (tauFlow t a) = E0.rad a := rfl
  have h4 : (tauFlow t a).1 = a.1 + t := rfl
  rw [h1, h1, h2, ← map_smul, ← map_add, BPrimeE0.lift_eq, BPrimeE0.lift_eq, h3, h4]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  ring

theorem mem_sector_tauFlow {a : E0} (ha : a.2 ≠ 0) (t : ℝ) : tauFlow t a ∈ (E0.sectorChart a ha).source :=
  E0.mem_sector_self ha

variable (hX : MassCovered X (Ici 0)) (hι : IsAEMorphism (Flat.isom 2) (Minkowski 2) ι) (hιi : Injective ι)
  (hN : MassCovered N {0}) (hφ : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ) (hφi : Injective φ)

include hX hι hιi hN hφ hφi

/-- **A complete regular vertical ray of `E₀`, run to the past, does not converge in an `E₀`-manifold.** -/
theorem no_regular_ray {a : E0} (ha : a.2 ≠ 0) {R : ℝ → X} (hR : ∀ s, 0 ≤ s → ι (R s) = tauFlow (-s) a) {y : N}
    (hy : Tendsto (φ ∘ R) atTop (𝓝 y)) : False := by
  have hN' : MassCovered N (Ici 0) := hN.mono (singleton_subset_iff.2 (mem_Ici.2 le_rfl))
  have hιo := isOpenEmbedding_of_injective hX massCovered_e0 hι hιi
  haveI : Nonempty X := ⟨R 0⟩
  have hRc : ∀ s, 0 < s → ContinuousAt R s := fun s hs ↦ by
    rw [hιo.isInducing.continuousAt_iff]
    have h1 : Continuous fun s : ℝ ↦ tauFlow (-s) a := tauFlow.continuous continuous_neg continuous_const
    exact h1.continuousAt.congr ((lt_mem_nhds hs).mono fun t ht ↦ (hR t ht.le).symm)
  -- one flat chart of `X` along the ray
  set c := (hιo.toOpenPartialHomeomorph ι).trans (E0.sectorChart a ha) with hc
  have hcA : c ∈ aeAtlas (Flat.isom 2) (Minkowski 2) X :=
    (isAEChart_of_isAEMorphism_of_isLocalHomeomorph hι hιo.isLocalHomeomorph rfl).trans_chart_mem_aeAtlas
      (E0GX.sectorAtlas_subset_aeAtlas (E0GX.sectorChart_mem_sectorAtlas ha))
  have hcs : ∀ s, 0 ≤ s → R s ∈ c.source := fun s hs ↦ by
    rw [hc, OpenPartialHomeomorph.trans_source]
    refine ⟨trivial, ?_⟩
    show ι (R s) ∈ (E0.sectorChart a ha).source
    rw [hR s hs]
    exact mem_sector_tauFlow ha _
  have hcv : ∀ s, 0 ≤ s → c (R s) = c (R 0) - s • E0.nullToMink (2, 0, 0) := fun s hs ↦ by
    have h1 : ∀ s, 0 ≤ s → c (R s) = E0.sectorChart a ha a - s • E0.nullToMink (2, 0, 0) := fun s hs ↦ by
      show E0.sectorChart a ha (ι (R s)) = _
      rw [hR s hs, sectorChart_tauFlow, neg_smul, sub_eq_add_neg]
    rw [h1 s hs, h1 0 le_rfl, zero_smul, sub_zero]
  have hreg : ∀ s, 0 ≤ s → R s ∈ Reg (Flat.isom 2) (Minkowski 2) X := fun s hs ↦ mem_support.2 ⟨c, hcA, hcs s hs⟩
  have hmor := isMorOn_top_of_injective hX hN' hφ hφi
  by_cases hyr : y ∈ Reg (Flat.isom 2) (Minkowski 2) N
  · -- a flat chart at the limit
    obtain ⟨e, he, hye⟩ := mem_support.1 hyr
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((hy.eventually (e.open_source.mem_nhds hye)).and (eventually_gt_atTop 0))
    have huniq : ∀ t, t₀ < t → ∀ g g' : Flat.isom 2, (∀ᶠ x in 𝓝 (R t), g • c x = g' • c x) → g = g' := fun t ht g g' hgg ↦ by
      have h0 := (ht₀ t ht.le).2.le
      have h1 : ∀ᶠ w in 𝓝 (c (R t)), g • w = g' • w := by
        have h2 := (c.symm.continuousAt (c.map_source (hcs t h0))).tendsto
        rw [c.left_inv (hcs t h0)] at h2
        filter_upwards [h2.eventually hgg, c.open_target.mem_nhds (c.map_source (hcs t h0))] with w hw hwt
        rwa [c.right_inv hwt] at hw
      obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 h1
      exact eq_of_smul_eq_smul (α := Minkowski 2) (IsRigidAction.smul_eq_of_eqOn hUo ⟨_, hxU⟩ fun y hy ↦ hU hy)
    have key : ∀ T, t₀ < T → ∃ g : Flat.isom 2, ∀ t ∈ Ioo t₀ T, ∀ᶠ x in 𝓝 (R t), e (φ x) = g • c x := fun T hT ↦
      VerticalBox.exists_const_along (act := fun (g : Flat.isom 2) x ↦ g • x) (f := c) (f' := fun x ↦ e (φ x)) (b := R) hT
        (fun t ht ↦ hRc t (ht₀ t ht.1.le).2) (fun t ht ↦ by
          have h0 := (ht₀ t ht.1.le).2.le
          obtain ⟨χ, hχ, hxχ, hev⟩ := hmor (R t) trivial
          obtain ⟨g, hg⟩ := hχ.regularOn.exists_smul_eq (R t) ⟨hxχ, hreg t h0⟩ c hcA e he (hcs t h0)
            (by rw [← hev.self_of_nhds]; exact (ht₀ t ht.1.le).1)
          exact ⟨g, by filter_upwards [hev, hg] with w h1 h2; rw [h1, h2]⟩)
        fun t ht ↦ huniq t ht.1
    -- one isometry on the whole tail
    obtain ⟨g, hg⟩ := key (t₀ + 2) (by linarith)
    have hgt : ∀ t, t₀ < t → e (φ (R t)) = g • c (R t) := fun t ht ↦ by
      obtain ⟨g', hg'⟩ := key (max (t₀ + 2) (t + 1)) (lt_max_of_lt_left (by linarith))
      have h1 : g' = g := huniq (t₀ + 1) (by linarith) g' g (by
        filter_upwards [hg' (t₀ + 1) ⟨by linarith, lt_max_of_lt_left (by linarith)⟩, hg (t₀ + 1) ⟨by linarith, by linarith⟩]
          with x h1 h2
        rw [← h1, ← h2])
      rw [← h1]
      exact (hg' t ⟨ht, lt_max_of_lt_right (by linarith)⟩).self_of_nhds
    have h1 : Tendsto (fun t ↦ g⁻¹ • e (φ (R t))) atTop (𝓝 (g⁻¹ • e y)) :=
      ((e.continuousAt hye).tendsto.comp hy).const_smul _
    have h2 : Tendsto (fun t : ℝ ↦ (E0.nullToMink.symm (c (R 0))).1 - t * 2) atTop (𝓝 (E0.nullToMink.symm (g⁻¹ • e y)).1) := by
      have h3 : Continuous fun v : Minkowski 2 ↦ (E0.nullToMink.symm v).1 :=
        continuous_fst.comp (LinearMap.continuous_of_finiteDimensional E0.nullToMink.symm.toLinearMap)
      refine ((h3.tendsto _).comp h1).congr' ((eventually_gt_atTop t₀).mono fun t ht ↦ ?_)
      show (E0.nullToMink.symm (g⁻¹ • e (φ (R t)))).1 = _
      rw [hgt t ht, inv_smul_smul, hcv t (ht₀ t ht.le).2.le, map_sub, map_smul, LinearEquiv.symm_apply_apply]
      rfl
    have h4 : Tendsto (fun t : ℝ ↦ (E0.nullToMink.symm (c (R 0))).1 - t * 2) atTop atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2)))
    exact not_tendsto_nhds_of_tendsto_atBot h4 _ h2
  · -- a chart at a BTZ point
    obtain ⟨ψ, hψ, hyψ⟩ := exists_chart_e0 hN hyr
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((hy.eventually (ψ.open_source.mem_nhds hyψ)).and (eventually_gt_atTop 0))
    have hφc : Continuous φ := IsAEMorphismOf.continuous hφ
    set O := connectedComponentIn (c.source ∩ φ ⁻¹' ψ.source) (R t₀)
    have hDo : IsOpen (c.source ∩ φ ⁻¹' ψ.source) := c.open_source.inter (ψ.open_source.preimage hφc)
    have hO : IsOpen O := isOpen_connectedComponentIn_of_subset_source c hDo inter_subset_left _
    have hOD : O ⊆ c.source ∩ φ ⁻¹' ψ.source := connectedComponentIn_subset _ _
    have htail : ∀ t, t₀ ≤ t → R t ∈ O := fun t ht ↦ by
      have h1 : IsPreconnected (R '' Ici t₀) := isPreconnected_Ici.image _ fun s hs ↦
        (hRc s (ht₀ s hs).2).continuousWithinAt
      exact h1.subset_connectedComponentIn ⟨t₀, self_mem_Ici, rfl⟩ (by
        rintro _ ⟨s, hs, rfl⟩; exact ⟨hcs s (ht₀ s hs).2.le, (ht₀ s hs).1⟩) ⟨t, ht, rfl⟩
    obtain ⟨g, hg⟩ := BranchedMorphisms.e0Gauge.local_form_on hφ hcA hψ hO isPreconnected_connectedComponentIn ⟨_, htail t₀ le_rfl⟩
      (fun p hp ↦ (hOD hp).1) fun p hp ↦ (hOD hp).2
    have hg' : ∀ t, t₀ ≤ t → E0.rad (ψ (φ (R t))) = BranchedMorphisms.nullForm (g • c (R t)) := fun t ht ↦ hg _ (htail t ht)
    have hψy : ψ y ∈ E0.axis := by
      by_contra h
      exact hyr ((hψ.mem_reg_iff hyψ).2 (by rw [E0GX.reg_eq]; exact h))
    have hlim : Tendsto (fun t ↦ E0.rad (ψ (φ (R t)))) atTop (𝓝 0) := by
      have h1 := (E0.continuous_rad.continuousAt (x := ψ y)).tendsto.comp ((ψ.continuousAt hyψ).tendsto.comp hy)
      rwa [E0.rad_eq_zero.2 hψy] at h1
    -- the radius is an affine function of `t`
    set L := (g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).linear
    set B := BranchedMorphisms.nullForm (L (E0.nullToMink (2, 0, 0)))
    set A := BranchedMorphisms.nullForm (g • c (R 0))
    have haff : ∀ t, t₀ ≤ t → E0.rad (ψ (φ (R t))) = A - t * B := fun t ht ↦ by
      rw [hg' t ht, hcv t (ht₀ t ht).2.le]
      have h1 : g • (c (R 0) - t • E0.nullToMink (2, 0, 0)) = g • c (R 0) - t • L (E0.nullToMink (2, 0, 0)) := by
        have h2 := (g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).map_vadd (c (R 0)) (-(t • E0.nullToMink (2, 0, 0)))
        rw [map_neg, map_smul] at h2
        rw [sub_eq_neg_add, sub_eq_neg_add]
        exact h2
      rw [h1, map_sub BranchedMorphisms.nullForm, map_smul BranchedMorphisms.nullForm, smul_eq_mul]
    have hB : B = 0 := by
      have h1 : Tendsto (fun t ↦ A - (t + 1) * B - (A - t * B)) atTop (𝓝 (0 - 0)) := by
        refine ((hlim.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hlim).congr'
          ((eventually_ge_atTop t₀).mono fun t ht ↦ ?_)
        show E0.rad (ψ (φ (R (t + 1)))) - _ = _
        rw [haff t ht, haff (t + 1) (by linarith)]
      have h2 : (fun t : ℝ ↦ A - (t + 1) * B - (A - t * B)) = fun _ ↦ -B := funext fun t ↦ by ring
      rw [h2, sub_zero] at h1
      exact neg_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h1)
    have hA : A = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ ?_)) hlim
      rw [haff t ht, hB, mul_zero, sub_zero]
    have h1 := haff t₀ le_rfl
    rw [hA, hB, mul_zero, sub_zero] at h1
    have h2 : φ (R t₀) ∈ Reg (Flat.isom 2) (Minkowski 2) N := (hmor.mem_reg_iff trivial).1 (hreg t₀ (ht₀ t₀ le_rfl).2.le)
    have h3 := (hψ.mem_reg_iff (ht₀ t₀ le_rfl).1).1 h2
    rw [E0GX.reg_eq] at h3
    exact h3 (E0.rad_eq_zero.1 h1)

/-- **The axis of `E₀`, run to the future, does not converge in an `E₀`-manifold.** -/
theorem no_axis_ray [T2Space N] [SecondCountableTopology N] {D : Causality N}
    (hD : IsoChartsCoverDEC25 (Flat.isom 2) D (minkowski 2) massAModelCausality) {R : ℝ → X}
    (hR : ∀ s : ℝ, 0 ≤ s → ι (R s) = ((s, 0) : E0)) {y : N} (hy : Tendsto (φ ∘ R) atTop (𝓝 y)) : False := by
  have hN' : MassCovered N (Ici 0) := hN.mono (singleton_subset_iff.2 (mem_Ici.2 le_rfl))
  have hιo := isOpenEmbedding_of_injective hX massCovered_e0 hι hιi
  haveI : Nonempty X := ⟨R 0⟩
  have hmor := isMorOn_top_of_injective hX hN' hφ hφi
  have hax : ∀ s : ℝ, 0 ≤ s → φ (R s) ∈ SFALocal.sing N 0 := fun s hs ↦ by
    refine (mem_sing_iff_of_injective hX hN' hφ hφi _ 0).1 ((mem_sing_iff_of_injective hX massCovered_e0 hι hιi _ 0).2 ?_)
    rw [hR s hs, SFALocal.nonvacuous_e0.2.2.1]; exact rfl
  have hys : y ∈ SFALocal.sing N 0 :=
    ((SFAManifolds.singularFlatAxioms D.absolutelyMinimal hD).isClosed_sing 0 le_rfl).mem_of_tendsto hy
      ((eventually_ge_atTop 0).mono hax)
  obtain ⟨ψ, hψ, hyψ⟩ := exists_chart_e0 hN (SFALocal.sing_subset 0 hys)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((hy.eventually (ψ.open_source.mem_nhds hyψ)).and (eventually_gt_atTop 0))
  set i := hιo.toOpenPartialHomeomorph ι
  have hi : IsAEChart (Flat.isom 2) (Minkowski 2) i := isAEChart_of_isAEMorphism_of_isLocalHomeomorph hι hιo.isLocalHomeomorph rfl
  have hiR : ∀ s : ℝ, 0 ≤ s → ((s, 0) : E0) ∈ i.target ∧ i.symm ((s, 0) : E0) = R s := fun s hs ↦ by
    have h1 : i (R s) = ((s, 0) : E0) := hR s hs
    rw [← h1]
    exact ⟨i.map_source trivial, i.left_inv trivial⟩
  -- the first coordinate less `s` is locally constant
  set F : ℝ → ℝ := fun s ↦ (ψ (φ (R s))).1 - s with hF
  have hloc : ∀ s ∈ Ici t₀, ∀ᶠ s' in 𝓝 s, F s' = F s := fun s hs ↦ by
    have hs0 := (ht₀ s hs).2
    obtain ⟨χ, hχ, hxχ, hev⟩ := hmor (R s) trivial
    have hx : ((s, 0) : E0) ∈ (i.symm.trans (χ.trans ψ)).source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
      refine ⟨(hiR s hs0.le).1, ?_⟩
      show i.symm ((s, 0) : E0) ∈ χ.source ∩ χ ⁻¹' ψ.source
      rw [(hiR s hs0.le).2]
      exact ⟨hxχ, by show χ _ ∈ ψ.source; rw [← hev.self_of_nhds]; exact (ht₀ s hs).1⟩
    obtain ⟨θ, t, O, hxO, -, hO⟩ := BPrimeE0.exists_eqOn_rotE0_tauShift (hi.symm.trans (hχ.trans hψ)) hx rfl
    have hc : Continuous fun s : ℝ ↦ ((s, 0) : E0) := by fun_prop
    have h1 : ∀ s' : ℝ, 0 ≤ s' → ((s', 0) : E0) ∈ O → φ (R s') = χ (R s') → F s' = t := fun s' h0 h2 h3 ↦ by
      have h4 : (ψ (χ (i.symm ((s', 0) : E0)))).1 = s' + t := congrArg Prod.fst (hO _ h2)
      rw [(hiR s' h0).2] at h4
      show (ψ (φ (R s'))).1 - s' = t
      rw [h3, h4]; ring
    have h5 : ContinuousAt R s := by
      rw [hιo.isInducing.continuousAt_iff]
      exact hc.continuousAt.congr ((lt_mem_nhds hs0).mono fun t ht ↦ (hR t ht.le).symm)
    rw [h1 s hs0.le hxO hev.self_of_nhds]
    filter_upwards [hc.continuousAt.eventually (O.isOpen.mem_nhds hxO), h5.eventually hev, lt_mem_nhds hs0] with s' h2 h3 h4
    exact h1 s' h4.le h2 h3
  have hconst : ∀ s ∈ Ici t₀, F s = F t₀ := fun s hs ↦
    isPreconnected_Ici.induction₂' (fun a b ↦ F a = F b) (fun a ha ↦ by
      filter_upwards [nhdsWithin_le_nhds (hloc a ha)] with b hb
      exact ⟨hb.symm, hb⟩) (fun _ _ _ _ _ _ h1 h2 ↦ h1.trans h2) hs self_mem_Ici
  have h1 : Tendsto (fun s : ℝ ↦ (ψ (φ (R s))).1) atTop (𝓝 (ψ y).1) :=
    (continuous_fst.tendsto _).comp ((ψ.continuousAt hyψ).tendsto.comp hy)
  have h2 : Tendsto (fun s : ℝ ↦ (ψ (φ (R s))).1) atTop atTop := by
    refine (tendsto_atTop_add_const_left _ (F t₀) tendsto_id).congr' ((eventually_ge_atTop t₀).mono fun s hs ↦ ?_)
    show F t₀ + s = _
    rw [← hconst s hs, hF]; ring
  exact not_tendsto_nhds_of_tendsto_atTop h2 _ h1

end Rays

end SingularBTZExample

end Causal
