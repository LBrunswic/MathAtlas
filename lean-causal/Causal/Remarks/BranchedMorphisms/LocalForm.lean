import Causal.Remarks.BranchedMorphisms.Abstract
import Causal.Remarks.MassAModelsInstance

/-!
# The local form of an a.e. `(G,X)`-morphism at a point sent to a singular point

No ETT label is certified here. Step of `T-loc-branched-morphisms`
(`rem:hypotheses_proposition_prop_gx`, `ETT.tex:635`).

Let `f : M → N` be an a.e. `(G,X)`-morphism (DEC-25), `x` a regular point of `M`, `e` a chart of `M` at
`x`, and `ψ` an `X_A`-chart of `N` at `f x` into a model `Y`. Near `x`, off the preimage of the singular
locus, `f` reads in the charts of `Y` as an element of `G`, which changes by the holonomy of `Y` from
a chart to the next. A quantity `ρ` of `Y` which the regular charts read as a function `F` of `X`
invariant by that holonomy (`Gauge`) is therefore read by **one** `g ∈ G`:

* **`Gauge.local_form`**: `ρ(ψ(f p)) = F(g • e p)` for all `p` near `x`, singular values included;
  `Gauge.local_form_on`: on any preconnected open set of the chart, with one `g`.

No homotopy, no covering and no hypothesis on the size of the singular preimage: it uses that a portly
set meets a connected open set in a connected set. Two gauges:

* `massiveGauge κ`: on `E_κ`, `κ > 0`, `ρ = (t, r)`, `F(t, v) = (t, |v|)`: `massive_local_form`: time and
  distance to the line are those of `E^{1,2}` seen from the timelike line `g⁻¹{v = 0}`;
* `e0Gauge`: on `E₀`, `ρ = r` and `F` is a linear form.

So **the preimage of the singular locus lies near `x` in an affine plane of the chart**
(`exists_affine_sing`), which is all the causal argument needs.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

namespace BranchedMorphisms

universe u v w y z

section Gauge

variable {G : Type w} {X : Type v} [TopologicalSpace X] [Group G] [MulAction G X]

variable (G X) in
/-- A quantity `ρ` of a singular `(G,X)`-manifold `Y` read in regular charts as one function `F` of `X`,
invariant by the transitions of these charts. -/
structure Gauge (Y : Type y) [TopologicalSpace Y] [SingularGXStructure G X Y] (B : Type z)
    [TopologicalSpace B] where
  ρ : Y → B
  F : X → B
  T : Set (OpenPartialHomeomorph Y X)
  continuous_ρ : Continuous ρ
  continuous_F : Continuous F
  subset_aeAtlas : T ⊆ aeAtlas G X Y
  cover : ∀ y ∈ Reg G X Y, ∃ k ∈ T, y ∈ k.source
  read : ∀ k ∈ T, ∀ y ∈ k.source, ρ y = F (k y)
  trans : ∀ k₁ ∈ T, ∀ k₂ ∈ T, ∀ y, y ∈ k₁.source → y ∈ k₂.source →
    ∃ h : G, (∀ᶠ z in 𝓝 y, k₁ z = h • k₂ z) ∧ ∀ v, F (h • v) = F v

variable [ContinuousConstSMul G X] [LocallyConnectedSpace X] [IsRigidAction G X]
  {M : Type u} [TopologicalSpace M] [SingularGXStructure G X M]
  {N : Type*} [TopologicalSpace N] [SingularGXStructure G X N]
  {Y : Type y} [TopologicalSpace Y] [SingularGXStructure G X Y] {B : Type z} [TopologicalSpace B]

omit [LocallyConnectedSpace X] in
/-- **The local form on a preconnected open set** `O` in a chart `e` of `M`, sent into an `X_A`-chart `ψ` of `N`:
`ρ ∘ ψ ∘ f = F ∘ g ∘ e` on `O` for one `g ∈ G`. -/
theorem Gauge.local_form_on [T2Space B] (𝒢 : Gauge G X Y B) {f : M → N} (hf : IsAEMorphism G X f)
    {e : OpenPartialHomeomorph M X} (he : e ∈ aeAtlas G X M) {ψ : OpenPartialHomeomorph N Y}
    (hψ : IsAEChart G X ψ) {O : Set M} (hOo : IsOpen O) (hOc : IsPreconnected O) (hOn : O.Nonempty)
    (hOe : O ⊆ e.source) (hOψ : MapsTo f O ψ.source) :
    ∃ g : G, ∀ p ∈ O, 𝒢.ρ (ψ (f p)) = 𝒢.F (g • e p) := by
  have hfc : Continuous f := IsAEMorphismOf.continuous hf
  set R := regLocus G X f
  have hR : IsPortly R := IsAEMorphismOf.isPortly_regLocusOf hf
  have hRreg : IsRegularOn G (aeAtlas G X M) (aeAtlas G X N) f R := isRegularOn_regLocusOf _ _ f
  have hS : IsPreconnected (O ∩ R) := hR.isPreconnected_inter hOo hOc
  let P : M → G → Prop := fun p g => ∃ k ∈ 𝒢.T, ψ (f p) ∈ k.source ∧
    ∀ᶠ q in 𝓝 p, k (ψ (f q)) = g • e q
  have hPex : ∀ p ∈ O ∩ R, ∃ g, P p g := by
    rintro p ⟨hpO, hpR⟩
    have hfpR : f p ∈ Reg G X N := hRreg.mapsTo hpR
    obtain ⟨c, hc, hpc⟩ := mem_support.1 hfpR
    obtain ⟨k, hk, hpk⟩ := 𝒢.cover _ ((hψ.mem_reg_iff (hOψ hpO)).1 hfpR)
    obtain ⟨g₁, hg₁⟩ := hRreg.exists_smul_eq p hpR e he c hc (hOe hpO) hpc
    obtain ⟨g₂, hg₂⟩ := hψ.regularOn.exists_smul_eq (f p) ⟨hOψ hpO, hfpR⟩ c hc k
      (𝒢.subset_aeAtlas hk) hpc hpk
    refine ⟨g₂ * g₁, k, hk, hpk, ?_⟩
    filter_upwards [hg₁, hfc.continuousAt.eventually hg₂] with q h1 h2
    rw [h2, h1, mul_smul]
  have hψf : ∀ p ∈ O, ContinuousAt (fun q => ψ (f q)) p := fun p hp =>
    (ψ.continuousAt (hOψ hp)).comp hfc.continuousAt
  have hPnhds : ∀ p ∈ O, ∀ g, P p g → ∀ᶠ q in 𝓝 p, P q g := by
    rintro p hp g ⟨k, hk, hpk, hg⟩
    filter_upwards [hg.eventually_nhds, (hψf p hp).eventually (k.open_source.mem_nhds hpk)]
      with q h1 h2 using ⟨k, hk, h2, h1⟩
  have hPuniq : ∀ p ∈ O, ∀ g g', P p g → P p g' → ∀ v, 𝒢.F (g • v) = 𝒢.F (g' • v) := by
    rintro p hp g g' ⟨k, hk, hpk, hg⟩ ⟨k', hk', hpk', hg'⟩ v
    obtain ⟨h, hh, hF⟩ := 𝒢.trans k hk k' hk' _ hpk hpk'
    obtain ⟨t, ht, hto, hpt⟩ := mem_nhds_iff.1 (((hg.and hg').and
      ((hψf p hp).eventually hh)).and (e.open_source.mem_nhds (hOe hp)))
    have key : ∀ v : X, g • v = (h * g') • v := by
      refine IsRigidAction.smul_eq_of_eqOn (U := e '' t)
        (e.isOpen_image_of_subset_source hto fun q hq => (ht hq).2) ⟨_, p, hpt, rfl⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := ht hq
      show g • e q = (h * g') • e q
      rw [← h1, h3, h2, mul_smul]
    rw [key, mul_smul, hF]
  obtain ⟨x₀, hx₀⟩ : (O ∩ R).Nonempty := hR.dense.inter_open_nonempty O hOo hOn
  obtain ⟨c, hc⟩ := BPrimeEAlpha.exists_forall_of_isPreconnected hS
    (Q := fun (c : X → B) p => ∃ g, P p g ∧ c = fun v => 𝒢.F (g • v))
    (fun p hp => by
      obtain ⟨g, hg⟩ := hPex p hp
      exact ⟨fun v => 𝒢.F (g • v), (hPnhds p hp.1 g hg).mono fun q hq => ⟨g, hq, rfl⟩⟩)
    (fun p hp c c' ⟨g, hg, h1⟩ ⟨g', hg', h2⟩ => by
      rw [h1, h2]; exact funext (hPuniq p hp.1 g g' hg hg')) hx₀
  obtain ⟨g₀, -, hg₀⟩ := hc x₀ hx₀
  refine ⟨g₀, fun p hp => ?_⟩
  have hon : EqOn (fun p => 𝒢.ρ (ψ (f p))) (fun p => 𝒢.F (g₀ • e p)) (O ∩ R) := fun p hp => by
    obtain ⟨g, ⟨k, hk, hpk, hg⟩, hcg⟩ := hc p hp
    show 𝒢.ρ (ψ (f p)) = 𝒢.F (g₀ • e p)
    rw [𝒢.read k hk _ hpk, hg.self_of_nhds]
    exact (congrFun hcg (e p)).symm.trans (congrFun hg₀ (e p))
  have hcl : O ⊆ closure (O ∩ R) := fun q hq => hOo.inter_closure ⟨hq, hR.dense q⟩
  exact Set.EqOn.of_subset_closure hon
    (fun q hq => (𝒢.continuous_ρ.continuousAt.comp (hψf q hq)).continuousWithinAt)
    (𝒢.continuous_F.comp_continuousOn ((e.continuousOn.mono hOe).const_smul g₀))
    inter_subset_left hcl hp

/-- **The local form.** Near a regular point `x`, `ρ ∘ ψ ∘ f` is `F ∘ g ∘ e` for one `g ∈ G`. -/
theorem Gauge.local_form [T2Space B] (𝒢 : Gauge G X Y B) {f : M → N} (hf : IsAEMorphism G X f)
    {e : OpenPartialHomeomorph M X} (he : e ∈ aeAtlas G X M) {ψ : OpenPartialHomeomorph N Y}
    (hψ : IsAEChart G X ψ) {x : M} (hx : x ∈ e.source) (hfx : f x ∈ ψ.source) :
    ∃ W : Opens M, x ∈ W ∧ (∀ p ∈ W, p ∈ e.source ∧ f p ∈ ψ.source) ∧
      ∃ g : G, ∀ p ∈ W, 𝒢.ρ (ψ (f p)) = 𝒢.F (g • e p) := by
  have hfc : Continuous f := IsAEMorphismOf.continuous hf
  set D := e.source ∩ f ⁻¹' ψ.source
  have hDo : IsOpen D := e.open_source.inter (ψ.open_source.preimage hfc)
  set O := connectedComponentIn D x
  have hOo : IsOpen O := isOpen_connectedComponentIn_of_subset_source e hDo inter_subset_left x
  have hOD : O ⊆ D := connectedComponentIn_subset _ _
  have hxO : x ∈ O := mem_connectedComponentIn ⟨hx, hfx⟩
  obtain ⟨g, hg⟩ := 𝒢.local_form_on hf he hψ hOo isPreconnected_connectedComponentIn ⟨x, hxO⟩
    (fun p hp => (hOD hp).1) fun p hp => (hOD hp).2
  exact ⟨⟨O, hOo⟩, hxO, fun p hp => hOD hp, g, hg⟩

end Gauge

/-! ### The gauges of the models -/

section Models

open EAlphaSector EAlphaGX BPrimeEAlpha

/-- The norm of the space part is invariant by the rotations about the time axis. -/
theorem norm_rotIsom_snd (c : ℝ) (v : Minkowski 2) : ‖(rotIsom c • v).2‖ = ‖v.2‖ := by
  rw [rotIsom_smul]; exact (planeRot c).norm_map _

/-- A sector chart reads the distance to the line as the norm of the space part. -/
theorem norm_chart_snd {κ : ℝ} [Fact (0 < κ)] (k : Index κ) {y : Massive κ}
    (hy : y ∈ (chart k).source) : ‖(chart k y).2‖ = Cone.rad y.2 := by
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective k.1.θ
  rw [← norm_rotIsom_snd φ, (chart_dev k φ hφ hy).2, norm_devPt_snd, abs_of_nonneg (Cone.rad_nonneg _)]

section Massive

attribute [local instance] EAlphaGX.singularGX

/-- **The gauge `(t, r)` of `E_κ`**, `κ ≠ 2π`. -/
noncomputable def massiveGauge (κ : ℝ) [Fact (0 < κ)] (hκ : κ ≠ 2 * Real.pi) :
    Gauge (Flat.isom 2) (Minkowski 2) (Massive κ) (ℝ × ℝ) where
  ρ y := (y.1, Cone.rad y.2)
  F v := (v.1, ‖v.2‖)
  T := sectorAtlas κ
  continuous_ρ := continuous_fst.prodMk (continuous_const.dist continuous_snd)
  continuous_F := continuous_fst.prodMk continuous_snd.norm
  subset_aeAtlas := sectorAtlas_subset_aeAtlas
  cover y hy := by
    rw [reg_eq hκ] at hy
    obtain ⟨k, hk⟩ := exists_mem_chart_source hy
    exact ⟨_, chart_mem_sectorAtlas k, hk⟩
  read := by
    rintro _ ⟨k, rfl⟩ y hy
    exact Prod.ext rfl (norm_chart_snd k hy).symm
  trans := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ y h₁ h₂
    obtain ⟨c, hc⟩ := exists_rotation k₂ k₁
    refine ⟨rotIsom c, ?_, fun v => Prod.ext rfl (norm_rotIsom_snd c v)⟩
    filter_upwards [(chart k₁).open_source.mem_nhds h₁, (chart k₂).open_source.mem_nhds h₂]
      with z hz₁ hz₂ using hc z ⟨hz₂, hz₁⟩

/-- **The local form at a massive point**: near a regular point `x` of `M`, an a.e. `(G,X)`-morphism into
an `E_κ`-chart, `κ ≠ 2π`, reads time and distance to the line as one isometry `g` does in `E^{1,2}`. In
particular the preimage of the line is, near `x`, the timelike line `g⁻¹{v = 0}`, or empty. -/
theorem massive_local_form {κ : ℝ} [Fact (0 < κ)] (hκ : κ ≠ 2 * Real.pi)
    {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
    {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]
    {f : M → N} (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f)
    {e : OpenPartialHomeomorph M (Minkowski 2)} (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M)
    {ψ : OpenPartialHomeomorph N (Massive κ)} (hψ : IsAEChart (Flat.isom 2) (Minkowski 2) ψ) {x : M}
    (hx : x ∈ e.source) (hfx : f x ∈ ψ.source) :
    ∃ W : Opens M, x ∈ W ∧ (∀ p ∈ W, p ∈ e.source ∧ f p ∈ ψ.source) ∧ ∃ g : Flat.isom 2, ∀ p ∈ W,
      (ψ (f p)).1 = (g • e p).1 ∧ Cone.rad (ψ (f p)).2 = ‖(g • e p).2‖ ∧
        (ψ (f p) ∈ singLine κ ↔ (g • e p).2 = 0) := by
  obtain ⟨W, hxW, hW, g, hg⟩ := (massiveGauge κ hκ).local_form hf he hψ hx hfx
  refine ⟨W, hxW, hW, g, fun p hp => ?_⟩
  have h1 : (ψ (f p)).1 = (g • e p).1 := congrArg Prod.fst (hg p hp)
  have h2 : Cone.rad (ψ (f p)).2 = ‖(g • e p).2‖ := congrArg Prod.snd (hg p hp)
  exact ⟨h1, h2, by rw [← norm_eq_zero, ← h2, Cone.rad_eq_zero]; rfl⟩

end Massive

section E0Gauge

attribute [local instance] E0GX.singularGX

/-- The second null coordinate, a linear form of `𝐌³`. -/
noncomputable def nullForm : Minkowski 2 →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) ∘ₗ E0.nullToMink.symm.toLinearMap

theorem nullForm_nullToMink (z : ℝ × ℝ × ℝ) : nullForm (E0.nullToMink z) = z.2.1 := by
  show (E0.nullToMink.symm (E0.nullToMink z)).2.1 = z.2.1
  rw [LinearEquiv.symm_apply_apply]

theorem nullForm_hol (s : ℝ) (v : Minkowski 2) : nullForm (E0GX.hol s • v) = nullForm v := by
  obtain ⟨z, rfl⟩ := E0.nullToMink.surjective v
  rw [E0GX.hol_smul_nullToMink, nullForm_nullToMink, nullForm_nullToMink]
  rfl

/-- **The gauge `r` of `E₀`**: the radius is a linear form in the sector charts. -/
noncomputable def e0Gauge : Gauge (Flat.isom 2) (Minkowski 2) E0 ℝ where
  ρ := E0.rad
  F := nullForm
  T := E0GX.sectorAtlas
  continuous_ρ := E0.continuous_rad
  continuous_F := nullForm.continuous_of_finiteDimensional
  subset_aeAtlas := E0GX.sectorAtlas_subset_aeAtlas
  cover y hy := by
    have h : y ∈ support E0GX.sectorAtlas := by
      rw [E0GX.support_sectorAtlas, ← E0GX.reg_eq]; exact hy
    obtain ⟨k, hk, hyk⟩ := mem_support.1 h
    exact ⟨k, hk, hyk⟩
  read := by
    rintro _ ⟨c, hc, rfl⟩ y -
    show E0.rad y = nullForm (E0.nullToMink (E0.locLift c y))
    rw [nullForm_nullToMink]
    rfl
  trans := by
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ y h₁ h₂
    obtain ⟨k, hk⟩ := E0GX.sectorChart_eventually_eq_zpow_smul hc₂ hc₁ h₂ h₁
    exact ⟨_, hk, fun v => by rw [← E0GX.hol_two_pi_mul_int]; exact nullForm_hol _ v⟩

/-- **No a.e. `(G,X)`-morphism sends a regular point to a BTZ point**: near it the radius would be a
non-constant affine function, `≥ 0` and zero at an interior point. -/
theorem notMem_axis_of_mem_reg {M : Type u} [TopologicalSpace M]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
    {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]
    {f : M → N} (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f)
    {ψ : OpenPartialHomeomorph N E0} (hψ : IsAEChart (Flat.isom 2) (Minkowski 2) ψ) {x : M}
    (hx : x ∈ Reg (Flat.isom 2) (Minkowski 2) M) (hfx : f x ∈ ψ.source) : ψ (f x) ∉ E0.axis := by
  intro hax
  obtain ⟨e, he, hxe⟩ := mem_support.1 hx
  obtain ⟨W, hxW, hW, g, hg⟩ := e0Gauge.local_form hf he hψ hxe hfx
  have hg' : ∀ p ∈ W, E0.rad (ψ (f p)) = nullForm (g • e p) := hg
  -- move in the direction `u` in which the linear form decreases
  let u : Minkowski 2 := (g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).linear.symm (E0.nullToMink (0, -1, 0))
  have hlin : ∀ s : ℝ, nullForm (g • (e x + s • u)) = nullForm (g • e x) - s := by
    intro s
    have h1 : g • (e x + s • u) - g • e x = s • E0.nullToMink (0, -1, 0) := by
      have := Flat.isom_sub (g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2) (e x) (e x + s • u)
      rw [add_sub_cancel_left, map_smul, LinearEquiv.apply_symm_apply] at this
      exact this
    rw [← sub_add_cancel (g • (e x + s • u)) (g • e x), h1, map_add, map_smul, nullForm_nullToMink]
    simp
    ring
  have hc : Tendsto (fun s : ℝ => e.symm (e x + s • u)) (𝓝 0) (𝓝 x) := by
    have h1 : Tendsto (fun s : ℝ => e x + s • u) (𝓝 0) (𝓝 (e x)) := by
      have : Continuous fun s : ℝ => e x + s • u := by fun_prop
      simpa using this.tendsto 0
    have := (e.continuousAt_symm (e.map_source hxe)).tendsto.comp h1
    rwa [e.left_inv hxe] at this
  have ht : ∀ᶠ s : ℝ in 𝓝 0, e x + s • u ∈ e.target := by
    have : Continuous fun s : ℝ => e x + s • u := by fun_prop
    exact this.continuousAt.eventually (e.open_target.mem_nhds (by simpa using e.map_source hxe))
  obtain ⟨s, ⟨hsW, hst⟩, hs⟩ : ∃ s : ℝ, (e.symm (e x + s • u) ∈ W ∧ e x + s • u ∈ e.target) ∧
      0 < s :=
    ((((hc.eventually (W.isOpen.mem_nhds hxW)).and ht).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h1 := hg' _ hsW
  rw [e.right_inv hst, hlin, ← hg' x hxW, E0.rad_eq_zero.2 hax] at h1
  linarith [E0.rad_nonneg (ψ (f (e.symm (e x + s • u))))]

end E0Gauge

/-- Two linear forms used below are nonzero. -/
theorem nullForm_ne_zero : nullForm ≠ 0 := fun h => by
  have := nullForm_nullToMink (0, 1, 0)
  rw [h] at this
  simp at this

/-- The first space coordinate. -/
noncomputable def spaceForm : Minkowski 2 →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap ∘ₗ
    LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))

theorem spaceForm_apply (v : Minkowski 2) : spaceForm v = v.2 0 := rfl

theorem spaceForm_ne_zero : spaceForm ≠ 0 := fun h => by
  have : spaceForm (((0 : ℝ), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) : Minkowski 2) = 1 := by
    rw [spaceForm_apply]; simp
  rw [h] at this
  simp at this

/-- **Near a regular point `x` sent by `f` into an `X_A`-chart, the preimage of the singular locus lies in
an affine plane of the chart `e`**: every model of `E_{≥0}`. -/
theorem exists_affine_sing {M : Type u} [TopologicalSpace M]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
    {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]
    {f : M → N} (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f)
    {e : OpenPartialHomeomorph M (Minkowski 2)} (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M)
    {o : Option {κ : ℝ // 0 < κ}} {ψ : OpenPartialHomeomorph N (MassAModel o)}
    (hψ : IsAEChart (Flat.isom 2) (Minkowski 2) ψ) {x : M} (hx : x ∈ e.source)
    (hfx : f x ∈ ψ.source) :
    ∃ W : Opens M, x ∈ W ∧ (W : Set M) ⊆ e.source ∧ ∃ A : Minkowski 2 →ᵃ[ℝ] ℝ, A.linear ≠ 0 ∧
      ∀ p ∈ W, f p ∈ Sing (Flat.isom 2) (Minkowski 2) N → A (e p) = 0 := by
  have hcomp : ∀ (L : Minkowski 2 →ₗ[ℝ] ℝ), L ≠ 0 → ∀ g : Flat.isom 2,
      (L.toAffineMap.comp (g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).toAffineMap).linear ≠ 0 := by
    intro L hL g h
    refine hL (LinearMap.ext fun v => ?_)
    have := LinearMap.congr_fun h ((g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).linear.symm v)
    simpa using this
  have hsing : ∀ {p}, f p ∈ ψ.source → f p ∈ Sing (Flat.isom 2) (Minkowski 2) N →
      ψ (f p) ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) := fun hp h h' =>
    h ((hψ.mem_reg_iff hp).2 h')
  rcases o with _ | ⟨κ, hκ⟩
  · letI := E0GX.singularGX
    obtain ⟨W, hxW, hW, g, hg⟩ := e0Gauge.local_form (Y := E0) hf he hψ hx hfx
    refine ⟨W, hxW, fun p hp => (hW p hp).1, _, hcomp _ nullForm_ne_zero g, fun p hp hs => ?_⟩
    have h1 : ψ (f p) ∈ E0.axis := by rw [← E0GX.sing_eq]; exact hsing (hW p hp).2 hs
    exact (hg p hp).symm.trans (E0.rad_eq_zero.2 h1)
  · haveI : Fact (0 < κ) := ⟨hκ⟩
    letI := EAlphaGX.singularGX κ
    by_cases h2 : κ = 2 * Real.pi
    · subst h2
      refine ⟨chartSource e ⊓ ⟨f ⁻¹' ψ.source, ψ.open_source.preimage (IsAEMorphismOf.continuous hf)⟩,
        ⟨hx, hfx⟩, fun p hp => hp.1, _, hcomp _ spaceForm_ne_zero 1, fun p hp hs => ?_⟩
      have h1 : ψ (f p) ∈ Sing (Flat.isom 2) (Minkowski 2) (Massive (2 * Real.pi)) := hsing hp.2 hs
      rw [EAlphaGX.sing_eq_empty_two_pi] at h1
      exact absurd h1 (notMem_empty _)
    · obtain ⟨W, hxW, hW, g, hg⟩ := massive_local_form h2 hf he (ψ := ψ) hψ hx hfx
      refine ⟨W, hxW, fun p hp => (hW p hp).1, _, hcomp _ spaceForm_ne_zero g, fun p hp hs => ?_⟩
      have h1 : ψ (f p) ∈ singLine κ := by rw [← EAlphaGX.sing_eq h2]; exact hsing (hW p hp).2 hs
      show (g • e p).2 0 = 0
      rw [(hg p hp).2.2.1 h1]; rfl

end Models

end BranchedMorphisms

end Causal
