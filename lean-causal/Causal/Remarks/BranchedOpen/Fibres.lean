import Causal.Remarks.BranchedOpen.Models

/-!
# The fibres of an a.e. `(G,X)`-morphism between `E_{≥0}`-manifolds

No ETT label is certified here. Steps of the target `T-loc-branched-open`. Let `f : M → N` be an a.e.
`(G,X)`-morphism (DEC-25) between `E_{≥0}`-manifolds.

* `fibre_of_mem_reg`: a regular point of `M` is isolated in its fibre, its image singular or not.
* `fibre_of_btz`: a BTZ point is isolated in its fibre among the BTZ points: on a slit neighbourhood of the axis
  one isometry `g` reads `f`, and it moves the points of the null line. This is not causal: causal
  monotonicity alone does not forbid `f` to be constant on a piece of the axis.
* `fibre_of_mem_sing`: a singular point is isolated in its fibre among the singular points; at a massive point two
  points of the line are chronologically related, so their images are.
* `sing_comparable`, `exists_target_chart`: near a singular point the singular points are pairwise related, and `N`
  has charts into `ℝ × ℂ` whose time separates related points: so `f(Sing M)` meets each time slice in at most
  one point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Filter Topology TopologicalSpace

namespace BranchedOpen

open BranchedMorphisms

universe u v

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]
  {C : Causality M} {C' : Causality N} {f : M → N}

/-- **Regular points are isolated in their fibre.** -/
theorem fibre_of_mem_reg (hcovN : SFALocal.MassACovered N)
    (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) {x : M}
    (hx : x ∈ Reg (Flat.isom 2) (Minkowski 2) M) : ∃ O ∈ 𝓝 x, ∀ p ∈ O, f p = f x → p = x := by
  by_cases hfx : f x ∈ Reg (Flat.isom 2) (Minkowski 2) N
  · have hxR : x ∈ regLocus (Flat.isom 2) (Minkowski 2) f := by rw [hf.regLocus_eq]; exact ⟨hx, hfx⟩
    obtain ⟨e, hxe, hfe⟩ := (isRegularOn_regLocusOf (G := Flat.isom 2)
      (aeAtlas (Flat.isom 2) (Minkowski 2) M) (aeAtlas (Flat.isom 2) (Minkowski 2) N)
      f).isLocalHomeomorphOn x hxR
    exact ⟨e.source, e.open_source.mem_nhds hxe, fun p hp h => e.injOn hp hxe (by rwa [← hfe])⟩
  obtain ⟨e, he, hxe⟩ := mem_support.1 hx
  obtain ⟨o, ψ, hψ, hfψ⟩ := hcovN (f x) hfx
  have hs : ψ (f x) ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) := fun h =>
    hfx ((hψ.mem_reg_iff hfψ).2 h)
  rcases o with _ | ⟨κ, hκ⟩
  · letI := E0GX.singularGX
    refine absurd ?_ (notMem_axis_of_mem_reg hf (ψ := ψ) hψ hx hfψ)
    rw [← E0GX.sing_eq]; exact hs
  · haveI : Fact (0 < κ) := ⟨hκ⟩
    letI := EAlphaGX.singularGX κ
    obtain ⟨hκ2, hline⟩ := SFALocal.massive_mem_sing (κ := κ) hs
    obtain ⟨W, hxW, hW, g, hg⟩ := massive_local_form hκ2 hf he (ψ := ψ) hψ hxe hfψ
    refine ⟨W, W.isOpen.mem_nhds hxW, fun p hp h => e.injOn (hW p hp).1 hxe ?_⟩
    obtain ⟨a1, -, a3⟩ := hg p hp
    obtain ⟨b1, -, b3⟩ := hg x hxW
    rw [h] at a1 a3
    exact MulAction.injective g (Prod.ext (a1.symm.trans b1) ((a3.1 hline).trans (b3.1 hline).symm))

/-! ### BTZ points -/

section BTZ

attribute [local instance] E0GX.singularGX

open Complex in
omit [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] in
/-- **A slit neighbourhood of a BTZ point** inside a given neighbourhood `P`: open, preconnected, in the source
of one chart of the maximal a.e. atlas, whose value tends to the development of the axis. -/
theorem exists_slit {e : OpenPartialHomeomorph M E0} {x : M} (hx : x ∈ e.source)
    (hax : e x ∈ E0.axis) {P : Set M} (hP : P ∈ 𝓝 x) :
    ∃ ε > 0, ∃ S : Set M, IsOpen S ∧ IsPreconnected S ∧ S.Nonempty ∧
      S ⊆ (e.trans BPrimeE0.c₀).source ∧ S ⊆ P ∧ Metric.ball (e x) ε ⊆ e.target ∩ e.symm ⁻¹' P ∧
      ∀ τ : ℝ, ((τ, (0 : ℂ)) : E0) ∈ Metric.ball (e x) ε →
        Tendsto (fun r : ℝ => e.symm ((τ, (r : ℂ)) : E0)) (𝓝[>] 0) (𝓝 (e.symm ((τ, (0 : ℂ)) : E0))) ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0, e.symm ((τ, (r : ℂ)) : E0) ∈ S ∧ 0 < r ∧
          (e.trans BPrimeE0.c₀) (e.symm ((τ, (r : ℂ)) : E0)) = E0.nullToMink (2 * τ - r, r, 0) := by
  have hxt := e.map_source hx
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds hxt)
    ((e.continuousAt_symm hxt).preimage_mem_nhds (by rwa [e.left_inv hx])))
  set T : Set E0 := Metric.ball (e x).1 ε ×ˢ (Metric.ball (0 : ℂ) ε ∩ slitPlane) with hT
  have hTb : T ⊆ Metric.ball (e x) ε := by
    rintro w ⟨h1, h2, -⟩
    have hax' : (e x).2 = 0 := hax
    rw [← ball_prod_same, hax']
    exact ⟨h1, h2⟩
  have hTo : IsOpen T := Metric.isOpen_ball.prod (Metric.isOpen_ball.inter isOpen_slitPlane)
  have hmid : (((ε / 2 : ℝ)) : ℂ) ∈ Metric.ball (0 : ℂ) ε ∩ slitPlane := by
    refine ⟨?_, ofReal_mem_slitPlane.2 (by linarith)⟩
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hTc : IsPreconnected T := by
    refine (convex_ball _ _).isPreconnected.prod ?_
    exact ((starConvex_ofReal_slitPlane (by linarith : (0 : ℝ) < ε / 2)).inter
      ((convex_ball (0 : ℂ) ε).starConvex hmid.1) |>.isPathConnected ⟨hmid.2, hmid.1⟩
      |>.isConnected.isPreconnected |> fun h => by rwa [inter_comm] at h)
  have hTt : T ⊆ e.target := fun w hw => (hb (hTb hw)).1
  refine ⟨ε, hε, e.symm '' T, e.symm.isOpen_image_of_subset_source hTo hTt,
    hTc.image _ (e.continuousOn_symm.mono hTt), 
    ⟨_, ((e x).1, (((ε / 2 : ℝ)) : ℂ)), ⟨Metric.mem_ball_self hε, hmid⟩, rfl⟩,
    ?_, ?_, hb, fun τ hτ => ⟨?_, ?_⟩⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨e.map_target (hTt hw), ?_⟩
    show e (e.symm w) ∈ E0.sector BPrimeE0.y₀
    rw [e.right_inv (hTt hw)]
    exact BPrimeE0.mem_sector_y₀.2 hw.2.2
  · rintro _ ⟨w, hw, rfl⟩
    exact (hb (hTb hw)).2
  · have h1 : Continuous fun r : ℝ => ((τ, (r : ℂ)) : E0) := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [ofReal_zero] at h2
    exact ((e.continuousAt_symm (hb hτ).1).tendsto).comp h2
  · have hτ' : τ ∈ Metric.ball (e x).1 ε := (le_max_left (dist τ (e x).1) (dist 0 (e x).2)).trans_lt hτ
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r hr hrε
    have hr' : (0 : ℝ) < r := hr
    have hrε' : r < ε := hrε
    have hrT : ((τ, (r : ℂ)) : E0) ∈ T := by
      refine ⟨hτ', ?_, ofReal_mem_slitPlane.2 hr'⟩
      show (r : ℂ) ∈ Metric.ball (0 : ℂ) ε
      rwa [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos hr']
    refine ⟨⟨_, hrT, rfl⟩, hr', ?_⟩
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e.right_inv (hTt hrT), BPrimeE0.c₀_apply,
      BPrimeE0.lift_eq]
    have h1 : E0.rad ((τ, (r : ℂ)) : E0) = r := by
      show ‖(r : ℂ)‖ = r
      rw [norm_real, Real.norm_eq_abs, abs_of_pos hr']
    have h2 : arg (((τ, (r : ℂ)) : E0)).2 = 0 := arg_ofReal_of_nonneg hr'.le
    rw [h1, h2]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- An isometry of `E^{1,2}` which gives the same time to two points of a null line identifies them. -/
theorem null_eq_of_time_eq (g : Flat.isom 2) {a b : ℝ}
    (h : (g • E0.nullToMink (a, 0, 0)).1 = (g • E0.nullToMink (b, 0, 0)).1) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this h.symm (le_of_not_ge hab)).symm
  have h1 : (minkowski 2).le ⊤ (E0.nullToMink (a, 0, 0)) (E0.nullToMink (b, 0, 0)) := by
    rw [← E0.nullCone_sub_iff_le]
    exact ⟨by simpa using hab, by simp, by simp⟩
  have h2 : (minkowski 2).le ⊤ (g • E0.nullToMink (a, 0, 0)) (g • E0.nullToMink (b, 0, 0)) :=
    (Flat.isom_strongMorphism g).le_of_mapsTo (U := ⊤) (V := ⊤) (fun _ _ => trivial) h1
  have h3 := MulAction.injective g (staticLe.eq_of_fst_eq h2 h)
  exact congrArg Prod.fst (E0.nullToMink.injective h3)

/-- The isometries reading `f` near a BTZ point sent to a BTZ point move the axis injectively. -/
theorem time_eq_of_btz_btz {z : ℝ → ℝ → E0} {g : Flat.isom 2} {τ₀ τ₁ : ℝ} {y : E0} (hy : y ∈ E0.axis)
    (hz : ∀ τ ∈ ({τ₀, τ₁} : Set ℝ), Tendsto (z τ) (𝓝[>] 0) (𝓝 y))
    (hread : ∀ τ ∈ ({τ₀, τ₁} : Set ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧
      e0Gauge₂.ρ (z τ r) = e0Gauge₂.F (g • E0.nullToMink (2 * τ - r, r, 0))) : τ₀ = τ₁ := by
  by_contra hne
  have hlim : ∀ τ ∈ ({τ₀, τ₁} : Set ℝ), ∃ b, g • E0.nullToMink (2 * τ, 0, 0) = E0.nullToMink (b, 0, 0) := by
    intro τ hτ
    have h1 : Tendsto (fun r => e0Gauge₂.ρ (z τ r)) (𝓝[>] 0) (𝓝 (e0Gauge₂.ρ y)) :=
      (e0Gauge₂.continuous_ρ.tendsto y).comp (hz τ hτ)
    have hc : Continuous fun r : ℝ => e0Gauge₂.F (g • E0.nullToMink (2 * τ - r, r, 0)) := by
      have h : Continuous E0.nullToMink := E0.nullToMink.toLinearMap.continuous_of_finiteDimensional
      exact e0Gauge₂.continuous_F.comp ((h.comp (by fun_prop)).const_smul g)
    have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h3 := tendsto_nhds_unique (h1.congr' ((hread τ hτ).mono fun r hr => hr.2)) h2
    rw [sub_zero] at h3
    obtain ⟨⟨a, b, c⟩, hw⟩ := E0.nullToMink.surjective (g • E0.nullToMink (2 * τ, 0, 0))
    rw [← hw] at h3 ⊢
    have hr0 : E0.rad y = 0 := E0.rad_eq_zero.2 hy
    have h4 : (E0.rad y, E0.rad y ^ 2 - 2 * y.1 * E0.rad y) = ((E0.nullToMink.symm (E0.nullToMink (a, b, c))).2.1,
      BPrimeE0.nullQ (E0.nullToMink.symm (E0.nullToMink (a, b, c)))) := h3
    rw [LinearEquiv.symm_apply_apply, hr0] at h4
    have hb : b = 0 := (congrArg Prod.fst h4).symm
    have hc' : (0 : ℝ) ^ 2 - 2 * y.1 * 0 = c ^ 2 - a * b := congrArg Prod.snd h4
    have hc0 : c = 0 := by
      rw [hb] at hc'
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact ⟨a, by rw [hb, hc0]⟩
  obtain ⟨b₀, h₀⟩ := hlim τ₀ (by simp)
  obtain ⟨b₁, h₁⟩ := hlim τ₁ (by simp)
  obtain ⟨μ, w, s, hμ, hg⟩ := BPrimeE0.isom_of_null_line g
    (fun h => hne (mul_left_cancel₀ two_ne_zero h)) h₀ h₁
  -- the time of the image, read off the two invariants
  have htime : ∀ τ ∈ ({τ₀, τ₁} : Set ℝ), y.1 = (2 * μ * τ + s) / 2 := by
    intro τ hτ
    have h1 : Tendsto (fun r => (z τ r).1) (𝓝[>] 0) (𝓝 y.1) := (continuous_fst.tendsto y).comp (hz τ hτ)
    have hc : Continuous fun r : ℝ =>
        (r / μ - w ^ 2 * r * μ + (μ * (2 * τ - r + w ^ 2 * r) + s)) / 2 := by fun_prop
    have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h3 := tendsto_nhds_unique (h1.congr' ((hread τ hτ).mono fun r hr => ?_)) h2
    · rw [h3]; ring
    · obtain ⟨hr, h⟩ := hr
      rw [hg] at h
      have h4 : (E0.rad (z τ r), E0.rad (z τ r) ^ 2 - 2 * (z τ r).1 * E0.rad (z τ r)) =
        ((E0.nullToMink.symm (E0.nullToMink _)).2.1, BPrimeE0.nullQ (E0.nullToMink.symm (E0.nullToMink _))) := h
      rw [LinearEquiv.symm_apply_apply] at h4
      have h5 : E0.rad (z τ r) = r / μ := congrArg Prod.fst h4
      have h6 := congrArg Prod.snd h4
      simp only [BPrimeE0.nullQ, h5] at h6
      have hrμ : r / μ ≠ 0 := (div_pos hr hμ).ne'
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hrμ) ?_
      have h7 : (w * r) ^ 2 = w ^ 2 * r * μ * (r / μ) := by field_simp
      linear_combination -h6 - h7
  have := (htime τ₀ (by simp)).symm.trans (htime τ₁ (by simp))
  refine hne (mul_left_cancel₀ hμ.ne' ?_)
  linarith

/-- **A BTZ point is isolated in its fibre among the BTZ points.** -/
theorem fibre_of_btz (hcovN : SFALocal.MassACovered N) (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f)
    {e : OpenPartialHomeomorph M E0} (he : IsAEChart (Flat.isom 2) (Minkowski 2) e) {x : M}
    (hx : x ∈ e.source) (hax : e x ∈ E0.axis) :
    ∃ O ∈ 𝓝 x, ∀ p ∈ O, p ∈ Sing (Flat.isom 2) (Minkowski 2) M → f p = f x → p = x := by
  have hfc : Continuous f := IsAEMorphismOf.continuous hf
  have hχ : e.trans BPrimeE0.c₀ ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M :=
    he.trans_chart_mem_aeAtlas BPrimeE0.c₀_mem_aeAtlas
  -- it suffices to separate the times on the axis
  suffices H : ∃ P ∈ 𝓝 x, ∀ ε > 0, ∀ S : Set M, IsOpen S → IsPreconnected S → S.Nonempty →
      S ⊆ (e.trans BPrimeE0.c₀).source → S ⊆ P → Metric.ball (e x) ε ⊆ e.target ∩ e.symm ⁻¹' P →
      (∀ τ : ℝ, ((τ, (0 : ℂ)) : E0) ∈ Metric.ball (e x) ε →
        Tendsto (fun r : ℝ => e.symm ((τ, (r : ℂ)) : E0)) (𝓝[>] 0) (𝓝 (e.symm ((τ, (0 : ℂ)) : E0))) ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0, e.symm ((τ, (r : ℂ)) : E0) ∈ S ∧ 0 < r ∧
          (e.trans BPrimeE0.c₀) (e.symm ((τ, (r : ℂ)) : E0)) = E0.nullToMink (2 * τ - r, r, 0)) →
      ∀ τ₀ τ₁ : ℝ, ((τ₀, (0 : ℂ)) : E0) ∈ Metric.ball (e x) ε → ((τ₁, (0 : ℂ)) : E0) ∈ Metric.ball (e x) ε →
        f (e.symm ((τ₀, (0 : ℂ)) : E0)) = f x → f (e.symm ((τ₁, (0 : ℂ)) : E0)) = f x → τ₀ = τ₁ by
    obtain ⟨P, hP, H⟩ := H
    obtain ⟨ε, hε, S, h1, h2, h3, h4, h5, h6, h7⟩ := exists_slit hx hax hP
    refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) ε, inter_mem (e.open_source.mem_nhds hx)
      ((e.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)), fun p hp hps hpf => ?_⟩
    have hpax : e p ∈ E0.axis := by
      rw [← E0GX.sing_eq]; exact fun h => hps ((he.mem_reg_iff hp.1).2 h)
    have hform : ∀ q ∈ E0.axis, ((q.1, (0 : ℂ)) : E0) = q := fun q hq => Prod.ext rfl (Eq.symm hq)
    refine e.injOn hp.1 hx (E0.axis_eq_of_fst_eq hpax hax ?_)
    refine H ε hε S h1 h2 h3 h4 h5 h6 h7 _ _ ?_ ?_ ?_ ?_
    · rw [hform _ hpax]; exact hp.2
    · rw [hform _ hax]; exact Metric.mem_ball_self hε
    · rw [hform _ hpax, e.left_inv hp.1, hpf]
    · rw [hform _ hax, e.left_inv hx]
  -- the limit of a reading along the slit
  have hlimit : ∀ {B : Type} [TopologicalSpace B] [T2Space B] {H : N → B} {K : Minkowski 2 → B} {S : Set M}
      {τ : ℝ}, ContinuousAt H (f x) → Continuous K → (∀ p ∈ S, H (f p) = K ((e.trans BPrimeE0.c₀) p)) →
      f (e.symm ((τ, (0 : ℂ)) : E0)) = f x →
      (Tendsto (fun r : ℝ => e.symm ((τ, (r : ℂ)) : E0)) (𝓝[>] 0) (𝓝 (e.symm ((τ, (0 : ℂ)) : E0))) ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0, e.symm ((τ, (r : ℂ)) : E0) ∈ S ∧ 0 < r ∧
          (e.trans BPrimeE0.c₀) (e.symm ((τ, (r : ℂ)) : E0)) = E0.nullToMink (2 * τ - r, r, 0)) →
      H (f x) = K (E0.nullToMink (2 * τ, 0, 0)) := by
    intro B _ _ H K S τ hH hK hS hfτ ht
    have h1 : Tendsto (fun r : ℝ => H (f (e.symm ((τ, (r : ℂ)) : E0)))) (𝓝[>] 0) (𝓝 (H (f x))) := by
      refine hH.tendsto.comp ?_
      rw [← hfτ]
      exact (hfc.tendsto _).comp ht.1
    have hc : Continuous fun r : ℝ => K (E0.nullToMink (2 * τ - r, r, 0)) := by
      have h : Continuous E0.nullToMink := E0.nullToMink.toLinearMap.continuous_of_finiteDimensional
      exact hK.comp (h.comp (by fun_prop))
    have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [sub_zero] at h2
    refine tendsto_nhds_unique (h1.congr' (ht.2.mono fun r hr => ?_)) h2
    rw [hS _ hr.1, hr.2.2]
  by_cases hfx : f x ∈ Reg (Flat.isom 2) (Minkowski 2) N
  · -- a regular image
    obtain ⟨r, hr, hxr⟩ := mem_support.1 hfx
    refine ⟨f ⁻¹' r.source, (r.open_source.preimage hfc).mem_nhds hxr, ?_⟩
    intro ε _ S hSo hSc _ hSs hSP _ hτ τ₀ τ₁ h₀ h₁ hf₀ hf₁
    obtain ⟨g, hg⟩ := exists_smul_eq_on_of_isPreconnected (G := Flat.isom 2) (e := e.trans BPrimeE0.c₀)
      (F := fun p => r (f p)) hSc hSs fun p hp => by
        have hpR : p ∈ regLocus (Flat.isom 2) (Minkowski 2) f := by
          rw [hf.regLocus_eq]
          exact ⟨mem_support.2 ⟨_, hχ, hSs hp⟩, mem_support.2 ⟨r, hr, hSP hp⟩⟩
        exact (isRegularOn_regLocusOf (G := Flat.isom 2) _ _ f).exists_smul_eq p hpR _ hχ r hr
          (hSs hp) (hSP hp)
    have key : ∀ τ : ℝ, ((τ, (0 : ℂ)) : E0) ∈ Metric.ball (e x) ε → f (e.symm ((τ, (0 : ℂ)) : E0)) = f x →
        r (f x) = g • E0.nullToMink (2 * τ, 0, 0) := fun τ h h' =>
      hlimit (H := r) (K := fun v => g • v) (r.continuousAt hxr) (continuous_const_smul g) hg h' (hτ τ h)
    have := null_eq_of_time_eq g (congrArg Prod.fst ((key τ₀ h₀ hf₀).symm.trans (key τ₁ h₁ hf₁)))
    linarith
  obtain ⟨o, ψ, hψ, hfψ⟩ := hcovN (f x) hfx
  have hs : ψ (f x) ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) := fun h =>
    hfx ((hψ.mem_reg_iff hfψ).2 h)
  refine ⟨f ⁻¹' ψ.source, (ψ.open_source.preimage hfc).mem_nhds hfψ, ?_⟩
  intro ε _ S hSo hSc hSn hSs hSP hball hτ τ₀ τ₁ h₀ h₁ hf₀ hf₁
  rcases o with _ | ⟨κ, hκ⟩
  · -- a BTZ image
    have hy : ψ (f x) ∈ E0.axis := by rw [← E0GX.sing_eq]; exact hs
    obtain ⟨g, hg⟩ := Gauge.local_form_on (Y := E0) e0Gauge₂ hf hχ hψ hSo hSc hSn hSs hSP
    have hboth : ∀ τ ∈ ({τ₀, τ₁} : Set ℝ), ((τ, (0 : ℂ)) : E0) ∈ Metric.ball (e x) ε ∧
        f (e.symm ((τ, (0 : ℂ)) : E0)) = f x := by
      rintro τ (rfl | rfl)
      exacts [⟨h₀, hf₀⟩, ⟨h₁, hf₁⟩]
    refine time_eq_of_btz_btz (z := fun τ r => ψ (f (e.symm ((τ, (r : ℂ)) : E0)))) (g := g) hy
      (fun τ ht => ?_) fun τ ht => ?_
    · have h1 := (hfc.tendsto _).comp (hτ τ (hboth τ ht).1).1
      rw [(hboth τ ht).2] at h1
      exact (ψ.continuousAt hfψ).tendsto.comp h1
    · filter_upwards [(hτ τ (hboth τ ht).1).2] with r hr
      refine ⟨hr.2.1, ?_⟩
      rw [← hr.2.2]
      exact hg _ hr.1
  · -- a massive image
    haveI : Fact (0 < κ) := ⟨hκ⟩
    letI := EAlphaGX.singularGX κ
    obtain ⟨hκ2, -⟩ := SFALocal.massive_mem_sing (κ := κ) hs
    obtain ⟨g, hg⟩ := Gauge.local_form_on (Y := Massive κ) (massiveGauge κ hκ2) hf hχ hψ hSo hSc hSn hSs hSP
    have key : ∀ τ : ℝ, ((τ, (0 : ℂ)) : E0) ∈ Metric.ball (e x) ε → f (e.symm ((τ, (0 : ℂ)) : E0)) = f x →
        (massiveGauge κ hκ2).ρ (ψ (f x)) = (massiveGauge κ hκ2).F (g • E0.nullToMink (2 * τ, 0, 0)) :=
      fun τ h h' => hlimit (H := fun n => (massiveGauge κ hκ2).ρ (ψ n))
        (K := fun v => (massiveGauge κ hκ2).F (g • v))
        ((massiveGauge κ hκ2).continuous_ρ.continuousAt.comp (ψ.continuousAt hfψ))
        ((massiveGauge κ hκ2).continuous_F.comp (continuous_const_smul g)) hg h' (hτ τ h)
    have hF := (key τ₀ h₀ hf₀).symm.trans (key τ₁ h₁ hf₁)
    have ht : (g • E0.nullToMink (2 * τ₀, 0, 0)).1 = (g • E0.nullToMink (2 * τ₁, 0, 0)).1 :=
      congrArg (fun q : ℝ × ℝ => q.1) hF
    have := null_eq_of_time_eq g ht
    linarith

end BTZ

/-! ### Relations between singular points of the source, and time coordinates of the target -/

omit [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] in
/-- Relations of a small open set of the model come from the source of the chart. -/
theorem rel_of_chartIso {X : Type*} [TopologicalSpace X] {D : Causality X}
    {e : OpenPartialHomeomorph M X} (h : ChartIso C D e) {V : Opens M} {a b : M}
    (ha : a ∈ V ⊓ chartSource e) (hb : b ∈ V ⊓ chartSource e) :
    (D.le (chartImage e (V ⊓ chartSource e)) (e a) (e b) → C.le V a b) ∧
      (D.lt (chartImage e (V ⊓ chartSource e)) (e a) (e b) → C.lt V a b) := by
  have h1 := h (V ⊓ chartSource e) inf_le_right a ha b hb
  exact ⟨fun h' => C.le_mono inf_le_left (h1.1.2 h'), fun h' => C.lt_mono inf_le_left (h1.2.2 h')⟩

/-- **Near a singular point the singular points are pairwise related in every small open set**; chronologically at
a massive point. -/
theorem sing_comparable (hcov : SFALocal.MassACovered M)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) {x : M}
    (hx : x ∈ Sing (Flat.isom 2) (Minkowski 2) M) :
    (∀ V : Opens M, x ∈ V → ∃ O ∈ 𝓝 x, ∀ a ∈ O, a ∈ Sing (Flat.isom 2) (Minkowski 2) M → ∀ b ∈ O,
      b ∈ Sing (Flat.isom 2) (Minkowski 2) M → a ≠ b → C.le V a b ∨ C.le V b a) ∧
    ((∃ e : OpenPartialHomeomorph M E0, @IsAEChart (Flat.isom 2) (Minkowski 2) _ _ _ M _ _ E0 _
        E0GX.singularGX e ∧ x ∈ e.source ∧ e x ∈ E0.axis) ∨
      ∀ V : Opens M, x ∈ V → ∃ O ∈ 𝓝 x, ∀ a ∈ O, a ∈ Sing (Flat.isom 2) (Minkowski 2) M → ∀ b ∈ O,
        b ∈ Sing (Flat.isom 2) (Minkowski 2) M → a ≠ b → C.lt V a b ∨ C.lt V b a) := by
  obtain ⟨o, e, he, hxe⟩ := hcov x hx
  have hiso := hC.2.1 o e he
  have hs : ∀ p ∈ e.source, p ∈ Sing (Flat.isom 2) (Minkowski 2) M →
      e p ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) := fun p hp hps h =>
    hps ((he.mem_reg_iff hp).2 h)
  rcases o with _ | ⟨κ, hκ⟩
  · letI := E0GX.singularGX
    have hs' : ∀ p ∈ e.source, p ∈ Sing (Flat.isom 2) (Minkowski 2) M → e p ∈ E0.axis :=
      fun p hp hps => by rw [← E0GX.sing_eq]; exact hs p hp hps
    refine ⟨fun V hV => ?_, Or.inl ⟨e, he, hxe, hs' x hxe hx⟩⟩
    obtain ⟨O, hO, h⟩ := e0_axis_comparable (hs' x hxe hx)
      (V := chartImage e (V ⊓ chartSource e)) (mem_chartImage_of_mem hxe ⟨hV, hxe⟩)
    refine ⟨e ⁻¹' O ∩ (V ⊓ chartSource e : Opens M), inter_mem ((e.continuousAt hxe).preimage_mem_nhds hO)
      ((V ⊓ chartSource e).isOpen.mem_nhds ⟨hV, hxe⟩), fun a ha has b hb hbs _ => ?_⟩
    exact (h _ ha.1 (hs' a ha.2.2 has) _ hb.1 (hs' b hb.2.2 hbs)).imp
      (rel_of_chartIso hiso ha.2 hb.2).1 (rel_of_chartIso hiso hb.2 ha.2).1
  · haveI : Fact (0 < κ) := ⟨hκ⟩
    letI := EAlphaGX.singularGX κ
    have hs' : ∀ p ∈ e.source, p ∈ Sing (Flat.isom 2) (Minkowski 2) M → e p ∈ singLine κ :=
      fun p hp hps => (SFALocal.massive_mem_sing (κ := κ) (hs p hp hps)).2
    have key : ∀ V : Opens M, x ∈ V → ∃ O ∈ 𝓝 x, ∀ a ∈ O, a ∈ Sing (Flat.isom 2) (Minkowski 2) M →
        ∀ b ∈ O, b ∈ Sing (Flat.isom 2) (Minkowski 2) M → a ≠ b → C.lt V a b ∨ C.lt V b a := by
      intro V hV
      obtain ⟨O, hO, h⟩ := massive_line_comparable (hs' x hxe hx)
        (V := chartImage e (V ⊓ chartSource e)) (mem_chartImage_of_mem hxe ⟨hV, hxe⟩)
      refine ⟨e ⁻¹' O ∩ (V ⊓ chartSource e : Opens M),
        inter_mem ((e.continuousAt hxe).preimage_mem_nhds hO)
        ((V ⊓ chartSource e).isOpen.mem_nhds ⟨hV, hxe⟩), fun a ha has b hb hbs hne => ?_⟩
      exact (h _ ha.1 (hs' a ha.2.2 has) _ hb.1 (hs' b hb.2.2 hbs)
        fun h' => hne (e.injOn ha.2.2 hb.2.2 h')).imp
        (rel_of_chartIso hiso ha.2 hb.2).2 (rel_of_chartIso hiso hb.2 ha.2).2
    refine ⟨fun V hV => ?_, Or.inr key⟩
    obtain ⟨O, hO, h⟩ := key V hV
    exact ⟨O, hO, fun a ha has b hb hbs hne => (h a ha has b hb hbs hne).imp C.le_of_lt C.le_of_lt⟩

/-- **Charts of `N` into `ℝ × ℂ` whose first component separates causally related points, and singular
points.** -/
theorem exists_target_chart (hcov : SFALocal.MassACovered N)
    (hC' : IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) massAModelCausality) (y : N) :
    ∃ χ : OpenPartialHomeomorph N (ℝ × ℂ), y ∈ χ.source ∧
      (∀ a b, C'.le (chartSource χ) a b → (χ a).1 = (χ b).1 → a = b) ∧
      (∀ a, ¬ C'.lt (chartSource χ) a a) ∧
      ∀ a ∈ χ.source, a ∈ Sing (Flat.isom 2) (Minkowski 2) N → ∀ b ∈ χ.source,
        b ∈ Sing (Flat.isom 2) (Minkowski 2) N → (χ a).1 = (χ b).1 → a = b := by
  have main : ∀ {X : Type} [TopologicalSpace X] {D : Causality X} {ψ : OpenPartialHomeomorph N X}
      {Φ : X ≃ₜ ℝ × ℂ}, ChartIso C' D ψ → TimeCoord D Φ →
      (∀ a b, C'.le (chartSource (ψ.trans Φ.toOpenPartialHomeomorph)) a b →
        (ψ.trans Φ.toOpenPartialHomeomorph a).1 = (ψ.trans Φ.toOpenPartialHomeomorph b).1 → a = b) ∧
      ∀ a, ¬ C'.lt (chartSource (ψ.trans Φ.toOpenPartialHomeomorph)) a a := by
    intro X _ D ψ Φ h hΦ
    have hsrc : chartSource (ψ.trans Φ.toOpenPartialHomeomorph) ≤ chartSource ψ := fun p hp => by
      have : p ∈ (ψ.trans Φ.toOpenPartialHomeomorph).source := hp
      rw [OpenPartialHomeomorph.trans_source] at this
      exact this.1
    refine ⟨fun a b hab e => ?_, fun a ha => ?_⟩
    · have h1 := (h _ hsrc a (C'.le_mem_left hab) b (C'.le_mem_right hab)).1.1 hab
      exact ψ.injOn (hsrc (C'.le_mem_left hab)) (hsrc (C'.le_mem_right hab))
        (hΦ.1 _ _ (D.le_mono le_top h1) e)
    · have h1 := (h _ hsrc a (C'.lt_mem_left ha) a (C'.lt_mem_left ha)).2.1 ha
      exact hΦ.2 _ (D.lt_mono le_top h1)
  by_cases hy : y ∈ Reg (Flat.isom 2) (Minkowski 2) N
  · obtain ⟨r, hr, hyr⟩ := mem_support.1 hy
    obtain ⟨Φ, hΦ⟩ := exists_timeCoord_minkowski
    obtain ⟨h1, h2⟩ := main (hC'.1 r hr) hΦ
    refine ⟨r.trans Φ.toOpenPartialHomeomorph, by simpa using hyr, h1, h2, fun a ha has => ?_⟩
    exact absurd (mem_support.2 ⟨r, hr, by simpa using ha⟩) has
  · obtain ⟨o, ψ, hψ, hyψ⟩ := hcov y hy
    obtain ⟨Φ, hΦ, hΦs⟩ := exists_timeCoord o
    obtain ⟨h1, h2⟩ := main (hC'.2.1 o ψ hψ) hΦ
    refine ⟨ψ.trans Φ.toOpenPartialHomeomorph, by simpa using hyψ, h1, h2, fun a ha has b hb hbs e => ?_⟩
    have ha' : a ∈ ψ.source := by simpa using ha
    have hb' : b ∈ ψ.source := by simpa using hb
    exact ψ.injOn ha' hb' (hΦs _ (fun h => has ((hψ.mem_reg_iff ha').2 h)) _
      (fun h => hbs ((hψ.mem_reg_iff hb').2 h)) e)

/-- **A singular point is isolated in its fibre among the singular points**, massive (its line is chronal) or BTZ
(`fibre_of_btz`). -/
theorem fibre_of_mem_sing (hcovM : SFALocal.MassACovered M) (hcovN : SFALocal.MassACovered N)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hC' : IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) massAModelCausality)
    (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) {x : M}
    (hx : x ∈ Sing (Flat.isom 2) (Minkowski 2) M) :
    ∃ O ∈ 𝓝 x, ∀ p ∈ O, p ∈ Sing (Flat.isom 2) (Minkowski 2) M → f p = f x → p = x := by
  rcases (sing_comparable hcovM hC hx).2 with ⟨e, he, hxe, hax⟩ | h
  · letI := E0GX.singularGX
    exact fibre_of_btz hcovN hf he hxe hax
  · obtain ⟨χ, hy, -, hirr, -⟩ := exists_target_chart hcovN hC' (f x)
    obtain ⟨V, hxV, -, -, hV⟩ := (weakMorphism_of_isAEMorphism hcovM hcovN hC hC' hf).local_mono x
      (chartSource χ) hy
    obtain ⟨O, hO, h⟩ := h V hxV
    refine ⟨O, hO, fun p hp hps hpf => ?_⟩
    by_contra hne
    rcases h p hp hps x (mem_of_mem_nhds hO) hx hne with h' | h'
    · have := hV h'
      rw [hpf] at this
      exact hirr _ this
    · have := hV h'
      rw [hpf] at this
      exact hirr _ this

end BranchedOpen

end Causal
