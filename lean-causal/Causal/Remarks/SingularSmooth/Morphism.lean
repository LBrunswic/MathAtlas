import Causal.Remarks.SingularSmooth
import Causal.Remarks.SingularSmooth.Coordinates
import Causal.Remarks.SingularGeneral
import Causal.Remarks.BranchedMorphisms.Covering
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The `E_{≥0}`-morphisms and the smooth structures

Programme target T-loc-singular-cbg-smooth (layer 3, `E_{≥0}`). No label of ETT is certified. The smooth structure at the singular lines is a choice `h` (`AxisChange`), made the same on both sides.

* `isLocalDiffeomorph_of_isAEMorphism`: an a.e. morphism which is a local homeomorphism is an analytic local diffeomorphism, at the massive and at the BTZ lines too, for every `h`. The reason: at a singular point it is a screw motion `(t, z) ↦ (t + s, ζz)` in the
  model coordinates (`SingularSmooth.trans_mem_maxAtlas`), and an `AxisChange` commutes with these. `diffeomorphOfIsAEMorphism`: an isomorphism is a diffeomorphism.
* **`not_mdifferentiableAt_cover`**: false for the branched morphisms. The double cover `E_{2β} → E_β` is an a.e. morphism; at no point of the massive line is it differentiable, for any `h`. In the coordinates it is `(t, z) ↦ (t, z²/|z|)`, which is even in `z` and keeps `|z|`.
  `exists_isAEMorphism_not_mdifferentiable`: an instance, `E_π → E_{π/2}`.

## SCOPE (disclosed)

* « The same `h` on both sides » is needed: for two choices the structures can differ (`exists_two_smooth_structures`), and then the identity, which is a morphism, is no diffeomorphism.
* « Analytic » is for these structures: their changes of charts are analytic (`isManifold_smoothStructure`), at the lines too.
* The counterexample asks that neither angle be `2π`: at `2π` the line is regular, and its structure is that of `E^{1,2}` whatever `h`.
* At a BTZ line no branched morphism is discussed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Causal

universe u v

namespace SingularSmooth

open SingularGeneral

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]

/-- **An a.e. isomorphism chart is analytic on its source**, singular lines included, for every choice `h` of the coordinates at the lines. -/
theorem contMDiffOn_of_isAEChart (hM : SFALocal.MassACovered M) (hN : SFALocal.MassACovered N) (h : AxisChange) {ψ : OpenPartialHomeomorph M N}
    (hψ : IsAEChart (Flat.isom 2) (Minkowski 2) ψ) :
    letI := smoothStructure hM h; letI := smoothStructure hN h
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ω ψ ψ.source := by
  letI := smoothStructure hM h; letI := smoothStructure hN h
  haveI := isManifold_smoothStructure hM h; haveI := isManifold_smoothStructure hN h
  intro x hx
  obtain ⟨a, ha, hxa⟩ := exists_mem_smoothAtlas hN h (ψ x)
  have h1 : ψ.trans a ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ω M := trans_mem_maxAtlas hM h hψ ha
  have h2 : a ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ω N := smoothAtlas_subset_maxAtlas hN h ω ha
  have hx' : x ∈ (ψ.trans a).source := by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hxa⟩
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ω (a.symm ∘ ψ.trans a) x :=
    ContMDiffAt.comp x (contMDiffAt_symm_of_mem_maximalAtlas h2 (a.map_source hxa)) (contMDiffAt_of_mem_maximalAtlas h1 hx')
  refine (h3.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(ψ.trans a).open_source.mem_nhds hx'] with y hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  exact (a.left_inv hy.2).symm

/-- An a.e. isomorphism chart as an analytic partial diffeomorphism. -/
def partialDiffeomorph (hM : SFALocal.MassACovered M) (hN : SFALocal.MassACovered N) (h : AxisChange) {ψ : OpenPartialHomeomorph M N}
    (hψ : IsAEChart (Flat.isom 2) (Minkowski 2) ψ) :
    letI := smoothStructure hM h; letI := smoothStructure hN h
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) M N ω :=
  letI := smoothStructure hM h; letI := smoothStructure hN h
  { ψ.toPartialEquiv with
    open_source := ψ.open_source
    open_target := ψ.open_target
    contMDiffOn_toFun := contMDiffOn_of_isAEChart hM hN h hψ
    contMDiffOn_invFun := contMDiffOn_of_isAEChart hN hM h hψ.symm }

/-- **An `E_{≥0}`-morphism which is a local homeomorphism is an analytic local diffeomorphism**, at the massive and at the BTZ lines too, for every choice `h` of the coordinates at the lines, the same on both sides. -/
theorem isLocalDiffeomorph_of_isAEMorphism (hM : SFALocal.MassACovered M) (hN : SFALocal.MassACovered N) (h : AxisChange) {f : M → N}
    (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) (hl : IsLocalHomeomorph f) :
    letI := smoothStructure hM h; letI := smoothStructure hN h
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ω f := by
  letI := smoothStructure hM h; letI := smoothStructure hN h
  intro x
  obtain ⟨e, hxe, he⟩ := hl x
  exact ⟨partialDiffeomorph hM hN h (isAEChart_of_isAEMorphism_of_isLocalHomeomorph hf hl he), hxe, fun y _ ↦ congrFun he y⟩

/-- An isomorphism of `E_{≥0}`-manifolds is an analytic diffeomorphism. -/
def diffeomorphOfIsAEMorphism (hM : SFALocal.MassACovered M) (hN : SFALocal.MassACovered N) (h : AxisChange) (e : M ≃ₜ N)
    (he : IsAEMorphism (Flat.isom 2) (Minkowski 2) e) :
    letI := smoothStructure hM h; letI := smoothStructure hN h
    Diffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) M N ω :=
  letI := smoothStructure hM h; letI := smoothStructure hN h
  have hc : IsAEChart (Flat.isom 2) (Minkowski 2) e.toOpenPartialHomeomorph := isAEChart_of_isAEMorphism_of_isLocalHomeomorph he e.isLocalHomeomorph rfl
  { toEquiv := e.toEquiv
    contMDiff_toFun := contMDiffOn_univ.1 (contMDiffOn_of_isAEChart hM hN h hc)
    contMDiff_invFun := contMDiffOn_univ.1 (contMDiffOn_of_isAEChart hN hM h hc.symm) }

/-! ### The branched morphisms are not differentiable at the branch line -/

section Branched

open BranchedMorphisms MassAModelsInstance

attribute [local instance] EAlphaGX.singularGX

variable {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]

omit [Fact (0 < α)] in
/-- The double cover in the coordinates `(t, z)`: `z ↦ z²/|z|`. -/
theorem coneCoord_coverCone (h : α = ((2 : ℕ) : ℝ) * β) (y : Cone α) : coneCoord (coverCone h y) = coneCoord y ^ 2 / ‖coneCoord y‖ := by
  obtain ⟨p, hp⟩ := Cone.mk_surjective y
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective p.θ
  have hβ : (0 : ℝ) < β := Fact.out
  rw [← hp, coverCone_mk, coneCoord_mk, coneCoord_mk, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg p.r_nonneg]
  change (p.r : ℂ) * (AddCircle.toCircle (angMap h p.θ) : ℂ) = _
  rw [← hs]
  change (p.r : ℂ) * (AddCircle.toCircle ((s : ℝ) : AddCircle β) : ℂ) = (_ * (AddCircle.toCircle ((s : ℝ) : AddCircle α) : ℂ)) ^ 2 / _
  rw [toCircle_coe, toCircle_coe, mul_pow, ← Complex.exp_nat_mul]
  rcases eq_or_ne p.r 0 with h0 | h0
  · simp [h0]
  · have h' : (p.r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
    have h2 : (2 * π / β * s : ℝ) * Complex.I = ((2 : ℕ) : ℂ) * ((2 * π / α * s : ℝ) * Complex.I) := by
      have : (2 * π / β * s : ℝ) = 2 * (2 * π / α * s) := by rw [h]; push_cast; field_simp
      rw [this]; push_cast; ring
    rw [h2]; field_simp

/-- **An even function with `|f v| = |v|` is not differentiable at `0`.** -/
theorem not_differentiableAt_of_even {f : ℂ → ℂ} (he : ∀ v, f (-v) = f v) (hn : ∀ v, ‖f v‖ = ‖v‖) : ¬ DifferentiableAt ℝ f 0 := by
  intro hd
  have h1 := hd.hasFDerivAt
  have h2 : HasFDerivAt f (-(fderiv ℝ f 0)) 0 := by
    have h3 : HasFDerivAt (fun v : ℂ ↦ f (-v)) ((fderiv ℝ f 0).comp (-ContinuousLinearMap.id ℝ ℂ)) 0 :=
      HasFDerivAt.comp (0 : ℂ) (by simpa using h1) (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).neg
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ (he v).symm)).congr_fderiv ?_
    ext v; simp
  have h0 : fderiv ℝ f 0 = 0 := by
    have h3 := h1.unique h2
    have h4 : (2 : ℝ) • fderiv ℝ f 0 = 0 := by
      rw [two_smul]; nth_rw 1 [h3]; simp
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  rw [h0] at h1
  have hf0 : f 0 = 0 := norm_eq_zero.1 (by rw [hn, norm_zero])
  have h3 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 h1).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  simp only [zero_add, hf0, sub_zero, zero_apply, hn] at h3
  have h4 : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  obtain ⟨s, h5, h6⟩ := ((h4.eventually h3).and self_mem_nhdsWithin).exists
  have h6' : (0 : ℝ) < s := h6
  rw [Complex.norm_real, Real.norm_of_nonneg h6'.le] at h5
  linarith

/-- The double cover of cones as a map of the coordinates `(t, z)`. -/
def dbl (p : ℝ × ℂ) : ℝ × ℂ := (p.1, p.2 ^ 2 / ‖p.2‖)

theorem dbl_neg (t : ℝ) (z : ℂ) : dbl (t, -z) = dbl (t, z) := by simp [dbl]

/-- Read in changed coordinates `h`, it is even and keeps the norm of the second coordinate. -/
theorem not_differentiableAt_dbl (h : AxisChange) (t : ℝ) : ¬ DifferentiableAt ℝ (h.toHomeo ∘ dbl ∘ h.toHomeo.symm) ((t, 0) : ℝ × ℂ) := by
  intro hd
  set g : ℝ × ℂ → ℝ × ℂ := h.toHomeo ∘ dbl ∘ h.toHomeo.symm with hg
  have hrot : ∀ (ζ : ℂ), ‖ζ‖ = 1 → ∀ p : ℝ × ℂ, h.toHomeo (p.1, ζ * p.2) = ((h.toHomeo p).1, ζ * (h.toHomeo p).2) := fun ζ hζ p ↦ by
    simpa using h.map_screw 0 ζ hζ p
  refine not_differentiableAt_of_even (f := fun v ↦ (g (t, v)).2) (fun v ↦ ?_) (fun v ↦ ?_)
    ((DifferentiableAt.comp (0 : ℂ) (f := fun v : ℂ ↦ ((t, v) : ℝ × ℂ)) hd ((differentiableAt_const t).prodMk differentiableAt_id)).snd)
  · -- even
    have h1 : h.toHomeo.symm (t, -v) = ((h.toHomeo.symm (t, v)).1, -(h.toHomeo.symm (t, v)).2) := by
      rw [Homeomorph.symm_apply_eq]
      have := hrot (-1) (by simp) (h.toHomeo.symm (t, v))
      rw [neg_one_mul, neg_one_mul, Homeomorph.apply_symm_apply] at this
      exact this.symm
    change (h.toHomeo (dbl (h.toHomeo.symm (t, -v)))).2 = (h.toHomeo (dbl (h.toHomeo.symm (t, v)))).2
    rw [h1, dbl_neg]
  · -- norm
    set p := h.toHomeo.symm (t, v) with hp
    have hv : h.toHomeo p = (t, v) := h.toHomeo.apply_symm_apply _
    change ‖(h.toHomeo (dbl p)).2‖ = ‖v‖
    rcases eq_or_ne p.2 0 with h0 | h0
    · have h1 : dbl p = p := Prod.ext rfl (by simp [dbl, h0])
      rw [h1, hv]
    · have hn : (‖p.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
      have hζ : ‖p.2 / (‖p.2‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
      have h1 : dbl p = (p.1, p.2 / (‖p.2‖ : ℂ) * p.2) := Prod.ext rfl (by simp only [dbl]; ring)
      rw [h1, hrot _ hζ p, hv, norm_mul, hζ, one_mul]

omit [Fact (0 < α)] in
theorem mk_ne_twoPi (hα : 0 < α) (h : α ≠ 2 * π) : (some ⟨α, hα⟩ : Option {κ : ℝ // 0 < κ}) ≠ some twoPi := fun h' ↦ h (congrArg Subtype.val (Option.some.inj h'))

/-- **A branched `E_{≥0}`-morphism is not smooth**: `E_{2β} → E_β`, `(t, r, θ) ↦ (t, r, θ mod β)`, `β ≠ 2π`, `2β ≠ 2π`, is an a.e. morphism, and it is not differentiable at any point of the massive line, whatever the choice `h` of the coordinates at the lines,
the same on both sides. So « local homeomorphism » cannot be dropped in `isLocalDiffeomorph_of_isAEMorphism`. -/
theorem not_mdifferentiableAt_cover (h : α = ((2 : ℕ) : ℝ) * β) (hα : α ≠ 2 * π) (hβ : β ≠ 2 * π) (hcα : SFALocal.MassACovered (Massive α)) (hcβ : SFALocal.MassACovered (Massive β))
    (c : AxisChange) (t : ℝ) :
    letI := smoothStructure hcα c; letI := smoothStructure hcβ c
    IsAEMorphism (Flat.isom 2) (Minkowski 2) (cover h) ∧ ¬ MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (cover h) ((t, Cone.apex) : Massive α) := by
  letI := smoothStructure hcα c; letI := smoothStructure hcβ c
  haveI := isManifold_smoothStructure hcα c; haveI := isManifold_smoothStructure hcβ c
  refine ⟨isAEMorphism_cover h, fun hd ↦ ?_⟩
  have hα0 : (0 : ℝ) < α := Fact.out
  have hβ0 : (0 : ℝ) < β := Fact.out
  let a : OpenPartialHomeomorph (Massive α) (ℝ × ℂ) := ((massiveCoord α).trans c.toHomeo).toOpenPartialHomeomorph
  let b : OpenPartialHomeomorph (Massive β) (ℝ × ℂ) := ((massiveCoord β).trans c.toHomeo).toOpenPartialHomeomorph
  have ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ω (Massive α) := smoothAtlas_subset_maxAtlas hcα c ω
    (Or.inr ⟨some ⟨α, hα0⟩, OpenPartialHomeomorph.refl _, mk_ne_twoPi hα0 hα, isAEChart_refl, by ext <;> simp [a, modelChart, modelCoord]⟩)
  have hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ω (Massive β) := smoothAtlas_subset_maxAtlas hcβ c ω
    (Or.inr ⟨some ⟨β, hβ0⟩, OpenPartialHomeomorph.refl _, mk_ne_twoPi hβ0 hβ, isAEChart_refl, by ext <;> simp [b, modelChart, modelCoord]⟩)
  set y : Massive α := (t, Cone.apex) with hy
  have hay : ∃ t', a y = (t', 0) := ⟨(a y).1, Prod.ext rfl ((c.snd_eq_zero _).2 (coneCoord_eq_zero.2 rfl))⟩
  obtain ⟨t', ht'⟩ := hay
  refine not_differentiableAt_dbl c t' ?_
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (b ∘ cover h ∘ a.symm) (a y) := by
    have hs : a.symm (a y) = y := a.left_inv trivial
    refine MDifferentiableAt.comp _ ((contMDiffAt_of_mem_maximalAtlas hb trivial).mdifferentiableAt (by simp)) (MDifferentiableAt.comp _ ?_
      ((contMDiffAt_symm_of_mem_maximalAtlas ha trivial).mdifferentiableAt (by simp)))
    rwa [hs]
  rw [ht'] at h1
  refine (mdifferentiableAt_iff_differentiableAt.1 h1).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  change c.toHomeo (dbl (c.toHomeo.symm p)) = c.toHomeo (massiveCoord β (cover h ((massiveCoord α).symm (c.toHomeo.symm p))))
  congr 1
  set q := c.toHomeo.symm p
  have h2 : massiveCoord α ((massiveCoord α).symm q) = q := (massiveCoord α).apply_symm_apply q
  refine Prod.ext ?_ ?_
  · exact (congrArg Prod.fst h2).symm
  · change _ = coneCoord (coverCone h ((massiveCoord α).symm q).2)
    rw [coneCoord_coverCone, show coneCoord ((massiveCoord α).symm q).2 = q.2 from congrArg Prod.snd h2]
    rfl

/-- An instance: `E_π → E_{π/2}`. -/
theorem exists_isAEMorphism_not_mdifferentiable (c : AxisChange) : ∃ (M N : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace N) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) M)
    (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) N) (hM : SFALocal.MassACovered M) (hN : SFALocal.MassACovered N) (f : M → N),
    IsAEMorphism (Flat.isom 2) (Minkowski 2) f ∧ letI := smoothStructure hM c; letI := smoothStructure hN c; ∃ x, ¬ MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) f x := by
  have hp := Real.pi_pos
  haveI : Fact (0 < π) := ⟨hp⟩
  haveI : Fact (0 < π / 2) := ⟨by positivity⟩
  have hcov : ∀ (κ : ℝ) [hκ : Fact (0 < κ)], SFALocal.MassACovered (Massive κ) := fun κ hκ ↦
    ((isMassSpacetime_model_iff (some ⟨κ, hκ.out⟩) (Ici 0)).2 (Or.inl (SFALocal.angle_nonneg _))).covered.massACovered
  have h := not_mdifferentiableAt_cover (α := π) (β := π / 2) (by push_cast; ring) (by linarith) (by linarith) (hcov π) (hcov (π / 2)) c 0
  exact ⟨_, _, _, _, _, _, hcov π, hcov (π / 2), _, h.1, _, h.2⟩

end Branched

end SingularSmooth

end Causal
