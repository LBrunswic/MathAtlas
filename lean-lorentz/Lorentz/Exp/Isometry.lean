import Lorentz.Exp.Manifold

/-!
# Isometric maps carry geodesics to geodesics and commute with the exponential map

`ι : (N, gN) → (M, gM)` is isometric (`Metric.IsIsometricMap`), **of class C²**, and `dι` is onto at
every point; `N` and `M` may have different model spaces.

* `Lorentz.christoffel_pullback_of_differentiableAt`: the change of the Christoffel map by a C² map
  `φ : E → E'` with `B = φ^* B'`.
* `Metric.IsIsometricMap.isGeodesicOn_comp`: `ι ∘ γ` is a geodesic if `γ` is, and
  `Metric.IsGeodesicOn.velocityOn_comp`: its velocity is `dι γ'`.
* `Metric.IsIsometricMap.exp_tangentMap`: **`exp ∘ dι = ι ∘ exp`** on the whole domain of `exp`.
* `Metric.IsIsometricMap.eventually_expAt`: `exp_{ι x} (dι v) = ι (exp_x v)` for `v` near `0`.
* `Metric.IsIsometricMap.mfderiv_surjective`: `dι` is onto in equal finite dimension.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `ι` isometric (`IsIsometricMap`, C¹) | ⚠ strengthened: `ι` of class C². The change of `Γ` uses the second derivative of `ι` |
| the same dimension | ⚠ weakened: `dι` onto; it cannot be dropped, since a curved surface of Minkowski space does not contain the lines tangent to it (not formalised) |
| the metrics of class C^n, `n ≥ 2` | ⚠ weakened: C¹ on C² for the geodesics; C² on C³ for `gM` only, in `exp_tangentMap` |
| `N`, `M` Hausdorff | ✓ carried for `M`; for `N` only in `eventually_expAt` |

## SCOPE (disclosed)

* A C¹ isometric local diffeomorphism between C² metrics should be C²; this is not proved, so C² is a
  hypothesis.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']

variable {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {ι : N → M} {gN : Metric E N} {gM : Metric E' M} {γ : ℝ → N} {J : Set ℝ}

namespace Metric

omit [IsManifold 𝓘(ℝ, E') 1 M] in
/-- The velocity of `ι ∘ γ` is `dι` of the one of `γ`. -/
theorem IsGeodesicOn.velocityOn_comp (hγ : gN.IsGeodesicOn γ J) (hJ : UniqueDiffOn ℝ J)
    (hι : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E') ι) {t : ℝ} (ht : t ∈ J) :
    velocityOn (E := E') (fun s ↦ ι (γ s)) J t =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (γ t) (velocityOn (E := E) γ J t) := by
  refine velocityOn_of_hasMFDerivWithinAt (hJ t ht) (((hι (γ t)).hasMFDerivAt.comp_hasMFDerivWithinAt t
    (hγ.hasMFDerivWithinAt hJ ht)).congr_mfderiv ?_)
  ext
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (γ t)
      (ContinuousLinearMap.toSpanSingleton ℝ (velocityOn (E := E) γ J t : E) (1 : ℝ)) =
    ContinuousLinearMap.toSpanSingleton ℝ
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (γ t) (velocityOn (E := E) γ J t) : E') (1 : ℝ)
  simp

namespace IsIsometricMap

variable (h : gN.IsIsometricMap gM ι)
include h

/-- In equal finite dimension the derivative of an isometric map is onto. -/
theorem mfderiv_surjective [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hd : Module.finrank ℝ E = Module.finrank ℝ E') (x : N) :
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x) := by
  let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x
  have hA : Function.Injective (A : E →ₗ[ℝ] E') := h.mfderiv_injective x
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hA

variable {e : OpenPartialHomeomorph N E} {e' : OpenPartialHomeomorph M E'}

theorem fderiv_chart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 M) {y : E} (hy : y ∈ e.target)
    (hy' : ι (e.symm y) ∈ e'.source) (a : E) :
    fderiv ℝ (fun z ↦ e' (ι (e.symm z))) y a = dchart e' (ι (e.symm y))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (e.symm y) (dsymm e y a)) := by
  have h1 := ((mdifferentiable_of_mem_maximalAtlas he).mdifferentiableAt_symm hy).hasMFDerivAt
  have h2 := ((h.contMDiff.mdifferentiable one_ne_zero) (e.symm y)).hasMFDerivAt
  have h3 := ((mdifferentiable_of_mem_maximalAtlas he').mdifferentiableAt hy').hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') (fun z ↦ e' (ι (e.symm z))) y _ :=
    h3.comp y (h2.comp y h1)
  rw [← mfderiv_eq_fderiv, h4.mfderiv]
  rfl

/-- The coefficients of `gN` in a chart are the pull-back of those of `gM`. -/
theorem coordIn_eq (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 M) {y : E} (hy : y ∈ e.target)
    (hy' : ι (e.symm y) ∈ e'.source) (a b : E) :
    gN.coordIn e y a b = gM.coordIn e' (e' (ι (e.symm y)))
      (fderiv ℝ (fun z ↦ e' (ι (e.symm z))) y a) (fderiv ℝ (fun z ↦ e' (ι (e.symm z))) y b) := by
  rw [h.fderiv_chart he he' hy hy', h.fderiv_chart he he' hy hy']
  exact (h.val_mfderiv (e.symm y) (dsymm e y a) (dsymm e y b)).symm.trans
    (gM.val_eq_coordIn he' hy' _ _)

variable [gN.IsStrong] [gM.IsStrong] [IsManifold 𝓘(ℝ, E) 2 N] [IsManifold 𝓘(ℝ, E') 2 M]
  (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 2 ι)
  (hs : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x))
include hι hs

/-- A C² isometric map with `dι` onto carries the geodesics of a chart to geodesics of a chart. -/
theorem isGeodesicIn_comp (hgN : gN.IsCkMetric 1) (hgM : gM.IsCkMetric 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 N) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 2 M)
    (hγ : gN.IsGeodesicIn e γ J) (hs' : MapsTo (fun s ↦ ι (γ s)) J e'.source) :
    gM.IsGeodesicIn e' (fun s ↦ ι (γ s)) J := by
  obtain ⟨hsrc, v, hv⟩ := hγ
  rw [isIntegralCurveOn_sprayIn_iff] at hv
  have he1 := mem_atlas_one_of_two he
  have he1' := mem_atlas_one_of_two he'
  set φ : E → E' := fun z ↦ e' (ι (e.symm z)) with hφ
  have hx : EqOn (fun t ↦ e' (ι (γ t))) (fun t ↦ φ (e (γ t))) J := fun t ht ↦ by
    simp only [hφ, e.left_inv (hsrc ht)]
  refine ⟨hs', fun t ↦ fderiv ℝ φ (e (γ t)) (v t), isIntegralCurveOn_sprayIn_iff.2 fun t ht ↦ ?_⟩
  have hy := e.map_source (hsrc ht)
  have hy' : ι (e.symm (e (γ t))) ∈ e'.source := by rw [e.left_inv (hsrc ht)]; exact hs' ht
  have h2 : ContDiffAt ℝ 2 φ (e (γ t)) := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_of_mem_maximalAtlas he' hy').comp (e (γ t))
      ((hι _).comp (e (γ t)) (contMDiffAt_symm_of_mem_maximalAtlas he hy)))
  have h3 := (h2.differentiableAt two_ne_zero).hasFDerivAt
  have h4 := ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨hv1, hv2⟩ := hv t ht
  have h7 := h3.comp_hasDerivWithinAt t hv1
  refine ⟨h7.congr_of_mem hx ht, ?_⟩
  refine ((h4.comp_hasDerivWithinAt t hv1).clm_apply hv2).congr_deriv ?_
  have hev : ∀ᶠ z in 𝓝 (e (γ t)), ∀ a b, gN.coordIn e z a b =
      gM.coordIn e' (φ z) (fderiv ℝ φ z a) (fderiv ℝ φ z b) := by
    have hc : ContinuousAt (fun z ↦ ι (e.symm z)) (e (γ t)) :=
      ContinuousAt.comp (hι.continuous.continuousAt) (e.continuousAt_symm hy)
    filter_upwards [e.open_target.mem_nhds hy,
      hc.preimage_mem_nhds (e'.open_source.mem_nhds hy')] with z hz hz'
    exact h.coordIn_eq he1 he1' hz hz'
  have hsurj : Function.Surjective (fderiv ℝ φ (e (γ t))) := by
    have h8 : ⇑(fderiv ℝ φ (e (γ t))) = (dchart e' (ι (e.symm (e (γ t))))) ∘
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (e.symm (e (γ t)))) ∘ (dsymm e (e (γ t))) :=
      funext (h.fderiv_chart he1 he1' hy hy')
    rw [h8]
    exact (isInvertible_dchart he1' hy').surjective.comp
      ((hs _).comp (isInvertible_dsymm he1 hy).surjective)
  have h5 := christoffel_pullback_of_differentiableAt (B' := gM.coordIn e') h2
    (hgN.differentiableAt_coordIn he hy) (hgM.differentiableAt_coordIn he' (e'.map_source hy'))
    (gM.coordIn_symm e' _) hev (gN.isInvertible_coordIn he1 hy)
    (gM.isInvertible_coordIn he1' (e'.map_source hy')) hsurj (v t) (v t)
  have h6 : e' (ι (γ t)) = φ (e (γ t)) := hx ht
  change _ + fderiv ℝ φ (e (γ t)) (-christoffel (gN.coordIn e) (e (γ t)) (v t) (v t)) =
    -christoffel (gM.coordIn e') (e' (ι (γ t))) _ _
  rw [map_neg, h5, h6]
  simp

/-- **A C² isometric map with `dι` onto carries geodesics to geodesics.** -/
theorem isGeodesicOn_comp (hgN : gN.IsCkMetric 1) (hgM : gM.IsCkMetric 1)
    (hγ : gN.IsGeodesicOn γ J) : gM.IsGeodesicOn (fun s ↦ ι (γ s)) J := fun t ht ↦ by
  obtain ⟨U, hU, hγU⟩ := hγ t ht
  obtain ⟨V, hV, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((hι.continuous.continuousAt.comp_continuousWithinAt (hγ.continuousOn t ht))
      ((chartAt E' (ι (γ t))).open_source.mem_nhds (mem_chart_source E' (ι (γ t)))))
  exact ⟨U ∩ V, inter_mem hU hV, h.isGeodesicIn_comp hι hs hgN hgM
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
    (hγU.mono (inter_subset_inter_right _ inter_subset_left)) fun s hs ↦ hVs ⟨hs.2.2, hs.1⟩⟩

/-- **`exp ∘ dι = ι ∘ exp`**, on the whole domain of the exponential map of `N`, which `dι` maps into
the one of `M`. -/
theorem exp_tangentMap [IsManifold 𝓘(ℝ, E') 3 M] [T2Space M] (hgN : gN.IsCkMetric 1)
    (hgM : gM.IsCkMetric 2) {p : TangentBundle 𝓘(ℝ, E) N} (hp : p ∈ gN.expDomain) :
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E') ι p ∈ gM.expDomain ∧
      gM.exp (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E') ι p) = ι (gN.exp p) := by
  obtain ⟨γ, hγ, rfl, h1⟩ := exists_exp_eq hp
  have h2 := (h.isGeodesicOn_comp hι hs hgN (hgM.of_le (by norm_num)) hγ).exp_eq hgM
  rw [hγ.velocityOn_comp uniqueDiffOn_Icc_zero_one (hι.mdifferentiable two_ne_zero)
    (left_mem_Icc.2 zero_le_one)] at h2
  rw [h1]
  exact h2

/-- **`exp_{ι x} (dι v) = ι (exp_x v)`** for `v` near `0`. -/
theorem eventually_expAt [IsManifold 𝓘(ℝ, E) 3 N] [IsManifold 𝓘(ℝ, E') 3 M] [T2Space N] [T2Space M]
    (hgN : gN.IsCkMetric 2) (hgM : gM.IsCkMetric 2) (x : N) : ∀ᶠ v in 𝓝 (0 : E),
      gM.expAt (ι x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) = ι (gN.expAt x v) := by
  have hx := mem_chart_source E x
  have he : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 N := IsManifold.chart_mem_maximalAtlas x
  filter_upwards [Metric.eventually_expAt hgN x] with v hv
  refine (h.exp_tangentMap hι hs (hgN.of_le (by norm_num)) hgM (p := ⟨x, v⟩)
    (exp_eq_expIn hgN he (p := (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) N)) hx ?_).1).2
  have h4 : coordVec (chartAt E x) (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) N) = (chartAt E x x, v) :=
    Prod.ext rfl (congrArg (fun L : E →L[ℝ] E ↦ L v) (dchart_chartAt x))
  rw [h4]
  exact hv.1

end IsIsometricMap

end Metric

end Lorentz
