import Lorentz.Geodesic.Spray

/-!
# Geodesics of a Lorentzian metric

A curve `γ : ℝ → M` is a geodesic on `J` when, near each `t ∈ J`, it solves the geodesic equation in
the preferred chart at `γ t` (`Metric.IsGeodesicOn`). The equation does not depend on the chart.

* `Metric.IsGeodesicIn e γ J`: `γ` maps `J` into the source of the chart `e` and `(e ∘ γ, v)` is, for
  some `v`, an integral curve of the spray `Metric.sprayIn e` on `J`. `Metric.isGeodesicIn_iff`:
  `v` is the velocity of `γ` read in `e`.
* `Metric.isGeodesicIn_iff_of_mapsTo`: **the equation in one chart is the equation in another**.
  `Metric.isGeodesicOn_iff_isGeodesicIn`, `Metric.isGeodesicOn_iff_forall_chart`: a geodesic solves
  the equation in every chart of the C² atlas.
* `Metric.exists_isGeodesicOn`, `Metric.IsGeodesicOn.eqOn`: existence near a time, for every initial
  position and velocity, and uniqueness on every interval.
* `Metric.isGeodesicIn_geodesicFlowIn`, `Metric.IsGeodesicIn.eq_geodesicFlowIn`: the geodesics in the
  chart `e` are given by the C^{n-1} flow `Metric.geodesicFlowIn e`.
* `Metric.IsGeodesicOn.comp_affine`, `Metric.velocityOn_comp_affine`: affine reparametrisation.
* `Metric.IsGeodesicOn.contMDiffOn`: a geodesic is C².

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `E` finite-dimensional | ⚠ weakened: `g.IsStrong` |
| a C² metric on a C³ manifold | ⚠ weakened to C¹ on C² for the independence of the chart, the reparametrisation and the regularity; ✓ carried for existence and uniqueness |
| `M` Hausdorff | used by the uniqueness on `M` only |

## SCOPE (disclosed)

* `J` is any set of times. Velocities are derivatives within `J`, one-sided at its ends, so the
  statements that speak of the velocity ask for `UniqueDiffOn ℝ J`, which an interval with two points
  has, or for an interval. On `J = {t}` every curve is a geodesic.
* The maximal geodesic, defined on the largest interval, is not constructed; `IsGeodesicOn.eqOn` is
  what its construction needs.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

/-! ### Two facts on curves in a normed space -/

section Aux

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Two integral curves on an interval that agree at one time agree. -/
theorem eqOn_of_isIntegralCurveOn {f : G → G} {U : Set G} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {c c' : ℝ → G} {J : Set ℝ} (hJ : J.OrdConnected) {a : ℝ} (ha : a ∈ J)
    (hc : IsIntegralCurveOn c (fun _ ↦ f) J) (hc' : IsIntegralCurveOn c' (fun _ ↦ f) J)
    (hcU : MapsTo c J U) (hcU' : MapsTo c' J U) (h : c a = c' a) : EqOn c c' J := by
  have hI : ((fun s ↦ s + a) ⁻¹' J).OrdConnected := hJ.preimage_mono fun _ _ h ↦ by gcongr
  have key : ∀ b : ℝ → G, IsIntegralCurveOn b (fun _ ↦ f) J →
      IsIntegralCurveOn (fun s ↦ b (s + a)) (fun _ ↦ f) ((fun s ↦ s + a) ⁻¹' J) := by
    intro b hb s hs
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ s + a) 1 ((fun s ↦ s + a) ⁻¹' J) s :=
      ((hasDerivAt_id s).add_const a).hasDerivWithinAt
    simpa [Function.comp_def] using HasDerivWithinAt.scomp s (hb _ hs) h1 (mapsTo_preimage _ _)
  intro t ht
  have h0 : (0 : ℝ) ∈ (fun s ↦ s + a) ⁻¹' J := by simpa using ha
  have ht' : t - a ∈ (fun s ↦ s + a) ⁻¹' J := by simpa using ht
  have h1 := (ODE.flow_eq_of_isIntegralCurveOn hU hf hI h0 (key c hc) (fun s hs ↦ hcU hs) ht').2
  have h2 := (ODE.flow_eq_of_isIntegralCurveOn hU hf hI h0 (key c' hc') (fun s hs ↦ hcU' hs) ht').2
  simp only [zero_add, sub_add_cancel] at h1 h2
  rw [← h1, ← h2, h]

/-- An interval of `ℝ` has at most one point, or unique derivatives. -/
theorem subsingleton_or_uniqueDiffOn {J : Set ℝ} (hJ : J.OrdConnected) :
    J.Subsingleton ∨ UniqueDiffOn ℝ J := by
  rcases J.subsingleton_or_nontrivial with h | h
  · exact .inl h
  · have hc : Convex ℝ J := hJ.convex
    exact .inr (uniqueDiffOn_convex hc (hc.nontrivial_iff_nonempty_interior.1 h))

theorem hasDerivWithinAt_of_subsingleton {c : ℝ → G} {w : G} {J : Set ℝ} (hJ : J.Subsingleton)
    (t : ℝ) : HasDerivWithinAt c w J t :=
  HasFDerivWithinAt.of_subsingleton hJ

end Aux

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

/-! ### The velocity of a curve, in the manifold and in a chart -/

section Velocity

variable {e : OpenPartialHomeomorph M E} {γ γ' : ℝ → M} {J U : Set ℝ} {t : ℝ}

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The velocity at `t` of a curve on `J`, one-sided at the ends. `Lorentz.velocity` is the case
`J = [0, 1]` (`velocityOn_Icc`). -/
def velocityOn (γ : ℝ → M) (J : Set ℝ) (t : ℝ) : TangentSpace 𝓘(ℝ, E) (γ t) :=
  mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ J t (1 : ℝ)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem velocityOn_Icc (γ : ℝ → M) (t : ℝ) :
    velocityOn (E := E) γ (Icc 0 1) t = velocity (E := E) γ t := rfl

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem velocityOn_inter (hU : U ∈ 𝓝 t) :
    velocityOn (E := E) γ (J ∩ U) t = velocityOn (E := E) γ J t := by
  unfold velocityOn
  rw [mfderivWithin_inter hU]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The velocity read in the chart `e`. -/
def velocityIn (e : OpenPartialHomeomorph M E) (γ : ℝ → M) (J : Set ℝ) (t : ℝ) : E :=
  dchart e (γ t) (velocityOn (E := E) γ J t)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem velocityIn_inter (hU : U ∈ 𝓝 t) :
    velocityIn e γ (J ∩ U) t = velocityIn e γ J t := by
  unfold velocityIn
  rw [velocityOn_inter hU]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The derivative of a curve given by its coordinates. -/
theorem hasMFDerivWithinAt_of_chart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (ht : t ∈ J)
    (hs : MapsTo γ J e.source) {w : E} (h : HasDerivWithinAt (fun s ↦ e (γ s)) w J t) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ J t
      (ContinuousLinearMap.toSpanSingleton ℝ (dsymm e (e (γ t)) w)) := by
  have h1 := ((mdifferentiable_of_mem_maximalAtlas he).mdifferentiableAt_symm
    (e.map_source (hs ht))).hasMFDerivAt
  have h2 := h1.comp_hasMFDerivWithinAt t h.hasFDerivWithinAt.hasMFDerivWithinAt
  have h3 := h2.congr_of_eventuallyEq (f₁ := γ)
    (eventually_mem_nhdsWithin.mono fun s hs' ↦ (e.left_inv (hs hs')).symm)
    (e.left_inv (hs ht)).symm
  refine h3.congr_mfderiv ?_
  ext
  change dsymm e (e (γ t)) (ContinuousLinearMap.toSpanSingleton ℝ w (1 : ℝ)) =
    ContinuousLinearMap.toSpanSingleton ℝ (dsymm e (e (γ t)) w) (1 : ℝ)
  simp

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem velocityOn_of_hasMFDerivWithinAt (hJ : UniqueDiffWithinAt ℝ J t) {w : E}
    (h : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ J t (ContinuousLinearMap.toSpanSingleton ℝ w)) :
    (velocityOn (E := E) γ J t : E) = w := by
  unfold velocityOn
  erw [h.mfderivWithin hJ.uniqueMDiffWithinAt]
  change ContinuousLinearMap.toSpanSingleton ℝ w (1 : ℝ) = w
  simp

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The velocity read in a chart is the derivative of the coordinates. -/
theorem velocityIn_eq (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hJ : UniqueDiffWithinAt ℝ J t) (ht : t ∈ J) (hs : MapsTo γ J e.source) {w : E}
    (h : HasDerivWithinAt (fun s ↦ e (γ s)) w J t) : velocityIn e γ J t = w := by
  have h1 := velocityOn_of_hasMFDerivWithinAt hJ (hasMFDerivWithinAt_of_chart he ht hs h)
  have h2 := dchart_comp_dsymm he (e.map_source (hs ht))
  rw [e.left_inv (hs ht)] at h2
  unfold velocityIn
  erw [h1]
  exact congrArg (fun L : E →L[ℝ] E ↦ L w) h2

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem dsymm_velocityIn (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hs : γ t ∈ e.source) :
    dsymm e (e (γ t)) (velocityIn e γ J t) = (velocityOn (E := E) γ J t : E) :=
  congrArg (fun L : E →L[ℝ] E ↦ L (velocityOn (E := E) γ J t)) (dsymm_comp_dchart he hs)

/-- The metric on the velocity, read in a chart. -/
theorem val_velocityOn (g : Metric E M) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hs : γ t ∈ e.source) :
    g.val (γ t) (velocityOn γ J t) (velocityOn γ J t) =
      g.coordIn e (e (γ t)) (velocityIn e γ J t) (velocityIn e γ J t) :=
  g.val_eq_coordIn he hs _ _

end Velocity

/-! ### The geodesic equation in a chart -/

variable (g : Metric E M) {e e' : OpenPartialHomeomorph M E} {γ γ' : ℝ → M} {J J' U : Set ℝ}

/-- `γ` solves the **geodesic equation in the chart `e`** on `J`: it stays in the source of `e`, and
`(e ∘ γ, v)` is an integral curve of the spray for some `v`, which is the velocity
(`isGeodesicIn_iff`). -/
def IsGeodesicIn (e : OpenPartialHomeomorph M E) (γ : ℝ → M) (J : Set ℝ) : Prop :=
  MapsTo γ J e.source ∧
    ∃ v : ℝ → E, IsIntegralCurveOn (fun t ↦ (e (γ t), v t)) (fun _ ↦ g.sprayIn e) J

/-- `γ` is a **geodesic** on `J`: near each `t ∈ J` it solves the geodesic equation in the preferred
chart at `γ t`. By `isGeodesicOn_iff_forall_chart` it then does in every chart. -/
def IsGeodesicOn (γ : ℝ → M) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∃ U ∈ 𝓝 t, g.IsGeodesicIn (chartAt E (γ t)) γ (J ∩ U)

variable {g}

theorem isIntegralCurveOn_sprayIn_iff {x v : ℝ → E} :
    IsIntegralCurveOn (fun t ↦ (x t, v t)) (fun _ ↦ g.sprayIn e) J ↔
      ∀ t ∈ J, HasDerivWithinAt x (v t) J t ∧
        HasDerivWithinAt v (-g.christoffelIn e (x t) (v t) (v t)) J t :=
  forall₂_congr fun _ _ ↦ ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun h ↦ h.1.prodMk h.2⟩

theorem IsGeodesicIn.mono (h : g.IsGeodesicIn e γ J) (hJ : J' ⊆ J) : g.IsGeodesicIn e γ J' :=
  ⟨h.1.mono_left hJ, h.2.imp fun _ hv t ht ↦ (hv t (hJ ht)).mono hJ⟩

theorem IsGeodesicOn.mono (h : g.IsGeodesicOn γ J) (hJ : J' ⊆ J) : g.IsGeodesicOn γ J' :=
  fun t ht ↦ (h t (hJ ht)).imp fun _ hU ↦ ⟨hU.1, hU.2.mono (inter_subset_inter_left _ hJ)⟩

theorem IsGeodesicIn.continuousOn (h : g.IsGeodesicIn e γ J) : ContinuousOn γ J := by
  obtain ⟨hs, v, hv⟩ := h
  have h1 : ContinuousOn (fun t ↦ e (γ t)) J := fun t ht ↦
    (isIntegralCurveOn_sprayIn_iff.1 hv t ht).1.continuousWithinAt
  exact (e.continuousOn_symm.comp h1 fun t ht ↦ e.map_source (hs ht)).congr
    fun t ht ↦ (e.left_inv (hs ht)).symm

theorem IsGeodesicOn.continuousOn (h : g.IsGeodesicOn γ J) : ContinuousOn γ J := fun t ht ↦ by
  obtain ⟨U, hU, hγ⟩ := h t ht
  exact (continuousWithinAt_inter hU).1 (hγ.continuousOn t ⟨ht, mem_of_mem_nhds hU⟩)

theorem IsGeodesicIn.congr (h : g.IsGeodesicIn e γ J) (hγ : EqOn γ' γ J) :
    g.IsGeodesicIn e γ' J := by
  refine ⟨fun t ht ↦ hγ ht ▸ h.1 ht, h.2.imp fun v hv ↦ isIntegralCurveOn_sprayIn_iff.2
    fun t ht ↦ ?_⟩
  have h1 := isIntegralCurveOn_sprayIn_iff.1 hv t ht
  have h2 : EqOn (fun s ↦ e (γ' s)) (fun s ↦ e (γ s)) J := fun s hs ↦ congrArg e (hγ hs)
  rw [hγ ht]
  exact ⟨h1.1.congr_of_mem h2 ht, h1.2⟩

/-- **The geodesic equation in a chart, for the velocity of the curve**: `x' = v`,
`v' = -Γ_x(v, v)` for `x = e ∘ γ` and `v` the velocity read in `e`. -/
theorem isGeodesicIn_iff (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hJ : UniqueDiffOn ℝ J) :
    g.IsGeodesicIn e γ J ↔ MapsTo γ J e.source ∧ ∀ t ∈ J,
      HasDerivWithinAt (fun s ↦ e (γ s)) (velocityIn e γ J t) J t ∧
      HasDerivWithinAt (velocityIn e γ J)
        (-g.christoffelIn e (e (γ t)) (velocityIn e γ J t) (velocityIn e γ J t)) J t := by
  refine ⟨fun ⟨hs, v, hv⟩ ↦ ⟨hs, ?_⟩, fun h ↦ ⟨h.1, _, isIntegralCurveOn_sprayIn_iff.2 h.2⟩⟩
  rw [isIntegralCurveOn_sprayIn_iff] at hv
  have h1 : EqOn (velocityIn e γ J) v J := fun t ht ↦ velocityIn_eq he (hJ t ht) ht hs (hv t ht).1
  intro t ht
  rw [h1 ht]
  exact ⟨(hv t ht).1, (hv t ht).2.congr_of_mem h1 ht⟩

/-- A curve that solves the equation in `e` near every time solves it. -/
theorem isGeodesicIn_of_locally (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hJ : UniqueDiffOn ℝ J) (h : ∀ t ∈ J, ∃ U ∈ 𝓝 t, g.IsGeodesicIn e γ (J ∩ U)) :
    g.IsGeodesicIn e γ J := by
  rw [isGeodesicIn_iff he hJ]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨U, hU, hγ⟩ := h t ht
    exact hγ.1 ⟨ht, mem_of_mem_nhds hU⟩
  · obtain ⟨U', hU', hγ⟩ := h t ht
    obtain ⟨U, hUU', hU, htU⟩ := mem_nhds_iff.1 hU'
    have h1 := ((isGeodesicIn_iff he (hJ.inter hU)).1
      (hγ.mono (inter_subset_inter_right _ hUU'))).2 t ⟨ht, htU⟩
    have h2 : EqOn (velocityIn e γ (J ∩ U)) (velocityIn e γ J) (J ∩ U) := fun s hs ↦
      velocityIn_inter (hU.mem_nhds hs.2)
    rw [h2 ⟨ht, htU⟩] at h1
    exact ⟨(hasDerivWithinAt_inter (hU.mem_nhds htU)).1 h1.1,
      (hasDerivWithinAt_inter (hU.mem_nhds htU)).1
        (h1.2.congr_of_mem h2.symm ⟨ht, htU⟩)⟩

/-! ### Independence of the chart -/

section Change

variable [g.IsStrong] [IsManifold 𝓘(ℝ, E) 2 M]

/-- **Independence of the chart**: a curve that solves the geodesic equation in one chart solves it
in every other one that contains it. -/
theorem IsGeodesicIn.change (hg : g.IsCkMetric 1) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) (h : g.IsGeodesicIn e γ J)
    (hs' : MapsTo γ J e'.source) : g.IsGeodesicIn e' γ J := by
  obtain ⟨hs, v, hv⟩ := h
  rw [isIntegralCurveOn_sprayIn_iff] at hv
  set φ : E → E := fun z ↦ e' (e.symm z) with hφ
  have hx : EqOn (fun t ↦ e' (γ t)) (fun t ↦ φ (e (γ t))) J := fun t ht ↦ by
    simp only [hφ, e.left_inv (hs ht)]
  refine ⟨hs', fun t ↦ fderiv ℝ φ (e (γ t)) (v t), isIntegralCurveOn_sprayIn_iff.2 fun t ht ↦ ?_⟩
  have hy := e.map_source (hs ht)
  have hy' : e.symm (e (γ t)) ∈ e'.source := by rw [e.left_inv (hs ht)]; exact hs' ht
  have h2 : ContDiffAt ℝ 2 φ (e (γ t)) := contDiffAt_change he he' hy hy'
  have h3 := (h2.differentiableAt two_ne_zero).hasFDerivAt
  have h4 := ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨hv1, hv2⟩ := hv t ht
  have h7 := h3.comp_hasDerivWithinAt t hv1
  refine ⟨h7.congr_of_mem hx ht, ?_⟩
  refine ((h4.comp_hasDerivWithinAt t hv1).clm_apply hv2).congr_deriv ?_
  have h5 := christoffelIn_change hg he he' hy hy' (v t) (v t)
  have h6 : e' (γ t) = φ (e (γ t)) := hx ht
  rw [map_neg, h5, ← hφ, h6]
  simp [hφ]

/-- A curve in the sources of two charts solves the equation in one if and only if it does in the
other. -/
theorem isGeodesicIn_iff_of_mapsTo (hg : g.IsCkMetric 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) (hs : MapsTo γ J e.source)
    (hs' : MapsTo γ J e'.source) : g.IsGeodesicIn e γ J ↔ g.IsGeodesicIn e' γ J :=
  ⟨fun h ↦ h.change hg he he' hs', fun h ↦ h.change hg he' he hs⟩

theorem IsGeodesicIn.isGeodesicOn (hg : g.IsCkMetric 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) (h : g.IsGeodesicIn e γ J) :
    g.IsGeodesicOn γ J := fun t ht ↦ by
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (h.continuousOn t ht ((chartAt E (γ t)).open_source.mem_nhds (mem_chart_source E (γ t))))
  exact ⟨U, hU, (h.mono inter_subset_left).change hg he (IsManifold.chart_mem_maximalAtlas _)
    fun s hs ↦ hUs ⟨hs.2, hs.1⟩⟩

/-- **A curve in the source of a chart is a geodesic if and only if it solves the geodesic equation
in this chart.** -/
theorem isGeodesicOn_iff_isGeodesicIn (hg : g.IsCkMetric 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) (hJ : UniqueDiffOn ℝ J)
    (hs : MapsTo γ J e.source) : g.IsGeodesicOn γ J ↔ g.IsGeodesicIn e γ J := by
  refine ⟨fun h ↦ isGeodesicIn_of_locally (mem_atlas_one_of_two he) hJ fun t ht ↦ ?_,
    fun h ↦ h.isGeodesicOn hg he⟩
  obtain ⟨U, hU, hγ⟩ := h t ht
  exact ⟨U, hU, hγ.change hg (IsManifold.chart_mem_maximalAtlas _) he
    (hs.mono_left inter_subset_left)⟩

/-- **A geodesic solves the geodesic equation in every chart** of the C² atlas, where it is in its
source; and one whose restrictions to the charts do is a geodesic. -/
theorem isGeodesicOn_iff_forall_chart (hg : g.IsCkMetric 1) (hJ : UniqueDiffOn ℝ J) :
    g.IsGeodesicOn γ J ↔ ContinuousOn γ J ∧ ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M,
      g.IsGeodesicIn e γ (J ∩ γ ⁻¹' e.source) := by
  refine ⟨fun h ↦ ⟨h.continuousOn, fun e he ↦ ?_⟩, fun ⟨hc, h⟩ t ht ↦ ?_⟩
  · obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 h.continuousOn _ e.open_source
    have h1 : J ∩ γ ⁻¹' e.source = J ∩ U := by rw [inter_comm, hUe, inter_comm]
    exact (isGeodesicOn_iff_isGeodesicIn hg he (h1 ▸ hJ.inter hU) fun s hs ↦ hs.2).1
      (h.mono inter_subset_left)
  · obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hc t ht ((chartAt E (γ t)).open_source.mem_nhds (mem_chart_source E (γ t))))
    exact ⟨U, hU, (h _ (IsManifold.chart_mem_maximalAtlas (γ t))).mono
      fun s hs ↦ ⟨hs.1, hUs ⟨hs.2, hs.1⟩⟩⟩

end Change

/-- Near a time, a geodesic solves the equation in the preferred chart; its velocity is the one of
`γ` on `J`. -/
theorem IsGeodesicOn.exists_nhds (h : g.IsGeodesicOn γ J) (hJ : UniqueDiffOn ℝ J) {t : ℝ}
    (ht : t ∈ J) : ∃ U, IsOpen U ∧ t ∈ U ∧ MapsTo γ (J ∩ U) (chartAt E (γ t)).source ∧
      ∀ s ∈ J ∩ U,
        HasDerivWithinAt (fun r ↦ chartAt E (γ t) (γ r)) (velocityIn (chartAt E (γ t)) γ J s) J s ∧
        HasDerivWithinAt (velocityIn (chartAt E (γ t)) γ J)
          (-g.christoffelIn (chartAt E (γ t)) (chartAt E (γ t) (γ s))
            (velocityIn (chartAt E (γ t)) γ J s) (velocityIn (chartAt E (γ t)) γ J s)) J s := by
  obtain ⟨U', hU', hγ⟩ := h t ht
  obtain ⟨U, hUU', hU, htU⟩ := mem_nhds_iff.1 hU'
  obtain ⟨h0, h1⟩ := (isGeodesicIn_iff (IsManifold.chart_mem_maximalAtlas (γ t)) (hJ.inter hU)).1
    (hγ.mono (inter_subset_inter_right _ hUU'))
  refine ⟨U, hU, htU, h0, fun s hs ↦ ?_⟩
  have h2 : EqOn (velocityIn (chartAt E (γ t)) γ (J ∩ U)) (velocityIn (chartAt E (γ t)) γ J)
    (J ∩ U) := fun s hs ↦ velocityIn_inter (hU.mem_nhds hs.2)
  have h3 := h1 s hs
  rw [h2 hs] at h3
  exact ⟨(hasDerivWithinAt_inter (hU.mem_nhds hs.2)).1 h3.1,
    (hasDerivWithinAt_inter (hU.mem_nhds hs.2)).1 (h3.2.congr_of_mem h2.symm hs)⟩

/-- A geodesic has a derivative at every time. -/
theorem IsGeodesicOn.hasMFDerivWithinAt (h : g.IsGeodesicOn γ J) (hJ : UniqueDiffOn ℝ J) {t : ℝ}
    (ht : t ∈ J) : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ J t
      (ContinuousLinearMap.toSpanSingleton ℝ (velocityOn (E := E) γ J t : E)) := by
  obtain ⟨U, hU, htU, h0, h1⟩ := h.exists_nhds hJ ht
  have h2 := hasMFDerivWithinAt_of_chart (J := J ∩ U)
    (IsManifold.chart_mem_maximalAtlas (γ t)) ⟨ht, htU⟩ h0
    ((h1 t ⟨ht, htU⟩).1.mono inter_subset_left)
  rw [dsymm_velocityIn (IsManifold.chart_mem_maximalAtlas (γ t)) (mem_chart_source E _)] at h2
  exact (hasMFDerivWithinAt_inter (hU.mem_nhds htU)).1 h2

/-! ### Existence -/

section Flow

variable [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M]

/-- The geodesic flow in the chart `e` gives geodesics in `e`. -/
theorem isGeodesicIn_geodesicFlowIn (hg : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) (p : E × E) :
    g.IsGeodesicIn e (fun t ↦ e.symm (g.geodesicFlowIn e (t, p)).1)
      {t | (t, p) ∈ g.geodesicFlowDomainIn e} := by
  have hmem : ∀ t ∈ {t | (t, p) ∈ g.geodesicFlowDomainIn e},
      (g.geodesicFlowIn e (t, p)).1 ∈ e.target := fun t ht ↦
    (ODE.flow_mem (isOpen_sprayDomain e) (contDiffOn_one_sprayIn hg he) ht).1
  refine ⟨fun t ht ↦ e.map_target (hmem t ht), fun t ↦ (g.geodesicFlowIn e (t, p)).2,
    isIntegralCurveOn_sprayIn_iff.2 fun t ht ↦ ?_⟩
  have h1 := isIntegralCurveOn_sprayIn_iff (x := fun t ↦ (g.geodesicFlowIn e (t, p)).1).1
    (isIntegralCurveOn_geodesicFlowIn hg he p) t ht
  rw [e.right_inv (hmem t ht)]
  exact ⟨h1.1.congr_of_mem (fun s hs ↦ e.right_inv (hmem s hs)) ht, h1.2⟩

/-- The velocity of the geodesic given by the flow is the second component of the flow. -/
theorem velocityIn_geodesicFlowIn (hg : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {p : E × E} {t : ℝ}
    (ht : (t, p) ∈ g.geodesicFlowDomainIn e) (hJ : J ∈ 𝓝 t) :
    velocityIn e (fun t ↦ e.symm (g.geodesicFlowIn e (t, p)).1) J t =
      (g.geodesicFlowIn e (t, p)).2 := by
  set D := {t | (t, p) ∈ g.geodesicFlowDomainIn e}
  have he1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) he
  have hD : IsOpen D := (isOpen_geodesicFlowDomainIn hg he).preimage (by fun_prop)
  have h0 := isGeodesicIn_geodesicFlowIn hg he p
  have hmem : ∀ t ∈ D, (g.geodesicFlowIn e (t, p)).1 ∈ e.target := fun t ht ↦
    (ODE.flow_mem (isOpen_sprayDomain e) (contDiffOn_one_sprayIn hg he) ht).1
  have h1 := (isIntegralCurveOn_sprayIn_iff (x := fun t ↦ (g.geodesicFlowIn e (t, p)).1).1
    (isIntegralCurveOn_geodesicFlowIn hg he p) t ht).1
  have h2 : velocityIn e (fun t ↦ e.symm (g.geodesicFlowIn e (t, p)).1) D t =
      (g.geodesicFlowIn e (t, p)).2 :=
    velocityIn_eq he1 (hD.uniqueDiffOn t ht) ht h0.1
      (h1.congr_of_mem (fun s hs ↦ e.right_inv (hmem s hs)) ht)
  rw [← h2, ← velocityIn_inter (hD.mem_nhds ht), ← velocityIn_inter (J := D) hJ, inter_comm]

/-- Conversely, a geodesic in the chart `e` on an interval containing `0` is given by the flow. -/
theorem IsGeodesicIn.eq_geodesicFlowIn (hg : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) (h : g.IsGeodesicIn e γ J)
    (hJ : J.OrdConnected) (hJ' : UniqueDiffOn ℝ J) (h0 : 0 ∈ J) {t : ℝ} (ht : t ∈ J) :
    (t, e (γ 0), velocityIn e γ J 0) ∈ g.geodesicFlowDomainIn e ∧
      g.geodesicFlowIn e (t, e (γ 0), velocityIn e γ J 0) = (e (γ t), velocityIn e γ J t) := by
  have he1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) he
  have h1 := (isGeodesicIn_iff he1 hJ').1 h
  exact ODE.flow_eq_of_isIntegralCurveOn (γ := fun t ↦ (e (γ t), velocityIn e γ J t))
    (isOpen_sprayDomain e) (contDiffOn_one_sprayIn hg he) hJ h0
    (isIntegralCurveOn_sprayIn_iff.2 h1.2) (fun s hs ↦ ⟨e.map_source (h1.1 hs), mem_univ _⟩) ht

omit [IsManifold 𝓘(ℝ, E) 3 M] [IsManifold 𝓘(ℝ, E) 1 M] in
/-- Two tangent vectors at one point with the same coordinates are equal. -/
theorem tangentBundle_ext (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {p q : TangentBundle 𝓘(ℝ, E) M} (hp : p.1 ∈ e.source) (h : p.1 = q.1)
    (h' : dchart e p.1 p.2 = dchart e q.1 q.2) : p = q := by
  obtain ⟨x, v⟩ := p
  obtain ⟨y, w⟩ := q
  obtain rfl : x = y := h
  have : v = w := (isInvertible_dchart he hp).injective h'
  rw [this]

/-- **Existence.** For every point `x` and every tangent vector `v` at `x`, a geodesic on some
`(-ε, ε)` starts from `x` with the velocity `v`. -/
theorem exists_isGeodesicOn (hg : g.IsCkMetric 2) (p : TangentBundle 𝓘(ℝ, E) M) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, g.IsGeodesicOn γ (Ioo (-ε) ε) ∧
      (⟨γ 0, velocityOn γ (Ioo (-ε) ε) 0⟩ : TangentBundle 𝓘(ℝ, E) M) = p := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  set e := chartAt E p.1
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M := IsManifold.chart_mem_maximalAtlas p.1
  have hx : p.1 ∈ e.source := mem_chart_source E p.1
  set q : E × E := (e p.1, dchart e p.1 p.2)
  have h0 : ((0 : ℝ), q) ∈ g.geodesicFlowDomainIn e :=
    ODE.zero_mem_flowDomain.2 ⟨e.map_source hx, mem_univ _⟩
  have hD : IsOpen {t : ℝ | (t, q) ∈ g.geodesicFlowDomainIn e} :=
    (isOpen_geodesicFlowDomainIn hg he).preimage (by fun_prop)
  obtain ⟨ε, hε, hball⟩ := _root_.Metric.isOpen_iff.1 hD 0 h0
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hq : g.geodesicFlowIn e (0, q) = q := ODE.flow_zero q
  refine ⟨ε, hε, fun t ↦ e.symm (g.geodesicFlowIn e (t, q)).1,
    ((isGeodesicIn_geodesicFlowIn hg he q).mono hball).isGeodesicOn (hg.of_le (by norm_num))
      (IsManifold.maximalAtlas_subset_of_le (by norm_num) he), ?_⟩
  have h1 : e.symm (g.geodesicFlowIn e (0, q)).1 = p.1 := by rw [hq]; exact e.left_inv hx
  refine tangentBundle_ext (IsManifold.maximalAtlas_subset_of_le (by norm_num) he)
    (by change e.symm _ ∈ _; rwa [h1]) h1 ?_
  have h2 := velocityIn_geodesicFlowIn hg he h0 (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)
  rw [hq] at h2
  exact h2

/-! ### Uniqueness -/

/-- **Uniqueness.** On a Hausdorff manifold, two geodesics on an interval with the same position and
velocity at one time are equal, with their velocities. -/
theorem IsGeodesicOn.eqOn_tangent [T2Space M] (hg : g.IsCkMetric 2) (h : g.IsGeodesicOn γ J)
    (h' : g.IsGeodesicOn γ' J) (hJ : J.OrdConnected) {a : ℝ} (ha : a ∈ J)
    (heq : (⟨γ a, velocityOn γ J a⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨γ' a, velocityOn γ' J a⟩) :
    EqOn (fun t ↦ (⟨γ t, velocityOn γ J t⟩ : TangentBundle 𝓘(ℝ, E) M))
      (fun t ↦ ⟨γ' t, velocityOn γ' J t⟩) J := by
  rcases subsingleton_or_uniqueDiffOn hJ with hJs | hJu
  · intro t ht
    obtain rfl := hJs ha ht
    exact heq
  set T : (ℝ → M) → ℝ → TangentBundle 𝓘(ℝ, E) M := fun γ t ↦ ⟨γ t, velocityOn γ J t⟩ with hT
  intro b hb
  refine hJ.isPreconnected.induction₂' (fun s t ↦ T γ s = T γ' s → T γ t = T γ' t) (fun t ht ↦ ?_)
    (fun _ _ _ _ _ _ h1 h2 h3 ↦ h2 (h1 h3)) ha hb heq
  by_cases hne : T γ t = T γ' t
  · -- the curves agree near `t`, by uniqueness in the chart
    suffices hev : ∀ᶠ s in 𝓝[J] t, T γ s = T γ' s from hev.mono fun s hs ↦ ⟨fun _ ↦ hs, fun _ ↦ hne⟩
    obtain ⟨U, hU, htU, h0, h1⟩ := h.exists_nhds hJu ht
    obtain ⟨U', hU', htU', h0', h1'⟩ := h'.exists_nhds hJu ht
    have hγt : γ t = γ' t := congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ p.1) hne
    rw [← hγt] at h0' h1'
    set e := chartAt E (γ t)
    have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M := IsManifold.chart_mem_maximalAtlas (γ t)
    obtain ⟨ε, hε, hball⟩ := _root_.Metric.isOpen_iff.1 (hU.inter hU') t ⟨htU, htU'⟩
    rw [Real.ball_eq_Ioo] at hball
    set I := J ∩ Ioo (t - ε) (t + ε) with hI
    have hIO : I.OrdConnected := hJ.inter ordConnected_Ioo
    have hsub : I ⊆ J := inter_subset_left
    have hvt : velocityIn e γ J t = velocityIn e γ' J t :=
      congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ dchart e p.1 p.2) hne
    have key := eqOn_of_isIntegralCurveOn (J := I) (a := t)
      (c := fun s ↦ (e (γ s), velocityIn e γ J s)) (c' := fun s ↦ (e (γ' s), velocityIn e γ' J s))
      (isOpen_sprayDomain e) (contDiffOn_one_sprayIn hg he) hIO ⟨ht, by simp [hε]⟩
      (isIntegralCurveOn_sprayIn_iff.2 fun s hs ↦
        ⟨(h1 s ⟨hs.1, (hball hs.2).1⟩).1.mono hsub, (h1 s ⟨hs.1, (hball hs.2).1⟩).2.mono hsub⟩)
      (isIntegralCurveOn_sprayIn_iff.2 fun s hs ↦
        ⟨(h1' s ⟨hs.1, (hball hs.2).2⟩).1.mono hsub, (h1' s ⟨hs.1, (hball hs.2).2⟩).2.mono hsub⟩)
      (fun s hs ↦ ⟨e.map_source (h0 ⟨hs.1, (hball hs.2).1⟩), mem_univ _⟩)
      (fun s hs ↦ ⟨e.map_source (h0' ⟨hs.1, (hball hs.2).2⟩), mem_univ _⟩)
      (Prod.ext (congrArg e hγt) hvt)
    filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by linarith : t - ε < t) (by linarith : t < t + ε)))] with s hs
    have h2 := key hs
    simp only [Prod.mk.injEq] at h2
    have hs1 := h0 ⟨hs.1, (hball hs.2).1⟩
    exact tangentBundle_ext (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hs1
      (e.injOn hs1 (h0' ⟨hs.1, (hball hs.2).2⟩) h2.1) h2.2
  · -- the curves differ near `t`, by continuity
    suffices hev : ∀ᶠ s in 𝓝[J] t, T γ s ≠ T γ' s from
      hev.mono fun s hs ↦ ⟨fun h ↦ absurd h hne, fun h ↦ absurd h hs⟩
    by_cases hγt : γ t = γ' t
    · obtain ⟨U, hU, htU, h0, h1⟩ := h.exists_nhds hJu ht
      obtain ⟨U', hU', htU', h0', h1'⟩ := h'.exists_nhds hJu ht
      rw [← hγt] at h0' h1'
      set e := chartAt E (γ t)
      have hvt : velocityIn e γ J t ≠ velocityIn e γ' J t := fun hv ↦ hne
        (tangentBundle_ext (IsManifold.chart_mem_maximalAtlas (γ t)) (mem_chart_source E (γ t))
          hγt hv)
      have hc := (h1 t ⟨ht, htU⟩).2.continuousWithinAt.sub (h1' t ⟨ht, htU'⟩).2.continuousWithinAt
      filter_upwards [hc.tendsto.eventually_ne (sub_ne_zero.2 hvt)] with s hs hs'
      exact hs (sub_eq_zero.2
        (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ dchart e p.1 p.2) hs'))
    · obtain ⟨A, B, hA, hB, htA, htB, hAB⟩ := t2_separation hγt
      filter_upwards [h.continuousOn t ht (hA.mem_nhds htA), h'.continuousOn t ht (hB.mem_nhds htB)]
        with s hs hs' hT
      have h2 : γ s = γ' s := congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ p.1) hT
      exact hAB.le_bot ⟨hs, show γ s ∈ B from h2 ▸ hs'⟩

/-- **Uniqueness**, for the curves. -/
theorem IsGeodesicOn.eqOn [T2Space M] (hg : g.IsCkMetric 2) (h : g.IsGeodesicOn γ J)
    (h' : g.IsGeodesicOn γ' J) (hJ : J.OrdConnected) {a : ℝ} (ha : a ∈ J)
    (heq : (⟨γ a, velocityOn γ J a⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨γ' a, velocityOn γ' J a⟩) :
    EqOn γ γ' J := fun _ ht ↦
  congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ p.1) (h.eqOn_tangent hg h' hJ ha heq ht)

end Flow

/-! ### Affine reparametrisation -/

theorem IsGeodesicIn.comp_affine (h : g.IsGeodesicIn e γ J) (c b : ℝ) :
    g.IsGeodesicIn e (fun s ↦ γ (c * s + b)) ((fun s ↦ c * s + b) ⁻¹' J) := by
  obtain ⟨hs, v, hv⟩ := h
  refine ⟨fun s hs' ↦ hs hs', fun s ↦ c • v (c * s + b), isIntegralCurveOn_sprayIn_iff.2
    fun s hs' ↦ ?_⟩
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ c * s + b) c ((fun s ↦ c * s + b) ⁻¹' J) s := by
    simpa using (((hasDerivAt_id s).const_mul c).add_const b).hasDerivWithinAt
  obtain ⟨h2, h3⟩ := isIntegralCurveOn_sprayIn_iff.1 hv _ hs'
  have h4 := HasDerivWithinAt.scomp s h2 h1 (mapsTo_preimage _ _)
  have h5 := (HasDerivWithinAt.scomp s h3 h1 (mapsTo_preimage _ _)).const_smul c
  refine ⟨h4, h5.congr_deriv ?_⟩
  simp

/-- **Affine reparametrisation**: `s ↦ γ(c s + b)` is a geodesic if `γ` is. With `b = 0` this is
the homogeneity `γ_{cv}(t) = γ_v(ct)`, by `velocityOn_comp_affine` and uniqueness. -/
theorem IsGeodesicOn.comp_affine (h : g.IsGeodesicOn γ J) (c b : ℝ) :
    g.IsGeodesicOn (fun s ↦ γ (c * s + b)) ((fun s ↦ c * s + b) ⁻¹' J) := fun s hs ↦ by
  obtain ⟨U, hU, hγ⟩ := h _ hs
  exact ⟨_, (by fun_prop : Continuous fun s : ℝ ↦ c * s + b).continuousAt.preimage_mem_nhds hU,
    hγ.comp_affine c b⟩

/-- The velocity of `s ↦ γ(c s + b)` is `c` times the one of `γ`. -/
theorem velocityOn_comp_affine (h : g.IsGeodesicOn γ J) (hJ : UniqueDiffOn ℝ J) (c b : ℝ) {s : ℝ}
    (hs : c * s + b ∈ J) (hs' : UniqueDiffWithinAt ℝ ((fun s ↦ c * s + b) ⁻¹' J) s) :
    velocityOn (E := E) (fun s ↦ γ (c * s + b)) ((fun s ↦ c * s + b) ⁻¹' J) s =
      c • velocityOn (E := E) γ J (c * s + b) := by
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ c * s + b) c ((fun s ↦ c * s + b) ⁻¹' J) s := by
    simpa using (((hasDerivAt_id s).const_mul c).add_const b).hasDerivWithinAt
  have h2 := HasMFDerivWithinAt.comp (f := fun s : ℝ ↦ c * s + b) s (h.hasMFDerivWithinAt hJ hs)
    h1.hasFDerivWithinAt.hasMFDerivWithinAt (mapsTo_preimage _ _)
  refine velocityOn_of_hasMFDerivWithinAt hs' (h2.congr_mfderiv ?_)
  ext
  change ContinuousLinearMap.toSpanSingleton ℝ (velocityOn (E := E) γ J (c * s + b) : E)
      (ContinuousLinearMap.toSpanSingleton ℝ c (1 : ℝ)) =
    ContinuousLinearMap.toSpanSingleton ℝ (c • (velocityOn (E := E) γ J (c * s + b) : E)) (1 : ℝ)
  simp

/-! ### Regularity -/

/-- **A geodesic is C²**, for a C¹ metric. -/
theorem IsGeodesicOn.contMDiffOn [g.IsStrong] [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsCkMetric 1)
    (h : g.IsGeodesicOn γ J) (hJ : UniqueDiffOn ℝ J) : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 γ J := by
  intro t ht
  obtain ⟨U, hU, htU, h0, h1⟩ := h.exists_nhds hJ ht
  set e := chartAt E (γ t)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M := IsManifold.chart_mem_maximalAtlas (γ t)
  have hJU : UniqueDiffOn ℝ (J ∩ U) := hJ.inter hU
  have hx := fun s hs ↦ (h1 s hs).1.mono (inter_subset_left (s := J) (t := U))
  have hv := fun s hs ↦ (h1 s hs).2.mono (inter_subset_left (s := J) (t := U))
  have hxc : ContinuousOn (fun s ↦ e (γ s)) (J ∩ U) := fun s hs ↦ (hx s hs).continuousWithinAt
  have hvc : ContinuousOn (velocityIn e γ J) (J ∩ U) := fun s hs ↦ (hv s hs).continuousWithinAt
  have hΓ : ContinuousOn (fun s ↦ g.christoffelIn e (e (γ s))) (J ∩ U) :=
    (contDiffOn_christoffelIn (m := 0) (n := 1) (k := 2) (by norm_num) (by norm_num) hg
      he).continuousOn.comp hxc fun s hs ↦ e.map_source (h0 hs)
  have hv1 : ContDiffOn ℝ 1 (velocityIn e γ J) (J ∩ U) :=
    (contDiffOn_one_iff_derivWithin hJU).2 ⟨fun s hs ↦ (hv s hs).differentiableWithinAt,
      ((hΓ.clm_apply hvc).clm_apply hvc).neg.congr fun s hs ↦ (hv s hs).derivWithin (hJU s hs)⟩
  have hx2 : ContDiffOn ℝ 2 (fun s ↦ e (γ s)) (J ∩ U) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_derivWithin hJU]
    exact ⟨fun s hs ↦ (hx s hs).differentiableWithinAt, by simp,
      hv1.congr fun s hs ↦ (hx s hs).derivWithin (hJU s hs)⟩
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 γ (J ∩ U) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he).comp hx2.contMDiffOn
      fun s hs ↦ e.map_source (h0 hs)).congr fun s hs ↦ (e.left_inv (h0 hs)).symm
  exact (h2 t ⟨ht, htU⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds htU)))

end Metric

end Lorentz
