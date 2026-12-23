import Lorentz.Geodesic.Curve

/-!
# The causal character of a geodesic, and the geodesics of Minkowski space

* `Metric.IsGeodesicOn.val_velocityOn_eq`: `g(γ', γ')` is constant along a geodesic on an interval.
* `Metric.IsGeodesicOn.velocityOn_eq_zero_iff`: a velocity that vanishes once vanishes always.
* `Metric.IsGeodesicOn.isTimelike_iff`, `Metric.IsGeodesicOn.isCausalVector_iff`: so the causal
  character is constant.
* `Metric.IsGeodesicOn.isFutureCausal`, `Metric.IsGeodesicOn.isFutureTimelike`: a causal geodesic
  that is future-directed once is always.
* `Metric.IsGeodesicOn.causalStep`, `Metric.IsGeodesicOn.timelikeStep`: a geodesic of an open set `U`
  over `[0, 1]`, future-directed at `0`, is an arc of the package's `≤_U`, or `≪_U`.
* `Metric.isGeodesicIn_iff_affine`: where the coefficients of the metric are constant, geodesics are
  affine. `minkowski_isGeodesicOn_iff`: in Minkowski space they are the affine lines.
  `minkowski_geodesicFlowIn`: its flow is `(t, (x, v)) ↦ (x + t v, v)`.
  `minkowski_timelikeStep_add`: an instance of `Metric.IsGeodesicOn.timelikeStep`.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| a C² metric on a C³ manifold | ⚠ weakened: C¹ on C²; where the velocity vanishes this uses the linear equation `v' = A(t) v`, not the uniqueness of geodesics |
| `E` finite-dimensional | ⚠ weakened: `g.IsStrong`; the geodesics and the flow of Minkowski space need no completeness of `F` |
| an interval of times | ✓ carried: `J.OrdConnected` |

## SCOPE (disclosed)

* A constant geodesic has zero velocity, which is not a causal vector in this package; the
  statements on future-directed velocities exclude it by hypothesis at one time.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

section Aux

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem eq_zero_of_norm_deriv_le_right {c w : ℝ → G} {J : Set ℝ} (hJ : J.OrdConnected)
    {K : ℝ} (hc : ∀ s ∈ J, HasDerivWithinAt c (w s) J s) (hK : ∀ s ∈ J, ‖w s‖ ≤ K * ‖c s‖) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) (h0 : c a = 0) : c b = 0 := by
  have hsub : Icc a b ⊆ J := hJ.out ha hb
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := w) (K := K)
    (fun s hs ↦ ((hc s (hsub hs)).mono hsub).continuousWithinAt) (fun s hs ↦ ?_) h0
    (fun s hs ↦ hK s (hsub (Ico_subset_Icc_self hs))) b (right_mem_Icc.2 hab)
  exact ((hc s (hsub (Ico_subset_Icc_self hs))).mono hsub).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))

/-- A solution of a linear differential inequality `‖c'‖ ≤ K ‖c‖` on an interval that vanishes at one
time vanishes. -/
theorem eq_zero_of_norm_deriv_le {c w : ℝ → G} {J : Set ℝ} (hJ : J.OrdConnected) {K : ℝ}
    (hc : ∀ s ∈ J, HasDerivWithinAt c (w s) J s) (hK : ∀ s ∈ J, ‖w s‖ ≤ K * ‖c s‖) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (h0 : c a = 0) : c b = 0 := by
  rcases le_total a b with hab | hab
  · exact eq_zero_of_norm_deriv_le_right hJ hc hK ha hb hab h0
  · have h := eq_zero_of_norm_deriv_le_right (c := fun s ↦ c (-s)) (w := fun s ↦ -w (-s))
      (J := (fun s ↦ -s) ⁻¹' J) (K := K) (a := -a) (b := -b)
      ⟨fun x hx y hy z hz ↦ hJ.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩ (fun s hs ↦ ?_)
      (fun s hs ↦ by simpa using hK _ hs) (by simpa using ha) (by simpa using hb)
      (neg_le_neg hab) (by simpa using h0)
    · simpa using h
    · have h1 := HasDerivWithinAt.scomp s (hc _ hs) (hasDerivAt_neg s).hasDerivWithinAt
        (mapsTo_preimage (fun s : ℝ ↦ -s) J)
      simpa [Function.comp_def] using h1

/-- A curve of zero derivative on an interval is constant. -/
theorem eq_of_hasDerivWithinAt_zero {c : ℝ → G} {J : Set ℝ} (hJ : J.OrdConnected)
    (hc : ∀ s ∈ J, HasDerivWithinAt c 0 J s) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) : c a = c b := by
  refine sub_eq_zero.1 (eq_zero_of_norm_deriv_le (c := fun s ↦ c s - c b) (w := fun _ ↦ 0) (K := 0)
    hJ (fun s hs ↦ (hc s hs).sub_const _) (by simp) hb ha (by simp))

end Aux

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable {g : Metric E M} {e : OpenPartialHomeomorph M E} {γ : ℝ → M} {J : Set ℝ}

/-! ### `g(γ', γ')` is constant -/

section Constant

variable [g.IsStrong] [IsManifold 𝓘(ℝ, E) 2 M]

theorem IsGeodesicOn.hasDerivWithinAt_val_velocityOn (hg : g.IsCkMetric 1)
    (h : g.IsGeodesicOn γ J) (hJ : UniqueDiffOn ℝ J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ g.val (γ s) (velocityOn γ J s) (velocityOn γ J s)) 0 J t := by
  obtain ⟨U, hU, htU, h0, h1⟩ := h.exists_nhds hJ ht
  set e := chartAt E (γ t)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M := IsManifold.chart_mem_maximalAtlas (γ t)
  have he1 := mem_atlas_one_of_two he
  have hy : e (γ t) ∈ e.target := e.map_source (h0 ⟨ht, htU⟩)
  have h2 := hasDerivWithinAt_form_spray (.of_forall fun z ↦ g.coordIn_symm e z)
    (hg.differentiableAt_coordIn he hy) (g.isInvertible_coordIn he1 hy) (x := fun s ↦ e (γ s)) rfl
    (h1 t ⟨ht, htU⟩).1 (h1 t ⟨ht, htU⟩).2
  refine (hasDerivWithinAt_inter (hU.mem_nhds htU)).1
    ((h2.mono inter_subset_left).congr_of_mem (fun s hs ↦ ?_) ⟨ht, htU⟩)
  exact val_velocityOn g he1 (h0 hs)

/-- **`g(γ', γ')` is constant along a geodesic** on an interval. -/
theorem IsGeodesicOn.val_velocityOn_eq (hg : g.IsCkMetric 1) (h : g.IsGeodesicOn γ J)
    (hJ : J.OrdConnected) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    g.val (γ s) (velocityOn γ J s) (velocityOn γ J s) =
      g.val (γ t) (velocityOn γ J t) (velocityOn γ J t) := by
  rcases subsingleton_or_uniqueDiffOn hJ with hJs | hJu
  · rw [hJs hs ht]
  · exact eq_of_hasDerivWithinAt_zero hJ
      (fun r hr ↦ h.hasDerivWithinAt_val_velocityOn hg hJu hr) hs ht

/-- If the velocity of a geodesic on an interval vanishes once, it vanishes always. -/
theorem IsGeodesicOn.velocityOn_eq_zero (hg : g.IsCkMetric 1) (h : g.IsGeodesicOn γ J)
    (hJ : J.OrdConnected) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (h0 : velocityOn (E := E) γ J s = 0) : velocityOn (E := E) γ J t = 0 := by
  rcases subsingleton_or_uniqueDiffOn hJ with hJs | hJu
  · obtain rfl := hJs hs ht
    exact h0
  refine hJ.isPreconnected.induction₂' (fun s t ↦ velocityOn (E := E) γ J s = 0 →
    velocityOn (E := E) γ J t = 0) (fun t ht ↦ ?_) (fun _ _ _ _ _ _ h1 h2 h3 ↦ h2 (h1 h3)) hs ht h0
  obtain ⟨U, hU, htU, h1, h2⟩ := h.exists_nhds hJu ht
  set e := chartAt E (γ t)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M := IsManifold.chart_mem_maximalAtlas (γ t)
  have he1 := mem_atlas_one_of_two he
  have hiff : ∀ s ∈ J ∩ U, velocityIn e γ J s = 0 ↔ velocityOn (E := E) γ J s = 0 := fun s hs ↦
    ⟨fun h ↦ (isInvertible_dchart he1 (h1 hs)).injective (h.trans (map_zero _).symm),
      fun h ↦ (congrArg (dchart e (γ s)) h).trans (map_zero _)⟩
  -- the velocity solves `v' = A(s) v` with `A` bounded near `t`
  set A : ℝ → E →L[ℝ] E := fun s ↦ g.christoffelIn e (e (γ s)) (velocityIn e γ J s)
  have hA : ContinuousWithinAt A J t := by
    have h3 : ContinuousAt (g.christoffelIn e) (e (γ t)) :=
      (contDiffOn_christoffelIn (m := 0) (n := 1) (k := 2) (by norm_num) (by norm_num) hg
        he).continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source (h1 ⟨ht, htU⟩)))
    exact (h3.comp_continuousWithinAt (f := fun s ↦ e (γ s))
      (h2 t ⟨ht, htU⟩).1.continuousWithinAt).clm_apply (h2 t ⟨ht, htU⟩).2.continuousWithinAt
  have hbd : ∀ᶠ s in 𝓝[J] t, ‖A s‖ < ‖A t‖ + 1 :=
    hA.norm.tendsto.eventually_lt_const (lt_add_one _)
  obtain ⟨V, hV, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hbd
  obtain ⟨ε, hε, hball⟩ := _root_.Metric.mem_nhds_iff.1 (inter_mem hV (hU.mem_nhds htU))
  rw [Real.ball_eq_Ioo] at hball
  have htI : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have key : ∀ a ∈ J ∩ Ioo (t - ε) (t + ε), ∀ b ∈ J ∩ Ioo (t - ε) (t + ε),
      velocityOn (E := E) γ J a = 0 → velocityOn (E := E) γ J b = 0 := by
    intro a ha b hb hv
    rw [← hiff _ ⟨ha.1, (hball ha.2).2⟩] at hv
    rw [← hiff _ ⟨hb.1, (hball hb.2).2⟩]
    refine eq_zero_of_norm_deriv_le (hJ.inter ordConnected_Ioo) (K := ‖A t‖ + 1)
      (fun s hs ↦ (h2 s ⟨hs.1, (hball hs.2).2⟩).2.mono inter_subset_left) (fun s hs ↦ ?_) ha hb hv
    rw [norm_neg]
    exact ((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (le_of_lt (hVs ⟨(hball hs.2).1, hs.1⟩)) (norm_nonneg _))
  filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds htI.1 htI.2))] with s hs
  exact ⟨key t ⟨ht, htI⟩ s hs, key s hs t ⟨ht, htI⟩⟩

theorem IsGeodesicOn.velocityOn_eq_zero_iff (hg : g.IsCkMetric 1) (h : g.IsGeodesicOn γ J)
    (hJ : J.OrdConnected) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    velocityOn (E := E) γ J s = 0 ↔ velocityOn (E := E) γ J t = 0 :=
  ⟨h.velocityOn_eq_zero hg hJ hs ht, h.velocityOn_eq_zero hg hJ ht hs⟩

/-! ### The causal character -/

/-- A geodesic timelike at one time is timelike. -/
theorem IsGeodesicOn.isTimelike_iff (hg : g.IsCkMetric 1) (h : g.IsGeodesicOn γ J)
    (hJ : J.OrdConnected) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    g.IsTimelike (velocityOn γ J s) ↔ g.IsTimelike (velocityOn γ J t) := by
  rw [IsTimelike, IsTimelike, h.val_velocityOn_eq hg hJ hs ht]

/-- A geodesic causal at one time is causal. -/
theorem IsGeodesicOn.isCausalVector_iff (hg : g.IsCkMetric 1) (h : g.IsGeodesicOn γ J)
    (hJ : J.OrdConnected) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    g.IsCausalVector (velocityOn γ J s) ↔ g.IsCausalVector (velocityOn γ J t) := by
  rw [IsCausalVector, IsCausalVector, h.val_velocityOn_eq hg hJ hs ht, ne_eq, ne_eq,
    h.velocityOn_eq_zero_iff hg hJ hs ht]

end Constant

/-- The velocity of a geodesic is continuous, as a curve of the tangent bundle. -/
theorem IsGeodesicOn.continuousOn_tangent (h : g.IsGeodesicOn γ J) (hJ : UniqueDiffOn ℝ J) :
    ContinuousOn (fun t ↦ (⟨γ t, velocityOn γ J t⟩ : TangentBundle 𝓘(ℝ, E) M)) J := by
  intro t ht
  obtain ⟨U, hU, htU, h0, h1⟩ := h.exists_nhds hJ ht
  set e := chartAt E (γ t) with he
  have he1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas (γ t)
  have hy : e (γ t) ∈ e.target := e.map_source (h0 ⟨ht, htU⟩)
  have h2 : ContinuousAt (chartVec (E := E) (γ t))
      (e (γ t), velocityIn e γ J t) :=
    (continuousOn_chartVec (γ t)).continuousAt
      ((e.open_target.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)
  have h3 := h2.comp_continuousWithinAt (f := fun s ↦ (e (γ s), velocityIn e γ J s))
    ((h1 t ⟨ht, htU⟩).1.continuousWithinAt.prodMk (h1 t ⟨ht, htU⟩).2.continuousWithinAt)
  have key : ∀ s ∈ J ∩ U, (⟨γ s, velocityOn γ J s⟩ : TangentBundle 𝓘(ℝ, E) M) =
      chartVec (γ t) (e (γ s), velocityIn e γ J s) := fun s hs ↦
    tangentBundle_ext he1 (h0 hs) (e.left_inv (h0 hs)).symm
      (congrArg (fun L : E →L[ℝ] E ↦ L (velocityIn e γ J s))
        (dchart_comp_dsymm he1 (e.map_source (h0 hs)))).symm
  refine h3.congr_of_eventuallyEq ?_ (key t ⟨ht, htU⟩)
  filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds htU))]
    with s hs using key s hs

section Future

variable [g.IsStrong] [IsManifold 𝓘(ℝ, E) 2 M] {τ : TimeOrientation g}

/-- **A causal geodesic future-directed at one time is future-directed.** -/
theorem IsGeodesicOn.isFutureCausal (hg : g.IsCkMetric 1) (h : g.IsGeodesicOn γ J)
    (hJ : J.OrdConnected) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (h0 : τ.IsFutureCausal (velocityOn γ J s)) : τ.IsFutureCausal (velocityOn γ J t) := by
  rcases subsingleton_or_uniqueDiffOn hJ with hJs | hJu
  · obtain rfl := hJs hs ht
    exact h0
  have hc : ∀ r ∈ J, g.IsCausalVector (velocityOn γ J r) := fun r hr ↦
    (h.isCausalVector_iff hg hJ hs hr).1 h0.1
  refine ⟨hc t ht, ?_⟩
  by_contra hn
  have h1 : ContinuousOn (fun r ↦ g.val (γ r) (τ.field (γ r)) (velocityOn γ J r)) J :=
    τ.continuous_val_field.comp_continuousOn (h.continuousOn_tangent hJu)
  obtain ⟨r, hr, hr0⟩ := hJ.isPreconnected.intermediate_value hs ht h1 ⟨h0.2.le, not_lt.1 hn⟩
  exact τ.val_field_ne_zero (hc r hr) hr0

/-- A timelike geodesic future-directed at one time is future-directed. -/
theorem IsGeodesicOn.isFutureTimelike (hg : g.IsCkMetric 1) (h : g.IsGeodesicOn γ J)
    (hJ : J.OrdConnected) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (h0 : τ.IsFutureTimelike (velocityOn γ J s)) : τ.IsFutureTimelike (velocityOn γ J t) :=
  ⟨(h.isTimelike_iff hg hJ hs ht).1 h0.1, (h.isFutureCausal hg hJ hs ht h0.isFutureCausal).2⟩

/-- A geodesic of `U` over `[0, 1]` whose initial velocity is causal and future-directed is an arc of
the relation `≤_U`. -/
theorem IsGeodesicOn.causalStep (hg : g.IsCkMetric 1) (h : g.IsGeodesicOn γ (Icc 0 1))
    {U : Opens M} (hU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U)
    (h0 : τ.IsFutureCausal (velocityOn γ (Icc 0 1) 0)) : τ.CausalStep U (γ 0) (γ 1) :=
  ⟨γ, (h.contMDiffOn hg uniqueDiffOn_Icc_zero_one).of_le (by norm_num), hU,
    fun _ ht ↦ h.isFutureCausal hg ordConnected_Icc (by simp) ht h0, rfl, rfl⟩

/-- A geodesic of `U` over `[0, 1]` whose initial velocity is timelike and future-directed is an arc
of the relation `≪_U`. -/
theorem IsGeodesicOn.timelikeStep (hg : g.IsCkMetric 1) (h : g.IsGeodesicOn γ (Icc 0 1))
    {U : Opens M} (hU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U)
    (h0 : τ.IsFutureTimelike (velocityOn γ (Icc 0 1) 0)) : τ.TimelikeStep U (γ 0) (γ 1) :=
  ⟨γ, (h.contMDiffOn hg uniqueDiffOn_Icc_zero_one).of_le (by norm_num), hU,
    fun _ ht ↦ h.isFutureTimelike hg ordConnected_Icc (by simp) ht h0, rfl, rfl⟩

end Future

/-! ### Constant coefficients -/

/-- In a chart where the coefficients of the metric are constant, the Christoffel map is `0`. -/
theorem christoffelIn_eq_zero {B₀ : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ y ∈ e.target, g.coordIn e y = B₀) {y : E} (hy : y ∈ e.target) :
    g.christoffelIn e y = 0 :=
  christoffel_of_eventuallyEq_const (eventually_of_mem (e.open_target.mem_nhds hy) hB)

/-- **Where the coefficients are constant, the geodesics are the affine curves.** -/
theorem isGeodesicIn_iff_affine {B₀ : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ y ∈ e.target, g.coordIn e y = B₀) (hJ : J.OrdConnected) :
    g.IsGeodesicIn e γ J ↔
      MapsTo γ J e.source ∧ ∃ a b : E, ∀ t ∈ J, e (γ t) = a + t • b := by
  refine and_congr_right fun hs ↦ ?_
  have h0 : ∀ t ∈ J, g.christoffelIn e (e (γ t)) = 0 := fun t ht ↦
    christoffelIn_eq_zero hB (e.map_source (hs ht))
  constructor
  · rintro ⟨v, hv⟩
    rw [isIntegralCurveOn_sprayIn_iff] at hv
    rcases J.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
    · exact ⟨0, 0, by simp⟩
    have h1 : ∀ t ∈ J, v t = v r := fun t ht ↦ eq_of_hasDerivWithinAt_zero hJ
      (fun s hs ↦ by simpa [h0 s hs] using (hv s hs).2) ht hr
    refine ⟨e (γ r) - r • v r, v r, fun t ht ↦ ?_⟩
    have h2 : e (γ t) - t • v r = e (γ r) - r • v r :=
      eq_of_hasDerivWithinAt_zero (c := fun s ↦ e (γ s) - s • v r) hJ (fun s hs ↦ by
        have h3 := (hv s hs).1.sub ((hasDerivAt_id s).smul_const (v r)).hasDerivWithinAt
        rw [h1 s hs, one_smul, sub_self] at h3
        exact h3) ht hr
    rw [← h2, sub_add_cancel]
  · rintro ⟨a, b, hab⟩
    refine ⟨fun _ ↦ b, isIntegralCurveOn_sprayIn_iff.2 fun t ht ↦ ⟨?_, ?_⟩⟩
    · have h3 : HasDerivWithinAt (fun s : ℝ ↦ a + s • b) b J t := by
        simpa using (((hasDerivAt_id t).smul_const b).const_add a).hasDerivWithinAt
      exact h3.congr_of_mem hab ht
    · simpa [h0 t ht] using hasDerivWithinAt_const t J b

end Metric

/-! ### Minkowski space -/

section Minkowski

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The coefficients of Minkowski space in its global chart are constant. -/
theorem minkowski_coordIn_refl (y : ℝ × F) :
    (minkowski F).coordIn (OpenPartialHomeomorph.refl (ℝ × F)) y = minkowskiForm F := by
  have h : Metric.dsymm (OpenPartialHomeomorph.refl (ℝ × F)) y = .id ℝ (ℝ × F) := mfderiv_id
  rw [Metric.coordIn, h]
  rfl

variable {F}

/-- **The geodesics of Minkowski space are the affine lines** `t ↦ a + t b`, `b = 0` included. -/
theorem minkowski_isGeodesicOn_iff {γ : ℝ → ℝ × F} {J : Set ℝ} (hJ : J.OrdConnected) :
    (minkowski F).IsGeodesicOn γ J ↔ ∃ a b : ℝ × F, ∀ t ∈ J, γ t = a + t • b := by
  have h1 : (minkowski F).IsGeodesicIn (OpenPartialHomeomorph.refl (ℝ × F)) γ J ↔
      ∃ a b : ℝ × F, ∀ t ∈ J, γ t = a + t • b :=
    (Metric.isGeodesicIn_iff_affine (fun y _ ↦ minkowski_coordIn_refl F y) hJ).trans
      (and_iff_right fun _ _ ↦ mem_univ _)
  rw [← h1]
  constructor
  · intro h
    rcases subsingleton_or_uniqueDiffOn hJ with hJs | hJu
    · exact ⟨fun _ _ ↦ mem_univ _, fun _ ↦ 0, fun t _ ↦ hasDerivWithinAt_of_subsingleton hJs t⟩
    · refine Metric.isGeodesicIn_of_locally ?_ hJu fun t ht ↦ ?_
      · exact chartAt_self_eq (H := ℝ × F) (x := 0) ▸ IsManifold.chart_mem_maximalAtlas (0 : ℝ × F)
      · simpa only [chartAt_self_eq] using h t ht
  · intro h t _
    exact ⟨univ, univ_mem, by simpa only [chartAt_self_eq, inter_univ] using h⟩

/-- The segment from `a` to `a + b`, `b` timelike and future-directed, is a timelike arc: an instance
of `Metric.IsGeodesicOn.timelikeStep`. Here `F` is complete, so that Minkowski space is strong. -/
theorem minkowski_timelikeStep_add [CompleteSpace F] (a b : ℝ × F)
    (hb : (minkowskiTime F).IsFutureTimelike (x := a) b) :
    (minkowskiTime F).TimelikeStep ⊤ a (a + b) := by
  have hg : (minkowski F).IsGeodesicOn (fun t : ℝ ↦ a + t • b) (Icc 0 1) :=
    (minkowski_isGeodesicOn_iff ordConnected_Icc).2 ⟨a, b, fun _ _ ↦ rfl⟩
  have hv : (Metric.velocityOn (E := ℝ × F) (fun t : ℝ ↦ a + t • b) (Icc 0 1) 0 : ℝ × F) = b := by
    refine Metric.velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc_zero_one 0 (by simp)) ?_
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a).hasDerivWithinAt (s := Icc 0 1)
    rw [one_smul] at h
    exact h.hasFDerivWithinAt.hasMFDerivWithinAt
  have h := hg.timelikeStep (τ := minkowskiTime F) (minkowski_isCkMetric F 1) (U := ⊤)
    (fun _ _ ↦ trivial) (by
      constructor
      · change minkowskiForm F _ _ < 0
        rw [hv]; exact hb.1
      · change minkowskiForm F (1, 0) _ < 0
        rw [hv]; exact hb.2)
  simpa only [zero_smul, add_zero, one_smul] using h

/-- The geodesic flow of Minkowski space, defined for all times. -/
theorem minkowski_geodesicFlowIn (t : ℝ) (x v : ℝ × F) :
    (t, x, v) ∈ (minkowski F).geodesicFlowDomainIn (OpenPartialHomeomorph.refl (ℝ × F)) ∧
      (minkowski F).geodesicFlowIn (OpenPartialHomeomorph.refl (ℝ × F)) (t, x, v) =
        (x + t • v, v) := by
  have hΓ : ∀ y, (minkowski F).christoffelIn (OpenPartialHomeomorph.refl (ℝ × F)) y = 0 :=
    fun y ↦ Metric.christoffelIn_eq_zero (fun y _ ↦ minkowski_coordIn_refl F y) (mem_univ y)
  have hspray : (minkowski F).sprayIn (OpenPartialHomeomorph.refl (ℝ × F)) = fun p ↦ (p.2, 0) := by
    funext p
    rw [Metric.sprayIn_apply, hΓ]
    simp
  have h := ODE.flow_eq_of_isIntegralCurveOn (J := univ) (t := t)
    (f := (minkowski F).sprayIn (OpenPartialHomeomorph.refl (ℝ × F)))
    (U := (OpenPartialHomeomorph.refl (ℝ × F)).target ×ˢ univ) (γ := fun s ↦ (x + s • v, v))
    (Metric.isOpen_sprayDomain _) (by rw [hspray]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffOn)
    ordConnected_univ (mem_univ 0) (Metric.isIntegralCurveOn_sprayIn_iff.2 fun s _ ↦ ⟨by
      have h3 := (((hasDerivAt_id s).smul_const v).const_add x).hasDerivWithinAt (s := univ)
      rw [one_smul] at h3
      exact h3, by simpa [hΓ] using hasDerivWithinAt_const s univ v⟩)
    (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) (mem_univ t)
  rw [zero_smul, add_zero] at h
  exact h

end Minkowski

end Lorentz
