import Lorentz.VacuumReduced.Gaussian
import Lorentz.SecondFundamentalForm.Converse
import Lorentz.SecondBianchi.Manifold

/-!
# The normal exponential map: Gaussian normal coordinates, and uniqueness of a vacuum metric in them

Target T-loc-vacuum-reduced-system (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

`ι : S → M` is a smooth spacelike hypersurface of a smooth Lorentzian manifold, `normalExp τ (s, y) = exp(s N(y))`, `N` the future unit normal
(`SecondFundamentalForm/NormalExp`); `normalExpIn τ c e` is this map read in charts `c` of `S` and `e` of `M`.

* `eventually_covHess_normalExpIn`: its lines are geodesics in the chart, near `(0, c x)`; the library had it at `s = 0`.
* **`isGaussianForm_normalExpIn`**: the metric read by `normalExpIn` is `-dt² + h(t, y)` near `(0, c x)`.
* **`pullField_normalExpIn_eventuallyEq`**: for two smooth Ricci-flat metrics and two hypersurfaces with the same `(ḡ, k̄)` near `x`, the metrics read by the
  two normal exponential maps are equal near `(0, c x)`.

## Hypothesis checklist (`pullField_normalExpIn_eventuallyEq`)

| Sbierski 1309.7591, Thm 2.6, second half | here |
|---|---|
| `Ric = 0`, smooth | ✓ carried |
| the same `(ḡ, k̄)` | ✓ carried, near `x`, for the future unit normals (`SameDataAt`) |
| globally hyperbolic developments, `S` connected, `ι` an embedding | ⚠ weakened: not used |
| `M`, `N` Hausdorff, of finite dimension | ✓ carried, for the exponential map and the Ricci tensor; modelled on one space `E` |

## SCOPE (disclosed)

* The conclusion is an equality of fields of forms on `ℝ × F`, near one point. The isometry between open sets of `M` and `N`, which `VacuumLocalUniqueness`
  asks, is in `Lorentz/VacuumUniqueness/Local.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Type w'} [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℝ, F) ∞ S]

namespace Metric.IsSpacelikeHypersurface

section One

variable {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {g : Metric E M} {ι : S → M} (h : g.IsSpacelikeHypersurface F ι) (τ : TimeOrientation g)

/-- The normal exponential map read in the charts `c` of `S` and `e` of `M`: `(s, z) ↦ e (exp(s N(c⁻¹ z)))`. -/
def normalExpIn (c : OpenPartialHomeomorph S F) (e : OpenPartialHomeomorph M E) (p : ℝ × F) : E := e (h.normalExp τ (p.1, c.symm p.2))

variable (hg : g.IsCkMetric ∞) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) {c : OpenPartialHomeomorph S F} {e : OpenPartialHomeomorph M E}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ S) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {x : S} (hx : x ∈ c.source)
  (hx' : ι x ∈ e.source)
include hg hι hc he hx hx'

omit hc he hι hg [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, F) ∞ S] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [ChartedSpace F S] [ChartedSpace E M] in
theorem eventually_chart_point (hι : ContinuousAt ι x) {P : S → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ c.symm z ∈ c.source ∧ ι (c.symm z) ∈ e.source ∧ P (c.symm z) := by
  have h2 := c.continuousAt_symm (c.map_source hx)
  rw [ContinuousAt, c.left_inv hx] at h2
  filter_upwards [c.open_target.mem_nhds (c.map_source hx), h2.eventually (hι.preimage_mem_nhds (e.open_source.mem_nhds hx')), h2.eventually hP]
    with z a1 a2 a3 using ⟨a1, c.map_target a1, a2, a3⟩

/-- The normal exponential map read in charts is a normal map at the points near `c x`. -/
theorem eventually_isNormalMap : ∀ᶠ z in 𝓝 (c x), IsNormalMap (g.coordIn e) (readIn c e ι)
    (fun z ↦ dchart e (ι (c.symm z)) (h.unitNormal τ (c.symm z))) (h.normalExpIn τ c e) z := by
  filter_upwards [eventually_chart_point hx hx' hι.continuous.continuousAt (P := fun _ ↦ True) (.of_forall fun _ ↦ trivial)] with z hz
  have := h.isNormalMap_normalExp τ hg hι hc he hz.2.1 hz.2.2.1
  rwa [c.right_inv hz.1] at this

theorem eventually_contDiffAt_normalExpIn : ∀ᶠ p in 𝓝 ((0 : ℝ), c x), ContDiffAt ℝ 4 (h.normalExpIn τ c e) p ∧
    h.normalVec τ (p.1, c.symm p.2) ∈ g.expDomain ∧ h.normalExp τ (p.1, c.symm p.2) ∈ e.source := by
  have h1 : ContDiffAt ℝ 4 (h.normalExpIn τ c e) (0, c x) :=
    (h.contDiffAt_normalExp_chart τ hg hι hc he hx hx').of_le (show ((4 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have hc0' : Tendsto (fun p : ℝ × F ↦ (p.1, c.symm p.2)) (𝓝 (0, c x)) (𝓝 (0, x)) := by
    have hc0 : ContinuousAt (fun p : ℝ × F ↦ (p.1, c.symm p.2)) (0, c x) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := c.symm) (c.continuousAt_symm (c.map_source hx)) continuousAt_snd)
    have := hc0.tendsto
    rwa [c.left_inv hx] at this
  have hsrc : ∀ᶠ p in 𝓝 ((0 : ℝ), x), h.normalExp τ p ∈ e.source := by
    refine (h.eventually_normalExp τ hg hι x).self_of_nhds.2.continuousAt.preimage_mem_nhds ?_
    rw [(h.normalExp_zero τ hg x).2]; exact e.open_source.mem_nhds hx'
  exact (h1.eventually (by simp)).and ((hc0'.eventually ((h.eventually_normalExp τ hg hι x).mono fun _ hp ↦ hp.1)).and (hc0'.eventually hsrc))

/-- **The lines `s ↦ exp(s N(y))` are geodesics in charts, for `s ≠ 0` too**: `∇_s ∂_s = 0` near `(0, c x)`. -/
theorem eventually_covHess_normalExpIn :
    ∀ᶠ p in 𝓝 ((0 : ℝ), c x), covHess (g.coordIn e) (h.normalExpIn τ c e) p (1, 0) (1, 0) = 0 := by
  have h1i : (1 : ℕ∞ω) ≤ ∞ := by simp
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  have h3i : (3 : ℕ∞ω) ≤ ∞ := show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3i
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le h2i
  have he2 := IsManifold.maximalAtlas_subset_of_le h2i he
  have he1 := mem_atlas_one_of_two he2
  obtain ⟨ε, hε, hball⟩ := _root_.Metric.eventually_nhds_iff.1 (h.eventually_contDiffAt_normalExpIn τ hg hι hc he hx hx')
  filter_upwards [_root_.Metric.ball_mem_nhds _ hε, eventually_foot (h.eventually_isNormalMap τ hg hι hc he hx hx')] with p hp hN
  obtain ⟨s, z⟩ := p
  set Φ := h.normalExpIn τ c e with hΦ
  by_cases hs0 : s = 0
  · subst hs0; exact hN.accel
  -- the segment from `(0, z)` to `(s, z)`
  have hsm : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 4 Φ (t * s, z) ∧ h.normalVec τ (t * s, c.symm z) ∈ g.expDomain ∧
      h.normalExp τ (t * s, c.symm z) ∈ e.source := fun t ht ↦ hball (y := (t * s, z)) (by
    refine lt_of_le_of_lt ?_ hp
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_le_max ?_ le_rfl
    simp only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg s) ht.2)
  set y := c.symm z with hy
  have hmem : (⟨ι y, s • h.unitNormal τ y⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain := by
    have := (hsm 1 ⟨zero_le_one, le_rfl⟩).2.1
    rwa [one_mul] at this
  obtain ⟨-, hgeo, -⟩ := isGeodesicOn_exp_smul (hg.of_le h2i) hmem
  set γ : ℝ → M := fun t ↦ g.exp ⟨ι y, t • s • h.unitNormal τ y⟩ with hγ
  have hγe : ∀ t, γ t = h.normalExp τ (t * s, y) := fun t ↦ by
    change g.exp _ = g.exp ⟨ι y, (t * s) • h.unitNormal τ y⟩
    rw [mul_smul]
  have hms : MapsTo γ (Icc 0 1) e.source := fun t ht ↦ by rw [hγe]; exact (hsm t ht).2.2
  have hγΦ : ∀ t, e (γ t) = Φ (t * s, z) := fun t ↦ by rw [hγe]; rfl
  have hu := uniqueDiffOn_Icc_zero_one
  have hgeoIn := ((isGeodesicIn_iff he1 hu).1 ((isGeodesicOn_iff_isGeodesicIn (hg.of_le h1i) he2 hu hms).1 hgeo)).2
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (t * s, z)) ((s, 0) : ℝ × F) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).mul_const s).prodMk (hasDerivAt_const t z)
  have hW : EqOn (velocityIn e γ (Icc 0 1)) (fun t ↦ fderiv ℝ Φ (t * s, z) (s, 0)) (Icc 0 1) := fun t ht ↦ by
    have h1 := ((hsm t ht).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 := (h1.hasDerivWithinAt (s := Icc (0 : ℝ) 1)).congr (f₁ := fun t ↦ e (γ t)) (fun s _ ↦ hγΦ s) (hγΦ t)
    exact (hu t ht).eq_deriv _ (hgeoIn t ht).1 h2
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΦs : ContDiffAt ℝ 2 Φ (s, z) := by
    have := (hsm 1 h11).1.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)
    rwa [one_mul] at this
  -- the geodesic equation at `t = 1`
  have hD2 : fderiv ℝ (fderiv ℝ Φ) (s, z) (s, 0) (s, 0) =
      -g.christoffelIn e (Φ (s, z)) (fderiv ℝ Φ (s, z) (s, 0)) (fderiv ℝ Φ (s, z) (s, 0)) := by
    have h1 := (hgeoIn 1 h11).2.congr (f₁ := fun t ↦ fderiv ℝ Φ (t * s, z) (s, 0)) (fun s hs ↦ (hW hs).symm) (hW h11).symm
    have h2 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (s, z)) ((1 : ℝ) * s, z) := by
      rw [one_mul]; exact hasFDerivAt_fderiv_of_contDiffAt hΦs
    have h3 := ((h2.comp_hasDerivAt (1 : ℝ) (hline 1)).clm_apply (hasDerivAt_const (1 : ℝ) ((s, 0) : ℝ × F)))
    have h4 := (hu 1 h11).eq_deriv _ (h3.hasDerivWithinAt (s := Icc (0 : ℝ) 1)) h1
    simp only [map_zero, add_zero] at h4
    refine h4.trans ?_
    rw [hW h11, hγΦ]
    simp only [one_mul]
  have h5 : covHess (g.coordIn e) Φ (s, z) (s, 0) (s, 0) = 0 := by
    rw [covHess_apply, hD2]; exact neg_add_cancel _
  have hsc : ((s, 0) : ℝ × F) = s • (1, 0) := by simp
  rw [hsc] at h5
  simp only [map_smul, _root_.smul_apply, smul_smul] at h5
  exact (smul_eq_zero.1 h5).resolve_left (mul_ne_zero hs0 hs0)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, F) ∞ S] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] hg hι in
include h in
/-- The induced metric in charts is positive definite. -/
theorem pullField_readIn_pos (w : F) (hw : w ≠ 0) : 0 < pullField (g.coordIn e) (readIn c e ι) (c x) w w := by
  have h1i : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hc1 := IsManifold.maximalAtlas_subset_of_le h1i hc
  rw [h.pullField_readIn_apply hc1 (IsManifold.maximalAtlas_subset_of_le h1i he) hx hx']
  refine h.diffAt_pos x fun h0 ↦ hw ?_
  have h3 := dchart_comp_dsymm hc1 (c.map_source hx)
  rw [c.left_inv hx] at h3
  have h4 := congrArg (fun L : F →L[ℝ] F ↦ L w) h3
  change dchart c x (dsymm c (c x) w) = w at h4
  rw [← h4]
  exact (congrArg (dchart c x) h0).trans (map_zero _)

/-- The derivative of the normal exponential map read in charts is invertible near `(0, c x)`. -/
theorem eventually_isInvertible_fderiv_normalExpIn : ∀ᶠ p in 𝓝 ((0 : ℝ), c x), (fderiv ℝ (h.normalExpIn τ c e) p).IsInvertible := by
  haveI : Nonempty S := ⟨x⟩
  haveI := h.finiteDimensional_model
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hdim : finrank ℝ (ℝ × F) = finrank ℝ E := by rw [finrank_prod, finrank_self, add_comm, h.finrank_add_one]
  let L : (ℝ × F) ≃L[ℝ] E := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ (h.normalExpIn τ c e) (0, c x) : ℝ × F →ₗ[ℝ] E)
    (h.injective_fderiv_normalExp τ hg hι hc he hx hx') hdim).toContinuousLinearEquiv
  have hL : fderiv ℝ (h.normalExpIn τ c e) (0, c x) = (L : ℝ × F →L[ℝ] E) := ContinuousLinearMap.ext fun X ↦ rfl
  have h1 := ((h.eventually_contDiffAt_normalExpIn τ hg hι hc he hx hx').self_of_nhds.1.fderiv_right (m := 0) (by norm_num)).continuousAt
  rw [ContinuousAt, hL] at h1
  exact (h1.eventually (ContinuousLinearEquiv.nhds L)).mono fun p ⟨e, he⟩ ↦ ⟨e, he⟩

/-- **Gaussian normal coordinates**: read by the normal exponential map of a smooth spacelike hypersurface, a smooth metric is `-dt² + h(t, y)` near
`(0, c x)`, for `t ≠ 0` too. -/
theorem isGaussianForm_normalExpIn : IsGaussianForm (pullField (g.coordIn e) (h.normalExpIn τ c e)) (c x) := by
  haveI : Nonempty S := ⟨x⟩
  haveI := h.finiteDimensional_model
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have he1 := IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he
  have he2 := IsManifold.maximalAtlas_subset_of_le (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) he
  have hy : readIn c e ι (c x) = e (ι x) := readIn_apply hx
  refine (h.eventually_isNormalMap τ hg hι hc he hx hx').self_of_nhds.isGaussianForm ?_ (g.coordIn_symm e) ?_
    (h.eventually_covHess_normalExpIn τ hg hι hc he hx hx') (h.pullField_readIn_pos hc he hx hx')
  · rw [hy]; exact (hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt_coordIn (k := 2) (by norm_num) he2 (e.map_source hx')
  · rw [hy]
    filter_upwards [e.open_target.mem_nhds (e.map_source hx')] with z hz using g.isInvertible_coordIn he1 hz

end One

/-- **Uniqueness of a vacuum metric in Gaussian coordinates.** `gM` and `gN` are smooth Ricci-flat metrics, `ι : S → M` and `ι' : S → N` smooth spacelike
hypersurfaces with the same data `(ḡ, k̄)` near `x` for the future unit normals. Then the metrics read by the two normal exponential maps, in any charts `c`
of `S`, `e` of `M`, `e'` of `N`, are equal near `(0, c x)`, on both sides of the hypersurface. No existence theorem and no causality is used. -/
theorem pullField_normalExpIn_eventuallyEq {M N : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    {gM : Metric E M} {gN : Metric E N} {ι : S → M} {ι' : S → N} (h : gM.IsSpacelikeHypersurface F ι) (τM : TimeOrientation gM)
    (h' : gN.IsSpacelikeHypersurface F ι') (τN : TimeOrientation gN) (hgM : gM.IsCkMetric ∞) (hgN : gN.IsCkMetric ∞)
    (hRM : IsRicciFlat M gM) (hRN : IsRicciFlat N gN) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) (hι' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι') {x : S}
    (hdata : ∀ᶠ y in 𝓝 x, h.SameDataAt τM h' τN y) {c : OpenPartialHomeomorph S F} {e : OpenPartialHomeomorph M E} {e' : OpenPartialHomeomorph N E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ S) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N)
    (hx : x ∈ c.source) (hxe : ι x ∈ e.source) (hxe' : ι' x ∈ e'.source) :
    pullField (gM.coordIn e) (h.normalExpIn τM c e) =ᶠ[𝓝 ((0 : ℝ), c x)] pullField (gN.coordIn e') (h'.normalExpIn τN c e') := by
  haveI : Nonempty S := ⟨x⟩
  haveI := h.finiteDimensional_model
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1i : (1 : ℕ∞ω) ≤ ∞ := by simp
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  have h3i : (3 : ℕ∞ω) ≤ ∞ := show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  have h4i : (4 : ℕ∞ω) ≤ ∞ := show ((4 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  haveI : IsManifold 𝓘(ℝ, E) 4 M := .of_le h4i
  haveI : IsManifold 𝓘(ℝ, E) 4 N := .of_le h4i
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le h2i
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le h2i
  haveI : IsManifold 𝓘(ℝ, F) 2 S := .of_le h2i
  have hc2 := IsManifold.maximalAtlas_subset_of_le h2i hc
  have hc1 := IsManifold.maximalAtlas_subset_of_le h1i hc
  have he4 := IsManifold.maximalAtlas_subset_of_le h4i he
  have he4' := IsManifold.maximalAtlas_subset_of_le h4i he'
  have he2 := IsManifold.maximalAtlas_subset_of_le h2i he
  have he2' := IsManifold.maximalAtlas_subset_of_le h2i he'
  have he1 := IsManifold.maximalAtlas_subset_of_le h1i he
  have he1' := IsManifold.maximalAtlas_subset_of_le h1i he'
  have hy : readIn c e ι (c x) = e (ι x) := readIn_apply hx
  have hy' : readIn c e' ι' (c x) = e' (ι' x) := readIn_apply hx
  have dM := coordIn_chart_data (hgM.of_le h3i) he4 (e.map_source hxe)
  have dN := coordIn_chart_data (hgN.of_le h3i) he4' (e'.map_source hxe')
  have hpt := (eventually_chart_point (c := c) (e := e) (ι := ι) hx hxe hι.continuous.continuousAt hdata).and
    (eventually_chart_point (c := c) (e := e') (ι := ι') hx hxe' hι'.continuous.continuousAt hdata)
  refine IsNormalMap.pullField_eventuallyEq (h.eventually_isNormalMap τM hgM hι hc he hx hxe) (h'.eventually_isNormalMap τN hgN hι' hc he' hx hxe')
    (by rw [hy]; exact dM.1) (by rw [hy']; exact dN.1) (gM.coordIn_symm e) (gN.coordIn_symm e') (by rw [hy]; exact dM.2.2) (by rw [hy']; exact dN.2.2)
    (h.eventually_contDiffAt_normalExpIn τM hgM hι hc he hx hxe).self_of_nhds.1 (h'.eventually_contDiffAt_normalExpIn τN hgN hι' hc he' hx hxe').self_of_nhds.1
    (h.eventually_isInvertible_fderiv_normalExpIn τM hgM hι hc he hx hxe) (h'.eventually_isInvertible_fderiv_normalExpIn τN hgN hι' hc he' hx hxe')
    (h.eventually_covHess_normalExpIn τM hgM hι hc he hx hxe) (h'.eventually_covHess_normalExpIn τN hgN hι' hc he' hx hxe') ?_ ?_
    (h.pullField_readIn_pos hc he hx hxe) ?_ ?_
  · rw [hy]; filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with z hz using ricciTrace_eq_zero_of_isRicciFlat hRM he4 hz
  · rw [hy']; filter_upwards [e'.open_target.mem_nhds (e'.map_source hxe')] with z hz using ricciTrace_eq_zero_of_isRicciFlat hRN he4' hz
  · filter_upwards [hpt] with z hz
    obtain ⟨⟨z1, z2, z3, z4⟩, -, -, z5, -⟩ := hz
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    have q := h.pullField_readIn_apply hc1 he1 z2 z3 v w
    have q' := h'.pullField_readIn_apply hc1 he1' z2 z5 v w
    rw [c.right_inv z1] at q q'
    rw [q, q']
    exact (z4.induced_eq _ _).symm
  · filter_upwards [hpt] with z hz v w
    obtain ⟨⟨z1, z2, z3, z4⟩, -, -, z5, -⟩ := hz
    have hdc : ∀ w : F, dchart c (c.symm z) (dsymm c z w) = w := fun w ↦ congrArg (fun L : F →L[ℝ] F ↦ L w) (dchart_comp_dsymm hc1 z1)
    have q := z4.second_eq (dsymm c z v) (dsymm c z w)
    rw [h'.secondFundamentalForm_eq_chart τN (hgN.of_le h1i) (hι'.of_le h2i) hc2 he2' z2 z5,
      h.secondFundamentalForm_eq_chart τM (hgM.of_le h1i) (hι.of_le h2i) hc2 he2 z2 z3, neg_inj, hdc, hdc, hessIn, hessIn, c.right_inv z1] at q
    exact q.symm

end Metric.IsSpacelikeHypersurface

end Lorentz
