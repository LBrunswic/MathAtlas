import Lorentz.SecondFundamentalForm.Natural
import Lorentz.GaussLemma.ExpDomain

/-!
# The normal exponential map of a spacelike hypersurface

Target T-lor-second-fundamental-form (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 4. No label is
marked.

* `normalExp τ (s, x) = exp_{ι x}(s N(x))`, a map `ℝ × S → M`, `N` the future unit normal.
* `isNormalMap_normalExp`: read in charts it is a normal map (`IsNormalMap`): along `s = 0`, `∂_s = N` and `∇_s ∂_s = 0`. So the
  metric in Gaussian coordinates is `-ds² + ḡ` with the time derivative `2 k̄` there.
* `isLocalDiffeomorphAt_normalExp`: it is a local diffeomorphism, of class C^∞, at the points `(0, x)`.
* `exists_isOpen_injOn`: a topological lemma: a map locally injective near a set `T`, and a topological embedding on `T`, is
  injective on a neighbourhood of `T`. For metrizable spaces.
* `exists_isOpen_injOn_normalExp`: for `ι` an embedding, `normalExp` is injective, and a local diffeomorphism, on an open
  neighbourhood of `{0} × S`: **Gaussian normal coordinates near the whole hypersurface**.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `M` Hausdorff | ✓ carried, for `exp` |
| `S` compact, or closed in `M` | ⚠ weakened: `ι` a topological embedding |
| `M` second countable | ⚠ weakened: `ι(S)` is in an open metrizable subset of `M` |

## SCOPE (disclosed)

* Smooth metrics and hypersurfaces only.
* The neighbourhood of `{0} × S` is not uniform in `s`: no `ε` is claimed with `(-ε, ε) × S` in it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

/-! ### Injectivity near a set -/

/-- **Injectivity near a set.** `f : X → Y` is continuous and locally injective at the points of `T`, and near `f p`, `p ∈ T`, the
only points of `f(T)` are the images of points of `T` near `p`. Then `f` is injective on an open set containing `T`. The space `X`,
and an open set `A` containing `f(T)`, are metrizable. -/
theorem exists_isOpen_injOn {X Y : Type*} [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Y] {A : Set Y}
    (hA : IsOpen A) [MetrizableSpace A] {f : X → Y} {T : Set X} (hfA : ∀ p ∈ T, f p ∈ A)
    (hc : ∀ p ∈ T, ContinuousAt f p) (hloc : ∀ p ∈ T, ∃ V ∈ 𝓝 p, InjOn f V)
    (hemb : ∀ p ∈ T, ∀ V ∈ 𝓝 p, ∃ W ∈ 𝓝 (f p), ∀ q ∈ T, f q ∈ W → q ∈ V) :
    ∃ U : Set X, IsOpen U ∧ T ⊆ U ∧ InjOn f U := by
  letI : MetricSpace X := metrizableSpaceMetric X
  letI : MetricSpace A := metrizableSpaceMetric A
  have h1 : ∀ p : T, ∃ δ > 0, InjOn f (_root_.Metric.ball (p : X) δ) := fun p ↦ by
    obtain ⟨V, hV, hi⟩ := hloc p p.2
    obtain ⟨δ, hδ, hs⟩ := _root_.Metric.mem_nhds_iff.1 hV
    exact ⟨δ, hδ, hi.mono hs⟩
  choose δ hδ hinj using h1
  have h2 : ∀ p : T, ∃ η > 0, η ≤ δ p ∧ ∀ q : T, dist (⟨f q, hfA q q.2⟩ : A) ⟨f p, hfA p p.2⟩ < η →
      dist (q : X) p < δ p / 2 := fun p ↦ by
    obtain ⟨W, hW, hWq⟩ := hemb p p.2 _ (_root_.Metric.ball_mem_nhds (p : X) (half_pos (hδ p)))
    have hW' : Subtype.val ⁻¹' W ∈ 𝓝 (⟨f p, hfA p p.2⟩ : A) := continuous_subtype_val.continuousAt.preimage_mem_nhds hW
    obtain ⟨η, hη, hs⟩ := _root_.Metric.mem_nhds_iff.1 hW'
    refine ⟨min η (δ p), lt_min hη (hδ p), min_le_right _ _, fun q hq ↦ ?_⟩
    exact hWq q q.2 (hs (_root_.Metric.mem_ball.2 (hq.trans_le (min_le_left _ _))))
  choose η hη hηδ hηq using h2
  let Q : T → Set X := fun p ↦ {z | dist z p < η p / 4 ∧ ∃ hz : f z ∈ A, dist (⟨f z, hz⟩ : A) ⟨f p, hfA p p.2⟩ < η p / 2}
  have hQ : ∀ p : T, Q p ∈ 𝓝 (p : X) := fun p ↦ by
    refine inter_mem (_root_.Metric.ball_mem_nhds (p : X) (by have := hη p; positivity)) ?_
    have h3 : Subtype.val '' _root_.Metric.ball (⟨f p, hfA p p.2⟩ : A) (η p / 2) ∈ 𝓝 (f p) :=
      hA.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds (x := ⟨f p, hfA p p.2⟩)
        (_root_.Metric.ball_mem_nhds _ (half_pos (hη p)))
    refine mem_of_superset (hc p p.2 h3) ?_
    rintro z ⟨a, ha, haz⟩
    have hz : f z ∈ A := haz ▸ a.2
    refine ⟨hz, ?_⟩
    have h4 : (⟨f z, hz⟩ : A) = a := Subtype.ext haz.symm
    rw [h4]; exact ha
  refine ⟨⋃ p : T, interior (Q p), isOpen_iUnion fun p ↦ isOpen_interior, fun p hp ↦
    mem_iUnion.2 ⟨⟨p, hp⟩, mem_interior_iff_mem_nhds.2 (hQ ⟨p, hp⟩)⟩, ?_⟩
  have key : ∀ p q : T, η q ≤ η p → ∀ z ∈ Q p, ∀ z' ∈ Q q, f z = f z' → z = z' := by
    rintro p q hpq z ⟨hz1, hzA, hz2⟩ z' ⟨hz1', hzA', hz2'⟩ hzz
    have h3 : (⟨f z', hzA'⟩ : A) = ⟨f z, hzA⟩ := Subtype.ext hzz.symm
    rw [h3] at hz2'
    have h4 : dist (⟨f q, hfA q q.2⟩ : A) ⟨f p, hfA p p.2⟩ < η p := by
      have := dist_triangle_left (⟨f q, hfA q q.2⟩ : A) ⟨f p, hfA p p.2⟩ ⟨f z, hzA⟩
      linarith
    have h5 := hηq p q h4
    have h6 := dist_triangle z' (q : X) (p : X)
    have h7 := hηδ p
    have h8 := hη p
    refine hinj p (_root_.Metric.mem_ball.2 ?_) (_root_.Metric.mem_ball.2 ?_) hzz <;> linarith
  rintro z hz z' hz' hzz
  obtain ⟨p, hp⟩ := mem_iUnion.1 hz
  obtain ⟨q, hq⟩ := mem_iUnion.1 hz'
  rcases le_total (η q) (η p) with h | h
  · exact key p q h z (interior_subset hp) z' (interior_subset hq) hzz
  · exact (key q p h z' (interior_subset hq) z (interior_subset hp) hzz.symm).symm

/-! ### The normal exponential map -/

universe u v w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type w'} [TopologicalSpace S] [ChartedSpace F S]
  {g : Metric E M} {ι : S → M}

namespace Metric.IsSpacelikeHypersurface

variable [FiniteDimensional ℝ E] (h : g.IsSpacelikeHypersurface F ι) (τ : TimeOrientation g)

/-- The vector `s N(x)` at `ι x`. -/
def normalVec (p : ℝ × S) : TangentBundle 𝓘(ℝ, E) M := ⟨ι p.2, p.1 • h.unitNormal τ p.2⟩

/-- **The normal exponential map** `(s, x) ↦ exp_{ι x}(s N(x))`. -/
def normalExp (p : ℝ × S) : M := g.exp (h.normalVec τ p)

theorem contMDiff_normalVec [IsManifold 𝓘(ℝ, F) 1 S] {m n : ℕ∞ω} (hg : g.IsCkMetric m)
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) n ι) (hmn : m + 1 ≤ n) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, E).tangent m (h.normalVec τ) := by
  rintro ⟨s₀, x₀⟩
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) m (Prod.snd : ℝ × S → S) (s₀, x₀) := contMDiffAt_snd
  refine contMDiffAt_totalSpace.2 ⟨ContMDiffAt.comp (g := ι) (s₀, x₀) ((hι.of_le (le_self_add.trans hmn)) x₀) h1, ?_⟩
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, E) m (fun p : ℝ × S ↦ p.1 • h.normalCoord τ x₀ p.2) (s₀, x₀) :=
    contMDiffAt_fst.smul ((h.contMDiffAt_normalCoord τ hg hι hmn x₀).comp (s₀, x₀) h1)
  refine h2.congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
  exact map_smul (toCoord (E := E) (ι x₀) (ι p.2)) p.1 (h.unitNormal τ p.2 : E)

variable [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ S]

omit [ChartedSpace F S] [IsManifold 𝓘(ℝ, F) ∞ S] [TopologicalSpace S] [NormedSpace ℝ F] [T2Space M]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [IsManifold 𝓘(ℝ, E) 1 M] in
private theorem man3 : IsManifold 𝓘(ℝ, E) 3 M :=
  .of_le (n := ∞) (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)

private theorem two_le_infty' : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

private theorem three_le_infty' : (3 : ℕ∞ω) ≤ ∞ := show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

variable (hg : g.IsCkMetric ∞) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)

omit [IsManifold 𝓘(ℝ, F) ∞ S] in
include hg in
theorem normalExp_zero (x : S) : h.normalVec τ (0, x) ∈ g.expDomain ∧ h.normalExp τ (0, x) = ι x := by
  haveI := man3 (E := E) (M := M)
  have h1 : h.normalVec τ (0, x) = ⟨ι x, 0⟩ := by
    change (⟨ι x, (0 : ℝ) • h.unitNormal τ x⟩ : TangentBundle 𝓘(ℝ, E) M) = _
    rw [zero_smul]
  rw [normalExp, h1]
  exact exp_zero (hg.of_le two_le_infty') (ι x)

include hg hι

theorem eventually_normalExp (x : S) : ∀ᶠ p in 𝓝 ((0 : ℝ), x), h.normalVec τ p ∈ g.expDomain ∧
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, E) ∞ (h.normalExp τ) p := by
  haveI := man3 (E := E) (M := M)
  haveI : IsManifold 𝓘(ℝ, F) 1 S := .of_le (n := ∞) (by simp)
  have h1 := h.contMDiff_normalVec τ hg hι (m := ∞) (by simp)
  have h2 := eventually_contMDiffAt_exp_of_mem (g := g) (m := ⊤) (by simp) (n := ∞) (k := ∞) (by simp) (by simp) hg
    (h.normalExp_zero τ hg x).1
  filter_upwards [h1.continuous.continuousAt.eventually h2] with p hp
  exact ⟨hp.1, hp.2.comp p (h1 p)⟩

section Chart

variable {c : OpenPartialHomeomorph S F} {e : OpenPartialHomeomorph M E}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ S) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)

include hc he

omit [IsManifold 𝓘(ℝ, F) ∞ S] in
theorem contDiffAt_normalExp_chart [IsManifold 𝓘(ℝ, F) ∞ S] {x : S} (hx : x ∈ c.source) (hx' : ι x ∈ e.source) :
    ContDiffAt ℝ ∞ (fun p : ℝ × F ↦ e (h.normalExp τ (p.1, c.symm p.2))) (0, c x) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × F) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) ∞ (fun p : ℝ × F ↦ (p.1, c.symm p.2)) (0, c x) :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk (ContMDiffAt.comp (g := c.symm) (0, c x)
      (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)) contDiff_snd.contMDiff.contMDiffAt)
  have h2 : ((0 : ℝ), c.symm (c x)) = (0, x) := by rw [c.left_inv hx]
  refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp_of_eq (g := e) (y := ι x)
    (contMDiffAt_of_mem_maximalAtlas he hx') (ContMDiffAt.comp_of_eq (g := h.normalExp τ)
      (h.eventually_normalExp τ hg hι x).self_of_nhds.2 h1 h2) ?_)
  change h.normalExp τ (0, c.symm (c x)) = _
  rw [h2, (h.normalExp_zero τ hg x).2]

/-- Along the ray `s ↦ exp(s N)`: the first derivative at `0` is `N`, and the covariant second derivative vanishes. -/
theorem normalExp_ray {x : S} (hx : x ∈ c.source) (hx' : ι x ∈ e.source) :
    fderiv ℝ (fun p : ℝ × F ↦ e (h.normalExp τ (p.1, c.symm p.2))) (0, c x) (1, 0) =
        dchart e (ι x) (h.unitNormal τ x) ∧
      covHess (g.coordIn e) (fun p : ℝ × F ↦ e (h.normalExp τ (p.1, c.symm p.2))) (0, c x) (1, 0) (1, 0) = 0 := by
  haveI := man3 (E := E) (M := M)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le two_le_infty'
  set Φ : ℝ × F → E := fun p ↦ e (h.normalExp τ (p.1, c.symm p.2)) with hΦ
  have hΦ2 : ContDiffAt ℝ 2 Φ (0, c x) := (h.contDiffAt_normalExp_chart τ hg hι hc he hx hx').of_le two_le_infty'
  have he2 := IsManifold.maximalAtlas_subset_of_le two_le_infty' he
  have he1 := mem_atlas_one_of_two he2
  -- a small time
  have h0 := h.normalExp_zero τ hg x
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ Φ (s, c x) ∧ h.normalVec τ (s, x) ∈ g.expDomain ∧
      h.normalExp τ (s, x) ∈ e.source := by
    have h1 : ContinuousAt (fun s : ℝ ↦ (s, c x)) 0 := by fun_prop
    have h2 : ContinuousAt (fun s : ℝ ↦ (s, x)) 0 := by fun_prop
    refine (h1.eventually (eventually_differentiableAt hΦ2)).and ?_
    refine (h2.eventually ((h.eventually_normalExp τ hg hι x).mono fun p hp ↦ hp.1)).and ?_
    refine h2.eventually ((h.eventually_normalExp τ hg hι x).self_of_nhds.2.continuousAt.preimage_mem_nhds ?_)
    rw [h0.2]; exact e.open_source.mem_nhds hx'
  obtain ⟨ε', hε', hball⟩ := _root_.Metric.eventually_nhds_iff.1 hev
  set ε := ε' / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hsm : ∀ t ∈ Icc (0 : ℝ) 1, dist (t * ε) 0 < ε' := fun t ht ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ht.1 hε0.le)]
    nlinarith [ht.2]
  have hmem : (⟨ι x, ε • h.unitNormal τ x⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain := by
    have := (hball (hsm 1 ⟨zero_le_one, le_rfl⟩)).2.1
    rwa [one_mul] at this
  obtain ⟨-, hgeo, hvel⟩ := isGeodesicOn_exp_smul (hg.of_le two_le_infty') hmem
  set γ : ℝ → M := fun t ↦ g.exp ⟨ι x, t • ε • h.unitNormal τ x⟩ with hγ
  have hγe : ∀ t, γ t = h.normalExp τ (t * ε, x) := fun t ↦ by
    change g.exp _ = g.exp ⟨ι x, (t * ε) • h.unitNormal τ x⟩
    rw [mul_smul]
  have hs : MapsTo γ (Icc 0 1) e.source := fun t ht ↦ by rw [hγe]; exact (hball (hsm t ht)).2.2
  have hγΦ : ∀ t, e (γ t) = Φ (t * ε, c x) := fun t ↦ by
    rw [hγe]; simp only [hΦ, c.left_inv hx]
  have hu := uniqueDiffOn_Icc_zero_one
  have hgeoIn := ((isGeodesicIn_iff he1 hu).1
    ((isGeodesicOn_iff_isGeodesicIn (hg.of_le (by simp)) he2 hu hs).1 hgeo)).2
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (t * ε, c x)) ((ε, 0) : ℝ × F) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).mul_const ε).prodMk (hasDerivAt_const t (c x))
  have hW : EqOn (velocityIn e γ (Icc 0 1)) (fun t ↦ fderiv ℝ Φ (t * ε, c x) (ε, 0)) (Icc 0 1) := fun t ht ↦ by
    have h1 := (hball (hsm t ht)).1.hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 := (h1.hasDerivWithinAt (s := Icc (0 : ℝ) 1)).congr (f₁ := fun t ↦ e (γ t)) (fun s _ ↦ hγΦ s) (hγΦ t)
    exact (hu t ht).eq_deriv _ (hgeoIn t ht).1 h2
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the first derivative
  have hvel0 : fderiv ℝ Φ (0, c x) (ε, 0) = ε • dchart e (ι x) (h.unitNormal τ x) := by
    have h1 := hW h01
    simp only [zero_mul] at h1
    rw [← h1]
    have key : ∀ p q : TangentBundle 𝓘(ℝ, E) M, p = q → dchart e p.1 p.2 = dchart e q.1 q.2 := by
      rintro p _ rfl; rfl
    exact (key _ _ hvel).trans (map_smul (dchart e (ι x)) ε (h.unitNormal τ x : E))
  have hsc : ((ε, 0) : ℝ × F) = ε • (1, 0) := by simp
  -- the second derivative
  have hD2 : fderiv ℝ (fderiv ℝ Φ) (0, c x) (ε, 0) (ε, 0) =
      -g.christoffelIn e (e (ι x)) (fderiv ℝ Φ (0, c x) (ε, 0)) (fderiv ℝ Φ (0, c x) (ε, 0)) := by
    have h1 := (hgeoIn 0 h01).2.congr (f₁ := fun t ↦ fderiv ℝ Φ (t * ε, c x) (ε, 0)) (fun s hs ↦ (hW hs).symm)
      (hW h01).symm
    have h2 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (0, c x)) ((0 : ℝ) * ε, c x) := by
      rw [zero_mul]; exact hasFDerivAt_fderiv_of_contDiffAt hΦ2
    have h3 := ((h2.comp_hasDerivAt (0 : ℝ) (hline 0)).clm_apply (hasDerivAt_const (0 : ℝ) ((ε, 0) : ℝ × F)))
    have h4 := (hu 0 h01).eq_deriv _ (h3.hasDerivWithinAt (s := Icc (0 : ℝ) 1)) h1
    simp only [map_zero, add_zero] at h4
    refine h4.trans ?_
    rw [hW h01, hγe]
    simp only [zero_mul, h0.2]
  refine ⟨?_, ?_⟩
  · rw [hsc, map_smul] at hvel0
    exact smul_right_injective E hε0.ne' hvel0
  · have h5 : covHess (g.coordIn e) Φ (0, c x) (ε, 0) (ε, 0) = 0 := by
      have h6 : Φ (0, c x) = e (ι x) := by
        have := hγΦ 0
        rw [zero_mul] at this
        rw [← this, hγe, zero_mul, h0.2]
      rw [covHess_apply, hD2, h6]
      exact neg_add_cancel _
    rw [hsc] at h5
    simp only [map_smul, _root_.smul_apply, smul_smul] at h5
    exact (smul_eq_zero.1 h5).resolve_left (mul_pos hε0 hε0).ne'

/-- **The normal exponential map read in charts is a normal map** (`IsNormalMap`). -/
theorem isNormalMap_normalExp {x : S} (hx : x ∈ c.source) (hx' : ι x ∈ e.source) :
    IsNormalMap (g.coordIn e) (readIn c e ι) (fun z ↦ dchart e (ι (c.symm z)) (h.unitNormal τ (c.symm z)))
      (fun p : ℝ × F ↦ e (h.normalExp τ (p.1, c.symm p.2))) (c x) := by
  have he1 := IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he
  have hc1 := IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) hc
  have hev : ∀ᶠ z in 𝓝 (c x), ∃ y ∈ c.source, ι y ∈ e.source ∧ c y = z := by
    have h2 := c.continuousAt_symm (c.map_source hx)
    rw [ContinuousAt, c.left_inv hx] at h2
    filter_upwards [c.open_target.mem_nhds (c.map_source hx),
      h2.eventually (hι.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx'))] with z hz hz'
    exact ⟨c.symm z, c.map_target hz, hz', c.right_inv hz⟩
  refine ⟨(h.contDiffAt_normalExp_chart τ hg hι hc he hx hx').of_le two_le_infty', ?_, ?_, ?_, ?_,
    (h.normalExp_ray τ hg hι hc he hx hx').2⟩
  · refine .of_forall fun y ↦ ?_
    change e (h.normalExp τ (0, c.symm y)) = e (ι (c.symm y))
    rw [(h.normalExp_zero τ hg _).2]
  · filter_upwards [hev] with z hz
    obtain ⟨y, hy, hy', rfl⟩ := hz
    rw [(h.normalExp_ray τ hg hι hc he hy hy').1, c.left_inv hy]
  · filter_upwards [hev] with z hz w
    obtain ⟨y, hy, hy', rfl⟩ := hz
    have h2 : dchart c y (dsymm c (c y) w) = w := by
      have h3 := dchart_comp_dsymm hc1 (c.map_source hy)
      rw [c.left_inv hy] at h3
      exact congrArg (fun L : F →L[ℝ] F ↦ L w) h3
    rw [readIn_apply hy, c.left_inv hy, ← h2, fderiv_readIn (h.contMDiff.mdifferentiable one_ne_zero y) hc1 he1 hy hy']
    exact h.coordIn_unitNormal τ he1 hy' _
  · filter_upwards [hev] with z hz
    obtain ⟨y, hy, hy', rfl⟩ := hz
    rw [readIn_apply hy, c.left_inv hy]
    exact (g.val_eq_coordIn he1 hy' _ _).symm.trans (h.unitNormal_spec τ y).2.1

/-- The derivative at `(0, c x)` of the normal exponential map read in charts is injective. -/
theorem injective_fderiv_normalExp {x : S} (hx : x ∈ c.source) (hx' : ι x ∈ e.source) :
    Function.Injective (fderiv ℝ (fun p : ℝ × F ↦ e (h.normalExp τ (p.1, c.symm p.2))) (0, c x)) := by
  have he1 := IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he
  have hc1 := IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) hc
  have hN := h.isNormalMap_normalExp τ hg hι hc he hx hx'
  have hDΦ := hN.fderiv_apply.self_of_nhds
  refine (injective_iff_map_eq_zero _).2 fun X hX ↦ ?_
  rw [hDΦ X] at hX
  have h1 := congrArg (g.coordIn e (readIn c e ι (c x)) (dchart e (ι (c.symm (c x))) (h.unitNormal τ (c.symm (c x))))) hX
  rw [map_add, map_smul, hN.normal.self_of_nhds, hN.unit.self_of_nhds, map_zero, smul_eq_mul] at h1
  have h2 : X.1 = 0 := by linarith
  rw [h2, zero_smul, zero_add] at hX
  have h3 : dchart c x (dsymm c (c x) X.2) = X.2 := by
    have h3 := dchart_comp_dsymm hc1 (c.map_source hx)
    rw [c.left_inv hx] at h3
    exact congrArg (fun L : F →L[ℝ] F ↦ L X.2) h3
  rw [← h3, fderiv_readIn (h.contMDiff.mdifferentiable one_ne_zero x) hc1 he1 hx hx'] at hX
  have h4 : diffAt E F ι x (dsymm c (c x) X.2) = 0 :=
    (isInvertible_dchart he1 hx').injective (hX.trans (map_zero _).symm)
  have h5 : dsymm c (c x) X.2 = 0 := h.mfderiv_injective x (h4.trans (map_zero (diffAt E F ι x)).symm)
  rw [h5, map_zero] at h3
  exact Prod.ext h2 h3.symm

end Chart

/-- **The normal exponential map is a local diffeomorphism at the points of `{0} × S`**, of class C^∞. -/
theorem isLocalDiffeomorphAt_normalExp (x : S) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, E) ∞ (h.normalExp τ) (0, x) := by
  haveI : Nonempty S := ⟨x⟩
  haveI := h.finiteDimensional_model
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  set c := chartAt F x with hcdef
  set e := chartAt E (ι x) with hedef
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ S := IsManifold.chart_mem_maximalAtlas x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hx : x ∈ c.source := mem_chart_source F x
  have hx' : ι x ∈ e.source := mem_chart_source E _
  set Φ : ℝ × F → E := fun p ↦ e (h.normalExp τ (p.1, c.symm p.2)) with hΦ
  have h0 := h.normalExp_zero τ hg x
  -- `Φ` is smooth near `(0, c x)`
  have hc0 : ContinuousAt (fun p : ℝ × F ↦ (p.1, c.symm p.2)) (0, c x) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := c.symm) (c.continuousAt_symm (c.map_source hx)) continuousAt_snd)
  have hc0' : Tendsto (fun p : ℝ × F ↦ (p.1, c.symm p.2)) (𝓝 (0, c x)) (𝓝 (0, x)) := by
    have := hc0.tendsto
    rwa [c.left_inv hx] at this
  have hsrc : ∀ᶠ p in 𝓝 ((0 : ℝ), x), h.normalExp τ p ∈ e.source := by
    refine (h.eventually_normalExp τ hg hι x).self_of_nhds.2.continuousAt.preimage_mem_nhds ?_
    rw [h0.2]; exact e.open_source.mem_nhds hx'
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), c x), ContDiffAt ℝ ∞ Φ p := by
    filter_upwards [hc0'.eventually (h.eventually_normalExp τ hg hι x), hc0'.eventually hsrc,
      continuousAt_snd.eventually (c.open_target.mem_nhds (c.map_source hx))] with p hp1 hp2 hp3
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × F) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) ∞ (fun p : ℝ × F ↦ (p.1, c.symm p.2)) p :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk (ContMDiffAt.comp (g := c.symm) p
        (contMDiffAt_symm_of_mem_maximalAtlas hc hp3) contDiff_snd.contMDiff.contMDiffAt)
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := e) p (contMDiffAt_of_mem_maximalAtlas he hp2)
      (ContMDiffAt.comp (g := h.normalExp τ) p hp1.2 h1))
  obtain ⟨D, hD, hDo, hxD⟩ := eventually_nhds_iff.1 hev
  -- the derivative is invertible
  have hinj : Function.Injective (fderiv ℝ Φ (0, c x)) := h.injective_fderiv_normalExp τ hg hι hc he hx hx'
  have hdim : finrank ℝ (ℝ × F) = finrank ℝ E := by rw [finrank_prod, finrank_self, add_comm, h.finrank_add_one]
  let L : (ℝ × F) ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ Φ (0, c x) : ℝ × F →ₗ[ℝ] E) hinj hdim).toContinuousLinearEquiv
  have hL : HasFDerivAt Φ (L : ℝ × F →L[ℝ] E) (0, c x) := by
    have h1 : (L : ℝ × F →L[ℝ] E) = fderiv ℝ Φ (0, c x) := by
      refine ContinuousLinearMap.ext fun X ↦ rfl
    rw [h1]
    exact ((hD _ hxD).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨Ψ, hΨ, hxΨ, hΨD, hΨs⟩ := exists_openPartialHomeomorph_of_contDiffOn hDo (m := ∞) (by simp)
    (fun p hp ↦ (hD p hp).contDiffWithinAt) hxD L hL
  have hext : ∀ p : ℝ × S, extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) ((0 : ℝ), x) p = (p.1, c p.2) := fun p ↦ by
    simp [mfld_simps, hcdef]
  refine isLocalDiffeomorphAt_of_extChartAt (y := ι x) Ψ (by rw [hext]; exact hxΨ)
    (hΨ ▸ fun p hp ↦ (hD p (hΨD hp)).contDiffWithinAt) hΨs ?_
  filter_upwards [hsrc, continuousAt_snd.eventually (c.open_source.mem_nhds hx)] with p hp hp'
  refine ⟨by simpa [mfld_simps] using hp, ?_⟩
  rw [hext, hΨ]
  simp only [hΦ, c.left_inv hp']
  simp [mfld_simps, hedef]

/-- **Gaussian normal coordinates near the whole hypersurface**: for `ι` a topological embedding, `normalExp` is defined,
injective and a local diffeomorphism on an open set containing `{0} × S`. An open set `A` containing `ι(S)` is metrizable; it can
be `M` if `M` is connected (`Metric.secondCountableTopology`). -/
theorem exists_isOpen_injOn_normalExp (hιe : IsEmbedding ι) {A : Set M} (hA : IsOpen A) [MetrizableSpace A]
    (hιA : range ι ⊆ A) : ∃ U : Set (ℝ × S), IsOpen U ∧ (∀ x, (0, x) ∈ U) ∧ InjOn (h.normalExp τ) U ∧
      ∀ p ∈ U, h.normalVec τ p ∈ g.expDomain ∧
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, E) ∞ (h.normalExp τ) p := by
  haveI : MetrizableSpace S := (hιe.codRestrict A fun x ↦ hιA (mem_range_self x)).metrizableSpace
  have hz : ∀ x, h.normalExp τ (0, x) = ι x := fun x ↦ (h.normalExp_zero τ hg x).2
  have hld := h.isLocalDiffeomorphAt_normalExp τ hg hι
  obtain ⟨U, hU, hTU, hinj⟩ := exists_isOpen_injOn (X := ℝ × S) (Y := M) hA (f := h.normalExp τ) (T := {p | p.1 = 0})
    (by rintro ⟨s, x⟩ (rfl : s = 0); rw [hz]; exact hιA (mem_range_self x))
    (by rintro ⟨s, x⟩ (rfl : s = 0); exact (hld x).contMDiffAt.continuousAt)
    (by
      rintro ⟨s, x⟩ (rfl : s = 0)
      obtain ⟨Ψ, hx, heq⟩ := hld x
      exact ⟨Ψ.source, Ψ.open_source.mem_nhds hx, fun p hp q hq hpq ↦ Ψ.injOn hp hq (by rwa [heq hp, heq hq] at hpq)⟩)
    (by
      rintro ⟨s, x⟩ (rfl : s = 0) V hV
      have h1 : {y : S | ((0 : ℝ), y) ∈ V} ∈ 𝓝 x := (by fun_prop : ContinuousAt (fun y : S ↦ ((0 : ℝ), y)) x) hV
      rw [hιe.isInducing.nhds_eq_comap] at h1
      obtain ⟨W, hW, hWV⟩ := h1
      refine ⟨W, by rwa [hz], ?_⟩
      rintro ⟨s', y⟩ (rfl : s' = 0) hy
      rw [hz] at hy
      exact hWV hy)
  let U' : Set (ℝ × S) := {p | ∀ᶠ q in 𝓝 p, h.normalVec τ q ∈ g.expDomain ∧
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, E) ∞ (h.normalExp τ) q}
  have hU' : IsOpen U' := isOpen_setOf_eventually_nhds
  refine ⟨U ∩ U', hU.inter hU', fun x ↦ ⟨hTU rfl, ?_⟩, hinj.mono inter_subset_left, fun p hp ↦ hp.2.self_of_nhds⟩
  obtain ⟨Ψ, hx, heq⟩ := hld x
  filter_upwards [h.eventually_normalExp τ hg hι x, Ψ.open_source.mem_nhds hx] with q hq hq'
  exact ⟨hq.1, Ψ, hq', heq⟩

end Metric.IsSpacelikeHypersurface

end Lorentz
