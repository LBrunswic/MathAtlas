import Lorentz.Exp.Chart
import Lorentz.IsometricEmbedding

/-!
# The exponential map of a Lorentzian metric, on the manifold

`Metric.expDomain` is the set of the tangent vectors `p` that are the initial velocity of a geodesic
over `[0, 1]`, and `Metric.exp p` is the end point of this geodesic. No chart is in the statement. On a
Hausdorff `M` the end point is unique (`Metric.IsGeodesicOn.exp_eq`).

* `Metric.IsGeodesicOn.exp_smul`: `exp (t γ'(0)) = γ(t)` for a geodesic `γ` on an interval containing
  `0` and `t`, of any sign. `Metric.exp_zero`, `Metric.smul_mem_expDomain`,
  `Metric.isGeodesicOn_exp_smul`: `t ↦ exp (t v)` is the geodesic of initial velocity `v`.
* `Metric.mem_expDomainIn_iff`, `Metric.exp_eq_expIn`: **the relation with a chart** `e`. The coordinates
  of `p` are in `expDomainIn e` if and only if `p` is in `expDomain` and the geodesic stays in `e`, and
  then `exp p` is `expIn e` read in `e`. So `expIn` does not depend on the chart: `Metric.expIn_change`.
* `Metric.eventually_mem_expDomain`, `Metric.eventually_contMDiffAt_exp`,
  `Metric.exists_isOpen_contMDiffOn_exp`: `exp` is defined and C^m on an open neighbourhood of the zero
  section of `TM`.
* `Metric.isLocalDiffeomorphAt_expAt`: `exp_x : T_x M → M` is a local diffeomorphism at `0`, C^m both
  ways, and `Metric.mfderiv_expAt_zero`: its derivative there is the identity.
* `Metric.isLocalDiffeomorphAt_prod_exp`: so is `p ↦ (π p, exp p)`, from `TM` to `M × M`, at every zero
  vector.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `M` Hausdorff | ✓ carried where the uniqueness of the end point is used |
| `g` of class C^n on a C^{n+1} manifold, `m + 1 ≤ n`, `m ≠ 0` | ✓ carried, for the conclusions of class C^m; C² on C³ for the others |
| `g.IsStrong` | ✓ carried (an instance in finite dimension) |

## SCOPE (disclosed)

* `exp p = π p` outside `expDomain`, a junk value.
* The statements are on a neighbourhood of the zero section. That the whole of `expDomain` is open and
  that `exp` is C^m on it is in `Lorentz.GaussLemma.ExpDomain`.
* `Metric.expAt g x : E → M` reads `T_x M` as the model space `E`, to which it is equal by definition in
  mathlib; this is the identification by the derivative of the preferred chart at `x`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

/-! ### Local diffeomorphisms read in charts -/

section Charts

variable {EX HX X EY HY Y : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {I : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY}
  [TopologicalSpace Y] [ChartedSpace HY Y]

/-- The preferred chart of a manifold without boundary, valued in the vector space. -/
def extChart (I : ModelWithCorners ℝ EX HX) [I.Boundaryless] (x : X) : OpenPartialHomeomorph X EX where
  toPartialEquiv := extChartAt I x
  open_source := isOpen_extChartAt_source x
  open_target := isOpen_extChartAt_target x
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x

/-- A map that, read in the preferred charts at `x` and at `y`, is a diffeomorphism of class C^m
between open sets is a local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_extChartAt [I.Boundaryless] [J.Boundaryless] {m : ℕ∞ω}
    [IsManifold I m X] [IsManifold J m Y] {f : X → Y} {x : X} {y : Y}
    (Φ : OpenPartialHomeomorph EX EY) (hx : extChartAt I x x ∈ Φ.source)
    (hΦ : ContDiffOn ℝ m Φ Φ.source) (hΦ' : ContDiffOn ℝ m Φ.symm Φ.target)
    (h : ∀ᶠ z in 𝓝 x, f z ∈ (extChartAt J y).source ∧ extChartAt J y (f z) = Φ (extChartAt I x z)) :
    IsLocalDiffeomorphAt I J m f x := by
  obtain ⟨S, hS, hSo, hxS⟩ := eventually_nhds_iff.1 h
  set Θ : OpenPartialHomeomorph X Y :=
    (((extChart I x).trans Φ).trans (extChart J y).symm).restrOpen S hSo with hΘ
  have hmem : ∀ z ∈ Θ.source, z ∈ (extChartAt I x).source ∧ extChartAt I x z ∈ Φ.source ∧ z ∈ S := by
    intro z hz
    have hz' : ((z ∈ (extChartAt I x).source ∧ extChartAt I x z ∈ Φ.source) ∧
      Φ (extChartAt I x z) ∈ (extChartAt J y).target) ∧ z ∈ S := hz
    exact ⟨hz'.1.1.1, hz'.1.1.2, hz'.2⟩
  have hΘa : ∀ z, Θ z = (extChartAt J y).symm (Φ (extChartAt I x z)) := fun z ↦ rfl
  have hEq : EqOn f Θ Θ.source := fun z hz ↦ by
    obtain ⟨h1, h2⟩ := hS z (hmem z hz).2.2
    rw [hΘa, ← h2, (extChartAt J y).left_inv h1]
  have hxΘ : x ∈ Θ.source := by
    refine ⟨⟨⟨mem_extChartAt_source x, hx⟩, ?_⟩, hxS⟩
    change Φ (extChartAt I x x) ∈ (extChartAt J y).target
    rw [← (hS x hxS).2]
    exact (extChartAt J y).map_source (hS x hxS).1
  refine ⟨{ toPartialEquiv := Θ.toPartialEquiv
            open_source := Θ.open_source
            open_target := Θ.open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, hxΘ, hEq⟩
  · have h1 : ContMDiffOn I 𝓘(ℝ, EY) m (fun z ↦ Φ (extChartAt I x z)) Θ.source :=
      hΦ.contMDiffOn.comp ((contMDiffOn_extChartAt (I := I) (n := m) (x := x)).mono fun z hz ↦ by
        have := (hmem z hz).1; rwa [extChartAt_source] at this) fun z hz ↦ (hmem z hz).2.1
    refine (contMDiffOn_extChartAt_symm (I := J) (n := m) y).comp h1 fun z hz ↦ ?_
    obtain ⟨h1, h2⟩ := hS z (hmem z hz).2.2
    change Φ (extChartAt I x z) ∈ (extChartAt J y).target
    rw [← h2]
    exact (extChartAt J y).map_source h1
  · have ht : ∀ q ∈ Θ.target, q ∈ (extChartAt J y).source ∧ extChartAt J y q ∈ Φ.target ∧
        Φ.symm (extChartAt J y q) ∈ (extChartAt I x).target := by
      intro q hq
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Θ.source, Θ z = q := ⟨_, Θ.map_target hq, Θ.right_inv hq⟩
      obtain ⟨h1, h2⟩ := hS z (hmem z hz).2.2
      rw [← hEq hz, h2]
      refine ⟨h1, Φ.map_source (hmem z hz).2.1, ?_⟩
      rw [Φ.left_inv (hmem z hz).2.1]
      exact (extChartAt I x).map_source (hmem z hz).1
    have h1 : ContMDiffOn J 𝓘(ℝ, EX) m (fun q ↦ Φ.symm (extChartAt J y q)) Θ.target :=
      hΦ'.contMDiffOn.comp ((contMDiffOn_extChartAt (I := J) (n := m) (x := y)).mono fun q hq ↦ by
        have := (ht q hq).1; rwa [extChartAt_source] at this) fun q hq ↦ (ht q hq).2.1
    exact (contMDiffOn_extChartAt_symm (I := I) (n := m) x).comp h1 fun q hq ↦ (ht q hq).2.2

end Charts

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable {g : Metric E M} {e e' : OpenPartialHomeomorph M E} {γ γ' : ℝ → M} {J J' : Set ℝ}

/-! ### Complements on geodesics -/

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- Curves equal on `J` have the same velocities, as curves of the tangent bundle. -/
theorem tangent_congr (h : EqOn γ' γ J) {t : ℝ} (ht : t ∈ J) :
    (⟨γ' t, velocityOn γ' J t⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨γ t, velocityOn γ J t⟩ := by
  have h1 : γ' =ᶠ[𝓝[J] t] γ := eventually_of_mem self_mem_nhdsWithin h
  unfold velocityOn
  rw [h1.mfderivWithin_eq (h ht), h ht]

theorem IsGeodesicOn.congr (h : g.IsGeodesicOn γ J) (hγ : EqOn γ' γ J) : g.IsGeodesicOn γ' J :=
  fun t ht ↦ by
  obtain ⟨U, hU, hU'⟩ := h t ht
  rw [hγ ht]
  exact ⟨U, hU, hU'.congr (hγ.mono inter_subset_left)⟩

/-- The velocity of a geodesic does not change when the interval of times is restricted. -/
theorem IsGeodesicOn.velocityOn_mono (h : g.IsGeodesicOn γ J) (hJ : UniqueDiffOn ℝ J) (hJ' : J' ⊆ J)
    {t : ℝ} (ht : t ∈ J') (hu : UniqueDiffWithinAt ℝ J' t) :
    velocityOn (E := E) γ J' t = velocityOn (E := E) γ J t :=
  velocityOn_of_hasMFDerivWithinAt hu ((h.hasMFDerivWithinAt hJ (hJ' ht)).mono hJ')

/-- A constant curve is a geodesic. -/
theorem isGeodesicOn_const (x : M) (J : Set ℝ) : g.IsGeodesicOn (fun _ ↦ x) J := fun t _ ↦
  ⟨univ, univ_mem, fun _ _ ↦ mem_chart_source E x, fun _ ↦ 0, isIntegralCurveOn_sprayIn_iff.2
    fun s _ ↦ ⟨hasDerivWithinAt_const _ _ _, by simpa using hasDerivWithinAt_const s _ (0 : E)⟩⟩

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem velocityOn_const (x : M) (J : Set ℝ) (t : ℝ) :
    velocityOn (E := E) (fun _ ↦ x) J t = 0 := by
  unfold velocityOn
  rw [mfderivWithin_const]
  rfl

/-! ### Definition -/

variable (g) in
/-- The domain of the exponential map: the tangent vectors that are the initial velocity of a geodesic
over `[0, 1]`. -/
def expDomain : Set (TangentBundle 𝓘(ℝ, E) M) :=
  {p | ∃ γ : ℝ → M, g.IsGeodesicOn γ (Icc 0 1) ∧
    (⟨γ 0, velocityOn γ (Icc 0 1) 0⟩ : TangentBundle 𝓘(ℝ, E) M) = p}

open Classical in
variable (g) in
/-- The **exponential map**: `exp p` is the end point of the geodesic over `[0, 1]` of initial velocity
`p` (`IsGeodesicOn.exp_eq`). Outside of `expDomain` it is the base point of `p`, without meaning. -/
def exp (p : TangentBundle 𝓘(ℝ, E) M) : M :=
  if h : p ∈ g.expDomain then Classical.choose h 1 else p.1

variable (g) in
/-- The exponential map at `x`, a function on the model space `E = T_x M`. -/
def expAt (x : M) (v : E) : M := g.exp ⟨x, v⟩

/-- Some geodesic over `[0, 1]` of initial velocity `p` ends at `exp p`. -/
theorem exists_exp_eq {p : TangentBundle 𝓘(ℝ, E) M} (hp : p ∈ g.expDomain) :
    ∃ γ : ℝ → M, g.IsGeodesicOn γ (Icc 0 1) ∧
      (⟨γ 0, velocityOn γ (Icc 0 1) 0⟩ : TangentBundle 𝓘(ℝ, E) M) = p ∧ g.exp p = γ 1 := by
  refine ⟨Classical.choose hp, (Classical.choose_spec hp).1, (Classical.choose_spec hp).2, ?_⟩
  rw [exp, dif_pos hp]

section Hausdorff

variable [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M]

/-- **`exp` is the end point of every geodesic over `[0, 1]`** with the given initial velocity. -/
theorem IsGeodesicOn.exp_eq (hg : g.IsCkMetric 2) (h : g.IsGeodesicOn γ (Icc 0 1)) :
    (⟨γ 0, velocityOn γ (Icc 0 1) 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ∧
      g.exp ⟨γ 0, velocityOn γ (Icc 0 1) 0⟩ = γ 1 := by
  have h0 : (⟨γ 0, velocityOn γ (Icc 0 1) 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain := ⟨γ, h, rfl⟩
  refine ⟨h0, ?_⟩
  obtain ⟨c, hc, hc0, hc1⟩ := exists_exp_eq h0
  rw [hc1]
  exact hc.eqOn hg h ordConnected_Icc (left_mem_Icc.2 zero_le_one) hc0 (right_mem_Icc.2 zero_le_one)

/-- **`exp (t γ'(0)) = γ(t)`**, for a geodesic `γ` on an interval containing `0` and `t`. -/
theorem IsGeodesicOn.exp_smul (hg : g.IsCkMetric 2) (h : g.IsGeodesicOn γ J) (hJ : J.OrdConnected)
    (hJu : UniqueDiffOn ℝ J) (h0 : 0 ∈ J) {t : ℝ} (ht : t ∈ J) :
    (⟨γ 0, t • velocityOn γ J 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ∧
      g.exp ⟨γ 0, t • velocityOn γ J 0⟩ = γ t := by
  set J₁ : Set ℝ := (fun s ↦ t * s + 0) ⁻¹' J with hJ₁
  have hsub : Icc (0 : ℝ) 1 ⊆ J₁ := fun s hs ↦ by
    have h1 : t * s + 0 ∈ segment ℝ (0 : ℝ) t := by
      rw [segment_eq_image]
      exact ⟨s, hs, by simp [mul_comm]⟩
    exact hJ.convex.segment_subset h0 ht h1
  have hJ₁u : UniqueDiffOn ℝ J₁ := by
    refine uniqueDiffOn_convex (fun a ha b hb c d hc hd hcd ↦ ?_)
      ⟨1 / 2, interior_mono hsub (by rw [interior_Icc]; norm_num)⟩
    have h1 := hJ.convex ha hb hc hd hcd
    simp only [smul_eq_mul] at h1
    change t * (c * a + d * b) + 0 ∈ J
    convert! h1 using 1
    ring
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 := uniqueDiffOn_Icc_zero_one 0 h01
  have h2 : g.IsGeodesicOn (fun s ↦ γ (t * s + 0)) J₁ := h.comp_affine t 0
  have h3 := h2.mono hsub
  have h4 : velocityOn (E := E) (fun s ↦ γ (t * s + 0)) (Icc 0 1) 0 =
      t • velocityOn (E := E) γ J (t * 0 + 0) := by
    rw [← velocityOn_comp_affine h hJu t 0 (s := 0) (hsub h01) (hu.mono hsub)]
    exact h2.velocityOn_mono hJ₁u hsub h01 hu
  have h5 : ∀ r : ℝ, r = 0 → (⟨γ r, t • velocityOn γ J r⟩ : TangentBundle 𝓘(ℝ, E) M) =
      ⟨γ 0, t • velocityOn γ J 0⟩ := by rintro r rfl; rfl
  have h6 := h3.exp_eq hg
  rw [h4, h5 _ (by simp)] at h6
  simpa using h6

/-- **`exp` of a zero vector is its base point.** -/
theorem exp_zero (hg : g.IsCkMetric 2) (x : M) :
    (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ∧ g.exp ⟨x, 0⟩ = x := by
  have h := (isGeodesicOn_const (g := g) x (Icc 0 1)).exp_eq hg
  rwa [velocityOn_const] at h

/-- `expDomain` is star-shaped, and `t ↦ exp (t v)`, over `[0, 1]`, is **the geodesic of initial
velocity `v`**. -/
theorem isGeodesicOn_exp_smul (hg : g.IsCkMetric 2) {x : M} {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain) :
    (∀ t ∈ Icc (0 : ℝ) 1, (⟨x, t • v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain) ∧
      g.IsGeodesicOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) (Icc 0 1) ∧
      (⟨g.exp ⟨x, (0 : ℝ) • v⟩, velocityOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) (Icc 0 1) 0⟩ :
        TangentBundle 𝓘(ℝ, E) M) = ⟨x, v⟩ := by
  obtain ⟨γ, hγ, h0⟩ := hv
  obtain ⟨rfl, h1⟩ := (TotalSpace.mk.injEq _ _ _ _).mp h0
  obtain rfl := eq_of_heq h1
  have key : ∀ t ∈ Icc (0 : ℝ) 1, _ := fun t ht ↦ hγ.exp_smul hg ordConnected_Icc
    uniqueDiffOn_Icc_zero_one (left_mem_Icc.2 zero_le_one) ht
  have hE : EqOn (fun t : ℝ ↦ g.exp ⟨γ 0, t • velocityOn γ (Icc 0 1) 0⟩) γ (Icc 0 1) :=
    fun t ht ↦ (key t ht).2
  exact ⟨fun t ht ↦ (key t ht).1, hγ.congr hE, tangent_congr hE (left_mem_Icc.2 zero_le_one)⟩

theorem smul_mem_expDomain (hg : g.IsCkMetric 2) {x : M} {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (⟨x, t • v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain :=
  (isGeodesicOn_exp_smul hg hv).1 t ht

/-! ### The relation with a chart -/

/-- The coordinates of a tangent vector in the chart `e`. -/
def coordVec (e : OpenPartialHomeomorph M E) (p : TangentBundle 𝓘(ℝ, E) M) : E × E :=
  (e p.1, dchart e p.1 p.2)

/-- **The exponential map in a chart is the one of the manifold**: if the geodesic of initial velocity
`p` stays in the chart `e` up to the time `1`, `exp p` is `expIn e` read in `e`. -/
theorem exp_eq_expIn (hg : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    {p : TangentBundle 𝓘(ℝ, E) M} (hp : p.1 ∈ e.source) (h : coordVec e p ∈ g.expDomainIn e) :
    p ∈ g.expDomain ∧ g.exp p = e.symm (g.expIn e (coordVec e p)) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have he2 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) he
  have he1 := mem_atlas_one_of_two he2
  set y := e p.1
  set w : E := dchart e p.1 p.2
  have hy : y ∈ e.target := e.map_source hp
  set D : Set ℝ := {t | (y, t • w) ∈ g.expDomainIn e}
  have hDo : IsOpen D := (isOpen_expDomainIn hg he).preimage (by fun_prop)
  have h0 : (0 : ℝ) ∈ D := by
    change (y, (0 : ℝ) • w) ∈ g.expDomainIn e
    rw [zero_smul]
    exact zero_mem_expDomainIn hg he hy
  have h1 : (1 : ℝ) ∈ D := by
    change (y, (1 : ℝ) • w) ∈ g.expDomainIn e
    rwa [one_smul]
  have hDc : D.OrdConnected := by
    have : D = {t | (t, y, w) ∈ g.geodesicFlowDomainIn e} :=
      Set.ext fun t ↦ smul_mem_expDomainIn_iff hg he
    rw [this]
    exact ODE.ordConnected_flowDomain _
  have hγ := (isGeodesicIn_expIn hg he y w).isGeodesicOn (hg.of_le (by norm_num)) he2
  have h2 := hγ.exp_smul hg hDc hDo.uniqueDiffOn h0 h1
  have h3 : (⟨e.symm (g.expIn e (y, (0 : ℝ) • w)), velocityOn (fun t : ℝ ↦
      e.symm (g.expIn e (y, t • w))) D 0⟩ : TangentBundle 𝓘(ℝ, E) M) = p := by
    have h4 : e.symm (g.expIn e (y, (0 : ℝ) • w)) = p.1 := by
      rw [zero_smul, expIn_zero hg he hy]
      exact e.left_inv hp
    exact tangentBundle_ext he1 (by change e.symm _ ∈ _; rwa [h4]) h4
      (velocityIn_expIn_zero hg he hy w (hDo.mem_nhds h0))
  simp only [one_smul] at h2
  rwa [h3] at h2

/-- **The coordinates of `p` are in the domain of `expIn e` if and only if `p` is in the domain of
`exp` and its geodesic over `[0, 1]` stays in the chart.** -/
theorem mem_expDomainIn_iff (hg : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    {x : M} (hx : x ∈ e.source) {v : TangentSpace 𝓘(ℝ, E) x} :
    coordVec e ⟨x, v⟩ ∈ g.expDomainIn e ↔ (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g.exp ⟨x, t • v⟩ ∈ e.source := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have he2 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) he
  constructor
  · intro h
    refine ⟨(exp_eq_expIn hg he hx h).1, fun t ht ↦ ?_⟩
    have h1 : coordVec e (⟨x, t • v⟩ : TangentBundle 𝓘(ℝ, E) M) = (e x, t • dchart e x v) :=
      Prod.ext rfl ((dchart e x).map_smul t v)
    have h2 : coordVec e (⟨x, t • v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomainIn e := by
      rw [h1]; exact smul_mem_expDomainIn hg he ht h
    rw [(exp_eq_expIn hg he (p := ⟨x, t • v⟩) hx h2).2]
    exact e.map_target (expIn_mem_target hg he h2)
  · rintro ⟨hv, hs⟩
    obtain ⟨-, h1, h2⟩ := isGeodesicOn_exp_smul hg hv
    have h3 := (isGeodesicOn_iff_isGeodesicIn (hg.of_le (by norm_num)) he2
      uniqueDiffOn_Icc_zero_one hs).1 h1
    have h4 := (h3.eq_geodesicFlowIn hg he ordConnected_Icc uniqueDiffOn_Icc_zero_one
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).1
    have h5 : coordVec e (⟨g.exp ⟨x, (0 : ℝ) • v⟩, velocityOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩)
      (Icc 0 1) 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomainIn e := h4
    rwa [h2] at h5

/-- **Two charts give the same exponential map** where both are defined. -/
theorem expIn_change (hg : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {p : TangentBundle 𝓘(ℝ, E) M}
    (hp : p.1 ∈ e.source) (hp' : p.1 ∈ e'.source) (h : coordVec e p ∈ g.expDomainIn e)
    (h' : coordVec e' p ∈ g.expDomainIn e') :
    e.symm (g.expIn e (coordVec e p)) = e'.symm (g.expIn e' (coordVec e' p)) := by
  rw [← (exp_eq_expIn hg he hp h).2, ← (exp_eq_expIn hg he' hp' h').2]

end Hausdorff

/-! ### Regularity near the zero section -/

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The derivative at `x` of the preferred chart at `x` is the identity, in mathlib's model of
`T_x M`. -/
theorem dchart_chartAt [IsManifold 𝓘(ℝ, E) 1 M] (x : M) : dchart (chartAt E x) x = .id ℝ E := by
  unfold dchart
  rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source E x)]
  ext v
  exact tangentCoordChange_self (I := 𝓘(ℝ, E)) (by simp)

/-- The preferred chart of `TM` at a vector at `x` is `coordVec (chartAt E x)`. -/
theorem extChartAt_tangent (p₀ : TangentBundle 𝓘(ℝ, E) M) {p : TangentBundle 𝓘(ℝ, E) M}
    (hp : p.1 ∈ (chartAt E p₀.1).source) :
    extChartAt 𝓘(ℝ, E).tangent p₀ p = coordVec (chartAt E p₀.1) p := by
  unfold coordVec dchart
  rw [mfderiv_chartAt_eq_tangentCoordChange hp]
  rfl

/-- The coordinates of the vectors near a zero vector. -/
theorem tendsto_coordVec (x : M) : Tendsto (coordVec (chartAt E x))
    (𝓝 (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M)) (𝓝 (chartAt E x x, 0)) := by
  set p₀ : TangentBundle 𝓘(ℝ, E) M := ⟨x, 0⟩
  have h2 : coordVec (chartAt E x) p₀ = (chartAt E x x, 0) :=
    Prod.ext rfl (map_zero (dchart (chartAt E x) x))
  have h3 := (continuousAt_extChartAt (I := 𝓘(ℝ, E).tangent) p₀).tendsto
  rw [extChartAt_tangent p₀ (mem_chart_source E x), h2] at h3
  refine h3.congr' ?_
  filter_upwards [(FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).continuousAt.preimage_mem_nhds
    ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))] with p hp
  exact extChartAt_tangent p₀ hp

theorem eventually_coordVec_mem [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] (hg : g.IsCkMetric 2) (x : M) :
    ∀ᶠ p in 𝓝 (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M), p.1 ∈ (chartAt E x).source ∧
      coordVec (chartAt E x) p ∈ g.expDomainIn (chartAt E x) := by
  have he : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M := IsManifold.chart_mem_maximalAtlas x
  exact Filter.Eventually.and
    ((FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).continuousAt.preimage_mem_nhds
      ((chartAt E x).open_source.mem_nhds (mem_chart_source E x)))
    (tendsto_coordVec x ((isOpen_expDomainIn hg he).mem_nhds
      (zero_mem_expDomainIn hg he ((chartAt E x).map_source (mem_chart_source E x)))))

/-- **`exp` is defined near the zero section.** -/
theorem eventually_mem_expDomain [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M]
    (hg : g.IsCkMetric 2) (x : M) :
    ∀ᶠ p in 𝓝 (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M), p ∈ g.expDomain :=
  (eventually_coordVec_mem hg x).mono fun _ hp ↦
    (exp_eq_expIn hg (IsManifold.chart_mem_maximalAtlas x) hp.1 hp.2).1

/-- `exp_x` near `0`, in the preferred chart at `x`. -/
theorem eventually_expAt [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M]
    (hg2 : g.IsCkMetric 2) (x : M) : ∀ᶠ v in 𝓝 (0 : E),
    (chartAt E x x, v) ∈ g.expDomainIn (chartAt E x) ∧
      g.expAt x v = (chartAt E x).symm (g.expIn (chartAt E x) (chartAt E x x, v)) := by
  have he3 : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M := IsManifold.chart_mem_maximalAtlas x
  have hx := mem_chart_source E x
  have h1 : ∀ᶠ v in 𝓝 (0 : E), (chartAt E x x, v) ∈ g.expDomainIn (chartAt E x) :=
    ((isOpen_expDomainIn hg2 he3).preimage (by fun_prop : Continuous fun v : E ↦
      (chartAt E x x, v))).mem_nhds (zero_mem_expDomainIn hg2 he3 ((chartAt E x).map_source hx))
  filter_upwards [h1] with v hv
  have h4 : coordVec (chartAt E x) (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) = (chartAt E x x, v) :=
    Prod.ext rfl (congrArg (fun L : E →L[ℝ] E ↦ L v) (dchart_chartAt x))
  have h5 := (exp_eq_expIn hg2 he3 (p := (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M)) hx
    (by rwa [h4])).2
  rw [h4] at h5
  exact ⟨hv, h5⟩

section Smooth

variable [g.IsStrong] [T2Space M] {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n)
  (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M] (h : g.IsCkMetric n)
include hm hmn hk h

omit [T2Space M] [g.IsStrong] h hm in
/-- The regularity of `TM` that the statements below use. -/
theorem isManifold_tangent : IsManifold 𝓘(ℝ, E) m M ∧
    IsManifold 𝓘(ℝ, E).tangent m (TangentBundle 𝓘(ℝ, E) M) := by
  have h1 : (m : ℕ∞ω) + 1 ≤ k := hmn.trans (le_self_add.trans hk)
  haveI : IsManifold 𝓘(ℝ, E) (m + 1) M := .of_le h1
  haveI h2 : IsManifold 𝓘(ℝ, E) m M := .of_le (le_self_add.trans h1)
  haveI := TangentBundle.contMDiffVectorBundle (I := 𝓘(ℝ, E)) (M := M) (n := m)
  exact ⟨h2, inferInstance⟩

/-- **`exp` is C^m near the zero section of `TM`**, for a C^n metric on a C^{n+1} manifold,
`m + 1 ≤ n`. -/
theorem eventually_contMDiffAt_exp (x : M) :
    ∀ᶠ p in 𝓝 (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M), p ∈ g.expDomain ∧
      ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) m g.exp p := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  obtain ⟨hM, hTM⟩ := isManifold_tangent (E := E) (M := M) hmn hk
  have hg2 := h.of_le h2
  set p₀ : TangentBundle 𝓘(ℝ, E) M := ⟨x, 0⟩
  set e := chartAt E x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M := IsManifold.chart_mem_maximalAtlas x
  have he3 := IsManifold.maximalAtlas_subset_of_le h3 he
  obtain ⟨S, hS, hSo, hxS⟩ := eventually_nhds_iff.1 (eventually_coordVec_mem hg2 x)
  filter_upwards [hSo.mem_nhds hxS] with p hp
  refine ⟨(exp_eq_expIn hg2 he3 (hS p hp).1 (hS p hp).2).1, ?_⟩
  have h4 : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E × E) m (extChartAt 𝓘(ℝ, E).tangent p₀) S :=
    (contMDiffOn_extChartAt (n := m) (x := p₀)).mono fun q hq ↦
      (TangentBundle.mem_chart_source_iff q p₀).2 (hS q hq).1
  have h5 := (contDiffOn_expIn hm hmn hk h he).contMDiffOn.comp h4 fun q hq ↦ by
    change extChartAt 𝓘(ℝ, E).tangent p₀ q ∈ g.expDomainIn e
    rw [extChartAt_tangent p₀ (hS q hq).1]; exact (hS q hq).2
  have h6 := (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (n := k) (m := m) (le_self_add.trans
      (hmn.trans (le_self_add.trans hk))) he)).comp h5 fun q hq ↦ by
    change g.expIn e (extChartAt 𝓘(ℝ, E).tangent p₀ q) ∈ e.target
    rw [extChartAt_tangent p₀ (hS q hq).1]; exact expIn_mem_target hg2 he3 (hS q hq).2
  refine (h6.congr fun q hq ↦ ?_).contMDiffAt (hSo.mem_nhds hp)
  change _ = e.symm (g.expIn e (extChartAt 𝓘(ℝ, E).tangent p₀ q))
  rw [extChartAt_tangent p₀ (hS q hq).1]
  exact (exp_eq_expIn hg2 he3 (hS q hq).1 (hS q hq).2).2

/-- `exp` is defined and C^m on an open set of `TM` that contains the zero section. -/
theorem exists_isOpen_contMDiffOn_exp : ∃ Ω : Set (TangentBundle 𝓘(ℝ, E) M), IsOpen Ω ∧
    (∀ x : M, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Ω) ∧ Ω ⊆ g.expDomain ∧
    ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E) m g.exp Ω :=
  ⟨interior {p | p ∈ g.expDomain ∧ ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) m g.exp p}, isOpen_interior,
    fun x ↦ mem_interior_iff_mem_nhds.2 (eventually_contMDiffAt_exp hm hmn hk h x),
    fun _ hp ↦ (interior_subset hp).1, fun _ hp ↦ (interior_subset hp).2.contMDiffWithinAt⟩

/-- **`p ↦ (π p, exp p)`, from `TM` to `M × M`, is a local diffeomorphism at every zero vector**, of
class C^m both ways. -/
theorem isLocalDiffeomorphAt_prod_exp (x : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E).tangent (𝓘(ℝ, E).prod 𝓘(ℝ, E)) m
      (fun p : TangentBundle 𝓘(ℝ, E) M ↦ (p.1, g.exp p)) ⟨x, 0⟩ := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  obtain ⟨hM, hTM⟩ := isManifold_tangent (E := E) (M := M) hmn hk
  have hg2 := h.of_le h2
  set p₀ : TangentBundle 𝓘(ℝ, E) M := ⟨x, 0⟩
  have he : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M := IsManifold.chart_mem_maximalAtlas x
  have he3 := IsManifold.maximalAtlas_subset_of_le h3 he
  obtain ⟨Φ, h4, h5, -, h6, h7⟩ := exists_openPartialHomeomorph_expIn hm hmn hk h he
    ((chartAt E x).map_source (mem_chart_source E x))
  refine isLocalDiffeomorphAt_of_extChartAt (y := (x, x)) Φ ?_ h6 h7 ?_
  · rw [extChartAt_tangent p₀ (mem_chart_source E x)]
    have : coordVec (chartAt E x) p₀ = (chartAt E x x, 0) :=
      Prod.ext rfl (map_zero (dchart (chartAt E x) x))
    rwa [this]
  · filter_upwards [eventually_coordVec_mem hg2 x] with p hp
    obtain ⟨-, h8⟩ := exp_eq_expIn hg2 he3 hp.1 hp.2
    have h9 := expIn_mem_target hg2 he3 hp.2
    have h10 : g.exp p ∈ (chartAt E x).source := by rw [h8]; exact (chartAt E x).map_target h9
    rw [extChartAt_tangent p₀ hp.1, h4, extChartAt_prod]
    refine ⟨⟨by simpa using hp.1, by simpa using h10⟩, Prod.ext rfl ?_⟩
    change chartAt E x (g.exp p) = _
    rw [h8, (chartAt E x).right_inv h9]

/-- **`exp_x : T_x M → M` is a local diffeomorphism at `0`**, of class C^m both ways. -/
theorem isLocalDiffeomorphAt_expAt (x : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) m (g.expAt x) 0 := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  haveI := (isManifold_tangent (E := E) (M := M) hmn hk).1
  have hg2 := h.of_le h2
  have he : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M := IsManifold.chart_mem_maximalAtlas x
  have he3 := IsManifold.maximalAtlas_subset_of_le h3 he
  obtain ⟨Φ, h4, h5, -, h6, h7⟩ := exists_openPartialHomeomorph_expIn_fibre hm hmn hk h he
    ((chartAt E x).map_source (mem_chart_source E x))
  refine isLocalDiffeomorphAt_of_extChartAt (y := x) Φ (by simpa using h5) h6 h7 ?_
  filter_upwards [eventually_expAt hg2 x] with v ⟨hv, hv'⟩
  have h9 := expIn_mem_target hg2 he3 hv
  rw [hv', h4]
  refine ⟨by simpa using (chartAt E x).map_target h9, ?_⟩
  simpa using (chartAt E x).right_inv h9

end Smooth

/-- `exp_x` maps the neighbourhoods of `0` onto the neighbourhoods of `x`: the geodesics from `x`
cover a neighbourhood of `x`. -/
theorem map_expAt_nhds [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M]
    (hg2 : g.IsCkMetric 2) (x : M) : map (g.expAt x) (𝓝 0) = 𝓝 x := by
  obtain ⟨Φ, h4, h5⟩ := isLocalDiffeomorphAt_expAt (m := 1) one_ne_zero (n := 2) (k := 3)
    (by norm_num) (by norm_num) hg2 x
  have h6 : g.expAt x =ᶠ[𝓝 0] Φ.toOpenPartialHomeomorph :=
    eventually_of_mem (Φ.open_source.mem_nhds h4) h5
  rw [map_congr h6, Φ.toOpenPartialHomeomorph.map_nhds_eq h4]
  congr 1
  exact (h5 h4).symm.trans (exp_zero hg2 x).2

/-- **The derivative of `exp_x` at `0` is the identity of `T_x M`.** -/
theorem hasMFDerivAt_expAt_zero [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M]
    (hg2 : g.IsCkMetric 2) (x : M) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) 0 (ContinuousLinearMap.id ℝ E) := by
  set e := chartAt E x with hedef
  have he3 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M := IsManifold.chart_mem_maximalAtlas x
  have he1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) he3
  have hx : x ∈ e.source := mem_chart_source E x
  have hy := e.map_source hx
  have h4 : HasFDerivAt (fun v ↦ g.expIn e (e x, v)) (.id ℝ E) 0 := by
    have h5 := HasFDerivAt.comp (0 : E) (f := fun v ↦ (e x, v)) (hasFDerivAt_expIn_zero hg2 he3 hy)
      (hasFDerivAt_prodMk_right (e x) (0 : E))
    refine h5.congr_fderiv ?_
    ext v
    simp
  have h5 : g.expIn e (e x, 0) = e x := expIn_zero hg2 he3 hy
  have h6 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (g.expIn e (e x, 0)) (.id ℝ E) := by
    rw [h5]
    refine ((mdifferentiable_of_mem_maximalAtlas he1).mdifferentiableAt_symm
      hy).hasMFDerivAt.congr_mfderiv ?_
    have h7 := dsymm_comp_dchart he1 hx
    rw [hedef, dchart_chartAt] at h7
    exact h7
  have h7 := HasMFDerivAt.comp (0 : E) h6 h4.hasMFDerivAt
  exact h7.congr_of_eventuallyEq ((eventually_expAt hg2 x).mono fun v hv ↦ hv.2)

theorem mfderiv_expAt_zero [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M]
    (hg2 : g.IsCkMetric 2) (x : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) 0 = ContinuousLinearMap.id ℝ E :=
  (hasMFDerivAt_expAt_zero hg2 x).mfderiv

end Metric

end Lorentz
