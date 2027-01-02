import GX.Singular.Quotient
import GX.Singular.Compare

/-!
# One formula and one element of the group: the structure on `ℂ × Z`, and when a point of the axis is regular

Target `T-gx-singular-compare` (`roadmap/roadmap.toml`; research target, kind `research`, no ledger label).
Source: `lectures/particles/01-singular.tex`, `prop:cylinder`, (1) and (2), with `prop:cone` as the
instance. 0 `sorry`, standard axioms only. No row of a paper is claimed.

> Let $D:{]0,+\infty[}\times\R\times Z\to X$ be a local homeomorphism, and $\rho\in G$, such that
> $D(r,\theta+1,z)=\rho\,D(r,\theta,z)$. Let $p(r,\theta,z)=(re^{2i\pi\theta},z)\in\C\times Z$.
> (1) There is one and only one structure of singular $(G,X)$-manifold on $\C\times Z$ for which, for every
> open set $\Omega$ on which $p$ and $D$ are injective, the map $p(\Omega)\to D(\Omega)$, $p(y)\mapsto D(y)$,
> is a chart. Its singular points are in $\{0\}\times Z$.
> (2) A point $(0,z_0)$ is regular if and only if it has an open neighbourhood $W$ in $\C\times Z$, and there
> is a homeomorphism $\psi$ from $W$ onto an open set of $X$, such that $\psi(p(y))=D(y)$ for every $y$ with
> $p(y)\in W$.

## Main declarations

* `GX.cylProj` is the map `p`, `GX.cylCharts D` the set of the charts `p(Ω) → D(Ω)`; each `Ω` gives one,
  `GX.exists_mem_cylCharts`.
* **(1)** `GX.cylinder_existsUnique`: one and only one maximal almost everywhere atlas of `ℂ × Z` contains the
  charts `p(Ω) → D(Ω)`, and its singular set is in `{0} × Z`.
* **(2)** `GX.cylinder_regular_iff`. The proof of « only if »: on the connected set `]0, ε[ × ℝ × V`, a chart
  followed by `p` is one element of `G` followed by `D` (`GX.exists_smul_eq_on_of_isLocalHomeomorphOn`).
* **Corollary** `GX.cylinder_smul_eq_of_regular`: if `(0, z₀)` is regular, `ρ` acts as the identity of `X`;
  so `ρ = 1` if the action is faithful, `GX.cylinder_eq_one_of_regular`.
* **The same structure as that of `GX.quotientBase_of_holonomy`**, period `1`: `GX.cylHomeomorph` is an
  isomorphism from the one onto the other, `GX.isAEMorphismOf_cylHomeomorph`; and (2) for that
  structure, `GX.quotientBase_regular_iff`.
* **Instance, the cone of angle `α`**: `GX.cylinder_cone_regular_iff`, a point of the axis is regular iff
  `α = 2π`; `GX.exists_cylinder_cone`, for the circle acting on `ℂ`, all the hypotheses at once, and at
  `α = 4π` an element `ρ` which acts as the identity with a singular vertex.

## Hypothesis checklist

| text | here |
|---|---|
| `(G, X)` rigid, `X` locally connected and Hausdorff | ✓ carried |
| `Z` Hausdorff, locally connected, with a countable basis | ⚠ weakened: only `Z` locally connected is used (`Z` Hausdorff in the cone, where `X = ℂ × Z`) |
| `D` a local homeomorphism on `]0, +∞[ × ℝ × Z` | ✓ `IsLocalHomeomorph D`, `D : Ioi 0 × ℝ × Z → X`; on `𝔻_∞ × Z`, `IsLocalHomeomorphOn D' {r > 0}` |
| « a homeomorphism `ψ` from `W` onto an open set of `X` » | ✓ an `OpenPartialHomeomorph` of source `W` |
| « `(0, z₀)` is regular » | ✓ it is in the domain of an element of the maximal atlas |

## SCOPE (disclosed)

* **(a)** « One and only one structure »: one maximal almost everywhere atlas, as in `GX.maximal_atlas`.
* **(b)** A chart is an `OpenPartialHomeomorph`, whose values out of its domain are not fixed: `cylCharts D`
  contains each extension of `p(Ω) → D(Ω)`.
* **(c)** For the cone of angle `2π`, that the axis is regular is stated; that the identity of `ℂ × Z` is then a
  chart is in the proof, and not in a statement.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology

open scoped Real

namespace GX

/-! ## 1. The map `p(r, θ, z) = (r e^{2iπθ}, z)` -/

section Cyl

/-- The open part `]0, +∞[ × ℝ × Z` of the cylinder `𝔻_∞ × Z`. -/
def cylIncl (Z : Type*) (y : Ioi (0 : ℝ) × ℝ × Z) : DInfty × Z :=
  (⟨y.1, y.2.1, Or.inl y.1.2⟩, y.2.2)

/-- The map `p(r, θ, z) = (r e^{2iπθ}, z)` of `]0, +∞[ × ℝ × Z` into `ℂ × Z`. -/
def cylProj (Z : Type*) (y : Ioi (0 : ℝ) × ℝ × Z) : ℂ × Z :=
  (((y.1 : ℝ) : ℂ) * Complex.exp ((2 * π * y.2.1 : ℝ) * Complex.I), y.2.2)

variable {Z : Type*}

theorem cylProj_eq (y : Ioi (0 : ℝ) × ℝ × Z) :
    cylProj Z y = (DInfty.cplx 1 (cylIncl Z y).1, (cylIncl Z y).2) := by
  simp only [cylProj, DInfty.cplx, cylIncl, div_one]

theorem norm_cylProj_fst (y : Ioi (0 : ℝ) × ℝ × Z) : ‖(cylProj Z y).1‖ = y.1 := by
  rw [cylProj_eq, DInfty.norm_cplx]; rfl

theorem cylProj_fst_ne_zero (y : Ioi (0 : ℝ) × ℝ × Z) : (cylProj Z y).1 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cylProj_fst]; exact (ne_of_gt y.1.2)

/-- The translation of `θ` by an integer. -/
def cylShift (Z : Type*) (n : ℤ) (y : Ioi (0 : ℝ) × ℝ × Z) : Ioi (0 : ℝ) × ℝ × Z :=
  (y.1, y.2.1 + n, y.2.2)

/-- **Two points with the same image differ by a translation of `θ` by an integer.** -/
theorem cylProj_eq_iff {y y' : Ioi (0 : ℝ) × ℝ × Z} :
    cylProj Z y = cylProj Z y' ↔ ∃ n : ℤ, y' = cylShift Z n y := by
  rw [cylProj_eq, cylProj_eq, Prod.ext_iff, DInfty.cplx_eq_iff one_ne_zero]
  have key : ∀ k : GammaA 1, k • (cylIncl Z y).1 = ⟨y.1, y.2.1 + k.toInt, Or.inl y.1.2⟩ := fun k => by
    rw [DInfty.smul_def, DInfty.rot_of_pos (show 0 < (cylIncl Z y).1.r from y.1.2), mul_one]; rfl
  constructor
  · rintro ⟨⟨k, hk⟩, hz⟩
    rw [key] at hk
    exact ⟨k.toInt, Prod.ext (Subtype.ext (congrArg DInfty.r hk).symm)
      (Prod.ext (congrArg DInfty.θ hk).symm hz.symm)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨GammaA.ofInt n, by rw [key]; rfl⟩, rfl⟩

theorem exists_cylProj_eq {x : ℂ × Z} (hx : x.1 ≠ 0) : ∃ y, cylProj Z y = x := by
  refine ⟨(⟨‖x.1‖, norm_pos_iff.2 hx⟩, Complex.arg x.1 / (2 * π), x.2), Prod.ext ?_ rfl⟩
  show ((‖x.1‖ : ℝ) : ℂ) * Complex.exp ((2 * π * (Complex.arg x.1 / (2 * π)) : ℝ) * Complex.I) = x.1
  rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), Complex.norm_mul_exp_arg_mul_I]

variable [TopologicalSpace Z]

theorem isOpenEmbedding_cylIncl : IsOpenEmbedding (cylIncl Z) := by
  let H : Ioi (0 : ℝ) × ℝ ≃ₜ {q : ℝ × ℝ // 0 < q.1} :=
    { toFun := fun y => ⟨(y.1, y.2), y.1.2⟩
      invFun := fun q => (⟨q.1.1, q.2⟩, q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ((DInfty.isOpenEmbedding_posEmb.comp H.isOpenEmbedding).prodMap
    IsOpenEmbedding.id).comp (Homeomorph.prodAssoc (Ioi (0 : ℝ)) ℝ Z).symm.isOpenEmbedding

omit [TopologicalSpace Z] in
theorem range_cylIncl : range (cylIncl Z) = cylPos Z := by
  ext x
  refine ⟨?_, fun hx => ⟨(⟨x.1.r, hx⟩, x.1.θ, x.2), rfl⟩⟩
  rintro ⟨y, rfl⟩
  exact y.1.2

theorem isLocalHomeomorph_cylProj : IsLocalHomeomorph (cylProj Z) := by
  have h1 : IsLocalHomeomorphOn (Prod.map (DInfty.cplx 1) (id : Z → Z)) (cylPos Z) := fun x hx => by
    obtain ⟨e, hxe, he⟩ := DInfty.isLocalHomeomorphOn_cplx one_ne_zero x.1 hx
    exact ⟨e.prod (OpenPartialHomeomorph.refl Z), ⟨hxe, trivial⟩, by rw [he]; rfl⟩
  have h2 : cylProj Z = Prod.map (DInfty.cplx 1) id ∘ cylIncl Z := funext cylProj_eq
  rw [h2, isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  exact h1.comp isOpenEmbedding_cylIncl.isLocalHomeomorph.isLocalHomeomorphOn
    fun y _ => by show 0 < ((y.1 : ℝ)); exact y.1.2

theorem continuous_cylShift (n : ℤ) : Continuous (cylShift Z n) := by
  unfold cylShift; fun_prop

/-- **The axis `{0} × Z` is skeletal**, `Z` locally connected. -/
theorem isSkeletal_axis [LocallyConnectedSpace Z] : IsSkeletal {x : ℂ × Z | x.1 = 0} := by
  have h := (DInfty.isPortly_pos Z).image_of_isOpenMap
    ((DInfty.continuous_cplx 1).prodMap continuous_id)
    ((DInfty.isOpenMap_cplx one_ne_zero).prodMap IsOpenMap.id)
    ((DInfty.cplx_surjective one_ne_zero).prodMap Function.surjective_id)
  have he : Prod.map (DInfty.cplx 1) (id : Z → Z) '' {x : DInfty × Z | 0 < x.1.r} =
      {x : ℂ × Z | x.1 = 0}ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ h0
      have : ‖DInfty.cplx 1 y.1‖ = 0 := by rw [show DInfty.cplx 1 y.1 = 0 from h0, norm_zero]
      rw [DInfty.norm_cplx] at this
      exact (ne_of_gt (show 0 < y.1.r from hy)) this
    · intro hx
      obtain ⟨y, rfl⟩ := exists_cylProj_eq hx
      exact ⟨cylIncl Z y, y.1.2, (cylProj_eq y).symm⟩
  rw [he] at h
  exact h

end Cyl

/-! ## 2. The charts `p(Ω) → D(Ω)` and the structure -/

section Structure

variable {G X Z : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [TopologicalSpace Z]

/-- **The charts of the formula `D`**: the homeomorphisms `p(Ω) → D(Ω)`, `p(y) ↦ D(y)`, for `Ω` open in
`]0, +∞[ × ℝ × Z` on which `p` and `D` are injective. -/
def cylCharts (D : Ioi (0 : ℝ) × ℝ × Z → X) : Set (OpenPartialHomeomorph (ℂ × Z) X) :=
  {e | ∃ Ω : Set (Ioi (0 : ℝ) × ℝ × Z), IsOpen Ω ∧ InjOn (cylProj Z) Ω ∧ InjOn D Ω ∧
    e.source = cylProj Z '' Ω ∧ e.target = D '' Ω ∧ ∀ y ∈ Ω, e (cylProj Z y) = D y}

variable {D : Ioi (0 : ℝ) × ℝ × Z → X}

/-- Each `Ω` gives a chart. -/
theorem exists_mem_cylCharts (hD : IsLocalHomeomorph D) {Ω : Set (Ioi (0 : ℝ) × ℝ × Z)}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hp : InjOn (cylProj Z) Ω) (hDi : InjOn D Ω) :
    ∃ e ∈ cylCharts D, e.source = cylProj Z '' Ω ∧ e.target = D '' Ω ∧
      ∀ y ∈ Ω, e (cylProj Z y) = D y := by
  haveI : Nonempty (Ioi (0 : ℝ) × ℝ × Z) := ⟨hne.some⟩
  have hpl := isLocalHomeomorph_cylProj (Z := Z)
  let a := OpenPartialHomeomorph.ofContinuousOpen (hp.toPartialEquiv (cylProj Z) Ω)
    hpl.continuous.continuousOn hpl.isOpenMap hΩ
  let b := OpenPartialHomeomorph.ofContinuousOpen (hDi.toPartialEquiv D Ω)
    hD.continuous.continuousOn hD.isOpenMap hΩ
  let e := a.symm.trans' b rfl
  have hev : ∀ y ∈ Ω, e (cylProj Z y) = D y := fun y hy => by
    show D (a.symm (a y)) = D y
    rw [a.left_inv hy]
  exact ⟨e, ⟨Ω, hΩ, hp, hDi, rfl, rfl, hev⟩, rfl, rfl, hev⟩

/-- Near each point `y`, a chart of the formula reads `p(v) ↦ D(v)`. -/
theorem exists_mem_cylCharts_eventually (hD : IsLocalHomeomorph D) (y : Ioi (0 : ℝ) × ℝ × Z) :
    ∃ e ∈ cylCharts D, cylProj Z y ∈ e.source ∧ ∀ᶠ v in 𝓝 y, e (cylProj Z v) = D v := by
  obtain ⟨a, hya, ha⟩ := isLocalHomeomorph_cylProj (Z := Z) y
  obtain ⟨b, hyb, hb⟩ := hD y
  have hΩ : IsOpen (a.source ∩ b.source) := a.open_source.inter b.open_source
  obtain ⟨e, he, hs, -, hev⟩ := exists_mem_cylCharts hD hΩ ⟨y, hya, hyb⟩
    (by rw [ha]; exact a.injOn.mono inter_subset_left)
    (by rw [hb]; exact b.injOn.mono inter_subset_right)
  exact ⟨e, he, by rw [hs]; exact ⟨y, ⟨hya, hyb⟩, rfl⟩,
    mem_of_superset (hΩ.mem_nhds ⟨hya, hyb⟩) hev⟩

/-- Near each point of its domain, a chart of the formula is read through `D`. -/
theorem eventually_of_mem_cylCharts {e : OpenPartialHomeomorph (ℂ × Z) X} (he : e ∈ cylCharts D)
    {x : ℂ × Z} (hx : x ∈ e.source) :
    ∃ y, cylProj Z y = x ∧ ∀ᶠ v in 𝓝 y, e (cylProj Z v) = D v := by
  obtain ⟨Ω, hΩ, -, -, hs, -, hev⟩ := he
  rw [hs] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, rfl, mem_of_superset (hΩ.mem_nhds hy) hev⟩

/-- The domains of the charts of the formula cover exactly the complement of the axis. -/
theorem support_cylCharts (hD : IsLocalHomeomorph D) :
    support (cylCharts D) = {x : ℂ × Z | x.1 = 0}ᶜ := by
  ext x
  rw [mem_support]
  constructor
  · rintro ⟨e, he, hx⟩ h0
    obtain ⟨y, rfl, -⟩ := eventually_of_mem_cylCharts he hx
    exact cylProj_fst_ne_zero y h0
  · intro hx
    obtain ⟨y, rfl⟩ := exists_cylProj_eq hx
    obtain ⟨e, he, hy, -⟩ := exists_mem_cylCharts_eventually hD y
    exact ⟨e, he, hy⟩

omit [TopologicalSpace X] [TopologicalSpace Z] in
/-- The formula along the translations by integers. -/
theorem cylShift_apply {ρ : G} (hρ : ∀ r θ z, D (r, θ + 1, z) = ρ • D (r, θ, z)) (n : ℤ)
    (y : Ioi (0 : ℝ) × ℝ × Z) : D (cylShift Z n y) = ρ ^ n • D y := by
  obtain ⟨r, θ, z⟩ := y
  show D (r, θ + n, z) = _
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show θ + (((k : ℤ) + 1 : ℤ) : ℝ) = (θ + ((k : ℤ) : ℝ)) + 1 by push_cast; ring, hρ, ih,
      ← mul_smul, ← zpow_one_add, add_comm (1 : ℤ)]
  | pred k ih =>
    have h := hρ r (θ + ((-(k : ℤ) - 1 : ℤ) : ℝ)) z
    rw [show θ + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = θ + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring, ih] at h
    rw [show (-(k : ℤ) - 1) = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one, mul_smul, h,
      show (-1 + -(k : ℤ)) = -(k : ℤ) - 1 by ring, inv_smul_smul]

variable [ContinuousConstSMul G X] [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X]

omit [LocallyConnectedSpace X] [T2Space X] in
/-- The charts of the formula are a `(G, X)`-atlas. -/
theorem isGXAtlas_cylCharts {ρ : G} (hρ : ∀ r θ z, D (r, θ + 1, z) = ρ • D (r, θ, z)) :
    IsGXAtlas G (cylCharts D) := by
  refine isGXAtlas_of_eventually fun e he e' he' x hx => ?_
  obtain ⟨y, rfl, hy⟩ := eventually_of_mem_cylCharts he hx.1
  obtain ⟨y', hyy', hy'⟩ := eventually_of_mem_cylCharts he' hx.2
  obtain ⟨n, rfl⟩ := cylProj_eq_iff.1 hyy'.symm
  refine ⟨ρ ^ n, ?_⟩
  rw [← (isLocalHomeomorph_cylProj (Z := Z)).map_nhds_eq y, eventually_map]
  filter_upwards [hy, (continuous_cylShift n).continuousAt.eventually hy'] with v h1 h2
  rw [h1, ← cylShift_apply hρ, ← h2]
  exact congrArg e' (cylProj_eq_iff.2 ⟨n, rfl⟩)

variable [LocallyConnectedSpace Z]

/-- **One formula and one element of the group, on `ℂ × Z`.** Let `D : ]0, +∞[ × ℝ × Z → X` be a local
homeomorphism and `ρ ∈ G` with `D(r, θ + 1, z) = ρ D(r, θ, z)`. One and only one maximal almost everywhere
atlas of `ℂ × Z` contains the charts `p(Ω) → D(Ω)`, `p(y) ↦ D(y)`; its singular points are on the axis
`{0} × Z`. -/
theorem cylinder_existsUnique (hD : IsLocalHomeomorph D) {ρ : G}
    (hρ : ∀ r θ z, D (r, θ + 1, z) = ρ • D (r, θ, z)) :
    (∃! 𝓜 : Set (OpenPartialHomeomorph (ℂ × Z) X), IsMaximalAEAtlas G 𝓜 ∧ cylCharts D ⊆ 𝓜) ∧
      ∀ 𝓜 : Set (OpenPartialHomeomorph (ℂ × Z) X), IsMaximalAEAtlas G 𝓜 → cylCharts D ⊆ 𝓜 →
        (support 𝓜)ᶜ ⊆ ({0} : Set ℂ) ×ˢ (univ : Set Z) := by
  refine ⟨(existsUnique_maximalAEAtlas_of_isSkeletal isSkeletal_axis (isGXAtlas_cylCharts hρ)
    (support_cylCharts hD)).1, fun 𝓜 _ h x hx => ⟨?_, trivial⟩⟩
  by_contra h0
  refine hx (support_mono h ?_)
  rw [support_cylCharts hD]; exact h0

/-- **When a point of the axis is regular**: `(0, z₀)` is in the domain of a chart iff there is a
homeomorphism `ψ` from an open neighbourhood `W` of `(0, z₀)` onto an open set of `X` with `ψ(p(y)) = D(y)`
for each `y` with `p(y) ∈ W`. -/
theorem cylinder_regular_iff (hD : IsLocalHomeomorph D) {ρ : G}
    (hρ : ∀ r θ z, D (r, θ + 1, z) = ρ • D (r, θ, z))
    {𝓜 : Set (OpenPartialHomeomorph (ℂ × Z) X)} (h𝓜 : IsMaximalAEAtlas G 𝓜)
    (hsub : cylCharts D ⊆ 𝓜) (z₀ : Z) :
    ((0 : ℂ), z₀) ∈ support 𝓜 ↔ ∃ ψ : OpenPartialHomeomorph (ℂ × Z) X,
      ((0 : ℂ), z₀) ∈ ψ.source ∧ ∀ y, cylProj Z y ∈ ψ.source → ψ (cylProj Z y) = D y := by
  have hpl := isLocalHomeomorph_cylProj (Z := Z)
  rw [(existsUnique_maximalAEAtlas_of_isSkeletal isSkeletal_axis (isGXAtlas_cylCharts hρ)
    (support_cylCharts hD)).2 𝓜 h𝓜 hsub]
  constructor
  · rintro ⟨φ, h0, hφ⟩
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (φ.open_source.mem_nhds h0)
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
    obtain ⟨V, hVv, hVo, hzV, hVc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance z₀ v hv
    set W : Set (ℂ × Z) := Metric.ball 0 ε ×ˢ V
    have hWo : IsOpen W := Metric.isOpen_ball.prod hVo
    have hWφ : W ⊆ φ.source := fun x hx => huv ⟨hεu hx.1, hVv hx.2⟩
    have hC : IsPreconnected (cylProj Z ⁻¹' W) := by
      have hpre : cylProj Z ⁻¹' W = {r : Ioi (0 : ℝ) | (r : ℝ) < ε} ×ˢ ((univ : Set ℝ) ×ˢ V) := by
        ext y
        show (cylProj Z y).1 ∈ Metric.ball 0 ε ∧ y.2.2 ∈ V ↔ (y.1 : ℝ) < ε ∧ True ∧ y.2.2 ∈ V
        rw [mem_ball_zero_iff, norm_cylProj_fst, true_and]
      rw [hpre]
      refine IsPreconnected.prod ?_ (isPreconnected_univ.prod hVc.isPreconnected)
      have him : Subtype.val '' {r : Ioi (0 : ℝ) | (r : ℝ) < ε} = Ioo 0 ε := by
        ext r
        exact ⟨fun ⟨r', h1, h2⟩ => h2 ▸ ⟨r'.2, h1⟩, fun h => ⟨⟨r, h.1⟩, h.2, rfl⟩⟩
      rw [← IsInducing.subtypeVal.isPreconnected_image, him]
      exact isPreconnected_Ioo
    obtain ⟨g, hg⟩ := exists_smul_eq_on_of_isLocalHomeomorphOn (G := G) (f := D)
      (F := fun y => φ (cylProj Z y)) isOpen_univ
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hD) hC (subset_univ _) fun y hy => by
        obtain ⟨e, he, hye, hev⟩ := exists_mem_cylCharts_eventually hD y
        obtain ⟨a, ha⟩ := hφ e he _ ⟨hWφ hy, hye⟩
        refine ⟨a⁻¹, ?_⟩
        filter_upwards [hev, hpl.continuous.continuousAt.eventually ha] with w h1 h2
        rw [← h1, h2, inv_smul_smul]
    refine ⟨(φ.restrOpen W hWo).transHomeomorph (Homeomorph.smul g⁻¹),
      ⟨h0, Metric.mem_ball_self hε, hzV⟩, fun y hy => ?_⟩
    show g⁻¹ • φ (cylProj Z y) = D y
    rw [hg y hy.2, inv_smul_smul]
  · rintro ⟨ψ, h0, hψ⟩
    refine ⟨ψ, h0, fun e he x hx => ⟨1, ?_⟩⟩
    obtain ⟨y, rfl, hy⟩ := eventually_of_mem_cylCharts he hx.2
    rw [← hpl.map_nhds_eq y, eventually_map]
    filter_upwards [hy, hpl.continuous.continuousAt.eventually (ψ.open_source.mem_nhds hx.1)]
      with v h1 h2
    rw [h1, one_smul, hψ v h2]

/-- **If a point of the axis is regular, `ρ` acts as the identity** of `X`: after one turn `D` takes the
same value. The converse is false (the cone of angle `4π`, `GX.cylinder_cone_regular_iff`). -/
theorem cylinder_smul_eq_of_regular (hD : IsLocalHomeomorph D) {ρ : G}
    (hρ : ∀ r θ z, D (r, θ + 1, z) = ρ • D (r, θ, z))
    {𝓜 : Set (OpenPartialHomeomorph (ℂ × Z) X)} (h𝓜 : IsMaximalAEAtlas G 𝓜)
    (hsub : cylCharts D ⊆ 𝓜) {z₀ : Z} (h : ((0 : ℂ), z₀) ∈ support 𝓜) (q : X) : ρ • q = q := by
  obtain ⟨ψ, h0, hψ⟩ := (cylinder_regular_iff hD hρ h𝓜 hsub z₀).1 h
  have hpc := (isLocalHomeomorph_cylProj (Z := Z)).continuous
  have hO : IsOpen (cylProj Z ⁻¹' ψ.source) := ψ.open_source.preimage hpc
  have hne : (cylProj Z ⁻¹' ψ.source).Nonempty := by
    obtain ⟨x, hx, hx0⟩ := isSkeletal_axis.dense.inter_open_nonempty _ ψ.open_source ⟨_, h0⟩
    obtain ⟨y, rfl⟩ := exists_cylProj_eq hx0
    exact ⟨y, hx⟩
  have key := IsRigidAction.smul_eq_of_eqOn (g := ρ) (h := 1) (hD.isOpenMap _ hO) (hne.image D) (by
    rintro _ ⟨y, hy, rfl⟩
    have hs : cylProj Z y = cylProj Z (cylShift Z 1 y) := cylProj_eq_iff.2 ⟨1, rfl⟩
    have h1 := cylShift_apply hρ 1 y
    rw [zpow_one] at h1
    show ρ • D y = (1 : G) • D y
    rw [one_smul, ← h1, ← hψ y hy, hs]
    exact (hψ _ (by rw [← hs]; exact hy)).symm) q
  rw [key, one_smul]

/-- If the action is faithful, `ρ = 1`. -/
theorem cylinder_eq_one_of_regular [FaithfulSMul G X] (hD : IsLocalHomeomorph D) {ρ : G}
    (hρ : ∀ r θ z, D (r, θ + 1, z) = ρ • D (r, θ, z))
    {𝓜 : Set (OpenPartialHomeomorph (ℂ × Z) X)} (h𝓜 : IsMaximalAEAtlas G 𝓜)
    (hsub : cylCharts D ⊆ 𝓜) {z₀ : Z} (h : ((0 : ℂ), z₀) ∈ support 𝓜) : ρ = 1 :=
  eq_of_smul_eq_smul fun q : X => by
    rw [one_smul]; exact cylinder_smul_eq_of_regular hD hρ h𝓜 hsub h q

/-! ## 3. The structure is that of `GX.quotientBase_of_holonomy`, period `1` -/

variable {D' : DInfty × Z → X}

omit [ContinuousConstSMul G X] [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X]
  [LocallyConnectedSpace Z] [Group G] [MulAction G X] in
theorem isLocalHomeomorph_comp_cylIncl (hD' : IsLocalHomeomorphOn D' (cylPos Z)) :
    IsLocalHomeomorph (D' ∘ cylIncl Z) := by
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  exact hD'.comp isOpenEmbedding_cylIncl.isLocalHomeomorph.isLocalHomeomorphOn
    fun y _ => by show 0 < (y.1 : ℝ); exact y.1.2

omit [TopologicalSpace X] [ContinuousConstSMul G X] [LocallyConnectedSpace X] [T2Space X]
  [IsRigidAction G X] [TopologicalSpace Z] [LocallyConnectedSpace Z] in
/-- The holonomy of `GX.quotientBase_of_holonomy`, period `1`, read on `]0, +∞[ × ℝ × Z`. -/
theorem comp_cylIncl_add_one {ρ : G}
    (hρ : ∀ k : GammaA 1, ∀ x ∈ cylPos Z, D' (k • x) = (ρ ^ k.toInt) • D' x) (r : Ioi (0 : ℝ)) (θ : ℝ)
    (z : Z) : (D' ∘ cylIncl Z) (r, θ + 1, z) = ρ • (D' ∘ cylIncl Z) (r, θ, z) := by
  have h := hρ (GammaA.ofInt 1) (cylIncl Z (r, θ, z)) r.2
  rw [GammaA.toInt_ofInt, zpow_one] at h
  show D' _ = ρ • D' _
  rw [← h]
  congr 1
  rw [DInfty.smul_prod_def, DInfty.smul_def,
    DInfty.rot_of_pos (show 0 < (cylIncl Z (r, θ, z)).1.r from r.2)]
  simp [cylIncl]

/-- **The two constructions give the same structure**: the homeomorphism
`GX.cylHomeomorph : Γ_1\(𝔻_∞ × Z) ≃ₜ ℂ × Z` is an isomorphism from the structure of
`GX.quotientBase_of_holonomy` onto that of `GX.cylinder_existsUnique`. -/
theorem isAEMorphismOf_cylHomeomorph (hD' : IsLocalHomeomorphOn D' (cylPos Z))
    {B : Set (OpenPartialHomeomorph (Orbits (GammaA 1) (DInfty × Z)) X)} (hB : IsMaximalAEAtlas G B)
    (hπ : IsAEMorphismOf G (maximalAEAtlas G (devAtlas G D' (cylPos Z))) B (orbitMk (GammaA 1)))
    {𝓜 : Set (OpenPartialHomeomorph (ℂ × Z) X)} (h𝓜 : IsMaximalAEAtlas G 𝓜)
    (hsub : cylCharts (D' ∘ cylIncl Z) ⊆ 𝓜) :
    IsAEMorphismOf G B 𝓜 (cylHomeomorph one_ne_zero Z) := by
  have hP := DInfty.isPortly_pos Z
  have hD := isLocalHomeomorph_comp_cylIncl hD'
  have hloc := isLocalHomeomorphOn_orbitMk (DInfty.disc_prod (Z := Z) (one_ne_zero (α := ℝ)))
    (DInfty.free_pos (Z := Z) one_ne_zero)
  have hU : IsPortly (orbitMk (GammaA 1) '' cylPos Z) :=
    hP.image_of_isOpenMap continuous_quot_mk isOpenMap_quotient_mk'_mul Quotient.mk_surjective
  have hchart : ∀ x ∈ cylPos Z, ∃ e ∈ 𝓜, cylHomeomorph one_ne_zero Z (orbitMk (GammaA 1) x) ∈ e.source ∧
      ∀ᶠ x' in 𝓝 x, e (cylHomeomorph one_ne_zero Z (orbitMk (GammaA 1) x')) = D' x' := by
    intro x hx
    obtain ⟨y, rfl⟩ : x ∈ range (cylIncl Z) := by rw [range_cylIncl]; exact hx
    obtain ⟨e, he, hye, hev⟩ := exists_mem_cylCharts_eventually hD y
    have hpt : ∀ v, cylHomeomorph one_ne_zero Z (orbitMk (GammaA 1) (cylIncl Z v)) = cylProj Z v :=
      fun v => (cylHomeomorph_apply one_ne_zero _).trans (cylProj_eq v).symm
    refine ⟨e, hsub he, by rw [hpt]; exact hye, ?_⟩
    rw [← isOpenEmbedding_cylIncl.map_nhds_eq, eventually_map]
    filter_upwards [hev] with v hv
    rw [hpt]; exact hv
  refine (isAEMorphismOf_iff h𝓜.1).2 ⟨(cylHomeomorph one_ne_zero Z).continuous, _, hU,
    IsRegularOn.of_exists hB.1.1 h𝓜.1.1 hU.isOpen ?_ ?_
      (cylHomeomorph one_ne_zero Z).continuous.continuousOn ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (quotientBase_chart_eq one_ne_zero hD' hB hπ hx).1
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he, hxe, -⟩ := hchart x hx
    exact mem_support.2 ⟨e, he, hxe⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hs, hc⟩ := quotientBase_chart_eq one_ne_zero hD' hB hπ hx
    obtain ⟨e, he, hxe⟩ := mem_support.1 hs
    obtain ⟨e', he', hxe', hev⟩ := hchart x hx
    obtain ⟨a, ha⟩ := hc e he hxe
    refine ⟨e, he, e', he', hxe, hxe', a⁻¹, eventually_nhds_of_isLocalHomeomorphOn hloc hx ?_⟩
    filter_upwards [ha, hev] with x' h1 h2
    rw [h2, h1, inv_smul_smul]

/-- **When a point of the axis is regular, for the structure of `GX.quotientBase_of_holonomy`**, period
`1`: the class of `(0, z₀)` is regular iff there is a homeomorphism `ψ` from an open neighbourhood `W` of
`(0, z₀)` in `ℂ × Z` onto an open set of `X` with `ψ ∘ p = D` on the part `r > 0` of `p⁻¹(W)`, where
`p : 𝔻_∞ × Z → ℂ × Z` is the projection followed by `GX.cylHomeomorph`. -/
theorem quotientBase_regular_iff (hD' : IsLocalHomeomorphOn D' (cylPos Z)) {ρ : G}
    (hρ : ∀ k : GammaA 1, ∀ x ∈ cylPos Z, D' (k • x) = (ρ ^ k.toInt) • D' x)
    {B : Set (OpenPartialHomeomorph (Orbits (GammaA 1) (DInfty × Z)) X)} (hB : IsMaximalAEAtlas G B)
    (hπ : IsAEMorphismOf G (maximalAEAtlas G (devAtlas G D' (cylPos Z))) B (orbitMk (GammaA 1)))
    (z₀ : Z) :
    orbitMk (GammaA 1) (DInfty.apex, z₀) ∈ support B ↔
      ∃ ψ : OpenPartialHomeomorph (ℂ × Z) X, ((0 : ℂ), z₀) ∈ ψ.source ∧
        ∀ x ∈ cylPos Z, cylHomeomorph one_ne_zero Z (orbitMk (GammaA 1) x) ∈ ψ.source →
          ψ (cylHomeomorph one_ne_zero Z (orbitMk (GammaA 1) x)) = D' x := by
  have hD := isLocalHomeomorph_comp_cylIncl hD'
  have hρ1 := comp_cylIncl_add_one hρ
  obtain ⟨𝓜, ⟨h𝓜, hsub⟩, -⟩ := (cylinder_existsUnique (G := G) hD hρ1).1
  have hm := isAEMorphismOf_cylHomeomorph hD' hB hπ h𝓜 hsub
  have hpre := (hm.preimage_support_eq hB h𝓜 (cylHomeomorph one_ne_zero Z).isLocalHomeomorph).1
  have h0 : cylHomeomorph one_ne_zero Z (orbitMk (GammaA 1) (DInfty.apex, z₀)) = ((0 : ℂ), z₀) := by
    rw [cylHomeomorph_apply, DInfty.cplx_apex]
  have hpt : ∀ v, cylHomeomorph one_ne_zero Z (orbitMk (GammaA 1) (cylIncl Z v)) = cylProj Z v :=
    fun v => (cylHomeomorph_apply one_ne_zero _).trans (cylProj_eq v).symm
  rw [← hpre, mem_preimage, h0, cylinder_regular_iff hD hρ1 h𝓜 hsub]
  refine exists_congr fun ψ => and_congr_right fun _ => ⟨fun h x hx hxψ => ?_, fun h y hy => ?_⟩
  · obtain ⟨y, rfl⟩ : x ∈ range (cylIncl Z) := by rw [range_cylIncl]; exact hx
    rw [hpt] at hxψ ⊢
    exact h y hxψ
  · rw [← hpt] at hy ⊢
    exact h _ y.1.2 hy

end Structure

/-! ## 4. Instances: the cone of angle `α` -/

section Cone

variable {Z : Type*}

/-- The formula of the cone of angle `α`: `D(r, θ, z) = (r e^{iαθ}, z)`. -/
def coneFormula (Z : Type*) (α : ℝ) (y : Ioi (0 : ℝ) × ℝ × Z) : ℂ × Z :=
  (((y.1 : ℝ) : ℂ) * Complex.exp ((α * y.2.1 : ℝ) * Complex.I), y.2.2)

theorem coneFormula_two_pi : coneFormula Z (2 * π) = cylProj Z := rfl

theorem isLocalHomeomorph_coneFormula [TopologicalSpace Z] {α : ℝ} (hα : 0 < α) :
    IsLocalHomeomorph (coneFormula Z α) := by
  have hβ : 2 * π / α ≠ 0 := by positivity
  have h1 : IsLocalHomeomorphOn (Prod.map (DInfty.cplx (2 * π / α)) (id : Z → Z)) (cylPos Z) :=
    fun x hx => by
      obtain ⟨e, hxe, he⟩ := DInfty.isLocalHomeomorphOn_cplx hβ x.1 hx
      exact ⟨e.prod (OpenPartialHomeomorph.refl Z), ⟨hxe, trivial⟩, by rw [he]; rfl⟩
  have h2 : coneFormula Z α = Prod.map (DInfty.cplx (2 * π / α)) id ∘ cylIncl Z := funext fun y => by
    have : 2 * π / (2 * π / α) = α := by field_simp
    simp only [coneFormula, Function.comp_apply, Prod.map, DInfty.cplx, cylIncl, this, id]
  rw [h2]
  exact isLocalHomeomorph_comp_cylIncl h1

/-- After one turn the formula of the cone is followed by the rotation. -/
theorem coneFormula_add_one {G : Type*} [Group G] [MulAction G (ℂ × Z)] {α : ℝ} {R : G}
    (hR : ∀ w z, R • ((w, z) : ℂ × Z) = (Complex.exp ((α : ℝ) * Complex.I) * w, z))
    (r : Ioi (0 : ℝ)) (θ : ℝ) (z : Z) :
    coneFormula Z α (r, θ + 1, z) = R • coneFormula Z α (r, θ, z) := by
  simp only [coneFormula]
  rw [hR, show ((α * (θ + 1) : ℝ) : ℂ) * Complex.I = (α : ℂ) * Complex.I + ((α * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_add]
  refine Prod.ext ?_ rfl
  simp only; ring

/-- **The cone of angle `α > 0`**: for any rigid action on `ℂ × Z` which contains the rotation
`R(w, z) = (e^{iα} w, z)`, a point of the axis is regular iff `α = 2π`. For `α = 4π` the element `R` acts
as the identity and the axis is singular. -/
theorem cylinder_cone_regular_iff [TopologicalSpace Z] [T2Space Z] [LocallyConnectedSpace Z]
    {G : Type*} [Group G] [MulAction G (ℂ × Z)] [ContinuousConstSMul G (ℂ × Z)]
    [IsRigidAction G (ℂ × Z)] {α : ℝ} (hα : 0 < α) {R : G}
    (hR : ∀ w z, R • ((w, z) : ℂ × Z) = (Complex.exp ((α : ℝ) * Complex.I) * w, z))
    {𝓜 : Set (OpenPartialHomeomorph (ℂ × Z) (ℂ × Z))} (h𝓜 : IsMaximalAEAtlas G 𝓜)
    (hsub : cylCharts (coneFormula Z α) ⊆ 𝓜) (z₀ : Z) :
    ((0 : ℂ), z₀) ∈ support 𝓜 ↔ α = 2 * π := by
  have hD := isLocalHomeomorph_coneFormula (Z := Z) hα
  have hρ := coneFormula_add_one hR
  rw [cylinder_regular_iff hD hρ h𝓜 hsub]
  constructor
  · rintro ⟨ψ, h0, hψ⟩
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (ψ.open_source.mem_nhds h0)
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
    set r : Ioi (0 : ℝ) := ⟨ε / 2, half_pos hε⟩
    have hmem : ∀ θ : ℝ, cylProj Z (r, θ, z₀) ∈ ψ.source := fun θ => huv ⟨hεu (by
      rw [mem_ball_zero_iff, norm_cylProj_fst]; exact half_lt_self hε), mem_of_mem_nhds hv⟩
    -- `ψ` gives one value at the points of the circle, and is injective
    have key : ∀ θ θ' : ℝ, cylProj Z (r, θ, z₀) = cylProj Z (r, θ', z₀) ↔
        coneFormula Z α (r, θ, z₀) = coneFormula Z α (r, θ', z₀) := fun θ θ' => by
      rw [← hψ _ (hmem θ), ← hψ _ (hmem θ')]
      exact ⟨fun h => by rw [h], fun h => ψ.injOn (hmem θ) (hmem θ') h⟩
    have hr : (((r : Ioi (0 : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt r.2)
    have hval : ∀ (β θ : ℝ), coneFormula Z β (r, θ, z₀) = coneFormula Z β (r, 0, z₀) ↔
        ∃ n : ℤ, β * θ = 2 * π * n := fun β θ => by
      simp only [coneFormula, Prod.mk.injEq, and_true]
      rw [mul_right_inj' hr, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        Complex.exp_eq_one_iff]
      refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg Complex.im h
        simp at this
        linarith
      · rw [h]; push_cast; ring
    have h2π : (0 : ℝ) < 2 * π := by positivity
    obtain ⟨m, hm⟩ := (hval α 1).1 ((key 1 0).1 ((hval (2 * π) 1).2 ⟨1, by simp⟩))
    rw [mul_one] at hm
    obtain ⟨n, hn⟩ := (hval (2 * π) (2 * π / α)).1 ((key (2 * π / α) 0).2
      ((hval α (2 * π / α)).2 ⟨1, by rw [mul_div_cancel₀ _ hα.ne']; simp⟩))
    have hn' : 2 * π / α = n := mul_left_cancel₀ h2π.ne' hn
    have hmn : m * n = 1 := by
      have : (m : ℝ) * n = 1 := by
        have hm0 : (m : ℝ) ≠ 0 := by rintro h; rw [h, mul_zero] at hm; exact hα.ne' hm
        rw [← hn', hm]; field_simp
      exact_mod_cast this
    have hmpos : 0 < m := by
      have : (0 : ℝ) < m := by
        by_contra h; push Not at h
        nlinarith
      exact_mod_cast this
    have hm1 : m = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with h | h
      · exact h
      · omega
    rw [hm, hm1]; simp
  · rintro rfl
    exact ⟨OpenPartialHomeomorph.refl _, trivial, fun _ _ => rfl⟩

/-- **The hypotheses hold together, and the converse of `GX.cylinder_smul_eq_of_regular` is false.** The
circle acts on `ℂ × {pt}` by rotations, rigidly, and contains all the rotations `R(w) = e^{iα} w`. For each
`α > 0` there is a maximal atlas which contains the charts of the cone of angle `α` (only one,
`GX.cylinder_existsUnique`); its vertex is regular iff `α = 2π`. For `α = 4π`, `R` acts as
the identity and the vertex is singular. -/
theorem exists_cylinder_cone {α : ℝ} (hα : 0 < α) :
    ∃ (_ : ContinuousConstSMul Circle (ℂ × Unit)) (_ : IsRigidAction Circle (ℂ × Unit))
      (𝓜 : Set (OpenPartialHomeomorph (ℂ × Unit) (ℂ × Unit))),
      (∀ r θ z, coneFormula Unit α (r, θ + 1, z) = Circle.exp α • coneFormula Unit α (r, θ, z)) ∧
      IsMaximalAEAtlas Circle 𝓜 ∧ cylCharts (coneFormula Unit α) ⊆ 𝓜 ∧
      (((0 : ℂ), ()) ∈ support 𝓜 ↔ α = 2 * π) ∧
      (α = 4 * π → (∀ q : ℂ × Unit, Circle.exp α • q = q) ∧
        ((0 : ℂ), ()) ∉ support 𝓜) := by
  have hsm : ∀ (g : Circle) (w : ℂ) (z : Unit), g • ((w, z) : ℂ × Unit) = ((g : ℂ) * w, z) :=
    fun _ _ _ => rfl
  have hc : ContinuousConstSMul Circle (ℂ × Unit) := ⟨fun g => by
    have : (fun q : ℂ × Unit => g • q) = fun q => ((g : ℂ) * q.1, q.2) := rfl
    rw [this]; fun_prop⟩
  have hrig : IsRigidAction Circle (ℂ × Unit) := ⟨fun {g h U} hU hne heq p => by
    obtain ⟨q, hq, hq0⟩ := (isSkeletal_axis (Z := Unit)).dense.inter_open_nonempty U hU hne
    have h1 : (g : ℂ) * q.1 = (h : ℂ) * q.1 := congrArg Prod.fst (heq hq)
    rw [Circle.ext (mul_right_cancel₀ hq0 h1)]⟩
  have hR : ∀ (w : ℂ) (z : Unit), Circle.exp α • ((w, z) : ℂ × Unit) =
      (Complex.exp ((α : ℝ) * Complex.I) * w, z) := fun w z => by rw [hsm, Circle.coe_exp]
  have hρ := coneFormula_add_one hR
  obtain ⟨𝓜, ⟨h𝓜, hsub⟩, -⟩ :=
    (cylinder_existsUnique (G := Circle) (isLocalHomeomorph_coneFormula hα) hρ).1
  have hreg := cylinder_cone_regular_iff hα hR h𝓜 hsub ()
  refine ⟨hc, hrig, 𝓜, hρ, h𝓜, hsub, hreg, fun h4 => ⟨fun q => ?_, fun h => ?_⟩⟩
  · have : Circle.exp α = 1 := by
      rw [h4, show 4 * π = 2 * π + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, one_mul]
    rw [this, one_smul]
  · have := hreg.1 h
    linarith [Real.pi_pos]

end Cone

end GX
