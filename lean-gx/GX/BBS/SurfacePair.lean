import GX.BBS.DualDomainEnds
import GX.SingularII.Unloopable
import GX.Structure.Developing
import GX.Topology.CompactOneManifold

/-!
# A compact surface with two hyperbolic metrics with geodesic boundary and equal boundary lengths (BBS § 7.3): its holonomies, and the spacetime `M̂` of `bbsprop:pp` from six facts on them, `GX.HyperbolicHolonomyInput`, which `GX.BBS.SurfaceCyclic` proves

Target `T-bbs-s7-pp-surface` (`roadmap/roadmap.toml`, kind `research`; DEC-295, DEC-349). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.3182–3194 and l.3243–3262, for `bbsprop:pp`, marked in `GX.BBS.SurfaceComplete`. 0 `sorry`,
standard axioms only. The main theorem has a hypothesis, `GX.HyperbolicHolonomyInput`; it is a theorem, `GX.hyperbolicHolonomyInput`, and
`GX.SurfacePair.exists_spacetime` is the main theorem without it, both in `GX.BBS.SurfaceCyclic`.

> Let us fix a surface $S$ with some boundary component and negative Euler characteristic. Consider on $S$ two
> hyperbolic metrics $\mu_l$ and $\mu_r$ with geodesic boundary such that each boundary component has the same length with
> respect to those metrics. (l.3182–3187)
>
> Let $h_l,h_r:\pi_1(S)\rightarrow PSL(2,\mathbb R)$ be the corresponding holonomy representations. (l.3189–3190)
>
> There exists a manifold with singularities $\hat M$ such that The regular part of $\hat M$ is $M$. There is a future
> BTZ-type singularity and a past BTZ-type singularity for each boundary component of $M$. (l.3243–3250)

## Main declarations

* **The metric**: `GX.GeodesicBoundaryStructure S`: charts from open sets of `S` onto open sets of the closed half-plane
  `{Re z ≥ 0}` of `ℍ`, with changes of charts in `PSL(2, ℝ)`. This is Definition 3.5.1 of Martelli, *An introduction to
  geometric topology* (arXiv 1610.02592v3), « every point has an open neighbourhood isometric to an open set in a half-space »,
  with an orientation. `bdry` is the boundary, `IsBoundaryComponent` its connected components, `length` their length.
* **The data of l.3182–3187**: `GX.SurfacePair S`: `left`, `right`, one smooth structure and one orientation
  (`SameOrientation`), a non-empty boundary, `left.length C = right.length C`.
* **The holonomy**: `GeodesicBoundaryStructure.IsHolonomy s₀ h`, by a developing map on `GX.UniversalCover S s₀`. It exists
  (**`exists_isHolonomy`**), unique up to conjugation (`IsHolonomy.exists_conj`). `IsBoundaryLoop s₀ C c`: the loop `c` represents `C`.
* **The input**: **`GX.HyperbolicHolonomyInput`**, one `Prop` that quantifies over all these surfaces, metrics, base
  points and holonomies; six clauses, each with a reference. It was a cited theorem; it is proved now, by proofs of their own:
  five clauses in `GX.BBS.SurfaceHolonomy`, `cyclicOrder` in `GX.BBS.SurfaceCyclic`.
* **The theorem**: **`GX.SurfacePair.exists_singularSpacetime`**: under the input, `(h_l, h_r)` with loops for all the
  boundary components is a `GX.HolonomyPair`, and has a `GX.HolonomyPair.SingularSpacetime`: `M̂`, with regular part `M`,
  one future and one past BTZ-type line for each boundary component, no other. `exists_holonomy_singularSpacetime`: with `h_l`, `h_r`.
* **Proved, not in the input**: a boundary component of a compact `S` is a circle and has one length (`hasLength_iff`); the
  boundary is the same for the two metrics (`SameOrientation.bdry_eq`); **`IsHolonomy.trSq_eq`**: `tr² h(c) = 4 cosh²(length / 2)`,
  `length > 0`, so `c ≠ 1` and `h_l(c)`, `h_r(c)` have one translation length (l.3258–3259).
* **An instance of the data**: `GX.PantsSurface.pantsSurfacePair`, `μ_l = μ_r`, on a pair of pants: two copies of a right-angled hexagon
  of `ℍ` glued along three alternate sides (`GX.PantsSurface.pants`, `pantsStructure`); `exists_singularSpacetime_pants`.

## The proof

*Developing map*: the germs of the translates of the charts are a covering of `S̃` (`LocalMaps.Germs.isCoveringMap_pt`), as in
`GX.Structure.Developing`, but the local maps need not be open. *Length*: along the lift of a boundary component the developing map is
injective on one geodesic (`exists_geodesic`); its abscissa `f` satisfies `f (t + 1) = f t ± ℓ`, and `h(c)` is the translation by
`ℓ`. *Hexagon*: in the coordinates `x = Re z`, `w = |z|²` the geodesics are lines; the surface is `s² = ` the product of the three
glued sides, and a chart around a glued side unfolds the sheet `s < 0` by the reflection.

## Hypothesis checklist

| text | here |
|---|---|
| `S` a surface with boundary, `π₁(S)` | ✓ `S` a space with the charts; `FundamentalGroup S s₀`, any `s₀` |
| « negative Euler characteristic » | not a hypothesis: for `S` compact it follows from the metrics (Gauss–Bonnet), see `nonelementary` |
| `S` compact, connected, Hausdorff; one orientation for `μ_l`, `μ_r` | (!) added: the text does not say them |
| « geodesic boundary », « the same length » | ✓ the half-plane model; `length_eq` |
| the holonomies | ✓ all of them, `IsHolonomy` |
| « each boundary component » | ✓ all: `I = P.left.BoundaryComponent`, not empty |
| (H1)–(H4) of `GX.HolonomyPair` | ✓ from the input, proved in `GX.BBS.SurfaceCyclic`; `c ≠ 1` and the equal traces are proved here |

## SCOPE (disclosed)

* **(a)** The input is a hypothesis of the theorems of this file, not an axiom and not proved here; the axioms of these theorems do not
  show it. The theorems without it are in `GX.BBS.SurfaceCyclic`.
* **(b)** The input has no exception to make: a disc and an annulus have no such metric (Gauss–Bonnet), and a closed surface,
  allowed in the input, has the clauses on the boundary empty.
* **(c)** Cusps and infinite ends are excluded by « compact »; with a cusp `hyperbolic` is false. For a complete `S` of finite type with
  funnels and without cusp, (H1)–(H4) hold too, and the proposition: `GX.CompleteSurfacePair.exists_spacetime`, in `GX.BBS.SurfaceComplete`.
* **(d)** « Metric » is an atlas with isometric changes of charts, not a Riemannian tensor; the smooth structure is that of the atlas.
* **(e)** The instance has `μ_l = μ_r`. That it is a pair of pants (three boundary components) is said by hand.
* **(f)** Not proved: `M ≅ S × ℝ` (l.3199). In `GX.BBS.DualDomainCausal`: `M` strongly causal (l.3198). Two properties that the proposition
  does not state. The rays are open, without the vertex that l.3266 gives them.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups UpperHalfPlane ContDiff unitInterval

namespace GX

/-! ## 1. `PSL(2, ℝ)` on the hyperbolic plane -/

theorem center_le_ker_toPerm : Subgroup.center SL(2, ℝ) ≤ (MulAction.toPermHom SL(2, ℝ) ℍ).ker := by
  intro g hg
  have h : pslMk g = pslMk 1 := (QuotientGroup.eq_one_iff g).2 hg
  rw [MonoidHom.mem_ker]
  ext1 z
  change g • z = z
  rcases eq_or_eq_neg_of_pslMk_eq h.symm with rfl | rfl
  · exact one_smul _ z
  · ext1
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp

/-- The action of `PSL(2, ℝ)` on `ℍ` by homographies. -/
def pslPerm : PSL(2, ℝ) →* Equiv.Perm ℍ :=
  QuotientGroup.lift _ (MulAction.toPermHom SL(2, ℝ) ℍ) center_le_ker_toPerm

/-- `PSL(2, ℝ)`, the group of the isometries of `ℍ` that keep the orientation, acts on `ℍ`. -/
instance : MulAction PSL(2, ℝ) ℍ := MulAction.compHom ℍ pslPerm

theorem pslMk_smul_uhp (g : SL(2, ℝ)) (z : ℍ) : pslMk g • z = g • z := rfl

instance : ContinuousConstSMul PSL(2, ℝ) ℍ := ⟨fun g => by
  obtain ⟨g, rfl⟩ := pslMk_surjective g
  exact continuous_const_smul g⟩

theorem dist_psl_smul (g : PSL(2, ℝ)) (z w : ℍ) : dist (g • z) (g • w) = dist z w := by
  obtain ⟨g, rfl⟩ := pslMk_surjective g
  exact dist_smul g z w

theorem coe_sl_smul (g : SL(2, ℝ)) (z : ℍ) : ((g • z : ℍ) : ℂ) =
    ((g 0 0 : ℝ) * z + (g 0 1 : ℝ)) / ((g 1 0 : ℝ) * z + (g 1 1 : ℝ)) :=
  UpperHalfPlane.coe_specialLinearGroup_apply g z

theorem sl_denom_ne (g : SL(2, ℝ)) (z : ℍ) : ((g 1 0 : ℝ) : ℂ) * z + (g 1 1 : ℝ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  have hd := sl_det_entries g
  simp at h1 h2
  rcases h1 with h1 | h1
  · rw [h1] at h2 hd; simp at h2; rw [h2] at hd; simp at hd
  · exact z.im_pos.ne' h1

/-- An element of `PSL(2, ℝ)` that fixes two points of `ℍ` is `1`. -/
theorem psl_eq_one_of_fix {g : PSL(2, ℝ)} {z w : ℍ} (hz : g • z = z) (hw : g • w = w) (hzw : z ≠ w) : g = 1 := by
  obtain ⟨g, rfl⟩ := pslMk_surjective g
  have key : ∀ z : ℍ, pslMk g • z = z → g 1 0 * (z.re ^ 2 - z.im ^ 2) + (g 1 1 - g 0 0) * z.re - g 0 1 = 0 ∧
      2 * g 1 0 * z.re + (g 1 1 - g 0 0) = 0 := by
    intro z hz
    have h := congrArg (fun z : ℍ => (z : ℂ)) hz
    simp only [pslMk_smul_uhp, coe_sl_smul] at h
    rw [div_eq_iff (sl_denom_ne g z)] at h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    refine ⟨by linear_combination -h1, ?_⟩
    have : z.im * (2 * g 1 0 * z.re + (g 1 1 - g 0 0)) = 0 := by linear_combination -h2
    exact (mul_eq_zero.1 this).resolve_left z.im_pos.ne'
  obtain ⟨a, b⟩ := key z hz
  obtain ⟨a', b'⟩ := key w hw
  have hd := sl_det_entries g
  have hc : g 1 0 = 0 := by
    by_contra hc
    have h1 : z.re = w.re := by
      have : g 1 0 * (z.re - w.re) = 0 := by linear_combination (b - b') / 2
      linarith [(mul_eq_zero.1 this).resolve_left hc]
    have h2 : z.im = w.im := by
      rw [h1] at a
      have : g 1 0 * ((z.im - w.im) * (z.im + w.im)) = 0 := by linear_combination a' - a
      have h3 := (mul_eq_zero.1 this).resolve_left hc
      have := z.im_pos; have := w.im_pos
      rcases mul_eq_zero.1 h3 with h | h <;> linarith
    exact hzw (UpperHalfPlane.ext_re_im h1 h2)
  rw [hc] at a b hd
  have h1 : g 1 1 = g 0 0 := by linarith
  have h2 : g 0 1 = 0 := by rw [h1] at a; linarith
  rw [h1, h2] at hd
  have h3 : g 0 0 = 1 ∨ g 0 0 = -1 := by
    have : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by linear_combination hd
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rw [show (1 : PSL(2, ℝ)) = pslMk 1 from rfl]
  rcases h3 with h | h
  · congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp_all
  · have : g = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp_all
    rw [this, pslMk_eq_pslMk_iff, Subgroup.mem_center_iff]
    simp

theorem psl_eq_of_two {g h : PSL(2, ℝ)} {z w : ℍ} (hz : g • z = h • z) (hw : g • w = h • w) (hzw : z ≠ w) : g = h := by
  have : h⁻¹ * g = 1 := psl_eq_one_of_fix (z := z) (w := w) (by rw [mul_smul, hz, inv_smul_smul])
    (by rw [mul_smul, hw, inv_smul_smul]) hzw
  exact (inv_mul_eq_one.1 this).symm

/-! ## 2. The developing map of a space with rigid local maps -/

/-- Local maps `N → X`, one around each point, that differ by elements of `G`, each element being determined by its values
near a point. The charts of a `(G, X)`-manifold are an instance; here `N` may have a boundary. -/
structure LocalMaps (G X N : Type*) [Group G] [MulAction G X] [TopologicalSpace N] where
  /-- the local map at `x` -/
  φ : N → N → X
  /-- its domain -/
  src : N → Set N
  isOpen_src : ∀ x, IsOpen (src x)
  mem_src : ∀ x, x ∈ src x
  rigid : ∀ x y, y ∈ src x → ∀ g h : G, (∀ᶠ z in 𝓝 y, g • φ x z = h • φ x z) → g = h
  compat : ∀ x x' y, y ∈ src x → y ∈ src x' → ∃ a : G, ∀ᶠ z in 𝓝 y, φ x' z = a • φ x z

namespace LocalMaps

universe u v w

variable {G : Type w} {X : Type v} {N : Type u} [Group G] [MulAction G X] [TopologicalSpace N] (L : LocalMaps G X N)

/-- `D` is a translate of the local map near every point. -/
def IsDev (D : N → X) : Prop := ∀ x, ∃ g : G, ∀ᶠ y in 𝓝 x, D y = g • L.φ x y

/-- The points `(x, g)`, for the germ of `g • φ x` at `x`. -/
@[ext, nolint unusedArguments]
structure Germs {G : Type w} {X : Type v} {N : Type u} [Group G] [MulAction G X] [TopologicalSpace N]
    (_L : LocalMaps G X N) : Type (max u w) where
  /-- the base point -/
  pt : N
  /-- the element of `G` -/
  g : G

namespace Germs

variable {L}

/-- the local map of `c` -/
def germ (c : L.Germs) : N → X := fun z => c.g • L.φ c.pt z

/-- The germs of the local map of `c` over `U`. -/
def basic (c : L.Germs) (U : Set N) : Set L.Germs :=
  {c' | c'.pt ∈ U ∩ L.src c.pt ∧ c'.germ =ᶠ[𝓝 c'.pt] c.germ}

instance : TopologicalSpace L.Germs := TopologicalSpace.generateFrom {S | ∃ c U, IsOpen U ∧ S = basic c U}

theorem mem_basic_self {c : L.Germs} {U : Set N} (h : c.pt ∈ U) : c ∈ basic c U := ⟨⟨h, L.mem_src _⟩, EventuallyEq.rfl⟩

theorem basic_mono {c : L.Germs} {U V : Set N} (h : U ⊆ V) : basic c U ⊆ basic c V := fun _ hc' =>
  ⟨⟨h hc'.1.1, hc'.1.2⟩, hc'.2⟩

theorem exists_basic_subset {c c' : L.Germs} {U : Set N} (hU : IsOpen U) (h : c' ∈ basic c U) :
    ∃ V, IsOpen V ∧ c'.pt ∈ V ∧ basic c' V ⊆ basic c U := by
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.1 h.2
  refine ⟨W ∩ (U ∩ L.src c.pt), hWo.inter (hU.inter (L.isOpen_src _)), ⟨hxW, h.1⟩, ?_⟩
  rintro d ⟨⟨hdV, -⟩, hd⟩
  refine ⟨hdV.2, hd.trans ?_⟩
  filter_upwards [hWo.mem_nhds hdV.1] with z hz using hW hz

theorem isOpen_basic (c : L.Germs) {U : Set N} (hU : IsOpen U) : IsOpen (basic c U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨c, U, hU, rfl⟩

theorem basic_mem_nhds {c : L.Germs} {U : Set N} (hU : IsOpen U) (hc : c.pt ∈ U) : basic c U ∈ 𝓝 c :=
  (isOpen_basic c hU).mem_nhds (mem_basic_self hc)

theorem isTopologicalBasis :
    TopologicalSpace.IsTopologicalBasis {S : Set L.Germs | ∃ c U, IsOpen U ∧ S = basic c U} where
  exists_subset_inter := by
    rintro _ ⟨c, U, hU, rfl⟩ _ ⟨c', U', hU', rfl⟩ d ⟨h1, h2⟩
    obtain ⟨V, hV, hdV, hV1⟩ := exists_basic_subset hU h1
    obtain ⟨V', hV', hdV', hV2⟩ := exists_basic_subset hU' h2
    exact ⟨basic d (V ∩ V'), ⟨d, V ∩ V', hV.inter hV', rfl⟩, mem_basic_self ⟨hdV, hdV'⟩,
      subset_inter ((basic_mono inter_subset_left).trans hV1) ((basic_mono inter_subset_right).trans hV2)⟩
  sUnion_eq := eq_univ_of_forall fun c => ⟨basic c univ, ⟨c, univ, isOpen_univ, rfl⟩, mem_basic_self (mem_univ _)⟩
  eq_generateFrom := rfl

theorem continuous_pt : Continuous (Germs.pt : L.Germs → N) := by
  rw [continuous_def]
  intro s hs
  rw [isOpen_iff_mem_nhds]
  intro c hc
  exact mem_of_superset (basic_mem_nhds hs hc) fun _ h => h.1.1

theorem injOn_pt_basic (c : L.Germs) (U : Set N) : InjOn Germs.pt (basic c U) := by
  rintro ⟨y, h⟩ ⟨-, h1⟩ ⟨y', h'⟩ ⟨-, h2⟩ hyy
  change y = y' at hyy
  subst hyy
  have : h = h' := L.rigid y y (L.mem_src y) _ _ (h1.trans h2.symm)
  rw [this]

theorem exists_germ_eq (c : L.Germs) {y : N} (hy : y ∈ L.src c.pt) :
    ∃ h : G, (⟨y, h⟩ : L.Germs).germ =ᶠ[𝓝 y] c.germ := by
  obtain ⟨a, ha⟩ := L.compat y c.pt y (L.mem_src y) hy
  refine ⟨c.g * a, ?_⟩
  filter_upwards [ha] with z hz
  simp only [germ, hz, mul_smul]

theorem pt_image_basic (c : L.Germs) (U : Set N) : Germs.pt '' basic c U = U ∩ L.src c.pt := by
  ext y
  constructor
  · rintro ⟨c', hc', rfl⟩
    exact hc'.1
  · intro hy
    obtain ⟨h, hh⟩ := exists_germ_eq c hy.2
    exact ⟨⟨y, h⟩, ⟨hy, hh⟩, rfl⟩

theorem isOpenMap_pt : IsOpenMap (Germs.pt : L.Germs → N) := by
  rw [isTopologicalBasis.isOpenMap_iff]
  rintro _ ⟨c, U, hU, rfl⟩
  rw [pt_image_basic]
  exact hU.inter (L.isOpen_src _)

theorem isCoveringMap_pt : IsCoveringMap (Germs.pt : L.Germs → N) := by
  intro x
  refine isEvenlyCovered_of_sheets continuous_pt isOpenMap_pt (L.isOpen_src x)
    (L.mem_src x) (ι := G) (fun g => basic ⟨x, g⟩ (L.src x))
    (fun g => isOpen_basic _ (L.isOpen_src x)) (fun g => injOn_pt_basic _ _)
    (fun g w hw => ?_) (fun g g' hgg' => ?_) (fun c hc => ?_)
  · obtain ⟨h, hh⟩ := exists_germ_eq (⟨x, g⟩ : L.Germs) hw
    exact ⟨⟨w, h⟩, ⟨⟨hw, hw⟩, hh⟩, rfl⟩
  · rw [Function.onFun, disjoint_left]
    rintro c ⟨⟨-, hc⟩, h1⟩ ⟨-, h2⟩
    exact hgg' (L.rigid x _ hc _ _ (h1.symm.trans h2))
  · obtain ⟨a, ha⟩ := L.compat x c.pt c.pt hc (L.mem_src _)
    refine mem_iUnion.2 ⟨c.g * a, ⟨hc, hc⟩, ?_⟩
    filter_upwards [ha] with z hz
    simp only [germ, hz, mul_smul]

end Germs

/-- **Existence of a developing map**, `N` simply connected: a section of the covering by the germs. -/
theorem exists_isDev [SimplyConnectedSpace N] [LocPathConnectedSpace N] : ∃ D : N → X, L.IsDev D := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty N)
  obtain ⟨s, ⟨-, hs⟩, -⟩ := (Germs.isCoveringMap_pt (L := L)).existsUnique_continuousMap_lifts
    (ContinuousMap.id N) x₀ ⟨x₀, 1⟩ rfl
  have hps : ∀ x, (s x).pt = x := fun x => congrFun hs x
  refine ⟨fun y => (s y).germ y, fun x => ⟨(s x).g, ?_⟩⟩
  have : s ⁻¹' Germs.basic (s x) univ ∈ 𝓝 x :=
    s.continuous.continuousAt.preimage_mem_nhds (Germs.basic_mem_nhds isOpen_univ (mem_univ _))
  filter_upwards [this] with y hy
  have h := hy.2
  rw [hps y] at h
  rw [h.self_of_nhds, Germs.germ, hps x]

variable {L}

/-- **Uniqueness**: two developing maps of a connected `N` differ by an element of `G`. -/
theorem IsDev.exists_smul [PreconnectedSpace N] [Nonempty N] {D D' : N → X} (h : L.IsDev D) (h' : L.IsDev D') :
    ∃ g : G, ∀ z, D' z = g • D z := by
  obtain ⟨x₀⟩ := ‹Nonempty N›
  have key : ∀ x, ∃ g : G, ∀ᶠ z in 𝓝 x, D' z = g • D z := fun x => by
    obtain ⟨a, ha⟩ := h x
    obtain ⟨b, hb⟩ := h' x
    exact ⟨b * a⁻¹, by filter_upwards [ha, hb] with z hz hz'; rw [hz, hz', mul_smul, inv_smul_smul]⟩
  obtain ⟨g, hg⟩ := key x₀
  have hopen : IsOpen {x | ∀ᶠ z in 𝓝 x, D' z = g • D z} := isOpen_setOf_eventually_nhds
  have hclosed : IsClosed {x | ∀ᶠ z in 𝓝 x, D' z = g • D z} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨g', hg'⟩ := key x
    obtain ⟨a, ha⟩ := h x
    have h1 := ha.eventually_nhds.and (hg'.eventually_nhds.and ((L.isOpen_src x).mem_nhds (L.mem_src x)))
    obtain ⟨y, ⟨h2, h3, h4⟩, h5⟩ := mem_closure_iff_nhds.1 hx _ h1
    have : g' * a = g * a := L.rigid x y h4 _ _ (by
      filter_upwards [h2, h3, h5] with z h2 h3 h5
      rw [mul_smul, mul_smul, ← h2, ← h3, h5])
    rw [mul_right_cancel this] at hg'
    exact hg'
  have := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x₀, hg⟩)
  exact ⟨g, fun z => (this.symm ▸ mem_univ z : z ∈ {x | ∀ᶠ z in 𝓝 x, D' z = g • D z}).self_of_nhds⟩

end LocalMaps


/-! ## 3. Hyperbolic surfaces with geodesic boundary -/

/-- **The closed half-plane** `{Re z ≥ 0}` of `ℍ`, bounded by the geodesic `{Re z = 0}`: the model of a hyperbolic surface
with geodesic boundary. -/
abbrev HypHalf : Type := {z : ℍ // 0 ≤ z.re}

/-- **A hyperbolic metric with geodesic boundary on the surface `S`, with an orientation of `S`** (l.3184–3185): an atlas of
charts, each a homeomorphism of an open set of `S` onto a relatively open set of the closed half-plane `GX.HypHalf` of `ℍ`,
the changes of charts being, near each point, elements of `PSL(2, ℝ)`. A chart around an interior point may have its image off
the boundary geodesic: every small disc of `ℍ` can be moved there. -/
structure GeodesicBoundaryStructure (S : Type*) [TopologicalSpace S] where
  /-- the charts -/
  atlas : Set (OpenPartialHomeomorph S HypHalf)
  cover : ∀ x, ∃ e ∈ atlas, x ∈ e.source
  compat : ∀ e ∈ atlas, ∀ e' ∈ atlas, ∀ x, x ∈ e.source → x ∈ e'.source →
    ∃ g : PSL(2, ℝ), ∀ᶠ y in 𝓝 x, (e' y).1 = g • (e y).1

namespace HypHalf

/-- the point of `ℂ` -/
def toC (z : HypHalf) : ℂ := (z.1 : ℂ)

theorem isEmbedding_toC : IsEmbedding toC := UpperHalfPlane.isEmbedding_coe.comp IsEmbedding.subtypeVal

theorem toC_re (z : HypHalf) : (toC z).re = z.1.re := rfl

theorem image_ball (z : HypHalf) {ε : ℝ} (hε : ε ≤ z.1.im) :
    toC '' (toC ⁻¹' Metric.ball (toC z) ε) = Metric.ball (toC z) ε ∩ {w | 0 ≤ w.re} := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨h1, h2⟩
    have h3 : 0 < w.im := by
      have h4 : |(w - toC z).im| < ε := (Complex.abs_im_le_norm _).trans_lt (by rwa [← dist_eq_norm])
      rw [Complex.sub_im, abs_lt] at h4
      have : (toC z).im = z.1.im := rfl
      linarith [h4.1]
    exact ⟨⟨⟨w, h3⟩, h2⟩, h1, rfl⟩

theorem convex_image (z : HypHalf) (ε : ℝ) : Convex ℝ (Metric.ball (toC z) ε ∩ {w | 0 ≤ w.re}) :=
  (convex_ball _ _).inter (convex_halfSpace_re_ge 0)

theorem hasBasis (z : HypHalf) :
    (𝓝 z).HasBasis (fun ε : ℝ => 0 < ε ∧ ε ≤ z.1.im) fun ε => toC ⁻¹' Metric.ball (toC z) ε := by
  rw [isEmbedding_toC.nhds_eq_comap]
  refine (Metric.nhds_basis_ball.comap toC).to_hasBasis (fun ε hε => ?_) fun ε hε => ⟨ε, hε.1, Subset.rfl⟩
  exact ⟨min ε z.1.im, ⟨lt_min hε z.1.im_pos, min_le_right _ _⟩, preimage_mono (Metric.ball_subset_ball (min_le_left _ _))⟩

instance : LocPathConnectedSpace HypHalf := by
  refine LocPathConnectedSpace.of_bases hasBasis fun z ε hε => ?_
  rw [isEmbedding_toC.isInducing.isPathConnected_iff, image_ball z hε.2]
  exact (convex_image z ε).isPathConnected ⟨toC z, Metric.mem_ball_self hε.1, z.2⟩

/-- Every neighbourhood of a point of the half-plane contains a second point. -/
theorem exists_ne {z : HypHalf} {U : Set HypHalf} (hU : U ∈ 𝓝 z) : ∃ w ∈ U, w.1 ≠ z.1 := by
  obtain ⟨ε, hε, h⟩ := (hasBasis z).mem_iff.1 hU
  refine ⟨⟨⟨toC z + (ε / 2 : ℝ), by simpa [toC] using z.1.im_pos⟩, ?_⟩, h ?_, fun h => ?_⟩
  · have := z.2
    change 0 ≤ (toC z + (ε / 2 : ℝ)).re
    rw [Complex.add_re, toC_re, Complex.ofReal_re]; linarith [hε.1]
  · change toC z + (ε / 2 : ℝ) ∈ Metric.ball (toC z) ε
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hε.1])]
    linarith [hε.1]
  · have h1 := congrArg (fun z : ℍ => (z : ℂ).re) h
    change (toC z + (ε / 2 : ℝ)).re = z.1.re at h1
    rw [Complex.add_re, toC_re, Complex.ofReal_re] at h1
    linarith [hε.1]

end HypHalf

namespace GeodesicBoundaryStructure

variable {S : Type*} [TopologicalSpace S] (A : GeodesicBoundaryStructure S)

/-- a chart at `x` -/
def chart (x : S) : OpenPartialHomeomorph S HypHalf := (A.cover x).choose

theorem chart_mem (x : S) : A.chart x ∈ A.atlas := (A.cover x).choose_spec.1

theorem mem_chart (x : S) : x ∈ (A.chart x).source := (A.cover x).choose_spec.2

/-- the topological atlas -/
@[reducible] def toChartedSpace : ChartedSpace HypHalf S where
  atlas := A.atlas
  chartAt := A.chart
  mem_chart_source := A.mem_chart
  chart_mem_atlas := A.chart_mem

include A in
theorem locPathConnectedSpace : LocPathConnectedSpace S :=
  letI := A.toChartedSpace
  ChartedSpace.locPathConnectedSpace HypHalf S

include A in
theorem semilocallySimplyConnected : SemilocallySimplyConnected S := by
  refine semilocallySimplyConnected_of_isOpenEmbedding (X := HypHalf) fun y => ?_
  have hy := A.mem_chart y
  set e := A.chart y
  obtain ⟨ε, hε, h⟩ := (HypHalf.hasBasis (e y)).mem_iff.1 (e.open_target.mem_nhds (e.map_source hy))
  set V : Set HypHalf := HypHalf.toC ⁻¹' Metric.ball (HypHalf.toC (e y)) ε with hV
  have hVo : IsOpen V := Metric.isOpen_ball.preimage HypHalf.isEmbedding_toC.continuous
  refine ⟨V, fun z => e.symm z, ?_, ⟨⟨e y, Metric.mem_ball_self hε.1⟩, e.left_inv hy⟩, ?_⟩
  · have h1 : IsOpenEmbedding (e.symm.source.restrict e.symm) := e.symm.isOpenEmbedding_restrict
    have h2 : IsOpenEmbedding (inclusion h : V → e.target) :=
      ⟨IsEmbedding.inclusion h, by rw [range_inclusion]; exact hVo.preimage continuous_subtype_val⟩
    exact h1.comp h2
  · have hc := HypHalf.convex_image (e y) ε
    rw [← HypHalf.image_ball _ hε.2] at hc
    haveI : ContractibleSpace (HypHalf.toC '' V) := hc.contractibleSpace ⟨_, _, Metric.mem_ball_self hε.1, rfl⟩
    haveI : ContractibleSpace V := (HypHalf.isEmbedding_toC.homeomorphImage V).contractibleSpace
    exact SemilocallySimplyConnected.of_simplyConnectedSpace V

/-- Every neighbourhood of a point of a chart contains a second point. -/
theorem exists_ne {e : OpenPartialHomeomorph S HypHalf} {x : S} (hx : x ∈ e.source) {U : Set S} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, (e y).1 ≠ (e x).1 := by
  have h1 : e.symm ⁻¹' U ∩ e.target ∈ 𝓝 (e x) :=
    inter_mem (e.symm.continuousAt (e.map_source hx) (by rwa [e.left_inv hx])) (e.open_target.mem_nhds (e.map_source hx))
  obtain ⟨w, ⟨hw, hw'⟩, hne⟩ := HypHalf.exists_ne h1
  exact ⟨e.symm w, hw, by rwa [e.right_inv hw']⟩

theorem rigid {e : OpenPartialHomeomorph S HypHalf} {x : S} (hx : x ∈ e.source) {g h : PSL(2, ℝ)}
    (H : ∀ᶠ y in 𝓝 x, g • (e y).1 = h • (e y).1) : g = h := by
  obtain ⟨y, hy, hne⟩ := exists_ne hx H
  exact psl_eq_of_two hy H.self_of_nhds hne

/-! ### Developing maps and holonomies -/

universe u
variable {S : Type u} [TopologicalSpace S] (A : GeodesicBoundaryStructure S) (s₀ : S)

/-- **`dev` is a developing map of the metric**: a map from the universal cover to `ℍ` that is, near each point, a chart of
`S` followed by an element of `PSL(2, ℝ)`. -/
def IsDevelopingMap (dev : UniversalCover S s₀ → ℍ) : Prop :=
  ∀ e ∈ A.atlas, ∀ x : UniversalCover S s₀, x.pt ∈ e.source → ∃ g : PSL(2, ℝ), ∀ᶠ y in 𝓝 x, dev y = g • (e y.pt).1

/-- **`h` is a holonomy of the metric** (l.3189–3190), « `h_l, h_r : π₁(S) → PSL(2, ℝ)` … the corresponding holonomy
representations »: there is a developing map that `h` makes equivariant, `π₁(S, s₀)` acting on the universal cover by the
deck transformations `GX.UniversalCover.deckHom`. -/
def IsHolonomy (h : FundamentalGroup S s₀ →* PSL(2, ℝ)) : Prop :=
  ∃ dev : UniversalCover S s₀ → ℍ, A.IsDevelopingMap s₀ dev ∧
    ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), dev ((UniversalCover.deckHom γ).1 x) = h γ • dev x

/-- the charts, on the universal cover -/
def localMaps : LocalMaps PSL(2, ℝ) ℍ (UniversalCover S s₀) where
  φ x y := (A.chart x.pt y.pt).1
  src x := UniversalCover.proj S s₀ ⁻¹' (A.chart x.pt).source
  isOpen_src x := (A.chart x.pt).open_source.preimage UniversalCover.continuous_proj
  mem_src x := A.mem_chart x.pt
  rigid := by
    intro x y hy g h H
    haveI := A.locPathConnectedSpace
    have h1 := (UniversalCover.isOpenMap_proj (Y := S) (y₀ := s₀)).image_mem_nhds H
    refine GeodesicBoundaryStructure.rigid (g := g) (h := h) hy ?_
    filter_upwards [h1]
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  compat x x' y hy hy' := by
    obtain ⟨g, hg⟩ := A.compat _ (A.chart_mem x.pt) _ (A.chart_mem x'.pt) y.pt hy hy'
    exact ⟨g, UniversalCover.continuous_proj.continuousAt.eventually hg⟩

variable {s₀}

theorem isDevelopingMap_iff {dev : UniversalCover S s₀ → ℍ} : A.IsDevelopingMap s₀ dev ↔ (A.localMaps s₀).IsDev dev := by
  constructor
  · intro h x
    exact h _ (A.chart_mem x.pt) x (A.mem_chart x.pt)
  · intro h e he x hx
    obtain ⟨g, hg⟩ := h x
    obtain ⟨a, ha⟩ := A.compat _ he _ (A.chart_mem x.pt) x.pt hx (A.mem_chart x.pt)
    refine ⟨g * a, ?_⟩
    filter_upwards [hg, UniversalCover.continuous_proj.continuousAt.eventually ha] with y h1 h2
    rw [h1, mul_smul]
    exact congrArg _ h2

theorem IsDevelopingMap.continuous {dev : UniversalCover S s₀ → ℍ} (h : A.IsDevelopingMap s₀ dev) : Continuous dev := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨g, hg⟩ := h _ (A.chart_mem x.pt) x (A.mem_chart x.pt)
  refine ContinuousAt.congr ?_ (EventuallyEq.symm hg)
  have h1 : ContinuousAt (fun y : UniversalCover S s₀ => A.chart x.pt y.pt) x :=
    ((A.chart x.pt).continuousAt (A.mem_chart x.pt)).comp (f := UniversalCover.proj S s₀)
      UniversalCover.continuous_proj.continuousAt
  exact (continuous_const_smul g).continuousAt.comp (continuous_subtype_val.continuousAt.comp h1)

variable (s₀) in
/-- **The developing theorem for a hyperbolic surface with geodesic boundary**: it has a holonomy. -/
theorem exists_isHolonomy : ∃ h, A.IsHolonomy s₀ h := by
  haveI := A.locPathConnectedSpace
  have hs := A.semilocallySimplyConnected
  haveI := UniversalCover.simplyConnectedSpace (y₀ := s₀) hs
  obtain ⟨dev, hdev⟩ := (A.localMaps s₀).exists_isDev
  have h1 : ∀ γ : FundamentalGroup S s₀, (A.localMaps s₀).IsDev fun x => dev ((UniversalCover.deckHom γ).1 x) := by
    intro γ
    rw [← isDevelopingMap_iff] at hdev ⊢
    intro e he x hx
    obtain ⟨g, hg⟩ := hdev e he ((UniversalCover.deckHom γ).1 x) hx
    exact ⟨g, (UniversalCover.deckHom γ).1.continuous.continuousAt.eventually hg⟩
  choose h hh using fun γ => hdev.exists_smul (h1 γ)
  have hinj : ∀ g g' : PSL(2, ℝ), (∀ z, g • dev z = g' • dev z) → g = g' := by
    intro g g' H
    obtain ⟨a, ha⟩ := hdev (UniversalCover.base s₀)
    have := (A.localMaps s₀).rigid _ _ ((A.localMaps s₀).mem_src (UniversalCover.base s₀)) (g * a) (g' * a) (by
      filter_upwards [ha] with z hz
      rw [mul_smul, mul_smul, ← hz, H])
    exact mul_right_cancel this
  refine ⟨MonoidHom.mk' h fun a b => hinj _ _ fun z => ?_, dev, A.isDevelopingMap_iff.2 hdev, hh⟩
  rw [← hh, map_mul, mul_smul, ← hh b, ← hh a]
  rfl

/-- **Two holonomies are conjugate**, by one element of `PSL(2, ℝ)`. -/
theorem IsHolonomy.exists_conj {h h' : FundamentalGroup S s₀ →* PSL(2, ℝ)} (H : A.IsHolonomy s₀ h)
    (H' : A.IsHolonomy s₀ h') : ∃ g : PSL(2, ℝ), ∀ γ, h' γ = g * h γ * g⁻¹ := by
  obtain ⟨dev, hdev, hh⟩ := H
  obtain ⟨dev', hdev', hh'⟩ := H'
  rw [isDevelopingMap_iff] at hdev hdev'
  obtain ⟨g, hg⟩ := hdev.exists_smul hdev'
  refine ⟨g, fun γ => ?_⟩
  obtain ⟨a, ha⟩ := hdev (UniversalCover.base s₀)
  have := (A.localMaps s₀).rigid _ _ ((A.localMaps s₀).mem_src (UniversalCover.base s₀)) (h' γ * g * a) (g * h γ * a) (by
      filter_upwards [ha] with z hz
      rw [mul_smul, mul_smul, mul_smul, mul_smul, ← hz, ← hg, ← hh, ← hh', hg])
  rw [← mul_right_cancel this, mul_inv_cancel_right]

end GeodesicBoundaryStructure

namespace HypHalf

theorem map_nhds {z : HypHalf} (h : 0 < z.1.re) : map toC (𝓝 z) = 𝓝 (toC z) := by
  refine isEmbedding_toC.map_nhds_of_mem _ ?_
  filter_upwards [(Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (show toC z ∈ _ from h),
    (Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds (show toC z ∈ _ from z.1.im_pos)] with w h1 h2
  exact ⟨⟨⟨w, h2⟩, le_of_lt h1⟩, rfl⟩

theorem re_ne_zero_of_eventually {p : ℂ} (hp : p.re = 0) (h : ∀ᶠ z in 𝓝 p, 0 ≤ z.re) : False := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 h
  have := @H (p - (ε / 2 : ℝ)) (by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
  rw [Complex.sub_re, hp, Complex.ofReal_re] at this
  linarith

end HypHalf

theorem det_mul_complex (c : ℂ) : (ContinuousLinearMap.restrictScalars ℝ
    (ContinuousLinearMap.toSpanSingleton ℂ c)).det = Complex.normSq c := by
  rw [← Algebra.norm_complex_apply, Algebra.norm_apply, ContinuousLinearMap.det]
  congr 1
  ext; simp [mul_comm]

theorem sl_smooth (g : SL(2, ℝ)) (z : ℍ) :
    let F : ℂ → ℂ := fun w => ((g 0 0 : ℝ) * w + (g 0 1 : ℝ)) / ((g 1 0 : ℝ) * w + (g 1 1 : ℝ))
    ContDiffAt ℝ ∞ F z ∧ 0 < (fderiv ℝ F z).det := by
  intro F
  have hd := sl_denom_ne g z
  have h1 : ContDiffAt ℂ ∞ F z := by
    refine ContDiffAt.div ?_ ?_ hd <;> fun_prop
  refine ⟨h1.restrict_scalars ℝ, ?_⟩
  have hc : (((g 0 0 : ℝ) : ℂ) * (g 1 1 : ℝ) - ((g 0 1 : ℝ) : ℂ) * (g 1 0 : ℝ)) = 1 := by
    exact_mod_cast sl_det_entries g
  have h2 : HasDerivAt F (1 / (((g 1 0 : ℝ) : ℂ) * z + (g 1 1 : ℝ)) ^ 2) z := by
    have a : HasDerivAt (fun w : ℂ => ((g 0 0 : ℝ) : ℂ) * w + (g 0 1 : ℝ)) (g 0 0 : ℝ) z := by
      simpa using ((hasDerivAt_id (z : ℂ)).const_mul ((g 0 0 : ℝ) : ℂ)).add_const ((g 0 1 : ℝ) : ℂ)
    have b : HasDerivAt (fun w : ℂ => ((g 1 0 : ℝ) : ℂ) * w + (g 1 1 : ℝ)) (g 1 0 : ℝ) z := by
      simpa using ((hasDerivAt_id (z : ℂ)).const_mul ((g 1 0 : ℝ) : ℂ)).add_const ((g 1 1 : ℝ) : ℂ)
    refine (a.div b hd).congr_deriv ?_
    congr 1
    linear_combination hc
  have h3 : fderiv ℝ F z = ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ
      (1 / (((g 1 0 : ℝ) : ℂ) * z + (g 1 1 : ℝ)) ^ 2)) := (h2.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h3, det_mul_complex, Complex.normSq_pos]
  exact one_div_ne_zero (pow_ne_zero _ hd)

namespace GeodesicBoundaryStructure

universe u
variable {S : Type u} [TopologicalSpace S] (A B : GeodesicBoundaryStructure S)

/-- **The boundary of `S`**: the points sent on the boundary geodesic of the half-plane by a chart (by every chart:
`mem_bdry_iff`). -/
def bdry : Set S := {x | ∃ e ∈ A.atlas, x ∈ e.source ∧ (e x).1.re = 0}

/-- **`μ_l` and `μ_r` are metrics on one smooth oriented surface**: every change of charts from `A` to `B` is, near each
point, the restriction of a smooth map of the plane with positive Jacobian. -/
def SameOrientation : Prop := ∀ e ∈ A.atlas, ∀ e' ∈ B.atlas, ∀ x, x ∈ e.source → x ∈ e'.source →
  ∃ F : ℂ → ℂ, ContDiffAt ℝ ∞ F ((e x).1 : ℂ) ∧ 0 < (fderiv ℝ F ((e x).1 : ℂ)).det ∧
    ∀ᶠ y in 𝓝 x, ((e' y).1 : ℂ) = F ((e y).1 : ℂ)

theorem sameOrientation_refl : A.SameOrientation A := by
  intro e he e' he' x hx hx'
  obtain ⟨g, hg⟩ := A.compat e he e' he' x hx hx'
  obtain ⟨g, rfl⟩ := pslMk_surjective g
  obtain ⟨h1, h2⟩ := sl_smooth g (e x).1
  refine ⟨_, h1, h2, ?_⟩
  filter_upwards [hg] with y hy
  rw [hy, pslMk_smul_uhp, coe_sl_smul]

variable {A B}

theorem SameOrientation.re_eq_zero_iff (h : A.SameOrientation B) {e e' : OpenPartialHomeomorph S HypHalf} (he : e ∈ A.atlas)
    (he' : e' ∈ B.atlas) {x : S} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    (e x).1.re = 0 ↔ (e' x).1.re = 0 := by
  obtain ⟨F, hF, hdet, hev⟩ := h e he e' he' x hx hx'
  set p : ℂ := HypHalf.toC (e x) with hp
  have hq : HypHalf.toC (e' x) = F p := hev.self_of_nhds
  set F' := (fderiv ℝ F p).toContinuousLinearEquivOfDetNeZero hdet.ne' with hF'
  have hs : HasStrictFDerivAt F (F' : ℂ →L[ℝ] ℂ) p := by
    have := hF.hasStrictFDerivAt (by simp)
    exact this
  set Φ := hs.toOpenPartialHomeomorph F with hΦ
  have hpΦ : p ∈ Φ.source := hs.mem_toOpenPartialHomeomorph_source
  have hΦF : ∀ z, Φ z = F z := fun z => rfl
  have hcont : Tendsto (fun y => HypHalf.toC (e y)) (𝓝 x) (𝓝 p) :=
    (HypHalf.isEmbedding_toC.continuous.tendsto _).comp (e.continuousAt hx)
  constructor
  · intro h0
    by_contra h1
    have h2 : 0 < (e' x).1.re := lt_of_le_of_ne (e' x).2 (Ne.symm h1)
    have h3 : ∀ᶠ y in 𝓝 x, 0 ≤ (Φ.symm (HypHalf.toC (e' y))).re := by
      filter_upwards [hev, hcont.eventually (Φ.open_source.mem_nhds hpΦ)] with y hy hy'
      rw [show HypHalf.toC (e' y) = Φ (HypHalf.toC (e y)) from hy, Φ.left_inv hy']
      exact (e y).2
    have h4 : ∀ᶠ w in 𝓝 (F p), 0 ≤ (Φ.symm w).re := by
      rw [← hq, ← HypHalf.map_nhds h2, ← e'.map_nhds_eq hx']
      exact h3
    refine HypHalf.re_ne_zero_of_eventually (p := p) h0 ?_
    filter_upwards [(Φ.continuousAt hpΦ).eventually h4, Φ.open_source.mem_nhds hpΦ] with z hz hz'
    rwa [Φ.left_inv hz'] at hz
  · intro h0
    by_contra h1
    have h2 : 0 < (e x).1.re := lt_of_le_of_ne (e x).2 (Ne.symm h1)
    have h3 : ∀ᶠ z in 𝓝 p, 0 ≤ (F z).re := by
      rw [hp, ← HypHalf.map_nhds h2, ← e.map_nhds_eq hx]
      change ∀ᶠ y in 𝓝 x, 0 ≤ (F (HypHalf.toC (e y))).re
      filter_upwards [hev] with y hy
      rw [show F (HypHalf.toC (e y)) = HypHalf.toC (e' y) from hy.symm]
      exact (e' y).2
    refine HypHalf.re_ne_zero_of_eventually (p := F p) (by rw [← hq]; exact h0) ?_
    rw [← hs.map_nhds_eq_of_equiv]
    exact h3

theorem mem_bdry_iff {e : OpenPartialHomeomorph S HypHalf} (he : e ∈ A.atlas) {x : S} (hx : x ∈ e.source) :
    x ∈ A.bdry ↔ (e x).1.re = 0 :=
  ⟨fun ⟨_, he', hx', h⟩ => (A.sameOrientation_refl.re_eq_zero_iff he' he hx' hx).1 h, fun h => ⟨e, he, hx, h⟩⟩

/-- **The two metrics have one boundary.** -/
theorem SameOrientation.bdry_eq (h : A.SameOrientation B) : A.bdry = B.bdry := by
  ext x
  rw [mem_bdry_iff (A.chart_mem x) (A.mem_chart x), mem_bdry_iff (B.chart_mem x) (B.mem_chart x),
    h.re_eq_zero_iff (A.chart_mem x) (B.chart_mem x) (A.mem_chart x) (B.mem_chart x)]

variable (A)

theorem isClosed_bdry : IsClosed A.bdry := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx' := A.mem_chart x
  have h1 : 0 < (A.chart x x).1.re :=
    lt_of_le_of_ne (A.chart x x).2 fun h => hx ((mem_bdry_iff (A.chart_mem x) hx').2 h.symm)
  have h2 : ContinuousAt (fun y => (A.chart x y).1.re) x :=
    (UpperHalfPlane.continuous_re.comp continuous_subtype_val).continuousAt.comp ((A.chart x).continuousAt hx')
  filter_upwards [h2.eventually (lt_mem_nhds h1), (A.chart x).open_source.mem_nhds hx'] with y h3 h4 h5
  exact h3.ne' ((mem_bdry_iff (A.chart_mem x) h4).1 h5)

/-- **`C` is a boundary component of `S`**: a connected component of the boundary. -/
def IsBoundaryComponent (C : Set S) : Prop := ∃ x ∈ A.bdry, C = connectedComponentIn A.bdry x

/-- the set of the boundary components -/
abbrev BoundaryComponent : Type u := {C : Set S // A.IsBoundaryComponent C}

variable {A}

theorem IsBoundaryComponent.subset {C : Set S} (h : A.IsBoundaryComponent C) : C ⊆ A.bdry := by
  obtain ⟨x, hx, rfl⟩ := h
  exact connectedComponentIn_subset _ _

theorem IsBoundaryComponent.isConnected {C : Set S} (h : A.IsBoundaryComponent C) : IsConnected C := by
  obtain ⟨x, hx, rfl⟩ := h
  exact isConnected_connectedComponentIn_iff.2 hx

theorem IsBoundaryComponent.isClosed {C : Set S} (h : A.IsBoundaryComponent C) : IsClosed C := by
  obtain ⟨x, hx, rfl⟩ := h
  rw [connectedComponentIn_eq_image hx]
  exact A.isClosed_bdry.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

theorem IsBoundaryComponent.subset_of_mem {C T : Set S} (h : A.IsBoundaryComponent C) (hT : IsPreconnected T) (hTb : T ⊆ A.bdry)
    {y : S} (hy : y ∈ C) (hyT : y ∈ T) : T ⊆ C := by
  obtain ⟨x, hx, rfl⟩ := h
  rw [connectedComponentIn_eq hy]
  exact hT.subset_connectedComponentIn hyT hTb

theorem IsBoundaryComponent.of_sameOrientation {C : Set S} (h : A.IsBoundaryComponent C) (hAB : A.SameOrientation B) :
    B.IsBoundaryComponent C := by
  obtain ⟨x, hx, rfl⟩ := h
  rw [hAB.bdry_eq] at hx ⊢
  exact ⟨x, hx, rfl⟩

end GeodesicBoundaryStructure

/-! ### The boundary geodesic of the half-plane -/

/-- The point `i eˢ`; `s` is the arc length on the geodesic `{Re z = 0}`. -/
def imAxisPt (s : ℝ) : ℍ := ⟨⟨0, Real.exp s⟩, Real.exp_pos s⟩

@[simp] theorem imAxisPt_re (s : ℝ) : (imAxisPt s).re = 0 := rfl
@[simp] theorem imAxisPt_im (s : ℝ) : (imAxisPt s).im = Real.exp s := rfl

theorem dist_imAxisPt (s t : ℝ) : dist (imAxisPt s) (imAxisPt t) = |s - t| := by
  rw [UpperHalfPlane.dist_of_re_eq (by simp)]; simp [Real.dist_eq]

theorem imAxisPt_injective : Function.Injective imAxisPt := fun s t h => by
  have := congrArg UpperHalfPlane.im h; simpa using this

theorem imAxisPt_log {z : ℍ} (h : z.re = 0) : imAxisPt (Real.log z.im) = z :=
  UpperHalfPlane.ext_re_im (by simp [h]) (by simp [Real.exp_log z.im_pos])

theorem continuous_imAxisPt : Continuous imAxisPt := by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  change Continuous fun s : ℝ => (⟨0, Real.exp s⟩ : ℂ)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

namespace GeodesicBoundaryStructure
universe u
variable {S : Type u} [TopologicalSpace S] {A : GeodesicBoundaryStructure S}

open Real in
/-- **A boundary component is a 1-manifold.** -/
theorem IsBoundaryComponent.hasLines {C : Set S} (hC : A.IsBoundaryComponent C) : CompactOneManifold.HasLines C := by
  refine CompactOneManifold.hasLines_of_charts fun ⟨x, hx⟩ => ?_
  have hxe := A.mem_chart x
  have he := A.chart_mem x
  set e := A.chart x with hedef
  have hre : (e x).1.re = 0 := (mem_bdry_iff he hxe).1 (hC.subset hx)
  set s₀ := log (e x).1.im with hs₀
  let ax : ℝ → HypHalf := fun s => ⟨imAxisPt s, le_rfl⟩
  have hax : Continuous ax := continuous_imAxisPt.subtype_mk _
  have hax0 : ax s₀ = e x := Subtype.ext (imAxisPt_log hre)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hax.continuousAt.preimage_mem_nhds
    (e.open_target.mem_nhds (by rw [hax0]; exact e.map_source hxe)) : ax ⁻¹' e.target ∈ 𝓝 s₀)
  have hbd : ∀ r ∈ Metric.ball s₀ δ, e.symm (ax r) ∈ A.bdry := fun r hr => by
    rw [mem_bdry_iff he (e.map_target (hball hr)), e.right_inv (hball hr)]; rfl
  have hcs : ContinuousOn (fun r => e.symm (ax r)) (Metric.ball s₀ δ) :=
    e.symm.continuousOn.comp hax.continuousOn hball
  have hmem : ∀ r ∈ Metric.ball s₀ δ, e.symm (ax r) ∈ C := by
    have h1 : IsPreconnected ((fun r => e.symm (ax r)) '' Metric.ball s₀ δ) :=
      ((convex_ball _ _).isPreconnected).image _ hcs
    have h2 := hC.subset_of_mem h1 (by rintro _ ⟨r, hr, rfl⟩; exact hbd r hr) hx
      ⟨s₀, Metric.mem_ball_self hδ, by simp only [hax0]; exact e.left_inv hxe⟩
    exact fun r hr => h2 ⟨r, hr, rfl⟩
  set L : S → ℝ := fun y => log (e y).1.im with hL
  have hLc : ContinuousOn L e.source := by
    refine ContinuousOn.log ?_ fun y _ => (e y).1.im_pos.ne'
    exact (UpperHalfPlane.continuous_im.comp continuous_subtype_val).comp_continuousOn e.continuousOn
  have hLax : ∀ r ∈ Metric.ball s₀ δ, L (e.symm (ax r)) = r := fun r hr => by
    simp only [hL]; rw [e.right_inv (hball hr)]; exact log_exp r
  have haxL : ∀ y ∈ e.source, y ∈ A.bdry → e.symm (ax (L y)) = y := fun y hy hyb => by
    have : ax (L y) = e y := Subtype.ext (imAxisPt_log ((mem_bdry_iff he hy).1 hyb))
    rw [this, e.left_inv hy]
  have hO : IsOpen (e.source ∩ L ⁻¹' Metric.ball s₀ δ) := hLc.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  refine ⟨Subtype.val ⁻¹' (e.source ∩ L ⁻¹' Metric.ball s₀ δ), hO.preimage continuous_subtype_val,
    ⟨hxe, Metric.mem_ball_self hδ⟩, ⟨?_⟩⟩
  refine Homeomorph.trans (Y := Metric.ball (0 : ℝ) 1) ?_ Homeomorph.unitBall.symm
  have hb : ∀ r ∈ Metric.ball (0 : ℝ) 1, s₀ + δ * r ∈ Metric.ball s₀ δ := fun r hr => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
    nlinarith
  exact
    { toFun := fun y => ⟨(L y.1.1 - s₀) / δ, by
        have := y.2.2
        rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at this
        rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hδ, div_lt_one hδ]⟩
      invFun := fun r => ⟨⟨e.symm (ax (s₀ + δ * r)), hmem _ (hb r r.2)⟩, e.map_target (hball (hb r r.2)), by
        rw [mem_preimage, hLax _ (hb r r.2)]; exact hb r r.2⟩
      left_inv := fun y => by
        refine Subtype.ext (Subtype.ext ?_)
        simp only
        rw [mul_div_cancel₀ _ hδ.ne', add_sub_cancel]
        exact haxL _ y.2.1 (hC.subset y.1.2)
      right_inv := fun r => by
        refine Subtype.ext ?_
        simp only
        rw [hLax _ (hb r r.2), add_sub_cancel_left, mul_div_cancel_left₀ _ hδ.ne']
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.div_const (Continuous.sub ?_ continuous_const) _
        exact hLc.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2.1
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact hcs.comp_continuous (by fun_prop) fun r => hb r r.2 }

/-- **A boundary component of a compact surface is a circle.** -/
theorem IsBoundaryComponent.nonempty_homeomorph [CompactSpace S] [T2Space S] {C : Set S} (hC : A.IsBoundaryComponent C) :
    Nonempty (C ≃ₜ Circle) := by
  haveI : CompactSpace C := isCompact_iff_compactSpace.1 hC.isClosed.isCompact
  haveI : ConnectedSpace C := isConnected_iff_connectedSpace.1 hC.isConnected
  exact CompactOneManifold.nonempty_homeomorph_circle hC.hasLines

end GeodesicBoundaryStructure

/-! ## 4. Curves along the boundary -/

/-- An element of `PSL(2, ℝ)` that sends two points of the geodesic `{Re z = 0}` on it preserves it; on it, by the arc
length, it is `s ↦ ± s + k`, and with the sign `+` it has `tr² = 4 cosh²(k / 2)`. -/
theorem psl_axis (g : PSL(2, ℝ)) {a b : ℝ} (hab : a ≠ b) (ha : (g • imAxisPt a).re = 0) (hb : (g • imAxisPt b).re = 0) :
    ∃ k : ℝ, ((∀ s, g • imAxisPt s = imAxisPt (s + k)) ∧ PSL2.trSq g = 4 * Real.cosh (k / 2) ^ 2) ∨
      ∀ s, g • imAxisPt s = imAxisPt (-s + k) := by
  obtain ⟨g, rfl⟩ := pslMk_surjective g
  have hd := sl_det_entries g
  have key : ∀ s, (pslMk g • imAxisPt s).re = 0 → g 0 1 * g 1 1 + g 0 0 * g 1 0 * Real.exp s ^ 2 = 0 := by
    intro s h
    have h1 := sl_denom_ne g (imAxisPt s)
    have h2 := congrArg Complex.re (coe_sl_smul g (imAxisPt s))
    rw [← pslMk_smul_uhp] at h2
    change (pslMk g • imAxisPt s).re = _ at h2
    rw [h, Complex.div_re] at h2
    have h3 := Complex.normSq_pos.2 h1
    rw [← add_div, eq_comm, div_eq_zero_iff] at h2
    have h4 := h2.resolve_right h3.ne'
    simp [imAxisPt] at h4
    linear_combination h4
  have h1 := key a ha
  have h2 := key b hb
  have h3 : Real.exp a ^ 2 ≠ Real.exp b ^ 2 := fun h => hab (Real.exp_injective
    ((sq_eq_sq₀ (Real.exp_pos a).le (Real.exp_pos b).le).1 h))
  have h4 : g 0 0 * g 1 0 = 0 := by
    have : g 0 0 * g 1 0 * (Real.exp a ^ 2 - Real.exp b ^ 2) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h3)
  have h5 : g 0 1 * g 1 1 = 0 := by rw [h4] at h1; linarith
  rcases mul_eq_zero.1 h4 with h0 | h0
  · have h6 : g 1 0 ≠ 0 := fun h => by rw [h0, h] at hd; simp at hd
    have h6' : g 0 1 ≠ 0 := fun h => by rw [h0, h] at hd; simp at hd
    have h7 : g 1 1 = 0 := (mul_eq_zero.1 h5).resolve_left h6'
    refine ⟨Real.log (g 0 1 ^ 2), Or.inr fun s => ?_⟩
    ext1
    rw [pslMk_smul_uhp, coe_sl_smul, h0, h7]
    have h8 : (g 1 0 : ℝ) = -(g 0 1)⁻¹ := by
      field_simp; rw [h0] at hd; linear_combination -hd
    rw [h8]
    have h9 : Real.exp (-s + Real.log (g 0 1 ^ 2)) = (Real.exp s)⁻¹ * g 0 1 ^ 2 := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    have h10 := Real.exp_pos s
    apply Complex.ext
    · simp [imAxisPt, Complex.div_re]
    · simp only [imAxisPt, h9]
      simp [Complex.div_im, Complex.normSq_apply]
      field_simp
  · have h6 : g 0 0 ≠ 0 := fun h => by rw [h0, h] at hd; simp at hd
    have h6' : g 1 1 ≠ 0 := fun h => by rw [h0, h] at hd; simp at hd
    have h7 : g 0 1 = 0 := (mul_eq_zero.1 h5).resolve_right h6'
    have h8 : (g 1 1 : ℝ) = (g 0 0)⁻¹ := by
      field_simp; rw [h0] at hd; linear_combination hd
    refine ⟨Real.log (g 0 0 ^ 2), Or.inl ⟨fun s => ?_, ?_⟩⟩
    · ext1
      rw [pslMk_smul_uhp, coe_sl_smul, h0, h7, h8]
      have h9 : Real.exp (s + Real.log (g 0 0 ^ 2)) = Real.exp s * g 0 0 ^ 2 := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
      apply Complex.ext
      · simp [imAxisPt]
      · simp only [imAxisPt, h9]
        simp
        field_simp
    · rw [PSL2.trSq_mk, Matrix.trace_fin_two, h8]
      have h9 : Real.log (g 0 0 ^ 2) / 2 = Real.log |g 0 0| := by
        rw [Real.log_pow, Real.log_abs]; push_cast; ring
      rw [h9, Real.cosh_eq, Real.exp_neg, Real.exp_log (abs_pos.2 h6)]
      have h10 : |g 0 0| * |g 0 0| = g 0 0 * g 0 0 := abs_mul_abs_self _
      have h11 : |g 0 0| ≠ 0 := abs_ne_zero.2 h6
      field_simp
      rw [sq_abs]; ring

/-- Injective near each point. -/
def LocInj {X : Type*} (f : ℝ → X) : Prop := ∀ t, ∃ ε > 0, InjOn f (Metric.ball t ε)

/-- A continuous map `ℝ → ℝ` that is injective near each point is injective. -/
theorem LocInj.injective {f : ℝ → ℝ} (h : LocInj f) (hf : Continuous f) : Function.Injective f := by
  have key : ∀ a b, a < b → f a = f b → False := by
    intro a b hab hfab
    obtain ⟨c, hc, hext⟩ := exists_isLocalExtr_Ioo hab hf.continuousOn hfab
    obtain ⟨ε, hε, hinj⟩ := h c
    have hsub : Icc (c - ε / 2) (c + ε / 2) ⊆ Metric.ball c ε := fun x hx => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hm := ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith : c - ε / 2 ≤ c + ε / 2) hf.continuousOn
      (hinj.mono hsub)
    have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ε / 2 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 2 by linarith)] with r hr using hr.2
    have hR : ∀ P : ℝ → Prop, (∀ᶠ y in 𝓝 c, P y) → ∃ r > 0, r < ε / 2 ∧ P (c - r) ∧ P (c + r) := by
      intro P hP
      obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 hP
      refine ⟨min (δ / 2) (ε / 4), by positivity, by linarith [min_le_right (δ / 2) (ε / 4)], H ?_, H ?_⟩ <;>
      · rw [Real.dist_eq]
        have := min_le_left (δ / 2) (ε / 4)
        have h0 : 0 < min (δ / 2) (ε / 4) := by positivity
        simp only [sub_sub_cancel_left, add_sub_cancel_left, abs_neg, abs_of_pos h0]
        linarith
    have m0 : c ∈ Icc (c - ε / 2) (c + ε / 2) := ⟨by linarith, by linarith⟩
    rcases hext with hext | hext <;> obtain ⟨r, hr, hr', h1, h2⟩ := hR _ hext <;>
      have m1 : c - r ∈ Icc (c - ε / 2) (c + ε / 2) := ⟨by linarith, by linarith⟩ <;>
      have m2 : c + r ∈ Icc (c - ε / 2) (c + ε / 2) := ⟨by linarith, by linarith⟩ <;>
      rcases hm with hm | hm <;>
      have h3 := hm m1 m0 (by linarith) <;> have h4 := hm m0 m2 (by linarith) <;> beta_reduce at h1 h2 h3 h4 <;> linarith
  intro a b hfab
  rcases lt_trichotomy a b with h | h | h
  · exact (key a b h hfab).elim
  · exact h
  · exact (key b a h hfab.symm).elim

/-- A curve of `ℍ` that is injective near each point, and near each point on a geodesic, is on one geodesic. -/
theorem exists_geodesic {v : ℝ → ℍ} (hv : Continuous v) (hi : LocInj v)
    (h : ∀ t, ∃ g : PSL(2, ℝ), ∀ᶠ s in 𝓝 t, (g • v s).re = 0) :
    ∃ (g : PSL(2, ℝ)) (f : ℝ → ℝ), Continuous f ∧ Function.Injective f ∧ ∀ t, v t = g • imAxisPt (f t) := by
  obtain ⟨g₀, hg₀⟩ := h 0
  have hopen : IsOpen {t | ∀ᶠ s in 𝓝 t, (g₀ • v s).re = 0} := isOpen_setOf_eventually_nhds
  have hclosed : IsClosed {t | ∀ᶠ s in 𝓝 t, (g₀ • v s).re = 0} := by
    refine isClosed_of_closure_subset fun t ht => ?_
    obtain ⟨g, hg⟩ := h t
    obtain ⟨t', h1, h2⟩ := mem_closure_iff_nhds.1 ht _ hg.eventually_nhds
    obtain ⟨ε, hε, hinj⟩ := hi t'
    have h3 : ∀ᶠ s in 𝓝 t', (g • v s).re = 0 ∧ (g₀ • v s).re = 0 ∧ s ∈ Metric.ball t' ε :=
      h1.and (h2.and (Metric.ball_mem_nhds t' hε))
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h3
    have H1 := @H t' (by simpa using hδ)
    have H2 := @H (t' + δ / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith)
    have hne : v t' ≠ v (t' + δ / 2) := fun he => by
      have := hinj H1.2.2 H2.2.2 he; linarith
    have e1 := imAxisPt_log H1.1
    have e2 := imAxisPt_log H2.1
    set a := Real.log (g • v t').im
    set b := Real.log (g • v (t' + δ / 2)).im
    have hab : a ≠ b := fun he => hne (smul_left_cancel g (by rw [← e1, ← e2, he]))
    have k1 : (g₀ * g⁻¹) • imAxisPt a = g₀ • v t' := by rw [e1, mul_smul, inv_smul_smul]
    have k2 : (g₀ * g⁻¹) • imAxisPt b = g₀ • v (t' + δ / 2) := by rw [e2, mul_smul, inv_smul_smul]
    obtain ⟨k, hk⟩ := psl_axis (g₀ * g⁻¹) hab (by rw [k1]; exact H1.2.1) (by rw [k2]; exact H2.2.1)
    have hk' : ∀ s, ((g₀ * g⁻¹) • imAxisPt s).re = 0 := fun s => by
      rcases hk with hk | hk
      · rw [hk.1]; rfl
      · rw [hk]; rfl
    refine Eventually.mono hg fun s hs => ?_
    have := hk' (Real.log (g • v s).im)
    rwa [imAxisPt_log hs, mul_smul, inv_smul_smul] at this
  have hall : ∀ t, (g₀ • v t).re = 0 := fun t => by
    have := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hg₀⟩
    exact (this.symm ▸ mem_univ t : t ∈ {t | ∀ᶠ s in 𝓝 t, (g₀ • v s).re = 0}).self_of_nhds
  have hf : Continuous fun t => Real.log (g₀ • v t).im :=
    (UpperHalfPlane.continuous_im.comp ((continuous_const_smul g₀).comp hv)).log fun t => (g₀ • v t).im_pos.ne'
  have he : ∀ t, v t = g₀⁻¹ • imAxisPt (Real.log (g₀ • v t).im) := fun t => by rw [imAxisPt_log (hall t), inv_smul_smul]
  refine ⟨g₀⁻¹, _, hf, LocInj.injective (fun t => ?_) hf, he⟩
  obtain ⟨ε, hε, hinj⟩ := hi t
  exact ⟨ε, hε, fun s hs s' hs' hss => hinj hs hs' (by rw [he s, he s']; exact congrArg _ (congrArg _ hss))⟩

/-- A simple loop, given as a `1`-periodic curve, takes a value twice only at an integer distance. -/
theorem exists_int_of_eq {X : Type*} {u : ℝ → X} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic u T) (hinj : InjOn u (Ico 0 T))
    {s s' : ℝ} (h : u s = u s') : ∃ n : ℤ, s' = s + n * T := by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hT s 0
  obtain ⟨m', hm', -⟩ := existsUnique_add_zsmul_mem_Ico hT s' 0
  rw [zero_add] at hm hm'
  have h1 : u (s + m • T) = u (s' + m' • T) := by rw [hper.zsmul m s, hper.zsmul m' s', h]
  have h2 := hinj hm hm' h1
  refine ⟨m - m', ?_⟩
  simp only [zsmul_eq_mul] at h2
  push_cast; linarith

theorem locInj_of_loop {X : Type*} {u : ℝ → X} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic u T) (hinj : InjOn u (Ico 0 T)) :
    LocInj u := by
  intro t
  refine ⟨T / 2, by linarith, fun s hs s' hs' h => ?_⟩
  obtain ⟨n, hn⟩ := exists_int_of_eq hT hper hinj h
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs hs'
  have h1 : (n : ℝ) < 1 := by by_contra h; push Not at h; nlinarith
  have h2 : (-1 : ℝ) < n := by by_contra h; push Not at h; nlinarith
  have h3 : n = 0 := by
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  rw [hn, h3]; simp

namespace GeodesicBoundaryStructure
universe u
variable {S : Type u} [TopologicalSpace S] (A : GeodesicBoundaryStructure S)

/-- **`c` is a parametrisation of `C` by arc length for the metric, and `C` is a closed curve of length `ℓ`**: `c` is
`ℓ`-periodic, injective on `[0, ℓ[`, of image `C`, and in the charts the distance in `ℍ` of two points `c s`, `c s'` near
each other is `|s − s'|`. -/
structure IsArcParam (C : Set S) (c : ℝ → S) (ℓ : ℝ) : Prop where
  continuous : Continuous c
  pos : 0 < ℓ
  periodic : Function.Periodic c ℓ
  injOn : InjOn c (Ico 0 ℓ)
  range_eq : range c = C
  arcLength : ∀ t, ∀ e ∈ A.atlas, c t ∈ e.source → ∃ ε > 0, ∀ s s', |s - t| < ε → |s' - t| < ε →
    dist (e (c s)).1 (e (c s')).1 = |s - s'|

/-- The closed curve `C` has length `ℓ`. -/
def HasLength (C : Set S) (ℓ : ℝ) : Prop := ∃ c, A.IsArcParam C c ℓ

/-- **The length of a boundary component** (l.3186). For a boundary component of a compact surface it is the only `ℓ` with
`GX.GeodesicBoundaryStructure.HasLength C ℓ`: `hasLength_iff`. -/
def length (C : Set S) : ℝ := sInf {ℓ | A.HasLength C ℓ}

variable {A} {s₀ : S}

theorem IsDevelopingMap.dist_eq {dev : UniversalCover S s₀ → ℍ} (h : A.IsDevelopingMap s₀ dev) {e : OpenPartialHomeomorph S HypHalf}
    (he : e ∈ A.atlas) {w : ℝ → UniversalCover S s₀} (hw : Continuous w) {t : ℝ} (ht : (w t).pt ∈ e.source) :
    ∃ g : PSL(2, ℝ), ∀ᶠ s in 𝓝 t, dev (w s) = g • (e (w s).pt).1 := by
  obtain ⟨g, hg⟩ := h e he (w t) ht
  exact ⟨g, hw.continuousAt.eventually hg⟩

/-- Along the boundary the developing map is on one geodesic. -/
theorem IsDevelopingMap.exists_boundary {dev : UniversalCover S s₀ → ℍ} (h : A.IsDevelopingMap s₀ dev)
    {w : ℝ → UniversalCover S s₀} (hw : Continuous w) (hb : ∀ t, (w t).pt ∈ A.bdry) (hi : LocInj fun t => (w t).pt) :
    ∃ (g : PSL(2, ℝ)) (f : ℝ → ℝ), Continuous f ∧ Function.Injective f ∧ ∀ t, dev (w t) = g • imAxisPt (f t) := by
  have hsrc : ∀ t, ∀ᶠ s in 𝓝 t, (w s).pt ∈ (A.chart (w t).pt).source := fun t =>
    (UniversalCover.continuous_proj.comp hw).continuousAt.eventually
      ((A.chart (w t).pt).open_source.mem_nhds (A.mem_chart _))
  refine exists_geodesic (h.continuous.comp hw) (fun t => ?_) fun t => ?_
  · obtain ⟨g, hg⟩ := h.dist_eq (A.chart_mem _) hw (A.mem_chart (w t).pt)
    obtain ⟨ε, hε, hinj⟩ := hi t
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (hg.and (hsrc t))
    refine ⟨min ε δ, lt_min hε hδ, fun s hs s' hs' hss => ?_⟩
    have h1 := @H s (lt_of_lt_of_le hs (min_le_right _ _))
    have h2 := @H s' (lt_of_lt_of_le hs' (min_le_right _ _))
    beta_reduce at hss
    rw [h1.1, h2.1] at hss
    exact hinj (Metric.ball_subset_ball (min_le_left _ _) hs) (Metric.ball_subset_ball (min_le_left _ _) hs')
      ((A.chart (w t).pt).injOn h1.2 h2.2 (Subtype.ext (smul_left_cancel g hss)))
  · obtain ⟨g, hg⟩ := h.dist_eq (A.chart_mem _) hw (A.mem_chart (w t).pt)
    refine ⟨g⁻¹, ?_⟩
    filter_upwards [hg, hsrc t] with s h1 h2
    rw [h1, inv_smul_smul]
    exact (mem_bdry_iff (A.chart_mem _) h2).1 (hb s)

end GeodesicBoundaryStructure

namespace GeodesicBoundaryStructure
universe u
variable {S : Type u} [TopologicalSpace S]

/-- The loop `t ↦ u t`, `0 ≤ t ≤ 1`, of a `1`-periodic curve. -/
def periodLoop {u : ℝ → S} (hu : Continuous u) (hper : Function.Periodic u 1) : Path (u 0) (u 0) where
  toFun t := u t
  continuous_toFun := hu.comp continuous_subtype_val
  source' := by simp
  target' := by simpa using hper 0

/-- **`γ ∈ π₁(S, s₀)` is a loop representing the boundary component `C`** (l.3254–3255): `γ` is the class of a path `p` from
`s₀` to `C`, then `C` once around, in one of the two directions, then `p` back. `C` once around is a `1`-periodic curve,
injective on `[0, 1[`, of image `C`. -/
def IsBoundaryLoop (s₀ : S) (C : Set S) (γ : FundamentalGroup S s₀) : Prop :=
  ∃ (u : ℝ → S) (hu : Continuous u) (hper : Function.Periodic u 1) (p : Path s₀ (u 0)), InjOn u (Ico 0 1) ∧ range u = C ∧
    FundamentalGroup.toPath γ = Path.Homotopic.Quotient.mk ((p.trans (periodLoop hu hper)).trans p.symm)

variable {A : GeodesicBoundaryStructure S} {s₀ : S}

/-- The lift of a periodic curve to the universal cover, moved by a deck transformation after one period. -/
theorem exists_lift [LocPathConnectedSpace S] (hS : SemilocallySimplyConnected S) {u : ℝ → S} (hu : Continuous u)
    (hper : Function.Periodic u 1) (p : Path s₀ (u 0)) {γ : FundamentalGroup S s₀}
    (hγ : FundamentalGroup.toPath γ = Path.Homotopic.Quotient.mk ((p.trans (periodLoop hu hper)).trans p.symm)) :
    ∃ w : ℝ → UniversalCover S s₀, Continuous w ∧ (∀ t, (w t).pt = u t) ∧
      ∀ t, w (t + 1) = (UniversalCover.deckHom γ⁻¹).1 (w t) := by
  have hcov := UniversalCover.isCoveringMap_proj (y₀ := s₀) hS
  obtain ⟨w, ⟨hw0, hw⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (⟨u, hu⟩ : C(ℝ, S)) 0
    ⟨u 0, Path.Homotopic.Quotient.mk p⟩ rfl
  have hw' : ∀ t, (w t).pt = u t := fun t => congrFun hw t
  refine ⟨w, w.continuous, hw', fun t => ?_⟩
  -- the end of the lift of one period
  have h1 : w 1 = ⟨u 0, (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk (periodLoop hu hper))⟩ := by
    have h2 : (fun t : I => w t) = UniversalCover.liftFrom (Path.Homotopic.Quotient.mk p) (periodLoop hu hper) := by
      refine hcov.eq_of_comp_eq (w.continuous.comp continuous_subtype_val) (Path.continuous _) ?_ 0 ?_
      · funext t; exact hw' t
      · simpa using hw0
    have h3 := congrFun h2 1
    simpa using h3
  have h4 : (fun t => w (t + 1)) = fun t => (UniversalCover.deckHom γ⁻¹).1 (w t) := by
    refine hcov.eq_of_comp_eq (w.continuous.comp (continuous_add_const 1))
      ((UniversalCover.deckHom γ⁻¹).1.continuous.comp w.continuous) ?_ 0 ?_
    · funext t
      change (w (t + 1)).pt = (w t).pt
      rw [hw', hw', hper t]
    · rw [zero_add, h1, hw0, UniversalCover.deckHom_apply, inv_inv, hγ]
      change _ = (⟨u 0, _⟩ : UniversalCover S s₀)
      congr 1
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
  exact congrFun h4 t

/-- A strictly increasing continuous `F` with `F (t + 1) = F t + L`, `L > 0`: its inverse. -/
theorem exists_inverse {F : ℝ → ℝ} (hF : StrictMono F) (hc : Continuous F) {L : ℝ} (hL : 0 < L)
    (h : ∀ t, F (t + 1) = F t + L) : ∃ G : ℝ ≃ₜ ℝ, (∀ t, F (G t) = t) ∧ (∀ t, G (F t) = t) ∧
      (∀ t, G (t + L) = G t + 1) ∧ ∀ (n : ℤ) t, F (t + n) = F t + n * L := by
  have hn : ∀ (n : ℤ) t, F (t + n) = F t + n * L := by
    intro n t
    have hP : Function.Periodic (fun t => F t - L * t) 1 := fun t => by simp only [h]; ring
    have := hP.int_mul n t
    simp only [mul_one] at this
    linear_combination this
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨n, hn1⟩ := exists_int_gt ((y - F 0) / L)
    obtain ⟨m, hm1⟩ := exists_int_lt ((y - F 0) / L)
    rw [div_lt_iff₀ hL] at hn1
    rw [lt_div_iff₀ hL] at hm1
    have a := hn n 0
    have b := hn m 0
    exact mem_range_of_exists_le_of_exists_ge hc ⟨_, by rw [b]; linarith⟩ ⟨_, by rw [a]; linarith⟩
  set O := hF.orderIsoOfSurjective F hs
  have h1 : ∀ t, F (O.symm t) = t := fun t => O.apply_symm_apply t
  have h2 : ∀ t, O.symm (F t) = t := fun t => O.symm_apply_apply t
  refine ⟨O.symm.toHomeomorph, h1, h2, fun t => hF.injective ?_, hn⟩
  change F (O.symm (t + L)) = F (O.symm t + 1)
  rw [h1, h, h1]

/-- **A simple loop along the boundary has a length, and the holonomy of its class is the translation by this length**:
`tr² = 4 cosh²(ℓ / 2)`. -/
theorem IsHolonomy.exists_length {h : FundamentalGroup S s₀ →* PSL(2, ℝ)} (H : A.IsHolonomy s₀ h) {C : Set S} (hC : C ⊆ A.bdry)
    {γ : FundamentalGroup S s₀} (hγ : IsBoundaryLoop s₀ C γ) :
    ∃ ℓ, A.HasLength C ℓ ∧ PSL2.trSq (h γ) = 4 * Real.cosh (ℓ / 2) ^ 2 := by
  haveI := A.locPathConnectedSpace
  obtain ⟨dev, hdev, hh⟩ := H
  obtain ⟨u, hu, hper, p, hinj, hr, hγ⟩ := hγ
  obtain ⟨w, hw, hwu, hw1⟩ := exists_lift A.semilocallySimplyConnected hu hper p hγ
  have hwu' : (fun t => (w t).pt) = u := funext hwu
  obtain ⟨g, f, hf, hfi, hgf⟩ := hdev.exists_boundary hw (fun t => by rw [hwu]; exact hC (hr ▸ mem_range_self t))
    (by rw [hwu']; exact locInj_of_loop one_pos hper hinj)
  -- one period
  set k : PSL(2, ℝ) := g⁻¹ * (h γ)⁻¹ * g with hk
  have hkf : ∀ t, k • imAxisPt (f t) = imAxisPt (f (t + 1)) := fun t => by
    rw [hk, mul_smul, mul_smul, ← hgf, inv_smul_eq_iff, ← hgf, hw1, hh, map_inv]
  obtain ⟨K, hK⟩ := psl_axis k (a := f 0) (b := f (1 / 2)) (fun h => by have := hfi h; norm_num at this)
    (by rw [hkf]; rfl) (by rw [hkf]; rfl)
  have hmono := hf.strictMono_of_inj hfi
  have hK' : (∀ t, f (t + 1) = f t + K) ∧ PSL2.trSq k = 4 * Real.cosh (K / 2) ^ 2 := by
    rcases hK with hK | hK
    · exact ⟨fun t => imAxisPt_injective (by rw [← hkf, hK.1]), hK.2⟩
    · exfalso
      have a : ∀ t, f (t + 1) = -f t + K := fun t => imAxisPt_injective (by rw [← hkf, hK])
      have a0 := a 0
      have a1 := a 1
      rw [zero_add] at a0
      have : f 0 = f (1 + 1) := by rw [a1, a0]; ring
      have := hfi this; norm_num at this
  have htr : PSL2.trSq (h γ) = 4 * Real.cosh (K / 2) ^ 2 := by
    rw [← hK'.2, hk, show g⁻¹ * (h γ)⁻¹ * g = g⁻¹ * (h γ)⁻¹ * (g⁻¹)⁻¹ by rw [inv_inv], PSL2.trSq_conj, GTilde.trSq_inv]
  -- the orientation
  obtain ⟨κ, hκ, hF⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ StrictMono fun t => κ * f t := by
    rcases hmono with hm | hm
    · exact ⟨1, Or.inl rfl, by simpa using hm⟩
    · exact ⟨-1, Or.inr rfl, by simpa using hm.neg⟩
  have habs : |κ| = 1 := by rcases hκ with rfl | rfl <;> simp
  have hstep : ∀ t, κ * f (t + 1) = κ * f t + κ * K := fun t => by rw [hK'.1]; ring
  have hL : 0 < κ * K := by
    have h1 := hF (show (0 : ℝ) < 0 + 1 by norm_num)
    simp only [hstep] at h1; linarith
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := exists_inverse hF (by fun_prop) hL hstep
  refine ⟨κ * K, ⟨u ∘ G, ?_⟩, ?_⟩
  · refine ⟨hu.comp G.continuous, hL, fun t => ?_, fun s hs s' hs' hss => ?_, ?_, fun t e he ht => ?_⟩
    · simp only [Function.comp_apply]; rw [hG3, hper]
    · obtain ⟨n, hn⟩ := exists_int_of_eq one_pos hper hinj hss
      rw [mul_one] at hn
      have h1 := hG4 n (G s)
      rw [← hn, hG1, hG1] at h1
      have h2 : (n : ℝ) < 1 := by by_contra h; push Not at h; nlinarith [hs.1, hs.2, hs'.1, hs'.2]
      have h3 : (-1 : ℝ) < n := by by_contra h; push Not at h; nlinarith [hs.1, hs.2, hs'.1, hs'.2]
      have h4 : n = 0 := by
        have h1' : n < 1 := by exact_mod_cast h2
        have h2' : -1 < n := by exact_mod_cast h3
        omega
      rw [h1, h4]; simp
    · rw [range_comp, G.surjective.range_eq, image_univ, hr]
    · have ht' : (w (G t)).pt ∈ e.source := by rw [hwu]; exact ht
      obtain ⟨g', hg'⟩ := hdev.dist_eq he hw ht'
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (G.continuous.continuousAt.eventually hg')
      refine ⟨ε, hε, fun s s' hs hs' => ?_⟩
      have a := @hball s hs
      have b := @hball s' hs'
      rw [hwu, hgf] at a b
      change dist (e (u (G s))).1 (e (u (G s'))).1 = _
      rw [← dist_psl_smul g', ← a, ← b, dist_psl_smul, dist_imAxisPt]
      have c1 := hG1 s
      have c2 := hG1 s'
      beta_reduce at c1 c2
      calc |f (G s) - f (G s')| = |κ| * |f (G s) - f (G s')| := by rw [habs, one_mul]
        _ = |κ * f (G s) - κ * f (G s')| := by rw [← abs_mul, mul_sub]
        _ = _ := by rw [c1, c2]
  · rw [htr]
    rcases hκ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, neg_div, Real.cosh_neg]

/-! ### The length is unique -/

/-- In a chart, a parametrisation of a part of the boundary by arc length is `s ↦ ± s + k`. -/
theorem IsArcParam.exists_local {C : Set S} {c : ℝ → S} {ℓ : ℝ} (hc : A.IsArcParam C c ℓ) (hC : C ⊆ A.bdry) {t : ℝ}
    {e : OpenPartialHomeomorph S HypHalf} (he : e ∈ A.atlas) (ht : c t ∈ e.source) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∃ k, ∀ᶠ s in 𝓝 0, c (t + s) ∈ e.source ∧ (e (c (t + s))).1 = imAxisPt (κ * s + k) := by
  obtain ⟨ε, hε, H⟩ := hc.arcLength t e he ht
  obtain ⟨δ, hδ, Hs⟩ := Metric.eventually_nhds_iff.1 (hc.continuous.continuousAt.eventually (e.open_source.mem_nhds ht))
  set η := min ε δ with hη
  have hη0 : 0 < η := lt_min hε hδ
  set φ : ℝ → ℝ := fun s => Real.log (e (c (t + s))).1.im with hφ
  have hax : ∀ s, |s| < η → c (t + s) ∈ e.source ∧ (e (c (t + s))).1 = imAxisPt (φ s) := fun s hs => by
    have h1 : c (t + s) ∈ e.source := @Hs (t + s) (by
      rw [Real.dist_eq, add_sub_cancel_left]; exact hs.trans_le (min_le_right _ _))
    exact ⟨h1, (imAxisPt_log ((mem_bdry_iff he h1).1 (hC (hc.range_eq ▸ mem_range_self _)))).symm⟩
  have hd : ∀ s s', |s| < η → |s'| < η → |φ s - φ s'| = |s - s'| := fun s s' hs hs' => by
    have := H (t + s) (t + s') (by rw [add_sub_cancel_left]; exact hs.trans_le (min_le_left _ _))
      (by rw [add_sub_cancel_left]; exact hs'.trans_le (min_le_left _ _))
    rw [(hax s hs).2, (hax s' hs').2, dist_imAxisPt] at this
    rw [this]; congr 1; ring
  have h0 : |(0 : ℝ)| < η := by simpa using hη0
  set r := η / 2
  have hr0 : 0 < r := by positivity
  have hr : |r| < η := by rw [abs_of_pos hr0]; exact half_lt_self hη0
  obtain ⟨κ, hκ, h1⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ φ r - φ 0 = κ * r := by
    have := hd r 0 hr h0
    rw [sub_zero] at this
    rcases abs_eq_abs.1 this with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  refine ⟨κ, hκ, φ 0, Metric.eventually_nhds_iff.2 ⟨η, hη0, fun s hs => ?_⟩⟩
  rw [Real.dist_eq, sub_zero] at hs
  refine ⟨(hax s hs).1, ?_⟩
  rw [(hax s hs).2]
  congr 1
  have a := hd s 0 hs h0
  have b := hd s r hs hr
  rw [sub_zero] at a
  rw [show φ s - φ r = (φ s - φ 0) - κ * r by linarith] at b
  have a' := congrArg (· ^ 2) a
  have b' := congrArg (· ^ 2) b
  simp only [sq_abs] at a' b'
  have hκ2 : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have : r * (κ * (φ s - φ 0) - s) = 0 := by linear_combination (a' - b' + r ^ 2 * hκ2) / 2
  have := (mul_eq_zero.1 this).resolve_left hr0.ne'
  linear_combination κ * this - (φ s - φ 0) * hκ2

theorem IsArcParam.eq_comp [T2Space S] {C : Set S} {c c' : ℝ → S} {ℓ ℓ' : ℝ} (hc : A.IsArcParam C c ℓ) (hc' : A.IsArcParam C c' ℓ')
    (hC : C ⊆ A.bdry) : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∃ a, ∀ t, c' t = c (a + κ * t) := by
  -- the local statement
  have loc : ∀ t a, c' t = c a → ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∀ᶠ s in 𝓝 0, c' (t + s) = c (a + κ * s) := by
    intro t a hta
    have he := A.chart_mem (c a)
    have ha := A.mem_chart (c a)
    set e := A.chart (c a)
    obtain ⟨κ, hκ, k, hk⟩ := hc.exists_local hC he ha
    obtain ⟨κ', hκ', k', hk'⟩ := hc'.exists_local hC he (t := t) (by rw [hta]; exact ha)
    have hkk : k = k' := by
      have h1 := hk.self_of_nhds.2
      have h2 := hk'.self_of_nhds.2
      rw [add_zero, mul_zero, zero_add] at h1 h2
      rw [hta, h1] at h2
      exact imAxisPt_injective h2
    have hκ2 : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
    refine ⟨κ * κ', by rcases hκ with rfl | rfl <;> rcases hκ' with rfl | rfl <;> norm_num, ?_⟩
    have hlim : Tendsto (fun s : ℝ => κ * κ' * s) (𝓝 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => κ * κ' * s := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hk', hlim.eventually hk] with s h1 h2
    refine e.injOn h1.1 h2.1 (Subtype.ext ?_)
    rw [h1.2, h2.2, hkk]
    congr 1
    linear_combination (-(κ' * s)) * hκ2
  obtain ⟨a, ha⟩ : c' 0 ∈ range c := by rw [hc.range_eq, ← hc'.range_eq]; exact mem_range_self _
  obtain ⟨κ, hκ, h0⟩ := loc 0 a ha.symm
  refine ⟨κ, hκ, a, ?_⟩
  have shift : ∀ t : ℝ, ∀ P : ℝ → Prop, (∀ᶠ s in 𝓝 0, P (t + s)) ↔ ∀ᶠ s in 𝓝 t, P s := fun t P => by
    rw [← map_add_left_nhds_zero t, eventually_map]
  have hopen : IsOpen {t | ∀ᶠ s in 𝓝 t, c' s = c (a + κ * s)} := isOpen_setOf_eventually_nhds
  have hclosed : IsClosed {t | ∀ᶠ s in 𝓝 t, c' s = c (a + κ * s)} := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have hE : IsClosed {s | c' s = c (a + κ * s)} := isClosed_eq hc'.continuous (hc.continuous.comp (by fun_prop))
    have ht1 : c' t = c (a + κ * t) := closure_minimal (fun s hs => hs.self_of_nhds) hE ht
    obtain ⟨τ, hτ, h1⟩ := loc t (a + κ * t) ht1
    -- `c` is injective near `a + κ t`
    obtain ⟨ε, hε, hinj⟩ := locInj_of_loop hc.pos hc.periodic hc.injOn (a + κ * t)
    have hκτ : τ = κ := by
      have h1 : ∀ᶠ s in 𝓝 t, c' s = c (a + κ * t + τ * (s - t)) := by
        refine (shift t fun s => c' s = c (a + κ * t + τ * (s - t))).1 ?_
        filter_upwards [h1] with s hs
        rw [hs]; congr 1; ring
      obtain ⟨t', ⟨h2, h3⟩, h4⟩ := mem_closure_iff_nhds.1 ht _ (h1.eventually_nhds.and (Metric.ball_mem_nhds t hε))
      obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 ((h2.and h4).and (Metric.isOpen_ball.mem_nhds h3))
      have key : ∀ s, dist s t' < δ → a + κ * t + τ * (s - t) = a + κ * s := fun s hs => by
        obtain ⟨⟨k1, k2⟩, k3⟩ := H hs
        rw [Real.dist_eq] at k3
        have hab : ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) → |ρ * (s - t)| < ε := fun ρ hρ => by
          rcases hρ with rfl | rfl
          · rwa [one_mul]
          · rwa [neg_one_mul, abs_neg]
        refine hinj ?_ ?_ (k1.symm.trans k2)
        · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hab τ hτ
        · rw [Metric.mem_ball, Real.dist_eq, show a + κ * s - (a + κ * t) = κ * (s - t) by ring]; exact hab κ hκ
      have k1 := key t' (by simpa using hδ)
      have k2 := key (t' + δ / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith)
      have : (τ - κ) * (δ / 2) = 0 := by linear_combination k2 - k1
      rcases mul_eq_zero.1 this with h | h <;> linarith
    rw [hκτ] at h1
    refine (shift t fun s => c' s = c (a + κ * s)).1 ?_
    filter_upwards [h1] with s hs
    rw [hs]; congr 1; ring
  have h0' : ∀ᶠ s in 𝓝 (0 : ℝ), c' s = c (a + κ * s) := by simpa using h0
  have := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0'⟩
  exact fun t => (this.symm ▸ mem_univ t : t ∈ {t | ∀ᶠ s in 𝓝 t, c' s = c (a + κ * s)}).self_of_nhds

theorem HasLength.unique [T2Space S] {C : Set S} (hC : C ⊆ A.bdry) {ℓ ℓ' : ℝ} (h : A.HasLength C ℓ) (h' : A.HasLength C ℓ') :
    ℓ = ℓ' := by
  have key : ∀ {c c' : ℝ → S} {ℓ ℓ' : ℝ}, A.IsArcParam C c ℓ → A.IsArcParam C c' ℓ' → ℓ ≤ ℓ' := by
    intro c c' ℓ ℓ' hc hc'
    obtain ⟨κ, hκ, a, H⟩ := hc.eq_comp hc' hC
    have h1 := hc'.periodic 0
    rw [H, H] at h1
    obtain ⟨n, hn⟩ := exists_int_of_eq hc.pos hc.periodic hc.injOn h1
    have h2 : κ * ℓ' = -(n * ℓ) := by linear_combination -hn
    have hp := hc.pos
    have hp' := hc'.pos
    have h3 : ℓ' = |(n : ℝ)| * ℓ := by
      have h3 := congrArg abs h2
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos hp, abs_of_pos hp'] at h3
      rcases hκ with rfl | rfl <;> simpa using h3
    have hn0 : n ≠ 0 := by rintro rfl; simp at h3; linarith
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    nlinarith
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact le_antisymm (key hc hc') (key hc' hc)

theorem HasLength.length_eq [T2Space S] {C : Set S} (hC : C ⊆ A.bdry) {ℓ : ℝ} (h : A.HasLength C ℓ) : A.length C = ℓ := by
  have : {ℓ' | A.HasLength C ℓ'} = {ℓ} := by
    ext ℓ'
    exact ⟨fun h' => HasLength.unique hC h' h, fun h' => by rw [mem_singleton_iff.1 h']; exact h⟩
  rw [length, this, csInf_singleton]

/-- `C` once around, as a `1`-periodic curve. -/
theorem IsBoundaryComponent.exists_loop [CompactSpace S] [T2Space S] {C : Set S} (hC : A.IsBoundaryComponent C) :
    ∃ u : ℝ → S, Continuous u ∧ Function.Periodic u 1 ∧ InjOn u (Ico 0 1) ∧ range u = C := by
  obtain ⟨Θ⟩ := hC.nonempty_homeomorph
  let Ψ := Θ.trans (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm
  refine ⟨fun t => (Ψ.symm (t : AddCircle (1 : ℝ)) : S), ?_, fun t => ?_, fun s hs s' hs' h => ?_, ?_⟩
  · exact continuous_subtype_val.comp (Ψ.symm.continuous.comp (AddCircle.continuous_mk' 1))
  · simp only [AddCircle.coe_add_period]
  · have h1 := Ψ.symm.injective (Subtype.ext h)
    haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using hs) (by simpa using hs')).1 h1
  · have h1 : range (fun t : ℝ => Ψ.symm (t : AddCircle (1 : ℝ))) = univ := by
      have : Function.Surjective fun t : ℝ => Ψ.symm (t : AddCircle (1 : ℝ)) :=
        Ψ.symm.surjective.comp QuotientAddGroup.mk_surjective
      exact this.range_eq
    calc range (fun t : ℝ => (Ψ.symm (t : AddCircle (1 : ℝ)) : S))
        = Subtype.val '' range (fun t : ℝ => Ψ.symm (t : AddCircle (1 : ℝ))) := by rw [← range_comp]; rfl
      _ = C := by rw [h1, image_univ, Subtype.range_coe]

/-- Every boundary component is represented by a loop. -/
theorem IsBoundaryComponent.exists_isBoundaryLoop [CompactSpace S] [T2Space S] [PathConnectedSpace S] {C : Set S}
    (hC : A.IsBoundaryComponent C) (s₀ : S) : ∃ γ, IsBoundaryLoop s₀ C γ := by
  obtain ⟨u, hu, hper, hinj, hr⟩ := hC.exists_loop
  let p : Path s₀ (u 0) := PathConnectedSpace.somePath s₀ (u 0)
  exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans (periodLoop hu hper)).trans p.symm)), u, hu, hper, p,
    hinj, hr, rfl⟩

/-- **The holonomy of a boundary loop is hyperbolic, its translation length is the length of the boundary component**:
`tr² = 4 cosh²(length / 2)`, `length > 0`. -/
theorem IsHolonomy.trSq_eq [T2Space S] {h : FundamentalGroup S s₀ →* PSL(2, ℝ)} (H : A.IsHolonomy s₀ h)
    {C : Set S} (hC : A.IsBoundaryComponent C) {γ : FundamentalGroup S s₀} (hγ : IsBoundaryLoop s₀ C γ) :
    0 < A.length C ∧ PSL2.trSq (h γ) = 4 * Real.cosh (A.length C / 2) ^ 2 := by
  obtain ⟨ℓ, hℓ, htr⟩ := H.exists_length hC.subset hγ
  rw [hℓ.length_eq hC.subset]
  obtain ⟨c, hc⟩ := hℓ
  exact ⟨hc.pos, htr⟩

/-- **A boundary component of a compact surface has one length.** -/
theorem IsBoundaryComponent.hasLength_iff [CompactSpace S] [T2Space S] [PathConnectedSpace S] {C : Set S}
    (hC : A.IsBoundaryComponent C) (ℓ : ℝ) : A.HasLength C ℓ ↔ ℓ = A.length C := by
  obtain ⟨x, hx, -⟩ := id hC
  obtain ⟨γ, hγ⟩ := hC.exists_isBoundaryLoop x
  obtain ⟨h, hh⟩ := A.exists_isHolonomy x
  obtain ⟨ℓ', hℓ', -⟩ := hh.exists_length hC.subset hγ
  rw [hℓ'.length_eq hC.subset]
  exact ⟨fun h => HasLength.unique hC.subset h hℓ', fun h => h ▸ hℓ'⟩

end GeodesicBoundaryStructure

/-! ## 5. The input, and the proposition for the surface -/

universe u

open GeodesicBoundaryStructure

/-- **The input**: what textbooks prove of the holonomies of a compact hyperbolic surface with geodesic boundary, for
all such surfaces `S`, all metrics, base points and holonomies. It is a hypothesis of the theorems below, never an axiom,
and it is proved: `GX.hyperbolicHolonomyInput` (`GX.BBS.SurfaceCyclic`). References, read on the arXiv: [M] B. Martelli, *An introduction to geometric topology*,
1610.02592v3; [LM] F. Labourie, G. McShane, *Cross ratios and identities for higher Teichmüller–Thurston theory*, math/0611245;
[BIW] M. Burger, A. Iozzi, A. Wienhard, *Higher Teichmüller spaces: from `SL(2, ℝ)` to other Lie groups*, 1004.2894. The common
ground of the first five clauses is [M], Theorem 3.5.2: the universal cover is isometric, by a developing map, to an
intersection of half-planes with disjoint boundaries; for `S` compact it is proved in `GX.BBS.SurfaceConvex`. -/
structure HyperbolicHolonomyInput : Prop where
  /-- **The holonomy is faithful and discrete**: finitely many `γ` have a matrix with entries `≤ C`. By [M], Theorem 3.5.2, the
  developing map is injective with closed image, and the deck group acts on it freely and properly discontinuously. -/
  discrete : ∀ (S : Type u) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (A : GeodesicBoundaryStructure S) (s₀ : S) (h : FundamentalGroup S s₀ →* PSL(2, ℝ)), A.IsHolonomy s₀ h →
    ∀ C : ℝ, {γ | ∃ M : SL(2, ℝ), pslMk M = h γ ∧ ∀ m n, |(M : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C}.Finite
  /-- **No elliptic and no parabolic element**, `S` being compact: [M], Corollary 4.1.14 for a closed surface; with boundary, apply
  it to the double, as in the proof of [M], Proposition 4.2.19. -/
  hyperbolic : ∀ (S : Type u) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (A : GeodesicBoundaryStructure S) (s₀ : S) (h : FundamentalGroup S s₀ →* PSL(2, ℝ)), A.IsHolonomy s₀ h →
    ∀ γ, γ ≠ 1 → PSL2.IsHyperbolic (h γ)
  /-- **The holonomy is not elementary**: three attracting points are distinct. `χ(S) < 0` (l.3183) by the formula of
  Gauss–Bonnet, [M], Proposition 6.2.13, on the double, so `π₁(S)` is not cyclic; and an elementary group without
  parabolic element, acting freely, is cyclic, [M], Proposition 4.2.9. -/
  nonelementary : ∀ (S : Type u) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (A : GeodesicBoundaryStructure S) (s₀ : S) (h : FundamentalGroup S s₀ →* PSL(2, ℝ)), A.IsHolonomy s₀ h →
    ∃ γ₁ γ₂ γ₃ ξ₁ ξ₂ ξ₃, IsAttractingVec (h γ₁) ξ₁ ∧ IsAttractingVec (h γ₂) ξ₂ ∧ IsAttractingVec (h γ₃) ξ₃ ∧
      cyclicDet ξ₁ ξ₂ ξ₃ ≠ 0
  /-- **A boundary loop bounds**: the attracting points of the elements off `⟨c⟩` are strictly on one side of the axis of
  `h(c)`. By [M], Theorem 3.5.2, the axis is a boundary line of the universal cover, which is on one side of it; `⟨c⟩` is the
  stabiliser of this line, and two elements of a discrete group with one common fixed point have the same axis ([M],
  Corollary 4.2.3). -/
  side : ∀ (S : Type u) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (A : GeodesicBoundaryStructure S) (s₀ : S) (h : FundamentalGroup S s₀ →* PSL(2, ℝ)), A.IsHolonomy s₀ h →
    ∀ C, A.IsBoundaryComponent C → ∀ c, IsBoundaryLoop s₀ C c → ∀ p q, IsAttractingVec (h c) p →
    IsAttractingVec (h c)⁻¹ q → ∀ γ γ' ξ ξ', γ ∉ Subgroup.zpowers c → γ' ∉ Subgroup.zpowers c →
    IsAttractingVec (h γ) ξ → IsAttractingVec (h γ') ξ' → 0 < cyclicDet p ξ q * cyclicDet p ξ' q
  /-- **Two boundary components are not freely homotopic**, with any orientations: [M], Proposition 4.2.20. -/
  eq_of_homotopic : ∀ (S : Type u) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (A : GeodesicBoundaryStructure S) (s₀ : S), ∀ C C', A.IsBoundaryComponent C → A.IsBoundaryComponent C' →
    ∀ c c', IsBoundaryLoop s₀ C c → IsBoundaryLoop s₀ C' c' → ∀ g, g * c * g⁻¹ = c' ∨ g * c * g⁻¹ = c'⁻¹ → C = C'
  /-- **One cyclic order**: the attracting points of `h` and `h'` have the same cyclic order, for two metrics on one oriented
  surface. [LM], Proposition 2.1.2 (one equivariant homeomorphism of the limit sets) and the remark on the cyclic ordering
  after Definition 2.1.3 (« the cyclic order is a topological invariant », reversed with the orientation); for a closed
  surface [BIW], p. 22: the two holonomies are conjugate in `Homeo⁺(S¹)`, `S` being compact. -/
  cyclicOrder : ∀ (S : Type u) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (A B : GeodesicBoundaryStructure S), A.SameOrientation B → ∀ (s₀ : S) (h h' : FundamentalGroup S s₀ →* PSL(2, ℝ)),
    A.IsHolonomy s₀ h → B.IsHolonomy s₀ h' → ∀ γ₁ γ₂ γ₃ ξ₁ ξ₂ ξ₃ η₁ η₂ η₃, IsAttractingVec (h γ₁) ξ₁ →
    IsAttractingVec (h γ₂) ξ₂ → IsAttractingVec (h γ₃) ξ₃ → IsAttractingVec (h' γ₁) η₁ → IsAttractingVec (h' γ₂) η₂ →
    IsAttractingVec (h' γ₃) η₃ → (0 < cyclicDet ξ₁ ξ₂ ξ₃ ↔ 0 < cyclicDet η₁ η₂ η₃)

/-- **The data of l.3182–3187**: on `S`, « a surface with some boundary component », two hyperbolic metrics with geodesic
boundary, for one orientation of `S`, « such that each boundary component has the same length with respect to those metrics ».
`S` is supposed compact, Hausdorff and connected in the theorems. -/
structure SurfacePair (S : Type u) [TopologicalSpace S] where
  /-- `μ_l` -/
  left : GeodesicBoundaryStructure S
  /-- `μ_r` -/
  right : GeodesicBoundaryStructure S
  /-- one smooth surface with one orientation -/
  sameOrientation : left.SameOrientation right
  /-- « `S` with some boundary component » -/
  bdry_nonempty : left.bdry.Nonempty
  /-- « each boundary component has the same length with respect to those metrics » -/
  length_eq : ∀ C, left.IsBoundaryComponent C → left.length C = right.length C

namespace SurfacePair

variable {S : Type u} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S] (P : SurfacePair S)

/-- **The holonomies `(h_l, h_r)` have the properties (H1)–(H4)**, under the input, for any choice `c` of loops that
represent the boundary components. `c ≠ 1` and the equality of the traces are not in the input: they are proved from the
lengths (`GX.GeodesicBoundaryStructure.IsHolonomy.trSq_eq`). -/
def holonomyPair (hI : HyperbolicHolonomyInput.{u}) {s₀ : S} {hl hr : FundamentalGroup S s₀ →* PSL(2, ℝ)}
    (Hl : P.left.IsHolonomy s₀ hl) (Hr : P.right.IsHolonomy s₀ hr) (c : P.left.BoundaryComponent → FundamentalGroup S s₀)
    (hc : ∀ C, IsBoundaryLoop s₀ C.1 (c C)) : HolonomyPair (FundamentalGroup S s₀) P.left.BoundaryComponent where
  hl := hl
  hr := hr
  finite_bounded C := (hI.discrete S P.left s₀ hl Hl C).subset fun _ ⟨M, _, hM, _, h, _⟩ => ⟨M, hM, h⟩
  hyperbolic_left := hI.hyperbolic S P.left s₀ hl Hl
  hyperbolic_right := hI.hyperbolic S P.right s₀ hr Hr
  exists_three := hI.nonelementary S P.left s₀ hl Hl
  cyclic := hI.cyclicOrder S P.left P.right P.sameOrientation s₀ hl hr Hl Hr
  c := c
  c_ne_one C h := by
    obtain ⟨h1, h2⟩ := Hl.trSq_eq C.2 (hc C)
    rw [h, map_one, PSL2.trSq_one] at h2
    have h3 := Real.one_lt_cosh.2 (half_pos h1).ne'
    nlinarith
  side C := hI.side S P.left s₀ hl Hl C.1 C.2 (c C) (hc C)
  eq_of_conj C C' g h := Subtype.ext (hI.eq_of_homotopic S P.left s₀ C.1 C'.1 C.2 C'.2 _ _ (hc C) (hc C') g h)
  length_eq C := by
    rw [(Hl.trSq_eq C.2 (hc C)).2, (Hr.trSq_eq (C.2.of_sameOrientation P.sameOrientation) (hc C)).2, P.length_eq C.1 C.2]

/-- **The statement of `bbsprop:pp` (l.3243–3250) for the surface of l.3182–3187**, under the input; without it, `GX.SurfacePair.exists_spacetime`. `S` is a compact
connected Hausdorff surface with a boundary, `μ_l`, `μ_r` are two hyperbolic metrics with geodesic boundary and equal boundary
lengths, for one orientation of `S`, `h_l`, `h_r` their holonomies. There are loops that represent the boundary components, and `M = Ω/π₁(S)`, `M̂` as in
`GX.HolonomyPair.SingularSpacetime`: a Hausdorff singular AdS spacetime, with regular part `M`, the singular lines of which are
one future and one past BTZ-type line for each boundary component of `S`; there is at least one. -/
theorem exists_singularSpacetime (hI : HyperbolicHolonomyInput.{u}) {s₀ : S} {hl hr : FundamentalGroup S s₀ →* PSL(2, ℝ)}
    (Hl : P.left.IsHolonomy s₀ hl) (Hr : P.right.IsHolonomy s₀ hr) :
    ∃ D : HolonomyPair (FundamentalGroup S s₀) P.left.BoundaryComponent, D.hl = hl ∧ D.hr = hr ∧
      (∀ C, IsBoundaryLoop s₀ C.1 (D.c C)) ∧ Nonempty P.left.BoundaryComponent ∧ Nonempty D.SingularSpacetime := by
  haveI := P.left.locPathConnectedSpace
  haveI : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  choose c hc using fun C : P.left.BoundaryComponent => C.2.exists_isBoundaryLoop s₀
  obtain ⟨x, hx⟩ := P.bdry_nonempty
  exact ⟨P.holonomyPair hI Hl Hr c hc, rfl, rfl, hc, ⟨⟨_, x, hx, rfl⟩⟩, HolonomyPair.nonempty_singularSpacetime _⟩

/-- The same, with the existence of the holonomies. -/
theorem exists_holonomy_singularSpacetime (hI : HyperbolicHolonomyInput.{u}) (s₀ : S) :
    ∃ D : HolonomyPair (FundamentalGroup S s₀) P.left.BoundaryComponent, P.left.IsHolonomy s₀ D.hl ∧
      P.right.IsHolonomy s₀ D.hr ∧ (∀ C, IsBoundaryLoop s₀ C.1 (D.c C)) ∧ Nonempty P.left.BoundaryComponent ∧
      Nonempty D.SingularSpacetime := by
  obtain ⟨hl, Hl⟩ := P.left.exists_isHolonomy s₀
  obtain ⟨hr, Hr⟩ := P.right.exists_isHolonomy s₀
  obtain ⟨D, rfl, rfl, h⟩ := P.exists_singularSpacetime hI Hl Hr
  exact ⟨D, Hl, Hr, h⟩

end SurfacePair

namespace PantsSurface

/-! ## 6. A pair of pants: two right-angled hexagons -/

/-! ### Real homographies in the coordinates `(Re z, |z|²)` -/

/-- `|z|²` -/
def nsq (z : ℍ) : ℝ := z.re ^ 2 + z.im ^ 2

theorem uhp_ext {z w : ℍ} (h1 : z.re = w.re) (h2 : nsq z = nsq w) : z = w := by
  refine UpperHalfPlane.ext_re_im h1 ?_
  simp only [nsq, h1] at h2
  have := z.im_pos; have := w.im_pos
  nlinarith

theorem continuous_nsq : Continuous nsq :=
  (UpperHalfPlane.continuous_re.pow 2).add (UpperHalfPlane.continuous_im.pow 2)

theorem re_sq_lt (z : ℍ) : z.re ^ 2 < nsq z := by simp only [nsq]; nlinarith [z.im_pos]

/-- A real matrix with positive determinant acts as an element of `PSL(2, ℝ)`. -/
theorem exists_psl (a b c d : ℝ) (h : 0 < a * d - b * c) : ∃ g : PSL(2, ℝ), ∀ z : ℍ,
    0 < c ^ 2 * nsq z + 2 * c * d * z.re + d ^ 2 ∧
    (g • z).re = (a * c * nsq z + (a * d + b * c) * z.re + b * d) / (c ^ 2 * nsq z + 2 * c * d * z.re + d ^ 2) ∧
    nsq (g • z) = (a ^ 2 * nsq z + 2 * a * b * z.re + b ^ 2) / (c ^ 2 * nsq z + 2 * c * d * z.re + d ^ 2) := by
  set r := √(a * d - b * c) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 h
  have hr2 : r ^ 2 = a * d - b * c := Real.sq_sqrt h.le
  let M : SL(2, ℝ) := ⟨!![a / r, b / r; c / r, d / r], by
    rw [Matrix.det_fin_two_of]; field_simp; linarith⟩
  refine ⟨pslMk M, fun z => ?_⟩
  have hN : 0 < c ^ 2 * nsq z + 2 * c * d * z.re + d ^ 2 := by
    have : c ^ 2 * nsq z + 2 * c * d * z.re + d ^ 2 = (c * z.re + d) ^ 2 + (c * z.im) ^ 2 := by simp only [nsq]; ring
    rw [this]
    rcases eq_or_ne c 0 with rfl | hc
    · have : d ≠ 0 := by rintro rfl; simp at h
      simp; positivity
    · have := mul_ne_zero hc z.im_pos.ne'; positivity
  have h1 := coe_sl_smul M z
  have h2 : ((pslMk M • z : ℍ) : ℂ) = (a * z + b) / (c * z + d) := by
    rw [pslMk_smul_uhp, h1]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, div_div_div_cancel_right₀ hr']
  have h3 : Complex.normSq (c * z + d) = c ^ 2 * nsq z + 2 * c * d * z.re + d ^ 2 := by
    rw [Complex.normSq_apply]; simp [nsq]; ring
  have h4 : ∀ w : ℍ, nsq w = Complex.normSq (w : ℂ) := fun w => by rw [Complex.normSq_apply]; simp [nsq]; ring
  refine ⟨hN, ?_, ?_⟩
  · change ((pslMk M • z : ℍ) : ℂ).re = _
    rw [h2, Complex.div_re, h3, ← add_div]
    congr 1
    simp [nsq]; ring
  · rw [h4, h2, Complex.normSq_div, h3]
    congr 1
    rw [Complex.normSq_apply]; simp [nsq]; ring

/-- an element of `PSL(2, ℝ)` with these coefficients, up to a factor -/
def hom (a b c d : ℝ) (h : 0 < a * d - b * c) : PSL(2, ℝ) := (exists_psl a b c d h).choose

theorem hom_spec (a b c d : ℝ) (h : 0 < a * d - b * c) (z : ℍ) :
    0 < c ^ 2 * nsq z + 2 * c * d * z.re + d ^ 2 ∧
    (c ^ 2 * nsq z + 2 * c * d * z.re + d ^ 2) * (hom a b c d h • z).re =
      a * c * nsq z + (a * d + b * c) * z.re + b * d ∧
    (c ^ 2 * nsq z + 2 * c * d * z.re + d ^ 2) * nsq (hom a b c d h • z) = a ^ 2 * nsq z + 2 * a * b * z.re + b ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := (exists_psl a b c d h).choose_spec z
  exact ⟨h1, by rw [hom, h2, mul_div_cancel₀ _ h1.ne'], by rw [hom, h3, mul_div_cancel₀ _ h1.ne']⟩

/-- the reflection `z ↦ −z̄` -/
def mir (z : ℍ) : ℍ := ⟨⟨-z.re, z.im⟩, z.im_pos⟩

@[simp] theorem mir_re (z : ℍ) : (mir z).re = -z.re := rfl
@[simp] theorem nsq_mir (z : ℍ) : nsq (mir z) = nsq z := by simp [nsq, mir]
theorem mir_mir (z : ℍ) : mir (mir z) = z := uhp_ext (by simp) (by simp)

theorem continuous_mir : Continuous mir := by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  have : ((↑) : ℍ → ℂ) ∘ mir = fun z : ℍ => -(starRingEnd ℂ) (z : ℂ) := by
    funext z; apply Complex.ext <;> simp [mir]
  rw [this]
  exact (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe).neg

/-! ### The hexagon -/

/-- The three sides along which the hexagon is glued to its copy: `gl i ≥ 0`, in the coordinates `x = Re z`, `w = |z|²`. -/
def gl : Fin 3 → ℝ → ℝ → ℝ
  | 0, x, _ => x
  | 1, x, w => 9 * w - 8 * x + 1
  | 2, x, w => w - 8 * x + 9

/-- The three other sides: `fr i ≥ 0`. The side `i` is opposite to the glued side `i` and orthogonal to the two others. -/
def fr : Fin 3 → ℝ → ℝ → ℝ
  | 0, x, w => 2 * w - 5 * x + 2
  | 1, _, w => 9 - w
  | 2, _, w => 9 * w - 1

/-- the product of the three functions `gl i` -/
def prd (x w : ℝ) : ℝ := gl 0 x w * gl 1 x w * gl 2 x w

/-- **The surface**: two copies of the hexagon, `s ≥ 0` and `s ≤ 0`, glued along three sides, `s = 0`. -/
def pants : Set (ℝ × ℝ × ℝ) := {p | (∀ i, 0 ≤ gl i p.1 p.2.1) ∧ (∀ i, 0 ≤ fr i p.1 p.2.1) ∧ p.2.2 ^ 2 = prd p.1 p.2.1}

theorem continuous_gl (i : Fin 3) : Continuous fun p : ℝ × ℝ => gl i p.1 p.2 := by
  fin_cases i <;> simp only [gl] <;> fun_prop

theorem continuous_fr (i : Fin 3) : Continuous fun p : ℝ × ℝ => fr i p.1 p.2 := by
  fin_cases i <;> simp only [fr] <;> fun_prop

theorem continuous_prd : Continuous fun p : ℝ × ℝ => prd p.1 p.2 :=
  ((continuous_gl 0).mul (continuous_gl 1)).mul (continuous_gl 2)

/-- The hexagon is in the hyperbolic plane `x² < w`. -/
theorem sq_lt {x w : ℝ} (h : ∀ i, 0 ≤ gl i x w) (h' : ∀ i, 0 ≤ fr i x w) : x ^ 2 < w := by
  have a0 := h 0; have a1 := h 1; have a2 := h 2
  have b0 := h' 0; have b1 := h' 1; have b2 := h' 2
  simp only [gl, fr] at a0 a1 a2 b0 b1 b2
  rcases le_total w (11 / 29) with h1 | h1
  · nlinarith
  · rcases le_total w (29 / 11) with h2 | h2
    · nlinarith
    · nlinarith

/-- two of the glued sides do not meet in the hexagon -/
theorem gl_ne {x w : ℝ} (h : ∀ i, 0 ≤ gl i x w) (h' : ∀ i, 0 ≤ fr i x w) {i j : Fin 3} (hij : i ≠ j)
    (hi : gl i x w = 0) : 0 < gl j x w := by
  have h0 := sq_lt h h'
  refine lt_of_le_of_ne (h j) fun hj => ?_
  have a0 := h 0; have a1 := h 1; have a2 := h 2
  have b0 := h' 0; have b1 := h' 1; have b2 := h' 2
  fin_cases i <;> fin_cases j <;> simp [gl, fr] at * <;> nlinarith

theorem fr_ne {x w : ℝ} (h : ∀ i, 0 ≤ gl i x w) (h' : ∀ i, 0 ≤ fr i x w) {i j : Fin 3} (hij : i ≠ j)
    (hi : fr i x w = 0) : 0 < fr j x w := by
  have h0 := sq_lt h h'
  refine lt_of_le_of_ne (h' j) fun hj => ?_
  have a0 := h 0; have a1 := h 1; have a2 := h 2
  have b0 := h' 0; have b1 := h' 1; have b2 := h' 2
  fin_cases i <;> fin_cases j <;> simp [gl, fr] at * <;> nlinarith

/-- opposite sides do not meet -/
theorem opp_ne {x w : ℝ} (h : ∀ i, 0 ≤ gl i x w) (h' : ∀ i, 0 ≤ fr i x w) {i : Fin 3}
    (hi : gl i x w = 0) : 0 < fr i x w := by
  have h0 := sq_lt h h'
  refine lt_of_le_of_ne (h' i) fun hj => ?_
  have a0 := h 0; have a1 := h 1; have a2 := h 2
  have b0 := h' 0; have b1 := h' 1; have b2 := h' 2
  fin_cases i <;> simp [gl, fr] at * <;> nlinarith

/-- at most one free side at each point -/
theorem exists_side {x w : ℝ} (h : ∀ i, 0 ≤ gl i x w) (h' : ∀ i, 0 ≤ fr i x w) : ∃ k, ∀ l, l ≠ k → 0 < fr l x w := by
  by_cases H : ∃ k, fr k x w = 0
  · obtain ⟨k, hk⟩ := H
    exact ⟨k, fun l hl => fr_ne h h' hl.symm hk⟩
  · push Not at H
    exact ⟨0, fun l _ => lt_of_le_of_ne (h' l) (H l).symm⟩

theorem exists_side' {x w : ℝ} (h : ∀ i, 0 ≤ gl i x w) (h' : ∀ i, 0 ≤ fr i x w) {i : Fin 3} (hi : gl i x w = 0) :
    ∃ k, k ≠ i ∧ ∀ l, l ≠ k → 0 < fr l x w := by
  have h0 := opp_ne h h' hi
  by_cases H : ∃ k, fr k x w = 0
  · obtain ⟨k, hk⟩ := H
    exact ⟨k, by rintro rfl; linarith, fun l hl => fr_ne h h' hl.symm hk⟩
  · push Not at H
    exact ⟨i + 1, by fin_cases i <;> decide, fun l _ => lt_of_le_of_ne (h' l) (H l).symm⟩

instance : CompactSpace pants := by
  rw [← isCompact_iff_compactSpace]
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((0, 0, -100) : ℝ × ℝ × ℝ)) (b := (3, 9, 100))) ?_ ?_
  · have c1 : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · change IsClosed {p : ℝ × ℝ × ℝ | ∀ i, 0 ≤ gl i p.1 p.2.1}
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_gl i).comp c1)
    · change IsClosed {p : ℝ × ℝ × ℝ | ∀ i, 0 ≤ fr i p.1 p.2.1}
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_fr i).comp c1)
    · exact isClosed_eq (by fun_prop) (continuous_prd.comp c1)
  · rintro ⟨x, w, s⟩ ⟨h, h', hs⟩
    have a0 := h 0; have a1 := h 1; have a2 := h 2
    have b0 := h' 0; have b1 := h' 1; have b2 := h' 2
    simp only [gl, fr, prd] at a0 a1 a2 b0 b1 b2 hs
    have hx : x ≤ 3 := by linarith
    have c1 : x * (9 * w - 8 * x + 1) ≤ 3 * 82 := by nlinarith
    have c2 : x * (9 * w - 8 * x + 1) * (w - 8 * x + 9) ≤ 3 * 82 * 18 := by
      have : 0 ≤ x * (9 * w - 8 * x + 1) := mul_nonneg a0 a1
      nlinarith
    have c3 : s ^ 2 ≤ 100 ^ 2 := by rw [hs]; linarith
    have c4 := abs_le_of_sq_le_sq' c3 (by norm_num)
    exact ⟨⟨a0, by linarith, c4.1⟩, ⟨hx, by linarith, c4.2⟩⟩

instance : ConnectedSpace pants := by
  rw [← isConnected_iff_connectedSpace]
  set H : Set (ℝ × ℝ) := {p | (∀ i, 0 ≤ gl i p.1 p.2) ∧ ∀ i, 0 ≤ fr i p.1 p.2} with hH
  have hc : Convex ℝ H := by
    rintro ⟨x, w⟩ ⟨h1, h2⟩ ⟨x', w'⟩ ⟨h1', h2'⟩ a b ha hb hab
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := h1 i; have := h1' i
      fin_cases i <;> dsimp [gl] at * <;> nlinarith
    · have := h2 i; have := h2' i
      fin_cases i <;> dsimp [fr] at * <;> nlinarith
  have h0 : ((0, 1) : ℝ × ℝ) ∈ H := ⟨fun i => by fin_cases i <;> norm_num [gl], fun i => by fin_cases i <;> norm_num [fr]⟩
  have hprd : ∀ p ∈ H, 0 ≤ prd p.1 p.2 := fun p hp => mul_nonneg (mul_nonneg (hp.1 0) (hp.1 1)) (hp.1 2)
  have hs : Continuous fun p : ℝ × ℝ => √(prd p.1 p.2) := continuous_prd.sqrt
  have e : pants = (fun p : ℝ × ℝ => (p.1, p.2, √(prd p.1 p.2))) '' H ∪ (fun p : ℝ × ℝ => (p.1, p.2, -√(prd p.1 p.2))) '' H := by
    ext ⟨x, w, s⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_total 0 s with h | h
      · refine Or.inl ⟨(x, w), ⟨h1, h2⟩, ?_⟩
        have : √(prd x w) = s := by rw [← h3]; exact Real.sqrt_sq h
        simp only [this]
      · refine Or.inr ⟨(x, w), ⟨h1, h2⟩, ?_⟩
        have : √(prd x w) = -s := by
          rw [← h3, ← neg_sq]; exact Real.sqrt_sq (by change 0 ≤ -s; linarith)
        simp only [this, neg_neg]
    · rintro (⟨p, hp, he⟩ | ⟨p, hp, he⟩) <;> simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl, rfl⟩ := he
      · exact ⟨hp.1, hp.2, Real.sq_sqrt (hprd p hp)⟩
      · refine ⟨hp.1, hp.2, ?_⟩
        rw [neg_sq]; exact Real.sq_sqrt (hprd p hp)
  rw [e]
  refine IsConnected.union ⟨(0, 1, 0), ⟨(0, 1), h0, by simp [prd, gl]⟩, ⟨(0, 1), h0, by simp [prd, gl]⟩⟩ ?_ ?_
  · exact (hc.isConnected ⟨_, h0⟩).image _ (by fun_prop)
  · exact (hc.isConnected ⟨_, h0⟩).image _ (by fun_prop)

end PantsSurface

namespace PantsSurface

/-! ### The reflections in the glued sides -/

/-- `refl i = turn i ∘ mir` -/
def turn : Fin 3 → PSL(2, ℝ)
  | 0 => hom 1 0 0 1 (by norm_num)
  | 1 => hom 4 1 9 4 (by norm_num)
  | 2 => hom 4 9 1 4 (by norm_num)

/-- the reflection of `ℍ` in the glued side `i` -/
def refl (i : Fin 3) (z : ℍ) : ℍ := turn i • mir z

theorem continuous_refl (i : Fin 3) : Continuous (refl i) := (continuous_const_smul (turn i)).comp continuous_mir

/-- `gl i` and `fr i` as functions on `ℍ` -/
def glz (i : Fin 3) (z : ℍ) : ℝ := gl i z.re (nsq z)
/-- see `glz` -/
def frz (i : Fin 3) (z : ℍ) : ℝ := fr i z.re (nsq z)

theorem continuous_glz (i : Fin 3) : Continuous (glz i) :=
  (continuous_gl i).comp (UpperHalfPlane.continuous_re.prodMk continuous_nsq)
theorem continuous_frz (i : Fin 3) : Continuous (frz i) :=
  (continuous_fr i).comp (UpperHalfPlane.continuous_re.prodMk continuous_nsq)

theorem refl_spec (i : Fin 3) (z : ℍ) : ∃ N > 0, ∃ k > 0, glz i (refl i z) * N = -(k * glz i z) ∧
    (∀ j, j ≠ i → frz j (refl i z) * N = k * frz j z) ∧ (glz i z = 0 → refl i z = z) ∧ refl i (refl i z) = z := by
  fin_cases i
  · obtain ⟨h0, h1, h2⟩ := hom_spec 1 0 0 1 (by norm_num) (mir z)
    have e1 : (refl 0 z).re = -z.re := by simp at h1; exact h1
    have e2 : nsq (refl 0 z) = nsq z := by simp at h2; exact h2
    have e : ∀ z, refl 0 z = mir z := fun z => by
      obtain ⟨h0, h1, h2⟩ := hom_spec 1 0 0 1 (by norm_num) (mir z)
      refine uhp_ext (by simp at h1; exact h1) (by simp at h2; simp only [nsq_mir]; exact h2)
    refine ⟨1, one_pos, 1, one_pos, ?_, fun j hj => ?_, fun h => ?_, ?_⟩
    · simp [glz, gl, e]
    · fin_cases j
      · exact absurd rfl hj
      · simp [frz, fr, e]
      · simp [frz, fr, e]
    · simp only [glz, gl] at h
      exact uhp_ext (by simp [e, h]) (by simp [e])
    · simp [e, mir_mir]
  · obtain ⟨h0, h1, h2⟩ := hom_spec 4 1 9 4 (by norm_num) (mir z)
    obtain ⟨k0, k1, k2⟩ := hom_spec 4 1 9 4 (by norm_num) (mir (refl 1 z))
    change _ * (refl 1 z).re = _ at h1
    change _ * nsq (refl 1 z) = _ at h2
    change _ * (refl 1 (refl 1 z)).re = _ at k1
    change _ * nsq (refl 1 (refl 1 z)) = _ at k2
    simp only [mir_re, nsq_mir] at h0 h1 h2 k0 k1 k2
    set x := z.re; set w := nsq z; set x' := (refl 1 z).re; set w' := nsq (refl 1 z)
    have hN : (9 ^ 2 * w' + 2 * 9 * 4 * -x' + 4 ^ 2) * (9 ^ 2 * w + 2 * 9 * 4 * -x + 4 ^ 2) = 49 := by
      linear_combination 81 * h2 - 72 * h1
    refine ⟨_, h0, 7, by norm_num, ?_, fun j hj => ?_, fun h => ?_, ?_⟩
    · simp only [glz, gl, Fin.mk_one]; linear_combination 9 * h2 - 8 * h1
    · fin_cases j
      · simp only [frz, fr, Fin.mk_one]; linear_combination 2 * h2 - 5 * h1
      · exact absurd rfl hj
      · simp only [frz, fr, Fin.mk_one]; linear_combination 9 * h2
    · simp only [glz, gl] at h
      have h7 : 9 ^ 2 * w + 2 * 9 * 4 * -x + 4 ^ 2 = 7 := by linear_combination 9 * h
      rw [h7] at h1 h2
      exact uhp_ext (by change x' = x; linear_combination h1 / 7 + 36 / 63 * h)
        (by change w' = w; linear_combination h2 / 7 + h / 7)
    · refine uhp_ext ?_ ?_
      · refine mul_left_cancel₀ (mul_pos k0 h0).ne' ?_
        change _ * (refl 1 (refl 1 z)).re = _ * x
        linear_combination -x * hN + (9 ^ 2 * w + 2 * 9 * 4 * -x + 4 ^ 2) * k1 + 36 * h2 - 25 * h1
      · refine mul_left_cancel₀ (mul_pos k0 h0).ne' ?_
        change _ * nsq (refl 1 (refl 1 z)) = _ * w
        linear_combination -w * hN + (9 ^ 2 * w + 2 * 9 * 4 * -x + 4 ^ 2) * k2 + 16 * h2 - 8 * h1
  · obtain ⟨h0, h1, h2⟩ := hom_spec 4 9 1 4 (by norm_num) (mir z)
    obtain ⟨k0, k1, k2⟩ := hom_spec 4 9 1 4 (by norm_num) (mir (refl 2 z))
    change _ * (refl 2 z).re = _ at h1
    change _ * nsq (refl 2 z) = _ at h2
    change _ * (refl 2 (refl 2 z)).re = _ at k1
    change _ * nsq (refl 2 (refl 2 z)) = _ at k2
    simp only [mir_re, nsq_mir] at h0 h1 h2 k0 k1 k2
    set x := z.re; set w := nsq z; set x' := (refl 2 z).re; set w' := nsq (refl 2 z)
    have hN : (1 ^ 2 * w' + 2 * 1 * 4 * -x' + 4 ^ 2) * (1 ^ 2 * w + 2 * 1 * 4 * -x + 4 ^ 2) = 49 := by
      linear_combination h2 - 8 * h1
    refine ⟨_, h0, 7, by norm_num, ?_, fun j hj => ?_, fun h => ?_, ?_⟩
    · simp only [glz, gl, Fin.reduceFinMk]; linear_combination h2 - 8 * h1
    · fin_cases j
      · simp only [frz, fr, Fin.reduceFinMk]; linear_combination 2 * h2 - 5 * h1
      · simp only [frz, fr, Fin.reduceFinMk]; linear_combination -h2
      · exact absurd rfl hj
    · simp only [glz, gl] at h
      have h7 : 1 ^ 2 * w + 2 * 1 * 4 * -x + 4 ^ 2 = 7 := by linear_combination h
      rw [h7] at h1 h2
      exact uhp_ext (by change x' = x; linear_combination h1 / 7 + 4 / 7 * h)
        (by change w' = w; linear_combination h2 / 7 + 9 / 7 * h)
    · refine uhp_ext ?_ ?_
      · refine mul_left_cancel₀ (mul_pos k0 h0).ne' ?_
        change _ * (refl 2 (refl 2 z)).re = _ * x
        linear_combination -x * hN + (1 ^ 2 * w + 2 * 1 * 4 * -x + 4 ^ 2) * k1 + 4 * h2 - 25 * h1
      · refine mul_left_cancel₀ (mul_pos k0 h0).ne' ?_
        change _ * nsq (refl 2 (refl 2 z)) = _ * w
        linear_combination -w * hN + (1 ^ 2 * w + 2 * 1 * 4 * -x + 4 ^ 2) * k2 + 16 * h2 - 72 * h1

/-- An element of `PSL(2, ℝ)` that sends the half-plane `fr k ≥ 0` on `{Re z ≥ 0}`; for `true`, its image by `mir`. -/
def toHalf : Bool → Fin 3 → PSL(2, ℝ)
  | false, 0 => hom 3 (-6) 2 (-1) (by norm_num)
  | true, 0 => hom 6 3 4 8 (by norm_num)
  | _, 1 => hom 6 18 (-1) 3 (by norm_num)
  | _, 2 => hom 6 (-2) 9 3 (by norm_num)

/-- `z ↦ −z̄` if `b` -/
def mirB (b : Bool) (z : ℍ) : ℍ := if b then mir z else z

theorem toHalf_spec (b : Bool) (k : Fin 3) (z : ℍ) : ∃ c > 0, (toHalf b k • z).re = c * frz k (mirB b z) := by
  have key : ∀ N x f c : ℝ, 0 < N → 0 < c → N * x = c * f → ∃ c' > 0, x = c' * f := fun N x f c hN hc h =>
    ⟨c / N, by positivity, by field_simp; linear_combination h⟩
  cases b <;> fin_cases k <;> simp only [mirB, toHalf, frz, fr, Bool.false_eq_true, if_false, if_true, mir_re, nsq_mir]
  · obtain ⟨h0, h1, -⟩ := hom_spec 3 (-6) 2 (-1) (by norm_num) z
    exact key _ _ _ 3 h0 (by norm_num) (h1.trans (by ring))
  · obtain ⟨h0, h1, -⟩ := hom_spec 6 18 (-1) 3 (by norm_num) z
    exact key _ _ _ 6 h0 (by norm_num) (h1.trans (by ring))
  · obtain ⟨h0, h1, -⟩ := hom_spec 6 (-2) 9 3 (by norm_num) z
    exact key _ _ _ 6 h0 (by norm_num) (h1.trans (by ring))
  · obtain ⟨h0, h1, -⟩ := hom_spec 6 3 4 8 (by norm_num) z
    exact key _ _ _ 12 h0 (by norm_num) (h1.trans (by ring))
  · obtain ⟨h0, h1, -⟩ := hom_spec 6 18 (-1) 3 (by norm_num) z
    exact key _ _ _ 6 h0 (by norm_num) (h1.trans (by ring))
  · obtain ⟨h0, h1, -⟩ := hom_spec 6 (-2) 9 3 (by norm_num) z
    exact key _ _ _ 6 h0 (by norm_num) (h1.trans (by ring))

/-! ### The charts -/

/-- the point of the hexagon under a point of the surface -/
def pt (p : pants) : ℍ := ⟨⟨p.1.1, √(p.1.2.1 - p.1.1 ^ 2)⟩, Real.sqrt_pos.2 (sub_pos.2 (sq_lt p.2.1 p.2.2.1))⟩

@[simp] theorem pt_re (p : pants) : (pt p).re = p.1.1 := rfl
@[simp] theorem nsq_pt (p : pants) : nsq (pt p) = p.1.2.1 := by
  change p.1.1 ^ 2 + √(p.1.2.1 - p.1.1 ^ 2) ^ 2 = _
  rw [Real.sq_sqrt (sub_nonneg.2 (sq_lt p.2.1 p.2.2.1).le)]; ring

theorem continuous_pt : Continuous pt := by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  change Continuous fun p : pants => (⟨p.1.1, √(p.1.2.1 - p.1.1 ^ 2)⟩ : ℂ)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

theorem glz_pt (i : Fin 3) (p : pants) : glz i (pt p) = gl i p.1.1 p.1.2.1 := by simp [glz]
theorem frz_pt (i : Fin 3) (p : pants) : frz i (pt p) = fr i p.1.1 p.1.2.1 := by simp [frz]

/-- the product of the three functions, on `ℍ` -/
def prz (z : ℍ) : ℝ := prd z.re (nsq z)
theorem continuous_prz : Continuous prz := continuous_prd.comp (UpperHalfPlane.continuous_re.prodMk continuous_nsq)
theorem prz_eq (z : ℍ) : prz z = glz 0 z * glz 1 z * glz 2 z := rfl
theorem sq_eq (p : pants) : p.1.2.2 ^ 2 = prz (pt p) := by rw [p.2.2.2]; simp [prz]

theorem prz_pos {z : ℍ} (h : ∀ i, 0 < glz i z) : 0 < prz z := mul_pos (mul_pos (h 0) (h 1)) (h 2)
theorem prz_eq_zero {z : ℍ} {i : Fin 3} (h : glz i z = 0) : prz z = 0 := by
  rw [prz_eq]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h <;> rw [h] <;> ring

theorem gl_pos_of_ne {p : pants} (h : p.1.2.2 ≠ 0) (i : Fin 3) : 0 < glz i (pt p) := by
  refine lt_of_le_of_ne (by rw [glz_pt]; exact p.2.1 i) fun h0 => h ?_
  have := sq_eq p
  rw [prz_eq_zero h0.symm] at this
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

theorem exists_gl_eq_zero {p : pants} (h : p.1.2.2 = 0) : ∃ i, glz i (pt p) = 0 := by
  have := sq_eq p
  rw [h, prz_eq] at this
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · exact ⟨2, h⟩

/-- the point of the surface over `z`, on the sheet of sign `c` -/
def lft (c : ℝ) (z : ℍ) : ℝ × ℝ × ℝ := (z.re, nsq z, c * √(prz z))

theorem continuous_lft (c : ℝ) : Continuous (lft c) :=
  UpperHalfPlane.continuous_re.prodMk (continuous_nsq.prodMk (continuous_const.mul continuous_prz.sqrt))

theorem lft_mem {c : ℝ} (hc : c = 1 ∨ c = -1) {z : ℍ} (h1 : ∀ i, 0 ≤ glz i z) (h2 : ∀ i, 0 ≤ frz i z) : lft c z ∈ pants := by
  refine ⟨h1, h2, ?_⟩
  have : 0 ≤ prz z := mul_nonneg (mul_nonneg (h1 0) (h1 1)) (h1 2)
  change (c * √(prz z)) ^ 2 = prz z
  rw [mul_pow, Real.sq_sqrt this]; rcases hc with rfl | rfl <;> ring

theorem pt_lft {c : ℝ} {z : ℍ} (h : lft c z ∈ pants) : pt ⟨lft c z, h⟩ = z := uhp_ext rfl (nsq_pt _)

theorem lft_pt_pos {p : pants} (h : 0 ≤ p.1.2.2) : lft 1 (pt p) = p.1 := by
  refine Prod.ext rfl (Prod.ext (nsq_pt p) ?_)
  change 1 * √(prz (pt p)) = _
  rw [← sq_eq, Real.sqrt_sq h, one_mul]

theorem lft_pt_neg {p : pants} (h : p.1.2.2 ≤ 0) : lft (-1) (pt p) = p.1 := by
  refine Prod.ext rfl (Prod.ext (nsq_pt p) ?_)
  change -1 * √(prz (pt p)) = _
  rw [← sq_eq, ← neg_sq, Real.sqrt_sq (by linarith)]; ring

/-- Charts from a map to `ℍ`, its inverse, and an element of `PSL(2, ℝ)` that sends the image in the half-plane. -/
theorem exists_chart {f : pants → ℍ} {J : ℍ → ℝ × ℝ × ℝ} (hJ : Continuous J) (g : PSL(2, ℝ)) {V : Set pants} (hV : IsOpen V)
    {N : Set ℍ} (hN : IsOpen N) (hf : ∀ p ∈ V, ContinuousAt f p)
    (h1 : ∀ p ∈ V, f p ∈ N ∧ 0 ≤ (g • f p).re ∧ J (f p) = p.1)
    (h2 : ∀ y ∈ N, 0 ≤ (g • y).re → ∃ h : J y ∈ pants, (⟨J y, h⟩ : pants) ∈ V ∧ f ⟨J y, h⟩ = y) :
    ∃ e : OpenPartialHomeomorph pants HypHalf, e.source = V ∧ ∀ p ∈ V, (e p).1 = g • f p := by
  classical
  let F : pants → HypHalf := fun p => if h : 0 ≤ (g • f p).re then ⟨g • f p, h⟩ else ⟨imAxisPt 0, le_rfl⟩
  have hF : ∀ p ∈ V, (F p).1 = g • f p := fun p hp => by simp only [F, dif_pos (h1 p hp).2.1]
  let p₀ : pants := ⟨(0, 1, 0), fun i => by fin_cases i <;> norm_num [gl], fun i => by fin_cases i <;> norm_num [fr],
    by simp [prd, gl]⟩
  let B : HypHalf → pants := fun z => if h : J (g⁻¹ • z.1) ∈ pants then ⟨J (g⁻¹ • z.1), h⟩ else p₀
  have hz : ∀ z : HypHalf, 0 ≤ (g • g⁻¹ • z.1).re := fun z => by rw [smul_inv_smul]; exact z.2
  have hB : ∀ z : HypHalf, g⁻¹ • z.1 ∈ N → (B z).1 = J (g⁻¹ • z.1) ∧ B z ∈ V ∧ f (B z) = g⁻¹ • z.1 := fun z hzN => by
    obtain ⟨h, h3, h4⟩ := h2 _ hzN (hz z)
    have : B z = ⟨J (g⁻¹ • z.1), h⟩ := dif_pos h
    rw [this]; exact ⟨rfl, h3, h4⟩
  have hc : Continuous fun z : HypHalf => g⁻¹ • z.1 := (continuous_const_smul g⁻¹).comp continuous_subtype_val
  refine ⟨{
    toFun := F
    invFun := B
    source := V
    target := {z | g⁻¹ • z.1 ∈ N}
    map_source' := fun p hp => ?_
    map_target' := fun z hz => (hB z hz).2.1
    left_inv' := fun p hp => ?_
    right_inv' := fun z hz => ?_
    open_source := hV
    open_target := hN.preimage hc
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }, rfl, hF⟩
  · change g⁻¹ • (F p).1 ∈ N
    rw [hF p hp, inv_smul_smul]; exact (h1 p hp).1
  · have h3 : g⁻¹ • (F p).1 = f p := by rw [hF p hp, inv_smul_smul]
    refine Subtype.ext ?_
    rw [(hB (F p) (by rw [h3]; exact (h1 p hp).1)).1, h3, (h1 p hp).2.2]
  · refine Subtype.ext ?_
    rw [hF _ (hB z hz).2.1, (hB z hz).2.2, smul_inv_smul]
  · refine IsEmbedding.subtypeVal.continuousOn_iff.2 ?_
    refine ContinuousOn.congr (f := fun p => g • f p) (fun p hp => ?_) hF
    exact ((continuous_const_smul g).continuousAt.comp (hf p hp)).continuousWithinAt
  · refine IsEmbedding.subtypeVal.continuousOn_iff.2 ?_
    exact ContinuousOn.congr (hJ.comp hc).continuousOn fun z hz => (hB z hz).1

/-- The map to `ℍ` on the open sheets: the point of the hexagon on the sheet `s > 0`, its image by `z ↦ −z̄` on the other. -/
def sheet (b : Bool) (p : pants) : ℍ := mirB b (pt p)

/-- The map to `ℍ` that unfolds the surface along the glued side `i`. -/
def fold (i : Fin 3) (p : pants) : ℍ := if 0 ≤ p.1.2.2 then pt p else refl i (pt p)

theorem mirB_mirB (b : Bool) (z : ℍ) : mirB b (mirB b z) = z := by cases b <;> simp [mirB, mir_mir]
theorem continuous_mirB (b : Bool) : Continuous (mirB b) := by
  cases b
  · exact continuous_id
  · exact continuous_mir

/-- the sign of the sheet -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

theorem isOpen_all {X : Type*} [TopologicalSpace X] (P : Fin 3 → Prop) {f : Fin 3 → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    IsOpen {x | ∀ l, P l → 0 < f l x} := by
  simp only [setOf_forall]
  exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (hf l)

theorem exists_sheetChart (b : Bool) (k : Fin 3) : ∃ e : OpenPartialHomeomorph pants HypHalf,
    e.source = {p | 0 < sgn b * p.1.2.2 ∧ ∀ l, l ≠ k → 0 < frz l (pt p)} ∧
    ∀ p ∈ e.source, (e p).1 = toHalf b k • sheet b p := by
  have hs : Continuous fun p : pants => p.1.2.2 := by fun_prop
  have hsg : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]
  have a1 : IsOpen {p : pants | 0 < sgn b * p.1.2.2 ∧ ∀ l, l ≠ k → 0 < frz l (pt p)} :=
    (isOpen_lt continuous_const (continuous_const.mul hs)).inter
      (isOpen_all (· ≠ k) fun l => (continuous_frz l).comp continuous_pt)
  have a2 : IsOpen {z | (∀ i, True → 0 < glz i (mirB b z)) ∧ ∀ l, l ≠ k → 0 < frz l (mirB b z)} :=
    (isOpen_all (fun _ => True) fun l => (continuous_glz l).comp (continuous_mirB b)).inter
      (isOpen_all (· ≠ k) fun l => (continuous_frz l).comp (continuous_mirB b))
  obtain ⟨e, he, he'⟩ := exists_chart (f := sheet b) (J := fun z => lft (sgn b) (mirB b z))
    ((continuous_lft _).comp (continuous_mirB b)) (toHalf b k) a1 a2
    (fun p _ => ((continuous_mirB b).comp continuous_pt).continuousAt) (by
      rintro p ⟨hp, hp'⟩
      have hne : p.1.2.2 ≠ 0 := by rintro h; rw [h] at hp; simp at hp
      simp only [sheet, mem_setOf_eq, mirB_mirB]
      refine ⟨⟨fun i _ => gl_pos_of_ne hne i, hp'⟩, ?_, ?_⟩
      · obtain ⟨c, hc, h⟩ := toHalf_spec b k (mirB b (pt p))
        rw [h, mirB_mirB, frz_pt]; exact mul_nonneg hc.le (p.2.2.1 k)
      · cases b <;> simp only [sgn, Bool.false_eq_true, if_false, if_true] at hp ⊢
        · exact lft_pt_pos (by linarith)
        · exact lft_pt_neg (by linarith)) (by
      rintro y ⟨h1', h2⟩ h3
      have h1 : ∀ i, 0 < glz i (mirB b y) := fun i => h1' i trivial
      obtain ⟨c, hc, h⟩ := toHalf_spec b k y
      rw [h] at h3
      have h4 : 0 ≤ frz k (mirB b y) := nonneg_of_mul_nonneg_right h3 hc
      have hm := lft_mem hsg (fun i => (h1 i).le) (fun i => by
        by_cases hi : i = k
        · rw [hi]; exact h4
        · exact (h2 i hi).le)
      refine ⟨hm, ⟨?_, ?_⟩, ?_⟩
      · change 0 < sgn b * (sgn b * √(prz (mirB b y)))
        have := Real.sqrt_pos.2 (prz_pos h1)
        rw [← mul_assoc]; rcases hsg with h | h <;> rw [h] <;> linarith
      · rw [pt_lft]; exact h2
      · rw [sheet, pt_lft, mirB_mirB])
  exact ⟨e, he, by rw [he]; exact he'⟩

theorem refl_refl (i : Fin 3) (z : ℍ) : refl i (refl i z) = z := by
  obtain ⟨N, _, k, _, _, _, _, h⟩ := refl_spec i z; exact h
theorem refl_eq {i : Fin 3} {z : ℍ} (h0 : glz i z = 0) : refl i z = z := by
  obtain ⟨N, _, k, _, _, _, h, _⟩ := refl_spec i z; exact h h0
theorem glz_refl_pos {i : Fin 3} {z : ℍ} : 0 < glz i (refl i z) ↔ glz i z < 0 := by
  obtain ⟨N, hN, k, hk, h, _, _, _⟩ := refl_spec i z
  constructor <;> intro h0
  · have := mul_pos h0 hN
    rw [h] at this; by_contra h1; push Not at h1; nlinarith
  · have : 0 < glz i (refl i z) * N := by rw [h]; nlinarith
    exact pos_of_mul_pos_left this hN.le
theorem frz_refl {i j : Fin 3} (hj : j ≠ i) (z : ℍ) : ∃ c > 0, frz j (refl i z) = c * frz j z := by
  obtain ⟨N, hN, k, hk, _, h, _, _⟩ := refl_spec i z
  exact ⟨k / N, by positivity, by field_simp; linear_combination h j hj⟩

theorem continuousAt_fold {i : Fin 3} {p : pants} (hp : ∀ j, j ≠ i → 0 < glz j (pt p)) : ContinuousAt (fold i) p := by
  have hs : Continuous fun p : pants => p.1.2.2 := by fun_prop
  have c2 : Continuous fun p => refl i (pt p) := (continuous_refl i).comp continuous_pt
  rcases lt_trichotomy p.1.2.2 0 with h | h | h
  · refine c2.continuousAt.congr ?_
    filter_upwards [hs.continuousAt.eventually (gt_mem_nhds h)] with q hq
    rw [fold, if_neg (not_le.2 hq)]
  · obtain ⟨j, hj⟩ := exists_gl_eq_zero h
    have hji : j = i := by by_contra hne; have := hp j hne; linarith
    have he : fold i p = pt p := by rw [fold, if_pos h.ge]
    rw [ContinuousAt, he]
    refine Tendsto.if' (continuous_pt.tendsto p) ?_
    have := c2.tendsto p
    rwa [refl_eq (hji ▸ hj)] at this
  · refine continuous_pt.continuousAt.congr ?_
    filter_upwards [hs.continuousAt.eventually (lt_mem_nhds h)] with q hq
    rw [fold, if_pos (le_of_lt hq)]

theorem exists_foldChart (i k : Fin 3) (hki : k ≠ i) : ∃ e : OpenPartialHomeomorph pants HypHalf,
    e.source = {p | (∀ j, j ≠ i → 0 < glz j (pt p)) ∧ ∀ l, l ≠ k → 0 < frz l (pt p)} ∧
    ∀ p ∈ e.source, (e p).1 = toHalf false k • fold i p := by
  classical
  let Q : Set ℍ := {z | (∀ j, j ≠ i → 0 < glz j z) ∧ ∀ l, l ≠ k → 0 < frz l z}
  have hQ : IsOpen Q := (isOpen_all (· ≠ i) continuous_glz).inter (isOpen_all (· ≠ k) continuous_frz)
  let J : ℍ → ℝ × ℝ × ℝ := fun z => if 0 ≤ glz i z then lft 1 z else lft (-1) (refl i z)
  have hJ : Continuous J := by
    refine Continuous.if_le (continuous_lft 1) ((continuous_lft (-1)).comp (continuous_refl i)) continuous_const
      (continuous_glz i) fun z hz => ?_
    rw [refl_eq hz.symm, lft, lft, prz_eq_zero hz.symm]; simp
  have hfr : ∀ z, 0 ≤ (toHalf false k • z).re ↔ 0 ≤ frz k z := fun z => by
    obtain ⟨c, hc, h⟩ := toHalf_spec false k z
    rw [h]; exact mul_nonneg_iff_of_pos_left hc
  have a2 : IsOpen {z | (0 ≤ glz i z → z ∈ Q) ∧ (glz i z ≤ 0 → refl i z ∈ Q)} := by
    rw [← isClosed_compl_iff]
    have : {z | (0 ≤ glz i z → z ∈ Q) ∧ (glz i z ≤ 0 → refl i z ∈ Q)}ᶜ =
        ({z | 0 ≤ glz i z} ∩ Qᶜ) ∪ ({z | glz i z ≤ 0} ∩ refl i ⁻¹' Qᶜ) := by
      ext z; simp only [mem_compl_iff, mem_setOf_eq, mem_union, mem_inter_iff, mem_preimage]; tauto
    rw [this]
    exact ((isClosed_le continuous_const (continuous_glz i)).inter hQ.isClosed_compl).union
      ((isClosed_le (continuous_glz i) continuous_const).inter (hQ.isClosed_compl.preimage (continuous_refl i)))
  obtain ⟨e, he, he'⟩ := exists_chart (f := fold i) hJ (toHalf false k)
    (V := {p | (∀ j, j ≠ i → 0 < glz j (pt p)) ∧ ∀ l, l ≠ k → 0 < frz l (pt p)}) (hQ.preimage continuous_pt) a2
    (fun p hp => continuousAt_fold hp.1) (by
      intro p hp
      have hgi : 0 ≤ glz i (pt p) := by rw [glz_pt]; exact p.2.1 i
      have hfk : 0 ≤ frz k (pt p) := by rw [frz_pt]; exact p.2.2.1 k
      rw [hfr]
      by_cases h : 0 ≤ p.1.2.2
      · rw [fold, if_pos h]
        refine ⟨⟨fun _ => hp, fun h0 => ?_⟩, hfk, ?_⟩
        · rw [refl_eq (le_antisymm h0 hgi)]; exact hp
        · simp only [J, if_pos hgi]; exact lft_pt_pos h
      · rw [fold, if_neg h]
        push Not at h
        have h1 : glz i (refl i (pt p)) < 0 := glz_refl_pos.1 (by rw [refl_refl]; exact gl_pos_of_ne h.ne i)
        refine ⟨⟨fun h0 => absurd h0 (not_le.2 h1), fun _ => by rw [refl_refl]; exact hp⟩, ?_, ?_⟩
        · obtain ⟨c, hc, h2⟩ := frz_refl hki (pt p)
          rw [h2]; exact mul_nonneg hc.le hfk
        · simp only [J, if_neg (not_le.2 h1), refl_refl]; exact lft_pt_neg h.le) (by
      rintro y ⟨h1, h2⟩ h3
      rw [hfr] at h3
      by_cases h : 0 ≤ glz i y
      · have hy := h1 h
        have hm : lft 1 y ∈ pants := lft_mem (Or.inl rfl) (fun j => by
          by_cases hj : j = i
          · rw [hj]; exact h
          · exact (hy.1 j hj).le) (fun l => by
          by_cases hl : l = k
          · rw [hl]; exact h3
          · exact (hy.2 l hl).le)
        have hJy : J y = lft 1 y := if_pos h
        rw [hJy]
        refine ⟨hm, by rw [mem_setOf_eq, pt_lft]; exact hy, ?_⟩
        rw [fold, if_pos, pt_lft]
        change 0 ≤ 1 * √(prz y); positivity
      · push Not at h
        have hy := h2 h.le
        have hg : 0 < glz i (refl i y) := glz_refl_pos.2 h
        have hm : lft (-1) (refl i y) ∈ pants := lft_mem (Or.inr rfl) (fun j => by
          by_cases hj : j = i
          · rw [hj]; exact hg.le
          · exact (hy.1 j hj).le) (fun l => by
          by_cases hl : l = k
          · obtain ⟨c, hc, h4⟩ := frz_refl hki y
            rw [hl, h4]; exact mul_nonneg hc.le h3
          · exact (hy.2 l hl).le)
        have hJy : J y = lft (-1) (refl i y) := if_neg (not_le.2 h)
        rw [hJy]
        refine ⟨hm, by rw [mem_setOf_eq, pt_lft]; exact hy, ?_⟩
        rw [fold, if_neg, pt_lft, refl_refl]
        change ¬ 0 ≤ -1 * √(prz (refl i y))
        have := Real.sqrt_pos.2 (prz_pos (z := refl i y) fun j => by
          by_cases hj : j = i
          · rw [hj]; exact hg
          · exact hy.1 j hj)
        linarith)
  exact ⟨e, he, by rw [he]; exact he'⟩

end PantsSurface

namespace PantsSurface

/-- a chart on an open sheet -/
def IsSheetChart (b : Bool) (k : Fin 3) (e : OpenPartialHomeomorph pants HypHalf) : Prop :=
  e.source = {p | 0 < sgn b * p.1.2.2 ∧ ∀ l, l ≠ k → 0 < frz l (pt p)} ∧ ∀ p ∈ e.source, (e p).1 = toHalf b k • sheet b p

/-- a chart around the glued side `i` -/
def IsFoldChart (i k : Fin 3) (e : OpenPartialHomeomorph pants HypHalf) : Prop :=
  e.source = {p | (∀ j, j ≠ i → 0 < glz j (pt p)) ∧ ∀ l, l ≠ k → 0 < frz l (pt p)} ∧
    ∀ p ∈ e.source, (e p).1 = toHalf false k • fold i p

/-- the atlas -/
def atl : Set (OpenPartialHomeomorph pants HypHalf) :=
  {e | (∃ b k, IsSheetChart b k e) ∨ ∃ i k, k ≠ i ∧ IsFoldChart i k e}

theorem continuous_s : Continuous fun p : pants => p.1.2.2 := by fun_prop

theorem germ_pos {e : OpenPartialHomeomorph pants HypHalf} (he : e ∈ atl) {p : pants} (hp : p ∈ e.source) (h : 0 < p.1.2.2) :
    ∃ g : PSL(2, ℝ), ∀ᶠ q in 𝓝 p, (e q).1 = g • pt q := by
  have hs := continuous_s.continuousAt.eventually (lt_mem_nhds h)
  have hso := e.open_source.mem_nhds hp
  rcases he with ⟨b, k, h1, h2⟩ | ⟨i, k, -, h1, h2⟩
  · cases b
    · exact ⟨_, by filter_upwards [hso] with q hq; exact h2 q hq⟩
    · rw [h1] at hp
      have := hp.1
      simp only [sgn, if_true] at this; linarith
  · refine ⟨toHalf false k, ?_⟩
    filter_upwards [hso, hs] with q hq hq'
    rw [h2 q hq, fold, if_pos (le_of_lt hq')]

theorem germ_neg {e : OpenPartialHomeomorph pants HypHalf} (he : e ∈ atl) {p : pants} (hp : p ∈ e.source) (h : p.1.2.2 < 0) :
    ∃ g : PSL(2, ℝ), ∀ᶠ q in 𝓝 p, (e q).1 = g • mir (pt q) := by
  have hs := continuous_s.continuousAt.eventually (gt_mem_nhds h)
  have hso := e.open_source.mem_nhds hp
  rcases he with ⟨b, k, h1, h2⟩ | ⟨i, k, -, h1, h2⟩
  · cases b
    · rw [h1] at hp
      have := hp.1
      simp only [sgn, Bool.false_eq_true, if_false] at this; linarith
    · exact ⟨_, by filter_upwards [hso] with q hq; exact h2 q hq⟩
  · refine ⟨toHalf false k * turn i, ?_⟩
    filter_upwards [hso, hs] with q hq hq'
    rw [h2 q hq, fold, if_neg (not_le.2 hq'), refl, mul_smul]

theorem germ_zero {e : OpenPartialHomeomorph pants HypHalf} (he : e ∈ atl) {p : pants} (hp : p ∈ e.source) (h : p.1.2.2 = 0)
    {i : Fin 3} (hi : glz i (pt p) = 0) : ∃ g : PSL(2, ℝ), ∀ᶠ q in 𝓝 p, (e q).1 = g • fold i q := by
  have hso := e.open_source.mem_nhds hp
  rcases he with ⟨b, k, h1, h2⟩ | ⟨j, k, -, h1, h2⟩
  · rw [h1] at hp
    have := hp.1
    rw [h] at this; simp at this
  · have hij : i = j := by
      by_contra hne
      rw [h1] at hp
      have := hp.1 i hne; linarith
    subst hij
    exact ⟨_, by filter_upwards [hso] with q hq; exact h2 q hq⟩

/-- **A pair of pants with a hyperbolic metric with geodesic boundary**: two copies of a right-angled hexagon, glued along
three alternate sides. The charts are the inclusion of one copy, its composition with `z ↦ −z̄` on the other, and the
unfoldings along the three glued sides. -/
def pantsStructure : GeodesicBoundaryStructure pants where
  atlas := atl
  cover p := by
    have h1 := p.2.1
    have h2 := p.2.2.1
    by_cases h : p.1.2.2 = 0
    · obtain ⟨i, hi⟩ := exists_gl_eq_zero h
      rw [glz_pt] at hi
      obtain ⟨k, hki, hk⟩ := exists_side' h1 h2 hi
      obtain ⟨e, he, he'⟩ := exists_foldChart i k hki
      refine ⟨e, Or.inr ⟨i, k, hki, he, he'⟩, ?_⟩
      rw [he]
      exact ⟨fun j hj => by rw [glz_pt]; exact gl_ne h1 h2 hj.symm hi, fun l hl => by rw [frz_pt]; exact hk l hl⟩
    · obtain ⟨k, hk⟩ := exists_side h1 h2
      obtain ⟨b, hb⟩ : ∃ b, 0 < sgn b * p.1.2.2 := by
        rcases lt_or_gt_of_ne h with h | h
        · exact ⟨true, by simp only [sgn, if_true]; linarith⟩
        · exact ⟨false, by simp only [sgn, Bool.false_eq_true, if_false]; linarith⟩
      obtain ⟨e, he, he'⟩ := exists_sheetChart b k
      refine ⟨e, Or.inl ⟨b, k, he, he'⟩, ?_⟩
      rw [he]
      exact ⟨hb, fun l hl => by rw [frz_pt]; exact hk l hl⟩
  compat e he e' he' p hp hp' := by
    have key : ∀ f : pants → ℍ, (∃ g : PSL(2, ℝ), ∀ᶠ q in 𝓝 p, (e q).1 = g • f q) →
        (∃ g : PSL(2, ℝ), ∀ᶠ q in 𝓝 p, (e' q).1 = g • f q) → ∃ g : PSL(2, ℝ), ∀ᶠ q in 𝓝 p, (e' q).1 = g • (e q).1 := by
      rintro f ⟨g, hg⟩ ⟨g', hg'⟩
      exact ⟨g' * g⁻¹, by filter_upwards [hg, hg'] with q h1 h2; rw [h1, h2, mul_smul, inv_smul_smul]⟩
    rcases lt_trichotomy p.1.2.2 0 with h | h | h
    · exact key _ (germ_neg he hp h) (germ_neg he' hp' h)
    · obtain ⟨i, hi⟩ := exists_gl_eq_zero h
      exact key _ (germ_zero he hp h hi) (germ_zero he' hp' h hi)
    · exact key _ (germ_pos he hp h) (germ_pos he' hp' h)

/-- A point is on the boundary iff it is on one of the sides `fr k = 0`. -/
theorem mem_bdry_of {p : pants} {k : Fin 3} (hk : fr k p.1.1 p.1.2.1 = 0) (hs : 0 < p.1.2.2) :
    p ∈ pantsStructure.bdry := by
  obtain ⟨e, he, he'⟩ := exists_sheetChart false k
  have hp : p ∈ e.source := by
    rw [he]
    exact ⟨by simpa [sgn] using hs, fun l hl => by rw [frz_pt]; exact fr_ne p.2.1 p.2.2.1 hl.symm hk⟩
  refine ⟨e, Or.inl ⟨false, k, he, he'⟩, hp, ?_⟩
  obtain ⟨c, -, h⟩ := toHalf_spec false k (sheet false p)
  rw [he' p hp, h, sheet, mirB_mirB, frz_pt, hk, mul_zero]

/-- the point `(1, 9)` of the hexagon, on the side `fr 1` -/
def bdryPt : pants := ⟨(1, 9, √740), fun i => by fin_cases i <;> norm_num [gl], fun i => by fin_cases i <;> norm_num [fr], by
  change √740 ^ 2 = prd 1 9
  rw [Real.sq_sqrt (by norm_num)]; norm_num [prd, gl]⟩

theorem bdryPt_mem : bdryPt ∈ pantsStructure.bdry :=
  mem_bdry_of (k := 1) (by change (9 : ℝ) - 9 = 0; norm_num) (Real.sqrt_pos.2 (by norm_num))

/-- **An instance of the data of l.3182–3187**, with `μ_l = μ_r`. -/
def pantsSurfacePair : SurfacePair pants where
  left := pantsStructure
  right := pantsStructure
  sameOrientation := pantsStructure.sameOrientation_refl
  bdry_nonempty := ⟨bdryPt, bdryPt_mem⟩
  length_eq _ _ := rfl

/-- A boundary component of the pair of pants, with its positive length. -/
theorem exists_length_pos : ∃ C, pantsSurfacePair.left.IsBoundaryComponent C ∧ 0 < pantsSurfacePair.left.length C := by
  haveI := pantsStructure.locPathConnectedSpace
  haveI : PathConnectedSpace pants := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hC : pantsStructure.IsBoundaryComponent (connectedComponentIn pantsStructure.bdry bdryPt) := ⟨_, bdryPt_mem, rfl⟩
  obtain ⟨γ, hγ⟩ := hC.exists_isBoundaryLoop bdryPt
  obtain ⟨h, hh⟩ := pantsStructure.exists_isHolonomy bdryPt
  exact ⟨_, hC, (hh.trSq_eq hC hγ).1⟩

/-- **The theorem on the instance**: all its hypotheses hold for the pair of pants, the input by
`GX.hyperbolicHolonomyInput`; without it, `GX.PantsSurface.exists_spacetime_pants`. -/
theorem exists_singularSpacetime_pants (hI : HyperbolicHolonomyInput.{0}) (s₀ : pants) :
    ∃ D : HolonomyPair (FundamentalGroup pants s₀) pantsSurfacePair.left.BoundaryComponent, Nonempty D.SingularSpacetime := by
  obtain ⟨D, -, -, -, -, h⟩ := pantsSurfacePair.exists_holonomy_singularSpacetime hI s₀
  exact ⟨D, h⟩

end PantsSurface
end GX
