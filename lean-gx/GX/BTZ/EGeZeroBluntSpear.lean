import GX.BTZ.EGeZeroSpears
import GX.BTZ.EGeZeroExtensions
import GX.BTZ.IsomStrong
import GX.BTZ.E0Class
import Causal.CompactSlabs
import Causal.Remarks.SingularBTZMaximal.Rays

/-!
# btz § 2.1, l.693: the blunt spear neighbourhood in which a Cauchy surface is a graph, for every `𝔼_{>0}`-manifold

Target `T-btz-egezero-blunt-lemma` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`, l.693–701. 0 `sorry`, standard axioms. Row:

* **`btzlem:blunt_spear_neighborhood`**, in a corrected form (DEC-366), « smooth » being false as printed: `btzlem_blunt_spear_neighborhood`, massive lines
  included, no hypothesis added; readings below.
  `btzlem_blunt_spear_neighborhood_smooth`: `Σ` smooth and spacelike, `τ_Σ` smooth, as printed.
  `exists_radius`: every small radius, one function `τ_Σ`, and `τ_Σ → +∞` at the axis.

> Let $M$ be a globally hyperbolic  $\mass{>0}$-manifold, let $\Sigma$ be Cauchy-surface of $M$ and let $\phi_0: \mathcal S_0\rightarrow \mass{0}$ be a
> blunt spear neighborhood in $M$. Then, there exists a blunt spear neighborhood $\phi:\mathcal S \rightarrow \Reg(\mass{0})$ such that
> $\mathcal S\subset \mathcal S_0$, $\phi = \phi_{0|\mathcal S}$ and $\inf(\phi(\S))=\inf(\phi(\S_0))$; $\Sigma\cap \mathcal S$ lie in the shaft of
> $\mathcal S$ and $\phi(\Sigma\cap \mathcal S)\subset \Reg(\mass{0})$ is the graph of a smooth function
> $\tau_\Sigma: \mathbb D_R^*\rightarrow \RR_+^*$. (l.694–700)

## Hypothesis checklist

| paper | here |
|---|---|
| `M` a globally hyperbolic `𝔼_{>0}`-manifold | ✓ `IsSpacetime C`, `C.GloballyHyperbolic`, `IsEManifold M {β \| 0 < β}`; not asked connected |
| `Σ` a Cauchy surface | ✓ `C.IsCauchySurface Sig`, topological |
| `φ₀ : 𝒮₀ → 𝔼₀` a blunt spear neighbourhood | ✓ any singular isomorphism `φ₀ : 𝒮₀ ≃ₜ bspear v R`, `R > 0`, the definition of l.621–629 (`exists_iso`); `φ₀⁻¹` is not asked to extend to a neighbourhood of the blunt spear |
| `φ : 𝒮 → reg(𝔼₀)` a blunt spear neighbourhood | ✓ `IsReduction.isBluntSpearNbhd`, `.isSingIso` |
| `𝒮 ⊂ 𝒮₀`, `φ = φ₀` on `𝒮` | ✓ `.subset`, `.eq` |
| `inf(φ(𝒮)) = inf(φ₀(𝒮₀))` | ✓ `.isInf`: the infimum for the causal order of `𝔼₀` (`IsInf`, unique by `IsInf.unique`), the vertex for both |
| « `Σ ∩ 𝒮` lie in the shaft of `𝒮` » | ⚠ `.shaft`: `τ > v + R'/2`, above the rim of the head, as DEC-116 (c). With the shaft of l.617, `r = R'`, it is false: `trace_not_subset_shaft`. The other true sense, `Σ` meets the boundary of `𝒮` in the shaft only: `trace_boundary` |
| « the graph of a function `τ_Σ : 𝔻*_R → ℝ₊*` » | ✓ `.graph`, over `0 < r ≤ R'`, `R'` the radius of `𝒮`; positive (`.pos`), for the given `φ₀`, with no change of `v` |
| « smooth » | ⚠ corrected (DEC-366): false as printed, even for a real analytic `Σ`: `exists_nonsmooth`. `.continuousOn`: continuous, for every `Σ`, as DEC-125 (c); `.contDiffAt`: `C^n`, `1 ≤ n ≤ ω`, at the points where `Σ` is a `C^n` spacelike surface; so `τ_Σ` is `C^n` if `Σ` is one (`btzlem_blunt_spear_neighborhood_smooth`) |

## The proof

`Φ = φ₀⁻¹`, read in the coordinates `(τ, r e^{iθ})` (`IsPar`). It is a chart on the interior of the blunt spear only.

1. `IsPar.le`: the relation of `𝔼₀` between two points of the blunt spear holds in `M`. In the interior, a chart; on the head and the shaft, a limit along
   the dilations `slide`, the relation of `M` being closed.
2. `IsPar.noLimit_vertical`: a vertical null ray has no end `q` in `M`. Near `q`, massive or not, there is a function that in flat charts is the first coordinate
   (for a massive point, the `t` of `𝔼_α`); along the ray it is affine and not constant (`exists_time`).
3. `IsPar.unbounded`: no point of `M` is below all the points of level `f = τ - r/2 > a`. If there were one, the in-falling rays of level `b > a` would have ends
   `q b`, increasing with `b`; at a `b` where a time function of `q b` is continuous, `Φ` would have a limit at `(b, 0)`, and this limit would be of type `0`
   (`noLimit_axis`, by `GX.IsomStrong.isom_strong_index`: parabolic is not elliptic).
4. `IsPar.exists_mem`: so `Σ` has points of any level in the blunt spear; `IsPar.low`: near the axis, the points of level `≤ K` are strictly below `Σ`.
5. `IsPar.exists_graph`: each vertical ray meets `Σ` once; continuity; `τ_Σ → +∞`.

It is not « essentially the same » proof as l.685's (l.721), which starts from the vertex, a point of `I⁻(Σ)`; here the vertex is not in `M`.

## SCOPE (disclosed)

* `M` is an `𝔼_{>0}`-manifold, and this is used: in `𝔼₀` itself, for the regular part of a spear whose vertex is above `Σ`, a small `𝒮` does not
  meet `Σ` (by hand).
* « smooth » needs `Σ` spacelike, not only smooth: `exists_nonsmooth`, `Σ = {r = e^{-τ}(1 + (sin τ + cos τ)/2)}` in `reg(𝔼₀)`. Its tangent plane is
  light-like, and contains `∂_τ`, along circles of radii that tend to `0`, so no choice of `𝒮` avoids them. In `btzlem:add_BTZ_param` (l.685) « smooth »
  is enough for `Σ`, because of its point on the axis.
* The conclusion is the definition of l.621–629, with no extension of `φ⁻¹`, since none is given for `φ₀` (DEC-361 (b)).
* The manifold of `exists_instance`, which has a massive line, is not connected; that of `exists_nonsmooth` is `reg(𝔼₀)`.
* `inv_isOpenEmbedding`, `isSingIso_shrink` are from the first audit of `GX/BTZ/EGeZeroSpears.lean`, `contDiffAt_implicit` is that of `EGeZeroAddParam`
  (`T-btz-egezero-add-param`); they are kept here in this namespace.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real ContDiff

namespace EGeZeroBluntSpear

open EGeZeroBridge EGeZeroCausality EGeZeroSpears IsomFamily SingSubmanifold

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u

attribute [local instance] causalStr

/-! ## 1. In `𝔼₀` -/

section Model

/-- The dilation of ratio `1 - ε` centred at `(v, 0)`, followed by the translation by `ε` along the axis. -/
noncomputable def slide (v ε : ℝ) (x : E0) : E0 := (v + (1 - ε) * (x.1 - v) + ε, ((1 - ε : ℝ) : ℂ) * x.2)

theorem rad_slide {v ε : ℝ} (h1 : ε ≤ 1) (x : E0) : E0.rad (slide v ε x) = (1 - ε) * E0.rad x := by
  simp only [slide, E0.rad, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1)]

/-- The dilations keep the causal relation of `𝔼₀`. -/
theorem le_slide {v ε : ℝ} (h1 : ε ≤ 1) {x y : E0} (h : E0.Le x y) : E0.Le (slide v ε x) (slide v ε y) := by
  obtain ⟨θ₁, θ₂, p1, p2, h2, h3, h4⟩ := E0.le_iff_closed.1 h
  have hε : 0 ≤ 1 - ε := sub_nonneg.2 h1
  have hp : ∀ {x : E0} {θ : ℝ}, E0.Polar x θ → E0.Polar (slide v ε x) θ := fun {x θ} hx => by
    show _ = _
    rw [rad_slide h1]
    show ((1 - ε : ℝ) : ℂ) * x.2 = _
    rw [show x.2 = _ from hx]; push_cast; ring
  refine E0.le_iff_closed.2 ⟨θ₁, θ₂, hp p1, hp p2, ?_, ?_, ?_⟩
  · simp only [slide]; nlinarith
  · rw [rad_slide h1, rad_slide h1]; exact mul_le_mul_of_nonneg_left h3 hε
  · rw [rad_slide h1, rad_slide h1]
    simp only [slide]
    have := mul_le_mul_of_nonneg_left h4 (sq_nonneg (1 - ε))
    nlinarith

/-- The interior `{v < τ - r/2, 0 < r < R}` of a blunt spear, in the printed coordinates. -/
def inn (v R : ℝ) : Set E0 := {x | v < E0.fcoord x ∧ 0 < E0.rad x ∧ E0.rad x < R}

theorem isOpen_inn (v R : ℝ) : IsOpen (inn v R) :=
  (isOpen_lt continuous_const E0.continuous_fcoord).inter
    ((isOpen_lt continuous_const E0.continuous_rad).inter (isOpen_lt E0.continuous_rad continuous_const))

theorem inn_subset (v R : ℝ) : inn v R ⊆ E0BluntSpear.bspear v R := fun _ h => ⟨h.1.le, h.2.1, h.2.2.le⟩

theorem slide_mem_inn {v R ε : ℝ} (hε : 0 < ε) (h1 : ε < 1) {x : E0} (hx : x ∈ E0BluntSpear.bspear v R) :
    slide v ε x ∈ inn v R := by
  obtain ⟨a, b, c⟩ := hx
  have h2 : 0 < 1 - ε := sub_pos.2 h1
  refine ⟨?_, ?_, ?_⟩
  · rw [E0.fcoord, rad_slide h1.le]
    rw [E0.fcoord] at a
    simp only [slide]; nlinarith
  · rw [rad_slide h1.le]; exact mul_pos h2 b
  · rw [rad_slide h1.le]; nlinarith

theorem tendsto_slide (v : ℝ) (x : E0) : Tendsto (fun ε => slide v ε x) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous fun ε => slide v ε x := by unfold slide; fun_prop
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h0 : slide v 0 x = x := by simp [slide]
  rwa [h0] at h

/-- In the interior of a blunt spear the relation of `𝔼₀` is that of the interior. -/
theorem le_inn {v R : ℝ} {x y : E0} (hx : x ∈ inn v R) (hy : y ∈ inn v R) (h : E0.Le x y) :
    E0.causality.le ⟨inn v R, isOpen_inn v R⟩ x y := by
  set v' := min (E0.fcoord x) (E0.fcoord y)
  set R' := max (E0.rad x) (E0.rad y)
  have hv : v < v' := lt_min hx.1 hy.1
  have hR : R' < R := max_lt hx.2.2 hy.2.2
  refine E0BluntSpear.le_of_le_top_of_mem_bspear (v := v') (R := R')
    (fun z (hz : z ∈ E0BluntSpear.bspear v' R') => show z ∈ inn v R from ⟨hv.trans_le hz.1, hz.2.1, hz.2.2.trans_lt hR⟩)
    ⟨min_le_left _ _, hx.2.1, le_max_left _ _⟩ ⟨min_le_right _ _, hy.2.1, le_max_right _ _⟩ (E0.le_top_iff.2 h)

/-- The point of level `b` and radius `s` on the null ray `θ = 0`. -/
noncomputable def pt (b s : ℝ) : E0 := (b + s / 2, (s : ℂ))

theorem rad_pt (b : ℝ) {s : ℝ} (hs : 0 ≤ s) : E0.rad (pt b s) = s := by
  simp only [pt, E0.rad, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]

theorem fcoord_pt (b : ℝ) {s : ℝ} (hs : 0 ≤ s) : E0.fcoord (pt b s) = b := by
  rw [E0.fcoord, rad_pt b hs]; simp [pt]

theorem pt_mem {v R b s : ℝ} (hb : v < b) (hs : 0 < s) (hsR : s < R) : pt b s ∈ inn v R :=
  ⟨by rw [fcoord_pt b hs.le]; exact hb, by rw [rad_pt b hs.le]; exact hs, by rw [rad_pt b hs.le]; exact hsR⟩

theorem pt_le (b : ℝ) {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') : E0.Le (pt b s) (pt b s') := by
  have := E0BluntSpear.le_infall (a := b) (u := 1) norm_one hs h
  simpa [pt] using this

/-- Points off the axis and near it are below the points of a higher level. -/
theorem eventually_le {b : ℝ} {y : E0} (hy : 0 < E0.rad y) (hb : b < E0.fcoord y) : ∀ᶠ x in 𝓝 ((b, 0) : E0), E0.Le x y := by
  have h1 : ContinuousAt (fun x : E0 => E0.fcoord y - E0.fcoord x - 4 * π ^ 2 * E0.rad x) ((b, 0) : E0) := by
    have := E0.continuous_fcoord; have := E0.continuous_rad; fun_prop
  have h2 : ContinuousAt (fun x : E0 => E0.rad y / 2 - E0.rad x) ((b, 0) : E0) := by
    have := E0.continuous_rad; fun_prop
  filter_upwards [h1.eventually (eventually_gt_nhds (b := 0) (by simp [E0.rad, E0.fcoord] at hb ⊢; linarith)),
    h2.eventually (eventually_gt_nhds (b := 0) (by simp [E0.rad] at hy ⊢; exact hy))] with x a1 a2
  exact E0BluntSpear.le_of_small_rad (by linarith) (by linarith)

/-- `τ ↦ (τ, z)` is future causal. -/
theorem le_vert (z : ℂ) {s t : ℝ} (h : s ≤ t) : E0.Le ((s, z) : E0) (t, z) := E0.le_top_iff.1 (E0Spear.le_vertical_top h)

end Model

/-! ## 2. The inverse of the isomorphism of a blunt spear neighbourhood -/

section Par

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- The interior of a blunt spear, in `𝔼₀`. -/
def innO (v R : ℝ) : Opens Mod0 := ⟨co ⁻¹' inn v R, (isOpen_inn v R).preimage co.continuous⟩

/-- `Φ` is the inverse of the isomorphism of a blunt spear neighbourhood, in the printed coordinates: continuous and injective on the blunt spear,
an a.e. morphism and an open embedding on its interior. -/
structure IsPar (v R : ℝ) (Φ : E0 → M) : Prop where
  pos : 0 < R
  cont : ContinuousOn Φ (E0BluntSpear.bspear v R)
  inj : InjOn Φ (E0BluntSpear.bspear v R)
  mor : IsAEMorphism 𝐆 𝐗 (fun w : innO v R => Φ (co w))
  emb : IsOpenEmbedding (fun w : innO v R => Φ (co w))

variable {v R : ℝ} {Φ : E0 → M}

theorem inn_nonempty (v : ℝ) {R : ℝ} (hR : 0 < R) : (inn v R).Nonempty := ⟨pt (v + 1) (R / 2), pt_mem (by linarith) (by linarith) (by linarith)⟩

theorem IsPar.exists_chart (h : IsPar v R Φ) : ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart none e ∧ e.target = inn v R ∧
    ∀ x ∈ inn v R, e.symm x = Φ x := by
  obtain ⟨x₀, hx₀⟩ := inn_nonempty v h.pos
  obtain ⟨e, he, -, ht, h1⟩ := exists_chart_of_map h.mor h.emb ⟨co.symm x₀, show co (co.symm x₀) ∈ inn v R by rwa [co.apply_symm_apply]⟩
  refine ⟨e, he, ?_, fun x hx => ?_⟩
  · rw [ht]; ext x
    show co (co.symm x) ∈ inn v R ↔ _
    rw [co.apply_symm_apply]
  · have h2 := (h1 ⟨co.symm x, show co (co.symm x) ∈ inn v R by rwa [co.apply_symm_apply]⟩).2
    simpa only [co.apply_symm_apply] using h2

/-- **The relation of `𝔼₀` between two points of the blunt spear, its boundary included, holds in `M`.** In the interior `φ⁻¹` is a chart; on the boundary, a limit. -/
theorem IsPar.le (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (h : IsPar v R Φ) {x y : E0} (hx : x ∈ E0BluntSpear.bspear v R)
    (hy : y ∈ E0BluntSpear.bspear v R) (hxy : E0.Le x y) : C.le ⊤ (Φ x) (Φ y) := by
  haveI := hM.t2
  obtain ⟨e, he, ht, hs⟩ := h.exists_chart
  have key : ∀ x ∈ inn v R, ∀ y ∈ inn v R, E0.Le x y → C.le ⊤ (Φ x) (Φ y) := fun x hx y hy hxy => by
    rw [← hs x hx, ← hs y hy]
    exact le_of_chart hM he (O := ⟨inn v R, isOpen_inn v R⟩) ht.ge hx hy (le_inn hx hy hxy)
  have hlim : ∀ x ∈ E0BluntSpear.bspear v R, Tendsto (fun ε => Φ (slide v ε x)) (𝓝[>] 0) (𝓝 (Φ x)) := fun x hx => by
    refine (h.cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_slide v x, ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε using inn_subset _ _ (slide_mem_inn hε.1 hε.2 hx)
  refine (hG.isClosed_le (singularFlatAxioms hM).tarentin).mem_of_tendsto ((hlim x hx).prodMk_nhds (hlim y hy)) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  exact key _ (slide_mem_inn hε.1 hε.2 hx) _ (slide_mem_inn hε.1 hε.2 hy) (le_slide hε.2.le hxy)

/-- A chart into `𝔼_a`, near a point off the axis, followed by the flat chart of `𝔼_a`. -/
theorem chart_flat {a : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart a e) {m : M} (hm : m ∈ e.source) (h0 : (e m).2 ≠ 0) :
    ∃ c ∈ aeAtlas 𝐆 𝐗 M, m ∈ c.source ∧ ∃ g : 𝐆, ∀ᶠ m' in 𝓝 m, c m' = g • flat a (e m) (e m') := by
  set S : Opens M := ⟨e.source, e.open_source⟩ with hS
  set f : S → EAll a := fun y => (eCoord a).symm (e y) with hf
  have ho : IsOpenEmbedding f := by
    refine (eCoord a).symm.isOpenEmbedding.comp ?_
    exact e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding
  set s : S := ⟨m, hm⟩
  have hfs : eCoord a (f s) = e m := (eCoord a).apply_symm_apply _
  have h0' : (eCoord a (f s)).2 ≠ 0 := by rw [hfs]; exact h0
  have hsR : s ∈ Reg 𝐆 𝐗 S := by
    rw [reg_opensSingular]; exact (he.mem_reg_iff hm).2 (mem_reg_of_ne_zero h0')
  obtain ⟨c₀, hc₀, c', hc', h1, h2, g, hg⟩ := exists_charts he ho hsR
  obtain ⟨c₁, hc₁, c, hc, h3, h4, g', hg'⟩ := exists_charts (isAEMorphism_opensSingular_val S) S.isOpen.isOpenEmbedding_subtypeVal hsR
  obtain ⟨k, hk⟩ := eventually_chart_eq hc₀ hc₁ h1 h3
  obtain ⟨g₂, hg₂⟩ := flat_chart h0' hc' h2
  refine ⟨c, hc, h4, g' * k * g⁻¹ * g₂⁻¹, ?_⟩
  rw [show 𝓝 m = map (Subtype.val : S → M) (𝓝 s) from (S.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq s).symm, eventually_map]
  filter_upwards [hg, hg', hk, ho.continuous.continuousAt.eventually hg₂] with y a1 a2 a3 a4
  rw [hfs, show eCoord a (f y) = e y from (eCoord a).apply_symm_apply _, a1] at a4
  rw [a4, a2, a3, mul_smul, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]

/-- Near a point of the interior, `Φ` in a flat chart of `M`. -/
theorem IsPar.charts (h : IsPar v R Φ) {x : E0} (hx : x ∈ inn v R) :
    ∃ c ∈ aeAtlas 𝐆 𝐗 M, Φ x ∈ c.source ∧ ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, c (Φ y) = g • flat none x y := by
  obtain ⟨e, he, ht, hs⟩ := h.exists_chart
  have hxt : x ∈ e.target := ht ▸ hx
  obtain ⟨c, hc, h1, g, hg⟩ := chart_flat he (e.map_target hxt) (by rw [e.right_inv hxt]; exact E0.rad_pos.1 hx.2.1)
  rw [hs x hx] at h1
  refine ⟨c, hc, h1, g, ?_⟩
  filter_upwards [(e.continuousAt_symm hxt).eventually hg, e.open_target.mem_nhds hxt] with y h2 h3
  rw [hs y (ht ▸ h3)] at h2
  rw [h2, e.right_inv hxt, ← hs y (ht ▸ h3), e.right_inv h3]

theorem IsPar.mem_reg (h : IsPar v R Φ) {x : E0} (hx : x ∈ inn v R) : Φ x ∈ Reg 𝐆 𝐗 M := by
  obtain ⟨c, hc, h1, -⟩ := h.charts hx
  exact mem_support.2 ⟨c, hc, h1⟩

end Par

/-! ## 3. The vertical null rays have no end -/

section Vertical

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {v R : ℝ} {Φ : E0 → M}

/-- An isometry gives to the null vector `∂_τ` a time component that is not `0`. -/
theorem fst_linear_ne_zero (g : 𝐆) : ((g.1 : 𝐗 ≃ᵃ[ℝ] 𝐗).linear (btzPaperDev (1, 0, 0))).1 ≠ 0 := by
  intro h
  have h1 : Causal.Flat.minkQ ((g.1 : 𝐗 ≃ᵃ[ℝ] 𝐗).linear (btzPaperDev (1, 0, 0))) = 0 := by
    rw [Causal.Flat.minkQ_isom_linear]
    simp [Causal.Flat.minkQ, btzPaperDev, EuclideanSpace.norm_sq_eq]
  have h2 := Causal.Flat.eq_zero_of_fst_eq_zero h h1.le
  rw [LinearEquiv.map_eq_zero_iff] at h2
  have h3 := congrArg Prod.fst h2
  simp [btzPaperDev] at h3

/-- The developing map of `𝔼₀` along a vertical line. -/
theorem dev_add (τ r s : ℝ) : btzPaperDev (τ + s, r, 0) = btzPaperDev (τ, r, 0) + s • btzPaperDev (1, 0, 0) := by
  simp only [btzPaperDev]
  refine Prod.ext (by simp) ?_
  ext i; fin_cases i <;> (simp; try ring)

/-- The first coordinate of an isometry, along a vertical line in the flat chart of `𝔼₀`, is affine with slope not `0`. -/
theorem exists_affine (g : 𝐆) {t : ℝ} {z : ℂ} (hz : z ≠ 0) :
    ∃ α β : ℝ, β ≠ 0 ∧ ∀ s : ℝ, (g • flat none ((t, z) : ℝ × ℂ) (s, z)).1 = α + s * β := by
  refine ⟨(g • btzPaperDev (0, ‖z‖, 0)).1, _, fst_linear_ne_zero g, fun s => ?_⟩
  have h1 : flat none ((t, z) : ℝ × ℂ) (s, z) = btzPaperDev (0, ‖z‖, 0) + s • btzPaperDev (1, 0, 0) := by
    show btzPaperDev (s, ‖z‖, Complex.arg (z / z)) = _
    rw [div_self hz, Complex.arg_one, show ((s, ‖z‖, 0) : ℝ × ℝ × ℝ) = (0 + s, ‖z‖, 0) by simp]
    exact dev_add 0 ‖z‖ s
  rw [h1, IsomStrong.isom_smul_eq, IsomStrong.isom_smul_eq g (btzPaperDev (0, ‖z‖, 0)), map_add, map_smul]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  ring

/-- **Near each point of an `𝔼_{>0}`-manifold, massive or regular, there is a time coordinate**: a function that is, near each regular point, the
first coordinate of a flat chart. For a massive point it is the `t` of `𝔼_α`. -/
theorem exists_time (hM : IsSpacetime C) (hP : BTZType.IsEManifold M {β | 0 < β}) (q : M) : ∃ (H : M → ℝ), ContinuousAt H q ∧
    ∀ᶠ m in 𝓝 q, m ∈ Reg 𝐆 𝐗 M → ∃ c ∈ aeAtlas 𝐆 𝐗 M, m ∈ c.source ∧ ∃ g : 𝐆, ∀ᶠ m' in 𝓝 m, H m' = (g • c m').1 := by
  haveI := hM.isEManifold.locallyConnectedSpace
  by_cases hq : q ∈ Reg 𝐆 𝐗 M
  · obtain ⟨c, hc, hqc⟩ := mem_support.1 hq
    refine ⟨fun m => (c m).1, continuous_fst.continuousAt.comp (c.continuousAt hqc), ?_⟩
    filter_upwards [c.open_source.mem_nhds hqc] with m hm _
    exact ⟨c, hc, hm, 1, Eventually.of_forall fun m' => by rw [one_smul]⟩
  · obtain ⟨α, hα, hqα⟩ := hP q hq
    obtain ⟨e, ⟨a, he⟩, hqe⟩ := IsEGeZeroManifold.exists_chart hM.isEManifold q
    have h1 : alpha a = α := (hasType_of_isEChart he hqe).unique hq hqα
    have ha : a ≠ twoPi := by
      rintro rfl
      refine hq ((he.mem_reg_iff hqe).2 ?_)
      rw [reg_twoPi]; trivial
    obtain _ | θ := a
    · exact absurd h1 (ne_of_lt hα)
    refine ⟨fun m => (e m).1, continuous_fst.continuousAt.comp (e.continuousAt hqe), ?_⟩
    filter_upwards [e.open_source.mem_nhds hqe] with m hm hmR
    obtain ⟨c, hc, hmc, g, hg⟩ := chart_flat he hm fun h0 => (he.mem_sing_iff ha hm).2 h0 hmR
    refine ⟨c, hc, hmc, g⁻¹, ?_⟩
    filter_upwards [hg] with m' hm'
    rw [hm', inv_smul_smul]; rfl

/-- **A vertical null ray of the blunt spear has no end in `M`**, neither at a regular point nor at a massive one: in the coordinates of a chart at
the end its time would be an affine function that is not constant. -/
theorem IsPar.noLimit_vertical (hM : IsSpacetime C) (hP : BTZType.IsEManifold M {β | 0 < β}) (h : IsPar v R Φ) {z : ℂ} (hz0 : 0 < ‖z‖)
    (hz : ‖z‖ < R) (q : M) : ¬ Tendsto (fun t : ℝ => Φ (t, z)) atTop (𝓝 q) := by
  intro hq
  obtain ⟨H, hHc, hH⟩ := exists_time hM hP q
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hq.eventually hH)
  set T := max T₀ (v + ‖z‖ / 2) with hT
  have hin : ∀ t ∈ Ioi T, ((t, z) : E0) ∈ inn v R := fun t ht => by
    have h1 : v + ‖z‖ / 2 < t := (le_max_right _ _).trans_lt ht
    exact ⟨by simp only [E0.fcoord, E0.rad]; linarith, hz0, hz⟩
  set F : ℝ → ℝ := fun t => H (Φ (t, z)) with hF
  have hloc : ∀ t ∈ Ioi T, ∃ α β : ℝ, β ≠ 0 ∧ ∀ᶠ s in 𝓝 t, F s = α + s * β := by
    intro t ht
    obtain ⟨c, hc, hmc, g, hg⟩ := hT₀ t ((le_max_left _ _).trans (le_of_lt ht)) (h.mem_reg (hin t ht))
    obtain ⟨c₁, hc₁, h1, g₁, hg₁⟩ := h.charts (hin t ht)
    obtain ⟨k, hk⟩ := eventually_chart_eq hc₁ hc h1 hmc
    obtain ⟨α, β, hβ, hαβ⟩ := exists_affine (g * k * g₁) (t := t) (norm_pos_iff.1 hz0)
    refine ⟨α, β, hβ, ?_⟩
    have hc1 : ContinuousAt (fun s : ℝ => ((s, z) : E0)) t := by fun_prop
    have hc2 : ContinuousAt (fun s : ℝ => Φ (s, z)) t :=
      ContinuousAt.comp (g := Φ) (f := fun s : ℝ => ((s, z) : E0)) ((h.cont.mono (inn_subset v R)).continuousAt ((isOpen_inn v R).mem_nhds (hin t ht))) hc1
    filter_upwards [hc1.eventually hg₁, hc2.eventually hg, hc2.eventually hk] with s a1 a2 a3
    rw [← hαβ s, mul_smul, mul_smul, ← a1, ← a3]; exact a2
  have hd : ∀ t ∈ Ioi T, ∃ β : ℝ, β ≠ 0 ∧ ∀ᶠ s in 𝓝 t, HasDerivAt F β s := fun t ht => by
    obtain ⟨α, β, hβ, hs⟩ := hloc t ht
    refine ⟨β, hβ, ?_⟩
    filter_upwards [hs.eventually_nhds] with s hs'
    have h1 : HasDerivAt (fun s : ℝ => α + s * β) β s := by simpa using ((hasDerivAt_id s).mul_const β).const_add α
    exact h1.congr_of_eventuallyEq hs'
  have h1 : ∀ t ∈ Ioi T, deriv (deriv F) t = 0 ∧ DifferentiableAt ℝ (deriv F) t := fun t ht => by
    obtain ⟨β, -, hs⟩ := hd t ht
    have h2 : HasDerivAt (deriv F) 0 t := (hasDerivAt_const t β).congr_of_eventuallyEq (hs.mono fun s hs => hs.deriv)
    exact ⟨h2.deriv, h2.differentiableAt⟩
  have hT1 : T + 1 ∈ Ioi T := lt_add_one T
  obtain ⟨β, hβ, hβs⟩ := hd _ hT1
  have h2 : ∀ t ∈ Ioi T, deriv F t = β := fun t ht => by
    rw [← hβs.self_of_nhds.deriv]
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun t ht => (h1 t ht).2.differentiableWithinAt) (fun t ht => (h1 t ht).1) ht hT1
  obtain ⟨α, hα⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq (f := F) (g := fun s => s * β) isPreconnected_Ioi
    (fun t ht => (hd t ht).choose_spec.2.self_of_nhds.differentiableAt.differentiableWithinAt)
    (fun t _ => (differentiableAt_id.mul_const β).differentiableWithinAt) (fun t ht => by
      show _ = deriv (fun s : ℝ => s * β) t
      rw [h2 t ht]; simp)
  have h3 : Tendsto F atTop (𝓝 (H q)) := hHc.tendsto.comp hq
  have h4 : Tendsto (fun s : ℝ => s * β) atTop (𝓝 (H q - α)) := by
    refine (h3.sub_const α).congr' ?_
    filter_upwards [eventually_gt_atTop T] with s hs
    rw [hα hs]; ring
  rcases lt_or_gt_of_ne hβ with h5 | h5
  · exact not_tendsto_nhds_of_tendsto_atBot (tendsto_id.atTop_mul_const_of_neg h5) _ h4
  · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_id.atTop_mul_const h5) _ h4

end Vertical

/-! ## 4. The blunt spear is not bounded below above a level -/

section Fall

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {v R : ℝ} {Φ : E0 → M}

/-- **If `Φ` has a limit `Q` at the point `(b, 0)` of the axis, `Q` is a BTZ point.** So there is no such limit in an `𝔼_{>0}`-manifold. The
model theorem used is `GX.IsomStrong.isom_strong_index`: no injective morphism from the regular part of a neighbourhood of a singular point of `𝔼₀` to
`𝔼_α`, `α > 0`. -/
theorem IsPar.noLimit_axis (hM : IsSpacetime C) (hP : BTZType.IsEManifold M {β | 0 < β}) (h : IsPar v R Φ) {b : ℝ} (hb : v < b) (Q : M) :
    ¬ Tendsto Φ (𝓝[inn v R] ((b, 0) : E0)) (𝓝 Q) := by
  intro hQ
  haveI := hM.isEManifold.locallyConnectedSpace
  have hR := h.pos
  obtain ⟨e, ⟨a, he⟩, hQe⟩ := IsEGeZeroManifold.exists_chart hM.isEManifold Q
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hQ.eventually (e.open_source.mem_nhds hQe))
  set δ := min δ₀ (min (R / 2) ((b - v) / 2)) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (by linarith) (by linarith))
  have hd1 : δ ≤ R / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δ ≤ (b - v) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set U : Opens Mod0 := ⟨co ⁻¹' Metric.ball ((b, 0) : E0) δ, Metric.isOpen_ball.preimage co.continuous⟩ with hU
  have hUin : ∀ x ∈ U, (co x).2 ≠ 0 → co x ∈ inn v R := by
    intro x hx h0
    have h1 : dist (co x) ((b, 0) : E0) < δ := hx
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right] at h1
    have h2 := (abs_lt.1 h1.1).1
    have h3 : ‖(co x).2‖ < δ := h1.2
    simp only at h2
    exact ⟨by simp only [E0.fcoord, E0.rad]; linarith, norm_pos_iff.2 h0, by simp only [E0.rad]; linarith⟩
  have hRin : ∀ x : IsomStrong.regOpens U, co x ∈ inn v R := fun x => hUin x x.2.1 (mem_reg_iff0.1 x.2.2)
  -- the morphism `reg(U) → 𝔼_a`
  set S : Opens M := ⟨e.source, e.open_source⟩ with hS
  set i : IsomStrong.regOpens U → innO v R := fun x => ⟨x, hRin x⟩ with hi
  have him : IsAEMorphism 𝐆 𝐗 i := isAEMorphism_of_val_comp _ (isAEMorphism_opensSingular_val (IsomStrong.regOpens U))
  haveI : LocallyConnectedSpace (IsomStrong.regOpens U) := (IsomStrong.regOpens U).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  haveI : LocallyConnectedSpace (innO v R) := (innO v R).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hio : IsOpenEmbedding i := by
    refine IsOpenEmbedding.of_comp _ (innO v R).isOpen.isOpenEmbedding_subtypeVal ?_
    exact (IsomStrong.regOpens U).isOpen.isOpenEmbedding_subtypeVal
  have hfS : ∀ x : IsomStrong.regOpens U, Φ (co x) ∈ S := fun x => hball ⟨Metric.ball_subset_ball (min_le_left _ _) x.2.1, hRin x⟩
  set j : IsomStrong.regOpens U → S := fun x => ⟨Φ (co x), hfS x⟩ with hj
  have hjm : IsAEMorphism 𝐆 𝐗 j := isAEMorphism_of_val_comp _
    (IsAEMorphismOf.comp (f' := fun w : innO v R => Φ (co w)) (f := i) h.mor him)
  have hjo : IsOpenEmbedding j := by
    refine IsOpenEmbedding.of_comp _ S.isOpen.isOpenEmbedding_subtypeVal ?_
    exact h.emb.comp hio
  set f : S → EAll a := fun y => (eCoord a).symm (e y) with hf
  have hfo : IsOpenEmbedding f := by
    refine (eCoord a).symm.isOpenEmbedding.comp ?_
    exact e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding
  haveI : LocallyConnectedSpace S := S.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hφ : IsomStrong.IsEMorphism (f ∘ j) := (IsomStrong.isEMorphism_iff_isLocalHomeomorph (IsomStrong.reg_regOpens U)).2
    ⟨IsAEMorphismOf.comp (f' := f) (f := j) he hjm, (hfo.comp hjo).isLocalHomeomorph⟩
  have hUc : IsConnected (U : Set Mod0) := by
    have h1 : (U : Set Mod0) = co.symm '' Metric.ball ((b, 0) : E0) δ := (congrFun co.image_symm (Metric.ball ((b, 0) : E0) δ)).symm
    rw [h1]
    exact ((convex_ball _ _).isConnected ⟨_, Metric.mem_ball_self hδ⟩).image _ co.symm.continuous.continuousOn
  obtain ⟨hab, t₀, θ₀, hx⟩ := IsomStrong.isom_strong_index none_ne_twoPi U hUc
    ⟨vertex b, by show co (vertex b) ∈ Metric.ball ((b, 0) : E0) δ; rw [co_vertex]; exact Metric.mem_ball_self hδ, mem_sing_iff0.2 (by rw [co_vertex])⟩ (f ∘ j) hφ
    (hfo.comp hjo).injective
  subst hab
  -- the limit is on the axis
  have hx' : ∀ y ∈ inn v R ∩ Metric.ball ((b, 0) : E0) δ, e (Φ y) = co (isomE none t₀ θ₀ (co.symm y)) := by
    rintro y ⟨h1, h2⟩
    have h3 : co.symm y ∈ IsomStrong.regOpens U := by
      refine ⟨?_, mem_reg_iff0.2 ?_⟩
      · show co (co.symm y) ∈ Metric.ball ((b, 0) : E0) δ
        rwa [co.apply_symm_apply]
      · rw [co.apply_symm_apply]; exact norm_pos_iff.1 h1.2.1
    have h4 := congrArg co (hx ⟨_, h3⟩)
    have h5 : co (f (j ⟨_, h3⟩)) = e (Φ (co (co.symm y))) := co.apply_symm_apply _
    rw [co.apply_symm_apply] at h5
    exact h5.symm.trans h4
  haveI : (𝓝[inn v R] ((b, 0) : E0)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    refine ⟨pt b (min (ε / 2) (R / 2)), pt_mem hb (by positivity) ((min_le_right _ _).trans_lt (by linarith)), ?_⟩
    have h1 := min_le_left (ε / 2) (R / 2)
    have h2 : 0 < min (ε / 2) (R / 2) := by positivity
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_left]
    simp only [pt, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
    exact ⟨by rw [abs_lt]; constructor <;> linarith, by linarith⟩
  have h1 : Tendsto (fun y => e (Φ y)) (𝓝[inn v R] ((b, 0) : E0)) (𝓝 (e Q)) := (e.continuousAt hQe).tendsto.comp hQ
  have h2 : Tendsto (fun y => e (Φ y)) (𝓝[inn v R] ((b, 0) : E0)) (𝓝 (co (isomE none t₀ θ₀ (vertex b)))) := by
    have h3 : Continuous fun y : E0 => co (isomE none t₀ θ₀ (co.symm y)) := co.continuous.comp ((isomE none t₀ θ₀).continuous.comp co.symm.continuous)
    refine ((h3.tendsto ((b, 0) : E0)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)] with y h4 h5 using (hx' y ⟨h4, h5⟩).symm
  have h3 : (e Q).2 = 0 := by
    rw [tendsto_nhds_unique h1 h2]
    have h4 := (co_isomE t₀ θ₀ (vertex b)).2
    rw [co_vertex] at h4
    exact norm_eq_zero.1 (h4.trans (by simp [E0.rad]))
  have hQs : Q ∈ Sing 𝐆 𝐗 M := (he.mem_sing_iff none_ne_twoPi hQe).2 h3
  obtain ⟨β, hβ, hQβ⟩ := hP Q hQs
  have h4 : alpha none = β := (hasType_of_isEChart he hQe).unique hQs hQβ
  exact (ne_of_lt hβ) h4

/-- The radii of a sequence that goes down to the axis. -/
noncomputable def rad' (R : ℝ) (n : ℕ) : ℝ := R / (n + 2)

theorem rad'_pos {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < rad' R n := by unfold rad'; positivity

theorem rad'_lt {R : ℝ} (hR : 0 < R) (n : ℕ) : rad' R n < R := by
  unfold rad'
  rw [div_lt_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

theorem rad'_anti {R : ℝ} (hR : 0 < R) {m n : ℕ} (h : m ≤ n) : rad' R n ≤ rad' R m := by
  unfold rad'
  have : (m : ℝ) ≤ n := Nat.cast_le.2 h
  gcongr

theorem tendsto_pt (R b : ℝ) : Tendsto (fun n => pt b (rad' R n)) atTop (𝓝 ((b, 0) : E0)) := by
  have h1 : Tendsto (rad' R) atTop (𝓝 0) := by
    unfold rad'
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Continuous (pt b) := by unfold pt; fun_prop
  have h3 := (h2.tendsto 0).comp h1
  have h4 : pt b 0 = (b, 0) := by simp [pt]
  rwa [h4] at h3

/-- The points of an in-falling null ray that are above a compact set or a point converge in the past. -/
theorem IsPar.exists_limit (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (h : IsPar v R Φ) {b : ℝ} (hb : v < b) {K : Set M}
    (hK : IsCompact K) (hKy : ∀ n, Φ (pt b (rad' R n)) ∈ K) :
    ∃ q, Tendsto (fun n => Φ (pt b (rad' R n))) atTop (𝓝 q) ∧ (∀ n, C.le ⊤ q (Φ (pt b (rad' R n)))) ∧
      ∀ y, b < E0.fcoord y → 0 < E0.rad y → E0.rad y < R → C.le ⊤ q (Φ y) := by
  haveI := hM.t2
  have hT := (singularFlatAxioms hM).tarentin
  have hcl := hG.isClosed_le hT
  have hmem : ∀ n, pt b (rad' R n) ∈ E0BluntSpear.bspear v R := fun n => inn_subset _ _ (pt_mem hb (rad'_pos h.pos n) (rad'_lt h.pos n))
  obtain ⟨q, hq, hq'⟩ := Causal.SingularBTZExample.exists_tendsto_atTop_dual hG.1 hcl hK (x := fun n => Φ (pt b (rad' R n)))
    (Eventually.of_forall hKy) fun m n hmn => h.le hM hG (hmem n) (hmem m) (pt_le b (rad'_pos h.pos n).le (rad'_anti h.pos hmn))
  refine ⟨q, hq, hq', fun y h1 h2 h3 => ?_⟩
  refine (hcl.preimage (Continuous.prodMk_left (Φ y))).mem_of_tendsto hq ?_
  filter_upwards [(tendsto_pt R b).eventually (eventually_le h2 h1)] with n hn
  exact h.le hM hG (hmem n) ⟨(hb.trans h1).le, h2, h3.le⟩ hn

/-- **No point of `M` is below all the points of the blunt spear of level `> a`.** If there were one, the in-falling null rays of level `b > a` would
end at points `q b`, increasing with `b`; at a `b` where a time function of `q b` is continuous, `Φ` would tend to `q b` at `(b, 0)`, against
`noLimit_axis`. -/
theorem IsPar.unbounded (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hP : BTZType.IsEManifold M {β | 0 < β}) (h : IsPar v R Φ)
    {a : ℝ} (ha : v ≤ a) (p : M) (hp : ∀ y, a < E0.fcoord y → 0 < E0.rad y → E0.rad y < R → C.le ⊤ p (Φ y)) : False := by
  haveI := hM.t2
  haveI := hM.secondCountable
  have hT := (singularFlatAxioms hM).tarentin
  have hcl := hG.isClosed_le hT
  have hR := h.pos
  obtain ⟨T, hTc, hTm, hTs⟩ := Causal.Causality.exists_timeFunction_of_secondCountable hT hG
  set β : ℝ → ℝ := fun t => a + Real.exp t with hβ
  have hβa : ∀ t, a < β t := fun t => lt_add_of_pos_right _ (Real.exp_pos t)
  have hβm : StrictMono β := fun s t hst => by simpa [hβ] using hst
  have hβc : Continuous β := by fun_prop
  have hpt : ∀ t n, C.le ⊤ p (Φ (pt (β t) (rad' R n))) := fun t n => by
    have h1 := (rad'_pos hR n).le
    exact hp _ (by rw [fcoord_pt _ h1]; exact hβa t) (by rw [rad_pt _ h1]; exact rad'_pos hR n) (by rw [rad_pt _ h1]; exact rad'_lt hR n)
  have hmem : ∀ t n, pt (β t) (rad' R n) ∈ inn v R := fun t n => pt_mem (ha.trans_lt (hβa t)) (rad'_pos hR n) (rad'_lt hR n)
  have hex : ∀ t, _ := fun t => h.exists_limit hM hG (ha.trans_lt (hβa t)) (hG.2 p (Φ (pt (β t) (rad' R 0)))) fun n =>
    Causal.Causality.mem_diamond.2 ⟨hpt t n, h.le hM hG (inn_subset _ _ (hmem t n)) (inn_subset _ _ (hmem t 0))
      (pt_le _ (rad'_pos hR n).le (rad'_anti hR (Nat.zero_le n)))⟩
  choose q hq hqn hqy using hex
  have hqm : ∀ s t, s ≤ t → C.le ⊤ (q s) (q t) := fun s t hst => by
    rcases hst.eq_or_lt with rfl | hst
    · exact C.le_refl trivial
    refine (hcl.preimage (Continuous.prodMk_right (q s))).mem_of_tendsto (hq t) (Eventually.of_forall fun n => ?_)
    have h1 := (rad'_pos hR n).le
    exact hqy s _ (by rw [fcoord_pt _ h1]; exact hβm hst) (hmem t n).2.1 (hmem t n).2.2
  -- a level at which `T ∘ q` is continuous
  set g : ℝ → ℝ := fun t => T (q t) with hg
  have hgm : Monotone g := fun s t hst => hTm _ _ (hqm s t hst)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, ContinuousAt g t₀ := by
    by_contra hcon
    push Not at hcon
    have h1 := hgm.countable_not_continuousAt
    rw [show {x | ¬ ContinuousAt g x} = univ from eq_univ_of_forall hcon] at h1
    exact not_countable_univ h1
  -- the points between the limits from below and from above
  have huniq : ∀ m, (∀ t, t < t₀ → C.le ⊤ (q t) m) → (∀ t, t₀ < t → C.le ⊤ m (q t)) → m = q t₀ := by
    have hTq : ∀ m, (∀ t, t < t₀ → C.le ⊤ (q t) m) → (∀ t, t₀ < t → C.le ⊤ m (q t)) → T m = g t₀ := by
      intro m h1 h2
      refine le_antisymm ?_ ?_
      · refine ge_of_tendsto (ht₀.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t₀))) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht using hTm _ _ (h2 t ht)
      · refine le_of_tendsto (ht₀.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₀))) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht using hTm _ _ (h1 t ht)
    set s : ℕ → ℝ := fun n => t₀ - 1 / (n + 1) with hs
    have hst : ∀ n, s n < t₀ := fun n => sub_lt_self _ (by positivity)
    have hsm : ∀ m n, m ≤ n → s m ≤ s n := fun m n hmn => sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) _
    have hsl : Tendsto s atTop (𝓝 t₀) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub t₀
      rwa [sub_zero] at this
    obtain ⟨y, hy, hy'⟩ := Causal.SingularBTZExample.exists_tendsto_atTop hG.1 hcl (hG.2 (q (s 0)) (q t₀)) (x := fun n => q (s n))
      (Eventually.of_forall fun n => Causal.Causality.mem_diamond.2 ⟨hqm _ _ (hsm 0 n (Nat.zero_le n)), hqm _ _ (hst n).le⟩)
      fun m n hmn => hqm _ _ (hsm m n hmn)
    have hTy : T y = g t₀ := tendsto_nhds_unique ((hTc.tendsto y).comp hy) (ht₀.tendsto.comp hsl)
    have key : ∀ m, (∀ t, t < t₀ → C.le ⊤ (q t) m) → (∀ t, t₀ < t → C.le ⊤ m (q t)) → y = m := by
      intro m h1 h2
      have h3 : C.le ⊤ y m := (hcl.preimage (Continuous.prodMk_left m)).mem_of_tendsto hy (Eventually.of_forall fun n => h1 _ (hst n))
      by_contra hne
      exact absurd (hTs _ _ h3 hne) (by rw [hTy, hTq m h1 h2]; exact lt_irrefl _)
    intro m h1 h2
    exact (key m h1 h2).symm.trans (key _ (fun t ht => hqm _ _ ht.le) fun t ht => hqm _ _ ht.le)
  -- the limit
  refine h.noLimit_axis hM hP (ha.trans_lt (hβa t₀)) (q t₀) ?_
  have hup : ∀ t, t₀ < t → ∀ n, ∀ᶠ y in 𝓝[inn v R] ((β t₀, 0) : E0), C.le ⊤ (Φ y) (Φ (pt (β t) (rad' R n))) := fun t ht n => by
    have h1 := (rad'_pos hR n).le
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le (hmem t n).2.1 (by rw [fcoord_pt _ h1]; exact hβm ht))] with y h2 h3
    exact h.le hM hG (inn_subset _ _ h2) (inn_subset _ _ (hmem t n)) h3
  have hdown : ∀ t, t < t₀ → ∀ᶠ y in 𝓝[inn v R] ((β t₀, 0) : E0), C.le ⊤ (q t) (Φ y) := fun t ht => by
    have h1 : E0.fcoord ((β t₀, 0) : E0) = β t₀ := by simp [E0.fcoord, E0.rad]
    have h2 : ∀ᶠ y in 𝓝 ((β t₀, 0) : E0), β t < E0.fcoord y :=
      E0.continuous_fcoord.continuousAt.eventually (lt_mem_nhds (by rw [h1]; exact hβm ht))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with y h3 h4 using hqy t y h4 h3.2.1 h3.2.2
  have hKc := hG.2 (q (t₀ - 1)) (Φ (pt (β (t₀ + 1)) (rad' R 0)))
  refine hKc.tendsto_nhds_of_unique_mapClusterPt ?_ fun m _ hm => huniq m (fun t ht => ?_) fun t ht => ?_
  · filter_upwards [hdown (t₀ - 1) (by linarith), hup (t₀ + 1) (by linarith) 0] with y h1 h2 using Causal.Causality.mem_diamond.2 ⟨h1, h2⟩
  · exact (hcl.preimage (Continuous.prodMk_right (q t))).mem_of_mapClusterPt hm (hdown t ht)
  · refine (hcl.preimage (Continuous.prodMk_right m)).mem_of_tendsto (hq t) (Eventually.of_forall fun n => ?_)
    exact (hcl.preimage (Continuous.prodMk_left (Φ (pt (β t) (rad' R n))))).mem_of_mapClusterPt hm (hup t ht n)

end Fall

/-! ## 5. The trace of a Cauchy surface -/

section Trace

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {v R : ℝ} {Φ : E0 → M}

theorem curvesExtend (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) : C.CurvesExtend := by
  haveI := hM.t2
  haveI := hM.secondCountable
  exact Causal.Causality.curvesExtend_of_secondCountable (singularFlatAxioms hM).tarentin hG

/-- A Cauchy surface is acausal. -/
theorem isAcausal (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {Sig : Set M} (hS : C.IsCauchySurface Sig) : C.IsAcausal Sig :=
  hS.isAcausal (singularFlatAxioms hM).causallyArcConnected (curvesExtend hM hG)

theorem mem_bspear_mk {v R t : ℝ} {z : ℂ} (h0 : 0 < ‖z‖) (h1 : ‖z‖ ≤ R) (h2 : v + ‖z‖ / 2 ≤ t) : ((t, z) : E0) ∈ E0BluntSpear.bspear v R :=
  E0BluntSpear.mem_bspear_vertical h0 h1 h2

/-- **A vertical null ray that starts in `J⁻(Σ)` meets `Σ`.** -/
theorem IsPar.vertical_meets (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hP : BTZType.IsEManifold M {β | 0 < β}) (h : IsPar v R Φ)
    {Sig : Set M} (hS : C.IsCauchySurface Sig) {z : ℂ} (hz0 : 0 < ‖z‖) (hz : ‖z‖ < R) {t₀ : ℝ} (ht₀ : v + ‖z‖ / 2 ≤ t₀)
    (hstart : Φ (t₀, z) ∈ C.Jminus ⊤ Sig) : ∃ t, t₀ ≤ t ∧ Φ (t, z) ∈ Sig := by
  haveI := hM.t2
  haveI := hM.secondCountable
  have hA := singularFlatAxioms hM
  have hext := curvesExtend hM hG
  obtain ⟨T, hTc, -, hT⟩ := Causal.Causality.exists_timeFunction_of_secondCountable hA.tarentin hG
  have hJp := E0LM.sfa_isClosed_Jplus_cauchy hA hG hext hS
  have hJm := E0LM.sfa_isClosed_Jminus_cauchy hA hG hext hS
  set γ : ℝ → M := fun t => Φ (t, z) with hγ
  have hmem : ∀ t, t₀ ≤ t → ((t, z) : E0) ∈ E0BluntSpear.bspear v R := fun t ht => mem_bspear_mk hz0 hz.le (ht₀.trans ht)
  have hmono : ∀ s t, t₀ ≤ s → s ≤ t → C.le ⊤ (γ s) (γ t) := fun s t hs hst =>
    h.le hM hG (hmem s hs) (hmem t (hs.trans hst)) (le_vert z hst)
  have hγc : ContinuousOn γ (Ici t₀) := h.cont.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => hmem t ht
  obtain ⟨t₁, ht₁, ht₁S⟩ : ∃ t₁, t₀ ≤ t₁ ∧ γ t₁ ∈ C.Jplus ⊤ Sig := by
    by_contra hcon
    push Not at hcon
    obtain ⟨q, hq⟩ := E0AbsMax.Mixed.exists_tendsto_of_monotone_gh hA.tarentin hG hmono
      (E0LM.sfa_isCompact_Jminus_inter_Jplus hA hG hTc hT hS (γ t₀)) fun t ht =>
      ⟨(Causal.Causality.mem_Jplus_union_Jminus_of_isCauchySurface hext hS (γ t)).resolve_left (hcon t ht), by simpa using hmono t₀ t le_rfl ht⟩
    exact h.noLimit_vertical hM hP hz0 hz q hq
  obtain ⟨_, ⟨t, ht, rfl⟩, hγt⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc.image γ (hγc.mono fun t (ht : t ∈ Icc t₀ t₁) => ht.1)) _ _ hJp hJm
    (fun _ ⟨t, _, ht⟩ => ht ▸ Causal.Causality.mem_Jplus_union_Jminus_of_isCauchySurface hext hS _)
    ⟨γ t₁, ⟨t₁, ⟨ht₁, le_rfl⟩, rfl⟩, ht₁S⟩ ⟨γ t₀, ⟨t₀, ⟨le_rfl, ht₁⟩, rfl⟩, hstart⟩
  refine ⟨t, ht.1, ?_⟩
  rw [← Causal.Causality.Jplus_inter_Jminus_eq hG.1 (isAcausal hM hG hS)]
  exact hγt

/-- **`Σ` has points of any level in the interior of the blunt spear.** Otherwise all the points of high level would be in `J⁺(Σ)`, an in-falling
null ray would have an end, and this end would be below all of them, against `unbounded`. -/
theorem IsPar.exists_mem (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hP : BTZType.IsEManifold M {β | 0 < β}) (h : IsPar v R Φ)
    {Sig : Set M} (hS : C.IsCauchySurface Sig) (K : ℝ) : ∃ ξ ∈ inn v R, Φ ξ ∈ Sig ∧ K ≤ E0.fcoord ξ := by
  haveI := hM.t2
  haveI := hM.secondCountable
  by_contra hcon
  push Not at hcon
  have hA := singularFlatAxioms hM
  have hext := curvesExtend hM hG
  obtain ⟨T, hTc, -, hT⟩ := Causal.Causality.exists_timeFunction_of_secondCountable hA.tarentin hG
  set b := max K v + 1 with hb
  have hKb : K < b := (le_max_left _ _).trans_lt (lt_add_one _)
  have hvb : v < b := (le_max_right _ _).trans_lt (lt_add_one _)
  have hup : ∀ y ∈ inn v R, K ≤ E0.fcoord y → Φ y ∈ C.Jplus ⊤ Sig := by
    intro y hy hKy
    refine (Causal.Causality.mem_Jplus_union_Jminus_of_isCauchySurface hext hS (Φ y)).resolve_right fun hJ => ?_
    have h1 : v + ‖y.2‖ / 2 ≤ y.1 := by have := hy.1; simp only [E0.fcoord, E0.rad] at this; linarith
    obtain ⟨t, ht, htS⟩ := h.vertical_meets hM hG hP hS (z := y.2) hy.2.1 hy.2.2 h1 hJ
    have h2 : E0.fcoord y ≤ E0.fcoord ((t, y.2) : E0) := by simp only [E0.fcoord, E0.rad]; linarith
    exact absurd (hKy.trans h2) (not_le.2 (hcon _ ⟨hy.1.trans_le h2, hy.2⟩ htS))
  have hmem : ∀ n, pt b (rad' R n) ∈ inn v R := fun n => pt_mem hvb (rad'_pos h.pos n) (rad'_lt h.pos n)
  obtain ⟨q, -, -, hq⟩ := h.exists_limit hM hG hvb (E0LM.sfa_isCompact_Jplus_inter_Jminus hA hG hTc hT hS (Φ (pt b (rad' R 0)))) fun n =>
    ⟨hup _ (hmem n) (by rw [fcoord_pt _ (rad'_pos h.pos n).le]; exact hKb.le), by
      simpa using h.le hM hG (inn_subset _ _ (hmem n)) (inn_subset _ _ (hmem 0)) (pt_le _ (rad'_pos h.pos n).le (rad'_anti h.pos (Nat.zero_le n)))⟩
  exact h.unbounded hM hG hP hvb.le q hq

/-- **Near the axis, the points of level `≤ K` are strictly below `Σ`.** -/
theorem IsPar.low (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hP : BTZType.IsEManifold M {β | 0 < β}) (h : IsPar v R Φ)
    {Sig : Set M} (hS : C.IsCauchySurface Sig) (K : ℝ) : ∃ ρ, 0 < ρ ∧ ρ < R ∧ ∀ x ∈ E0BluntSpear.bspear v ρ, E0.fcoord x ≤ K →
      Φ x ∈ C.Jminus ⊤ Sig ∧ Φ x ∉ Sig := by
  have hR := h.pos
  have hpi : 0 < 4 * π ^ 2 := by positivity
  obtain ⟨ξ, hξ, hξS, hξK⟩ := h.exists_mem hM hG hP hS (K + 4 * π ^ 2 * R)
  refine ⟨E0.rad ξ / 2, by linarith [hξ.2.1], by linarith [hξ.2.1, hξ.2.2], fun x hx hxK => ?_⟩
  have hxR : E0.rad x < R := by linarith [hx.2.2, hξ.2.1, hξ.2.2]
  have hxD : x ∈ E0BluntSpear.bspear v R := ⟨hx.1, hx.2.1, hxR.le⟩
  have hξD := inn_subset _ _ hξ
  have h1 : 4 * π ^ 2 * E0.rad x < 4 * π ^ 2 * R := mul_lt_mul_of_pos_left hxR hpi
  have hle := h.le hM hG hxD hξD (E0BluntSpear.le_of_small_rad hx.2.2 (by linarith))
  refine ⟨⟨_, hξS, hle⟩, fun hxS => ?_⟩
  have h2 := h.inj hxD hξD (isAcausal hM hG hS _ hxS _ hξS hle)
  rw [h2] at hxK
  linarith [mul_pos hpi hR]

/-- **The trace of `Σ` on a small blunt spear is a graph**, of a continuous function that tends to `+∞` at the axis. -/
theorem IsPar.exists_graph (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hP : BTZType.IsEManifold M {β | 0 < β}) (h : IsPar v R Φ)
    {Sig : Set M} (hS : C.IsCauchySurface Sig) : ∃ (ρ : ℝ) (τS : ℂ → ℝ), 0 < ρ ∧ ρ < R ∧ ContinuousOn τS {z | 0 < ‖z‖ ∧ ‖z‖ ≤ ρ} ∧
      (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ ρ → v + ρ / 2 < τS z ∧ 0 < τS z) ∧ Tendsto τS (𝓝[≠] 0) atTop ∧
      ∀ x ∈ E0BluntSpear.bspear v ρ, (Φ x ∈ Sig ↔ x.1 = τS x.2) := by
  have hR := h.pos
  have hA := singularFlatAxioms hM
  have hext := curvesExtend hM hG
  have hac := isAcausal hM hG hS
  have hJp := E0LM.sfa_isClosed_Jplus_cauchy hA hG hext hS
  have hJm := E0LM.sfa_isClosed_Jminus_cauchy hA hG hext hS
  have hJJ : C.Jplus ⊤ Sig ∩ C.Jminus ⊤ Sig = Sig := Causal.Causality.Jplus_inter_Jminus_eq hG.1 hac
  set K := max (v + R / 2) 0 with hK
  obtain ⟨ρ, hρ, hρR, hlow⟩ := h.low hM hG hP hS K
  have hsub : E0BluntSpear.bspear v ρ ⊆ E0BluntSpear.bspear v R := E0BluntSpear.bspear_mono hρR.le
  have hvK : v + R / 2 ≤ K := le_max_left _ _
  have h0K : 0 ≤ K := le_max_right _ _
  have hvert : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ ρ → ∀ s t, v + ‖z‖ / 2 ≤ s → s ≤ t → C.le ⊤ (Φ (s, z)) (Φ (t, z)) := fun z h0 h1 s t h2 h3 =>
    h.le hM hG (hsub (mem_bspear_mk h0 h1 h2)) (hsub (mem_bspear_mk h0 h1 (h2.trans h3))) (le_vert z h3)
  have hmeet : ∀ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ ≤ ρ → ∃ τ : ℝ, ((τ, z) : E0) ∈ E0BluntSpear.bspear v ρ ∧ Φ (τ, z) ∈ Sig := by
    rintro z ⟨h0, h1⟩
    have h2 : v + ‖z‖ / 2 ≤ K + ‖z‖ / 2 := by linarith
    obtain ⟨t, ht, htS⟩ := h.vertical_meets hM hG hP hS h0 (h1.trans_lt hρR) h2
      (hlow _ (mem_bspear_mk h0 h1 h2) (by simp only [E0.fcoord, E0.rad]; linarith)).1
    exact ⟨t, mem_bspear_mk h0 h1 (h2.trans ht), htS⟩
  have hhigh : ∀ x ∈ E0BluntSpear.bspear v ρ, Φ x ∈ Sig → K < E0.fcoord x := fun x hx hxS => by
    by_contra hcon
    exact (hlow x hx (not_lt.1 hcon)).2 hxS
  have huniq : ∀ (z : ℂ) (a b : ℝ), ((a, z) : E0) ∈ E0BluntSpear.bspear v ρ → ((b, z) : E0) ∈ E0BluntSpear.bspear v ρ → a ≤ b →
      Φ (a, z) ∈ Sig → Φ (b, z) ∈ Sig → a = b := by
    intro z a b ha hb hab haS hbS
    have h1 : v + ‖z‖ / 2 ≤ a := by have := ha.1; simp only [E0.fcoord, E0.rad] at this; linarith
    exact congrArg Prod.fst (h.inj (hsub ha) (hsub hb) (hac _ haS _ hbS (hvert z ha.2.1 ha.2.2 a b h1 hab)))
  classical
  let τS : ℂ → ℝ := fun z => if hz : 0 < ‖z‖ ∧ ‖z‖ ≤ ρ then (hmeet z hz).choose else 0
  have hτS : ∀ z (hz : 0 < ‖z‖ ∧ ‖z‖ ≤ ρ), ((τS z, z) : E0) ∈ E0BluntSpear.bspear v ρ ∧ Φ (τS z, z) ∈ Sig := fun z hz => by
    simp only [τS, dif_pos hz]; exact (hmeet z hz).choose_spec
  have hKτ : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ ρ → K < τS z := fun z h0 h1 => by
    have h2 := hhigh _ (hτS z ⟨h0, h1⟩).1 (hτS z ⟨h0, h1⟩).2
    simp only [E0.fcoord, E0.rad] at h2; linarith
  have hpos : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ ρ → v + ρ / 2 < τS z := fun z h0 h1 => by linarith [hKτ z h0 h1]
  have hgraph : ∀ x ∈ E0BluntSpear.bspear v ρ, (Φ x ∈ Sig ↔ x.1 = τS x.2) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hτS x.2 hx.2
    constructor
    · intro hxS
      rcases le_total x.1 (τS x.2) with h | h
      · exact huniq x.2 _ _ hx h1 h hxS h2
      · exact (huniq x.2 _ _ h1 hx h h2 hxS).symm
    · intro hx1
      have : x = (τS x.2, x.2) := Prod.ext hx1 rfl
      rw [this]; exact h2
  refine ⟨ρ, τS, hρ, hρR, ?_, fun z h0 h1 => ⟨hpos z h0 h1, h0K.trans_lt (hKτ z h0 h1)⟩, ?_, hgraph⟩
  · -- continuity
    set t₀ := v + ρ / 2 with ht₀
    have hhalf : ∀ z ∈ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ ρ}, v + ‖z‖ / 2 ≤ t₀ := fun z hz => by linarith [hz.2]
    have hmem : ∀ (t : ℝ), ∀ z ∈ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ ρ}, t₀ ≤ t → ((t, z) : E0) ∈ E0BluntSpear.bspear v ρ := fun t z hz ht =>
      mem_bspear_mk hz.1 hz.2 ((hhalf z hz).trans ht)
    have hcont : ∀ t, t₀ ≤ t → ContinuousOn (fun z : ℂ => Φ (t, z)) {z | 0 < ‖z‖ ∧ ‖z‖ ≤ ρ} := fun t ht =>
      h.cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz => hsub (hmem t z hz ht)
    intro z hz
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · by_cases hat : a < t₀
      · exact eventually_nhdsWithin_of_forall fun z' hz'' => hat.trans (hpos z' hz''.1 hz''.2)
      push Not at hat
      have hnot : Φ (a, z) ∉ C.Jplus ⊤ Sig := by
        intro hJ
        have hin : Φ (a, z) ∈ Sig := by
          rw [← hJJ]; exact ⟨hJ, _, (hτS z hz).2, hvert z hz.1 hz.2 _ _ ((hhalf z hz).trans hat) ha.le⟩
        exact (ne_of_lt ha) ((hgraph _ (hmem a z hz hat)).1 hin)
      filter_upwards [hcont a hat z hz (hJp.isOpen_compl.mem_nhds hnot), self_mem_nhdsWithin] with z' h1 h2
      by_contra hle
      push Not at hle
      exact h1 ⟨_, (hτS z' h2).2, hvert z' h2.1 h2.2 _ _ ((hhalf z' h2).trans (hpos z' h2.1 h2.2).le) hle⟩
    · have hbt : t₀ ≤ b := ((hpos z hz.1 hz.2).trans hb).le
      have hnot : Φ (b, z) ∉ C.Jminus ⊤ Sig := by
        intro hJ
        have hin : Φ (b, z) ∈ Sig := by
          rw [← hJJ]; exact ⟨⟨_, (hτS z hz).2, hvert z hz.1 hz.2 _ _ ((hhalf z hz).trans (hpos z hz.1 hz.2).le) hb.le⟩, hJ⟩
        exact (ne_of_gt hb) ((hgraph _ (hmem b z hz hbt)).1 hin)
      filter_upwards [hcont b hbt z hz (hJm.isOpen_compl.mem_nhds hnot), self_mem_nhdsWithin] with z' h1 h2
      by_contra hle
      push Not at hle
      exact h1 ⟨_, (hτS z' h2).2, hvert z' h2.1 h2.2 _ _ ((hhalf z' h2).trans hbt) hle⟩
  · -- the limit at the axis
    refine tendsto_atTop.2 fun L => ?_
    obtain ⟨ρ', hρ', -, hlow'⟩ := h.low hM hG hP hS L
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (lt_min hρ hρ'))] with z hz hz'
    rw [mem_ball_zero_iff, lt_min_iff] at hz'
    have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    obtain ⟨h1, h2⟩ := hτS z ⟨h0, hz'.1.le⟩
    by_contra hcon
    push Not at hcon
    exact (hlow' _ ⟨h1.1, h0, hz'.2.le⟩ (by simp only [E0.fcoord, E0.rad]; linarith)).2 h2

end Trace

/-! ## 6. Where `Σ` is a smooth spacelike surface the function is smooth -/

section Smooth

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {v R : ℝ} {Φ : E0 → M}

/-- `Σ` is a `C^n` spacelike surface near its point `m`: in a flat chart it lies near `m` in the zero set of a `C^n` function whose differential has a
spacelike kernel. -/
def IsSpacelikeAt (n : ℕ∞ω) (Sig : Set M) (m : M) : Prop :=
  ∃ c ∈ aeAtlas 𝐆 𝐗 M, m ∈ c.source ∧ ∃ F : 𝐗 → ℝ, ContDiffAt ℝ n F (c m) ∧ (∀ᶠ y in 𝓝 m, y ∈ Sig → F (c y) = 0) ∧
    ∀ w : 𝐗, w ≠ 0 → fderiv ℝ F (c m) w = 0 → 0 < Causal.Flat.minkQ w

/-- The slices `t = const` of a flat chart are such surfaces, `C^ω`. -/
theorem isSpacelikeAt_slice {c : OpenPartialHomeomorph M 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 M) {m : M} (hm : m ∈ c.source) :
    IsSpacelikeAt ω {y | (c y).1 = (c m).1} m := by
  have h1 : HasFDerivAt (fun w : 𝐗 => w.1 - (c m).1) (ContinuousLinearMap.fst ℝ ℝ _) (c m) := hasFDerivAt_fst.sub_const _
  refine ⟨c, hc, hm, fun w => w.1 - (c m).1, contDiffAt_fst.sub contDiffAt_const, Eventually.of_forall fun y hy => sub_eq_zero.2 hy, fun w hw h => ?_⟩
  rw [h1.fderiv] at h
  have h2 : w.1 = 0 := h
  refine lt_of_le_of_ne (Causal.Flat.minkQ_nonneg_of_fst_eq_zero h2) fun h3 => hw (Causal.Flat.eq_zero_of_fst_eq_zero h2 h3.ge)

/-- The implicit function theorem, in the form used. -/
theorem contDiffAt_implicit {n : ℕ∞ω} (hn : n ≠ 0) {F : ℝ × ℂ → ℝ} {τ : ℂ → ℝ} {z₀ : ℂ} (hF : ContDiffAt ℝ n F (τ z₀, z₀))
    (hd : fderiv ℝ F (τ z₀, z₀) (1, 0) ≠ 0) (hτ : ContinuousAt τ z₀) (h0 : ∀ᶠ z in 𝓝 z₀, F (τ z, z) = 0) : ContDiffAt ℝ n τ z₀ := by
  set L := fderiv ℝ F (τ z₀, z₀) with hL
  have hFd : HasFDerivAt F L (τ z₀, z₀) := (hF.differentiableAt hn).hasFDerivAt
  set Λ : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := L.prod (ContinuousLinearMap.snd ℝ ℝ ℂ) with hΛ
  have hinj : Injective Λ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    have hb : b = 0 := congrArg Prod.snd h
    subst hb
    have h1 : L (a, 0) = 0 := congrArg Prod.fst h
    have h2 : L (a, 0) = a * L (1, 0) := by
      rw [← smul_eq_mul, ← map_smul]; congr 1; simp
    rw [h2] at h1
    rw [(mul_eq_zero.1 h1).resolve_right hd]; rfl
  set E : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := (LinearEquiv.ofInjectiveEndo Λ.toLinearMap hinj).toContinuousLinearEquiv with hE
  have hE' : (E : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) = Λ := by ext v <;> rfl
  set Ψ : ℝ × ℂ → ℝ × ℂ := fun w => (F w, w.2) with hΨ
  have hΨc : ContDiffAt ℝ n Ψ (τ z₀, z₀) := hF.prodMk contDiffAt_snd
  have hΨd : HasFDerivAt Ψ (E : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) (τ z₀, z₀) := by rw [hE']; exact hFd.prodMk hasFDerivAt_snd
  obtain ⟨k, hk, -, hkl, -⟩ := exists_local_inverse hn hΨc hΨd
  have hz0 : Ψ (τ z₀, z₀) = (0, z₀) := Prod.ext h0.self_of_nhds rfl
  rw [hz0] at hk
  have h1 : ContDiffAt ℝ n (fun z : ℂ => (k (0, z)).1) z₀ :=
    contDiffAt_fst.comp z₀ (hk.comp z₀ (contDiffAt_const.prodMk contDiffAt_id))
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ContinuousAt (fun z : ℂ => (τ z, z)) z₀ := hτ.prodMk continuousAt_id
  filter_upwards [h0, h2.eventually hkl] with z h3 h4
  have h5 : Ψ (τ z, z) = (0, z) := Prod.ext h3 rfl
  rw [h5] at h4
  rw [h4]

theorem contDiff_smul (n : ℕ∞ω) (g : 𝐆) : ContDiff ℝ n (fun w : 𝐗 => g • w) := by
  have h1 : (fun w : 𝐗 => g • w) = fun w => (g.1 : 𝐗 ≃ᵃ[ℝ] 𝐗).linear.toLinearMap.toContinuousLinearMap w + g • (0 : 𝐗) :=
    funext fun w => IsomStrong.isom_smul_eq g w
  rw [h1]; exact (ContinuousLinearMap.contDiff _).add contDiff_const

/-- **If `Σ` is a `C^n` spacelike surface at the point over `z`, the function is `C^n` at `z`**: the vertical direction is null, so it is not
tangent to `Σ`. -/
theorem IsPar.contDiffAt (h : IsPar v R Φ) {Sig : Set M} {n : ℕ∞ω} (hn : n ≠ 0) {τ : ℂ → ℝ} {z : ℂ} (hz : ((τ z, z) : E0) ∈ inn v R)
    (hτ : ContinuousAt τ z) (hτS : ∀ᶠ z' in 𝓝 z, Φ (τ z', z') ∈ Sig) (hS : IsSpacelikeAt n Sig (Φ (τ z, z))) : ContDiffAt ℝ n τ z := by
  obtain ⟨c, hc, hmc, F, hF, hF0, hFs⟩ := hS
  obtain ⟨c₁, hc₁, h1, g, hg⟩ := h.charts hz
  obtain ⟨k, hk⟩ := eventually_chart_eq hc₁ hc h1 hmc
  set x : ℝ × ℂ := (τ z, z) with hx
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz.2.1
  have hΦc : ContinuousAt Φ x := (h.cont.mono (inn_subset v R)).continuousAt ((isOpen_inn v R).mem_nhds hz)
  -- `c ∘ Φ` in the flat chart of `𝔼₀`
  have hcΦ : ∀ᶠ y in 𝓝 x, c (Φ y) = (k * g) • flat none x y := by
    filter_upwards [hg, hΦc.eventually hk] with y a1 a2
    rw [a2, a1, mul_smul]
  set P : ℝ × ℂ → 𝐗 := fun y => (k * g) • flat none x y with hP
  have hPx : P x = c (Φ x) := hcΦ.self_of_nhds.symm
  have hPc : ContDiffAt ℝ n P x := by
    refine (contDiff_smul n (k * g)).contDiffAt.comp x ((contDiffAt_flat none hz0 ?_).of_le le_top)
    rw [show x.2 / x.2 = 1 from div_self hz0]; exact Complex.one_mem_slitPlane
  rw [← hPx] at hF hFs
  have hG : ContDiffAt ℝ n (F ∘ P) x := hF.comp x hPc
  refine contDiffAt_implicit hn (F := F ∘ P) hG ?_ hτ ?_
  · -- the vertical direction
    set w : 𝐗 := ((k * g : 𝐆).1 : 𝐗 ≃ᵃ[ℝ] 𝐗).linear (btzPaperDev (1, 0, 0)) with hw
    have hline : ∀ s : ℝ, P (x + s • ((1, 0) : ℝ × ℂ)) = P x + s • w := fun s => by
      have h2 : ∀ s : ℝ, flat none x (x + s • ((1, 0) : ℝ × ℂ)) = btzPaperDev (τ z, ‖z‖, 0) + s • btzPaperDev (1, 0, 0) := fun s => by
        have h3 : x + s • ((1, 0) : ℝ × ℂ) = (τ z + s, z) := by simp [hx]
        rw [h3]
        show btzPaperDev (τ z + s, ‖z‖, Complex.arg (z / z)) = _
        rw [div_self hz0, Complex.arg_one, dev_add]
      have h4 := h2 0
      rw [zero_smul, zero_smul, add_zero, add_zero] at h4
      show (k * g) • flat none x (x + s • ((1, 0) : ℝ × ℂ)) = (k * g) • flat none x x + _
      rw [h2 s, h4, IsomStrong.isom_smul_eq (k * g) (_ + _), IsomStrong.isom_smul_eq (k * g) (btzPaperDev _), map_add, map_smul, hw]
      abel
    have hw0 : w ≠ 0 := fun h0 => fst_linear_ne_zero (k * g) (by rw [← hw, h0]; rfl)
    have hwQ : Causal.Flat.minkQ w = 0 := by
      rw [hw, Causal.Flat.minkQ_isom_linear]
      simp [Causal.Flat.minkQ, btzPaperDev, EuclideanSpace.norm_sq_eq]
    have h5 : HasDerivAt (fun s : ℝ => x + s • ((1, 0) : ℝ × ℂ)) (1, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1, 0) : ℝ × ℂ)).const_add x
    have h6 : HasDerivAt (fun s : ℝ => P x + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (P x)
    have h7 : HasDerivAt (fun s : ℝ => (F ∘ P) (x + s • ((1, 0) : ℝ × ℂ))) (fderiv ℝ (F ∘ P) x (1, 0)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := F ∘ P) ?_ h5
      rw [zero_smul, add_zero]; exact (hG.differentiableAt hn).hasFDerivAt
    have h8 : HasDerivAt (fun s : ℝ => F (P x + s • w)) (fderiv ℝ F (P x) w) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := F) ?_ h6
      rw [zero_smul, add_zero]; exact (hF.differentiableAt hn).hasFDerivAt
    have h9 : (fun s : ℝ => (F ∘ P) (x + s • ((1, 0) : ℝ × ℂ))) = fun s : ℝ => F (P x + s • w) := funext fun s => by
      rw [comp_apply, hline]
    rw [h9] at h7
    rw [show (τ z, z) = x from rfl, h7.unique h8]
    intro h10
    have := hFs w hw0 h10
    rw [hwQ] at this
    exact lt_irrefl _ this
  · have h2 : ContinuousAt (fun z' : ℂ => ((τ z', z') : ℝ × ℂ)) z := hτ.prodMk continuousAt_id
    have h3 : ContinuousAt (fun z' : ℂ => Φ (τ z', z')) z := ContinuousAt.comp (g := Φ) (f := fun z' : ℂ => ((τ z', z') : ℝ × ℂ)) hΦc h2
    filter_upwards [hτS, h2.eventually hcΦ, h3.eventually hF0] with z' a1 a2 a3
    have := a3 a1
    rw [a2] at this
    exact this

end Smooth

/-! ## 7. The isomorphism of a blunt spear neighbourhood -/

section Iso

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- **`φ⁻¹` is an open embedding on the interior** of the image of a singular isomorphism. (From the first audit of `GX/BTZ/EGeZeroSpears.lean`.) -/
theorem inv_isOpenEmbedding (hM : IsSpacetime C) {U : Set M} {T : Set Mod0} {φ : U ≃ₜ T} (h : IsSingIso φ) :
    IsOpenEmbedding (fun x : (⟨interior T, isOpen_interior⟩ : Opens Mod0) => (φ.symm ⟨x, interior_subset x.2⟩ : M)) := by
  haveI := hM.t2
  haveI := (isSpacetime_model none).t2
  haveI := (isSpacetime_model none).isEManifold.locallyConnectedSpace
  have hf := h.symm.isAEMorphism_restrict (O := ⟨interior T, isOpen_interior⟩) interior_subset
  exact EGeZeroExtensions.isOpenEmbedding_of_injOn_reg (EGeZeroExtensions.isEManifold_opens (isSpacetime_model none).isEManifold _) hM.isEManifold hf
    fun x _ y _ hxy => Subtype.ext (congrArg (fun z : T => (z : Mod0)) (φ.symm.injective (Subtype.ext hxy)))

/-- **A singular isomorphism restricts** to a smaller piece whose interior is dense and locally connected in it. (From the first audit of
`GX/BTZ/EGeZeroSpears.lean`.) -/
theorem isSingIso_shrink (hM : IsSpacetime C) {U : Set M} {T T' : Set Mod0} {φ : U ≃ₜ T} (h : IsSingIso φ) (hT : T' ⊆ T)
    (hP : IsPortly (Subtype.val ⁻¹' interior T' : Set T')) {S : Set M} (hS : S ⊆ U) (ψ : S ≃ₜ T')
    (hψ : ∀ s : S, (ψ s : Mod0) = φ ⟨s, hS s.2⟩) : IsSingIso ψ := by
  haveI := (isSpacetime_model none).isEManifold.locallyConnectedSpace
  have hid : IsSingIso (Homeomorph.refl T') :=
    isSingIso_restrict (W := ⊤) (isAEMorphism_opensSingular_val ⊤)
      (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal (subset_univ T') hP (Homeomorph.refl T') fun _ => rfl
  obtain ⟨Q, -, hQ, -, -, h1, -⟩ := hid
  set W : Opens Mod0 := ⟨interior T, isOpen_interior⟩ with hW
  have hsub : interior T' ⊆ W := interior_mono hT
  set f : W → M := fun x => (φ.symm ⟨x, interior_subset x.2⟩ : M) with hfdef
  have hf : IsAEMorphism 𝐆 𝐗 f := h.symm.isAEMorphism_restrict (O := W) interior_subset
  have ho : IsOpenEmbedding f := inv_isOpenEmbedding hM h
  have key : ∀ (s : S) (hs : (ψ s : Mod0) ∈ W), f ⟨ψ s, hs⟩ = s := fun s hs => by
    have : (⟨ψ s, interior_subset hs⟩ : T) = φ ⟨s, hS s.2⟩ := Subtype.ext (hψ s)
    show (φ.symm ⟨ψ s, interior_subset hs⟩ : M) = s
    rw [this, φ.symm_apply_apply]
  have hch : ∀ s : S, (ψ s : Mod0) ∈ interior T' ∩ Reg 𝐆 𝐗 Mod0 →
      ∃ c ∈ aeAtlas 𝐆 𝐗 M, ∃ c' ∈ aeAtlas 𝐆 𝐗 Mod0, (s : M) ∈ c.source ∧ (ψ s : Mod0) ∈ c'.source ∧
      ∃ g : 𝐆, ∀ᶠ y in 𝓝 s, c' (ψ y) = g • c y := by
    intro s hs
    set w : W := ⟨ψ s, hsub hs.1⟩ with hw
    have hwR : w ∈ Reg 𝐆 𝐗 W := by rw [reg_opensSingular]; exact hs.2
    obtain ⟨c₀, hc₀, c, hc, hx₀, hx, g, hg⟩ := exists_charts hf ho hwR
    obtain ⟨c₁, hc₁, c', hc', hx₁, hx', g', hg'⟩ :=
      exists_charts (isAEMorphism_opensSingular_val W) W.isOpen.isOpenEmbedding_subtypeVal hwR
    obtain ⟨k, hk⟩ := eventually_chart_eq hc₀ hc₁ hx₀ hx₁
    rw [key s (hsub hs.1)] at hx
    refine ⟨c, hc, c', hc', hx, hx', g' * k * g⁻¹, ?_⟩
    have hcont : ContinuousAt (fun y : S => (ψ y : Mod0)) s := (continuous_subtype_val.comp ψ.continuous).continuousAt
    have hWn : ∀ᶠ y in 𝓝 s, (ψ y : Mod0) ∈ W := hcont.eventually (W.isOpen.mem_nhds w.2)
    have hall : ∀ᶠ z in 𝓝 (w : Mod0), ∀ hz : z ∈ W, c (f ⟨z, hz⟩) = g • c₀ ⟨z, hz⟩ ∧ c' z = g' • c₁ ⟨z, hz⟩ ∧ c₁ ⟨z, hz⟩ = k • c₀ ⟨z, hz⟩ := by
      have h3 := (hg.and (hg'.and hk))
      rw [← W.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq w]
      refine eventually_map.2 (h3.mono fun z hz hz' => hz)
    filter_upwards [hWn, hcont.eventually hall] with y h1 h2
    obtain ⟨a1, a2, a3⟩ := h2 h1
    rw [key y h1] at a1
    rw [a2, a3, a1, mul_smul, mul_smul, inv_smul_smul]
  refine ⟨ψ ⁻¹' Q, Q, isPortly_preimage ψ hQ, hQ, fun _ h => h, fun s hs => ⟨?_, ?_⟩, h1, fun s hs => hch s (h1 _ hs)⟩
  · refine mem_interior.2 ⟨f '' (Subtype.val ⁻¹' interior T'), ?_,
      ho.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val), ⟨⟨ψ s, hsub (h1 _ hs).1⟩, (h1 _ hs).1, key s _⟩⟩
    rintro _ ⟨w, hw, rfl⟩
    have h4 : ψ (ψ.symm ⟨w, interior_subset hw⟩) = ⟨w, interior_subset hw⟩ := ψ.apply_symm_apply _
    have h5 : (ψ (ψ.symm ⟨w, interior_subset hw⟩) : Mod0) = w := congrArg Subtype.val h4
    have h2 := key (ψ.symm ⟨w, interior_subset hw⟩) (by rw [h5]; exact w.2)
    have h3 : (⟨(ψ (ψ.symm ⟨w, interior_subset hw⟩) : Mod0), by rw [h5]; exact w.2⟩ : W) = w := Subtype.ext h5
    rw [h3] at h2
    rw [h2]; exact Subtype.coe_prop _
  · obtain ⟨c, hc, -, -, hx, -⟩ := hch s (h1 _ hs)
    exact mem_support.2 ⟨c, hc, hx⟩

theorem interior_bspear {v R : ℝ} (hR : 0 < R) : interior (bspear v R) = co ⁻¹' inn v R := by
  rw [bspear, interior_inter, (isOpen_reg 𝐆 𝐗 Mod0).interior_eq, interior_spear hR]
  ext x
  rw [mem_inter_iff, mem_reg_iff0]
  show (_ ∧ _) ∧ _ ↔ _ < E0.fcoord (co x) ∧ 0 < E0.rad (co x) ∧ _
  rw [E0.fcoord]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, norm_pos_iff.2 h3, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, h3⟩, norm_pos_iff.1 h2⟩

theorem mem_bspear_co {v R : ℝ} {x : Mod0} : x ∈ bspear v R ↔ co x ∈ E0BluntSpear.bspear v R := by rw [bspear_eq_preimage]; exact Iff.rfl

theorem bspear_mono {v R R' : ℝ} (h : R' ≤ R) : bspear v R' ⊆ bspear v R := fun _ hx =>
  mem_bspear_co.2 (E0BluntSpear.bspear_mono h (mem_bspear_co.1 hx))

/-- The inverse of the isomorphism of a blunt spear neighbourhood, in the printed coordinates. -/
theorem exists_isPar (hM : IsSpacetime C) {S₀ : Set M} {v R : ℝ} (hR : 0 < R) (φ₀ : S₀ ≃ₜ bspear v R) (hφ₀ : IsSingIso φ₀) :
    ∃ Φ : E0 → M, IsPar v R Φ ∧ ∀ x : bspear v R, Φ (co x) = φ₀.symm x := by
  classical
  obtain ⟨x₀, hx₀⟩ := bspear_nonempty v hR
  set Φ : E0 → M := fun y => if h : co.symm y ∈ bspear v R then φ₀.symm ⟨_, h⟩ else φ₀.symm ⟨x₀, hx₀⟩ with hΦ
  have key : ∀ x : bspear v R, Φ (co x) = φ₀.symm x := fun x => by
    have h1 : co.symm (co x) ∈ bspear v R := by rw [co.symm_apply_apply]; exact x.2
    simp only [hΦ, dif_pos h1]
    congr 2
    exact Subtype.ext (co.symm_apply_apply _)
  have hmem : ∀ y ∈ E0BluntSpear.bspear v R, co.symm y ∈ bspear v R := fun y hy => mem_bspear_co.2 (by rwa [co.apply_symm_apply])
  have key' : ∀ y (hy : y ∈ E0BluntSpear.bspear v R), Φ y = φ₀.symm ⟨_, hmem y hy⟩ := fun y hy => by
    rw [← key, co.apply_symm_apply]
  have hO : innO v R = ⟨interior (bspear v R), isOpen_interior⟩ := Opens.ext (interior_bspear hR).symm
  have hin : ∀ w : innO v R, (w : Mod0) ∈ bspear v R := fun w => mem_bspear_co.2 (inn_subset v R w.2)
  haveI := (isSpacetime_model none).isEManifold.locallyConnectedSpace
  refine ⟨Φ, ⟨hR, ?_, ?_, ?_, ?_⟩, key⟩
  · rw [continuousOn_iff_continuous_restrict]
    have h1 : (E0BluntSpear.bspear v R).restrict Φ = fun y => (φ₀.symm ⟨_, hmem y.1 y.2⟩ : M) := funext fun y => key' y.1 y.2
    rw [h1]
    exact continuous_subtype_val.comp (φ₀.symm.continuous.comp ((co.symm.continuous.comp continuous_subtype_val).subtype_mk _))
  · intro y hy y' hy' h
    rw [key' y hy, key' y' hy'] at h
    exact co.symm.injective (congrArg Subtype.val (φ₀.symm.injective (Subtype.ext h)))
  · have h1 := hφ₀.symm.isAEMorphism_restrict (O := innO v R) fun x hx => hin ⟨x, hx⟩
    have h2 : (fun w : innO v R => Φ (co w)) = fun w : innO v R => (φ₀.symm ⟨w, hin w⟩ : M) := funext fun w => key ⟨w, hin w⟩
    rw [h2]; exact h1
  · have h2 : (fun w : innO v R => Φ (co w)) = fun w : innO v R => (φ₀.symm ⟨w, hin w⟩ : M) := funext fun w => key ⟨w, hin w⟩
    rw [h2]
    have h3 : ∀ (O : Opens Mod0), O = ⟨interior (bspear v R), isOpen_interior⟩ → ∀ hO : ∀ w : O, (w : Mod0) ∈ bspear v R,
        IsOpenEmbedding fun w : O => (φ₀.symm ⟨w, hO w⟩ : M) := by
      rintro O rfl hO
      exact inv_isOpenEmbedding hM hφ₀
    exact h3 _ hO hin

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- `φ₀` restricted to `𝒮 = φ₀⁻¹(T)`, onto `T`. -/
theorem exists_restrict {S₀ : Set M} {T₀ T : Set Mod0} (φ₀ : S₀ ≃ₜ T₀) (hT : T ⊆ T₀) :
    ∃ φ : pull φ₀ T ≃ₜ T, ∀ s : pull φ₀ T, (φ s : Mod0) = φ₀ ⟨s, s.2.1⟩ :=
  ⟨{ toFun := fun s => ⟨φ₀ ⟨s, s.2.1⟩, s.2.2⟩
     invFun := fun x => ⟨φ₀.symm ⟨x, hT x.2⟩, symm_mem_pull φ₀ x.2⟩
     left_inv := fun s => Subtype.ext (by simp)
     right_inv := fun x => Subtype.ext (by simp)
     continuous_toFun := (continuous_subtype_val.comp (φ₀.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
     continuous_invFun := (continuous_subtype_val.comp (φ₀.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ },
    fun _ => rfl⟩

end Iso

/-! ## 8. `btzlem:blunt_spear_neighborhood` -/

section Main

/-- `inf A = p`, for the causal order of `𝔼₀`: `p` is below `A` and above every point that is below `A`. -/
def IsInf (A : Set Mod0) (p : Mod0) : Prop :=
  (∀ x ∈ A, (modelCausality none).le ⊤ p x) ∧ ∀ y, (∀ x ∈ A, (modelCausality none).le ⊤ y x) → (modelCausality none).le ⊤ y p

theorem model_le_iff {x y : Mod0} : (modelCausality none).le ⊤ x y ↔ E0.Le (co x) (co y) :=
  (isCausalIso_modelIso none).le_top_iff.trans E0.le_top_iff

/-- An infimum is unique. -/
theorem IsInf.unique {A : Set Mod0} {p p' : Mod0} (h : IsInf A p) (h' : IsInf A p') : p = p' :=
  (globallyHyperbolic_model none).1 (h'.2 _ h.1) (h.2 _ h'.1)

/-- **The infimum of a blunt spear is its vertex**, whatever its radius. -/
theorem isInf_bspear (v : ℝ) {R : ℝ} (hR : 0 < R) : IsInf (bspear v R) (vertex v) := by
  refine ⟨fun x hx => model_le_iff.2 ?_, fun y hy => model_le_iff.2 ?_⟩
  · rw [co_vertex]; exact E0BluntSpear.isLowerBound_vertex (mem_bspear_co.1 hx)
  · rw [co_vertex]
    refine E0BluntSpear.le_vertex_of_lowerBound hR fun x hx => ?_
    have := model_le_iff.1 (hy (co.symm x) (mem_bspear_co.2 (by rwa [co.apply_symm_apply])))
    rwa [co.apply_symm_apply] at this

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- **What the lemma says of `φ₀ : 𝒮₀ → 𝔼₀`, of `Σ`, of `φ : 𝒮 → reg(𝔼₀)` and of `τ_Σ`.** -/
structure IsReduction {S₀ : Set M} {v R : ℝ} (φ₀ : S₀ ≃ₜ bspear v R) (Sig : Set M) {S : Set M} {R' : ℝ} (φ : S ≃ₜ bspear v R') (τS : ℂ → ℝ) : Prop where
  /-- `𝒮` is a blunt spear neighbourhood of radius `R'` -/
  isBluntSpearNbhd : IsBluntSpearNbhd R' S
  /-- and `φ` its isomorphism, onto the blunt spear of the vertex of `𝒮₀`; -/
  isSingIso : IsSingIso φ
  /-- `𝒮 ⊆ 𝒮₀`; -/
  subset : S ⊆ S₀
  /-- `φ = φ₀` on `𝒮`; -/
  eq : ∀ (m : M) (h : m ∈ S) (h₀ : m ∈ S₀), (φ ⟨m, h⟩ : Mod0) = φ₀ ⟨m, h₀⟩
  /-- `inf φ(𝒮) = inf φ₀(𝒮₀)`, both being the vertex; -/
  isInf : IsInf (range fun s : S => (φ s : Mod0)) (vertex v) ∧ IsInf (range fun s : S₀ => (φ₀ s : Mod0)) (vertex v)
  /-- `Σ ∩ 𝒮` is above the head, at the height of the shaft; -/
  shaft : ∀ s : S, (s : M) ∈ Sig → v + R' / 2 < (co (φ s)).1
  /-- `τ_Σ` is continuous on the punctured closed disc of radius `R'`, -/
  continuousOn : ContinuousOn τS {z | 0 < ‖z‖ ∧ ‖z‖ ≤ R'}
  /-- positive, and larger than the height of the rim of the head, -/
  pos : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ R' → 0 < τS z ∧ v + R' / 2 < τS z
  /-- its graph is `φ(Σ ∩ 𝒮)`, -/
  graph : {x : ℝ × ℂ | ∃ s : S, (s : M) ∈ Sig ∧ co (φ s) = x} = {x | (0 < ‖x.2‖ ∧ ‖x.2‖ ≤ R') ∧ x.1 = τS x.2}
  /-- and it is `C^n` where `Σ` is a `C^n` spacelike surface. -/
  contDiffAt : ∀ n : ℕ∞ω, n ≠ 0 → ∀ s : S, (s : M) ∈ Sig → IsSpacelikeAt n Sig (s : M) → ContDiffAt ℝ n τS (co (φ s)).2

/-- **The lemma for every small radius, with one function**, and its limit at the axis: `τ_Σ → +∞`. -/
theorem exists_radius (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hP : BTZType.IsEManifold M {β | 0 < β}) {Sig : Set M}
    (hS : C.IsCauchySurface Sig) {S₀ : Set M} {v R : ℝ} (hR : 0 < R) (φ₀ : S₀ ≃ₜ bspear v R) (hφ₀ : IsSingIso φ₀) :
    ∃ (ρ : ℝ) (τS : ℂ → ℝ), 0 < ρ ∧ ρ < R ∧ Tendsto τS (𝓝[≠] 0) atTop ∧
      ∀ R', 0 < R' → R' ≤ ρ → ∃ φ : pull φ₀ (bspear v R') ≃ₜ bspear v R', IsReduction φ₀ Sig φ τS := by
  obtain ⟨Φ, h, hΦ⟩ := exists_isPar hM hR φ₀ hφ₀
  obtain ⟨ρ, τS, hρ, hρR, hc, hpos, hlim, hgr⟩ := h.exists_graph hM hG hP hS
  refine ⟨ρ / 2, τS, by linarith, by linarith, hlim, fun R' hR' hR'ρ => ?_⟩
  have hR'R : R' ≤ R := by linarith
  have hsub := bspear_mono (v := v) hR'R
  obtain ⟨φ, hφ⟩ := exists_restrict φ₀ hsub
  have hiso : IsSingIso φ := isSingIso_shrink hM hφ₀ hsub (isPortly_interior_bspear v hR') (pull_subset φ₀ _) φ hφ
  have hΦφ : ∀ s : pull φ₀ (bspear v R'), Φ (co (φ s)) = s := fun s => by
    have h1 := hΦ ⟨φ s, hsub (φ s).2⟩
    rw [h1]
    have h2 : (⟨φ s, hsub (φ s).2⟩ : bspear v R) = φ₀ ⟨s, s.2.1⟩ := Subtype.ext (hφ s)
    rw [h2, φ₀.symm_apply_apply]
  have hbρ : ∀ s : pull φ₀ (bspear v R'), co (φ s) ∈ E0BluntSpear.bspear v ρ := fun s =>
    E0BluntSpear.bspear_mono (by linarith) (mem_bspear_co.1 (φ s).2)
  have hS' : ∀ s : pull φ₀ (bspear v R'), (s : M) ∈ Sig ↔ (co (φ s)).1 = τS (co (φ s)).2 := fun s => by
    rw [← hgr _ (hbρ s), hΦφ]
  have hr1 : (range fun s : pull φ₀ (bspear v R') => (φ s : Mod0)) = bspear v R' := by
    rw [show (fun s : pull φ₀ (bspear v R') => (φ s : Mod0)) = Subtype.val ∘ φ from rfl, range_comp, φ.surjective.range_eq, image_univ, Subtype.range_coe]
  have hr2 : (range fun s : S₀ => (φ₀ s : Mod0)) = bspear v R := by
    rw [show (fun s : S₀ => (φ₀ s : Mod0)) = Subtype.val ∘ φ₀ from rfl, range_comp, φ₀.surjective.range_eq, image_univ, Subtype.range_coe]
  have hpos' : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ R' → 0 < τS z ∧ v + R' / 2 < τS z := fun z h0 h1 => by
    obtain ⟨h2, h3⟩ := hpos z h0 (by linarith)
    exact ⟨h3, by linarith⟩
  refine ⟨φ, ⟨(isBluntSpearNbhd_iff hP).2 ⟨hR', v, φ, hiso⟩, hiso, pull_subset φ₀ _, fun m hm h₀ => hφ ⟨m, hm⟩, ?_, ?_, ?_, hpos', ?_, ?_⟩⟩
  · rw [hr1, hr2]; exact ⟨isInf_bspear v hR', isInf_bspear v hR⟩
  · intro s hs
    have h1 := mem_bspear_co.1 (φ s).2
    rw [(hS' s).1 hs]; exact (hpos' _ h1.2.1 h1.2.2).2
  · exact hc.mono fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  · ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(mem_bspear_co.1 (φ s).2).2, (hS' s).1 hs⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      have h3 : x ∈ E0BluntSpear.bspear v R' := by
        have h4 := (hpos' x.2 h0 h1).2
        rw [← h2] at h4
        exact mem_bspear_mk h0 h1 (by linarith)
      have h5 : co.symm x ∈ bspear v R' := mem_bspear_co.2 (by rwa [co.apply_symm_apply])
      have h6 : co (φ (φ.symm ⟨_, h5⟩)) = x := by rw [φ.apply_symm_apply, co.apply_symm_apply]
      exact ⟨φ.symm ⟨_, h5⟩, (hS' _).2 (by rw [h6]; exact h2), h6⟩
  · intro n hn s hs hsn
    set x : E0 := co (φ s) with hx
    have h1 : x ∈ E0BluntSpear.bspear v R' := mem_bspear_co.1 (φ s).2
    have h2 : (τS x.2, x.2) = x := Prod.ext ((hS' s).1 hs).symm rfl
    have hnear : ∀ᶠ z in 𝓝 x.2, 0 < ‖z‖ ∧ ‖z‖ < ρ := by
      refine (continuous_norm.continuousAt.eventually (lt_mem_nhds h1.2.1)).and (continuous_norm.continuousAt.eventually (gt_mem_nhds ?_))
      have := h1.2.2
      show ‖x.2‖ < ρ
      simp only [E0.rad] at this; linarith
    have hτc : ContinuousAt τS x.2 := (hc x.2 ⟨h1.2.1, by have := h1.2.2; simp only [E0.rad] at this; linarith⟩).continuousAt
      (hnear.mono fun z hz => ⟨hz.1, hz.2.le⟩)
    refine h.contDiffAt hn (Sig := Sig) ?_ hτc ?_ ?_
    · rw [h2]
      refine ⟨?_, h1.2.1, by linarith [h1.2.2]⟩
      have h3 := (hpos x.2 hnear.self_of_nhds.1 hnear.self_of_nhds.2.le).1
      rw [← (hS' s).1 hs] at h3
      have h4 := h1.2.2
      simp only [E0.fcoord]; linarith
    · filter_upwards [hnear] with z hz
      have h3 := (hpos z hz.1 hz.2.le).1
      exact (hgr _ (mem_bspear_mk hz.1 hz.2.le (by linarith [hz.2]))).2 rfl
    · rw [h2, hx, hΦφ]; exact hsn

/-- `btzlem:blunt_spear_neighborhood` (`BTZ_1.tex:693–701`): `M` a globally hyperbolic `𝔼_{>0}`-manifold, massive lines included, `Σ` a Cauchy surface of `M`,
`φ₀ : 𝒮₀ → 𝔼₀` a blunt spear neighbourhood in `M`; there is a blunt spear neighbourhood `φ : 𝒮 → reg(𝔼₀)` with what `IsReduction` lists. -/
theorem btzlem_blunt_spear_neighborhood (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hP : BTZType.IsEManifold M {β | 0 < β}) {Sig : Set M}
    (hS : C.IsCauchySurface Sig) {S₀ : Set M} {v R : ℝ} (hR : 0 < R) (φ₀ : S₀ ≃ₜ bspear v R) (hφ₀ : IsSingIso φ₀) :
    ∃ (R' : ℝ) (S : Set M) (φ : S ≃ₜ bspear v R') (τS : ℂ → ℝ), 0 < R' ∧ IsReduction φ₀ Sig φ τS := by
  obtain ⟨ρ, τS, hρ, -, -, h⟩ := exists_radius hM hG hP hS hR φ₀ hφ₀
  obtain ⟨φ, hφ⟩ := h ρ hρ le_rfl
  exact ⟨ρ, _, φ, τS, hρ, hφ⟩

/-- Every blunt spear neighbourhood is of the form asked by the lemma. -/
theorem exists_iso (hP : BTZType.IsEManifold M {β | 0 < β}) {R : ℝ} {S₀ : Set M} (h : IsBluntSpearNbhd R S₀) :
    0 < R ∧ ∃ (v : ℝ) (φ₀ : S₀ ≃ₜ bspear v R), IsSingIso φ₀ := (isBluntSpearNbhd_iff hP).1 h

/-- **« `Σ ∩ 𝒮` lie in the shaft », to the letter, is false**: the shaft is in `{r = R'}`, and `φ(Σ ∩ 𝒮)`, a graph over the punctured disc, is not. -/
theorem trace_not_subset_shaft {S₀ : Set M} {v R : ℝ} {φ₀ : S₀ ≃ₜ bspear v R} {Sig : Set M} {S : Set M} {R' : ℝ} {φ : S ≃ₜ bspear v R'} {τS : ℂ → ℝ}
    (h : IsReduction φ₀ Sig φ τS) : ¬ ∀ s : S, (s : M) ∈ Sig → (φ s : Mod0) ∈ bshaft v R' := by
  intro hcon
  have hR' := h.isBluntSpearNbhd.pos
  have hn : ‖((R' / 2 : ℝ) : ℂ)‖ = R' / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 : (τS ((R' / 2 : ℝ) : ℂ), ((R' / 2 : ℝ) : ℂ)) ∈ {x : ℝ × ℂ | (0 < ‖x.2‖ ∧ ‖x.2‖ ≤ R') ∧ x.1 = τS x.2} :=
    ⟨⟨by rw [hn]; linarith, by rw [hn]; linarith⟩, rfl⟩
  rw [← h.graph] at h1
  obtain ⟨s, hs, hsx⟩ := h1
  have h2 := (mem_shaft_iff.1 (hcon s hs).1).1
  rw [hsx, E0.rad, hn] at h2
  linarith

/-- **The other sense of « in the shaft »** (« along a smooth curve on the shaft », l.673): `Σ` does not meet the head of `𝒮`, and its points with `r = R'` are
in the shaft; so `Σ` meets the boundary of `𝒮` in the shaft only. -/
theorem trace_boundary {S₀ : Set M} {v R : ℝ} {φ₀ : S₀ ≃ₜ bspear v R} {Sig : Set M} {S : Set M} {R' : ℝ} {φ : S ≃ₜ bspear v R'} {τS : ℂ → ℝ}
    (h : IsReduction φ₀ Sig φ τS) (s : S) (hs : (s : M) ∈ Sig) :
    (φ s : Mod0) ∉ bhead v R' ∧ (E0.rad (co (φ s)) = R' → (φ s : Mod0) ∈ bshaft v R') := by
  have h1 := h.shaft s hs
  refine ⟨fun h2 => ?_, fun h2 => ⟨mem_shaft_iff.2 ⟨h2, h1.le⟩, (φ s).2.2⟩⟩
  obtain ⟨h3, h4⟩ := mem_head_iff.1 h2.1
  linarith

/-- **« Along a smooth curve on the shaft »** (l.673): the points of `Σ` on the shaft of `𝒮` are the graph of `τ_Σ` over the circle `r = R'`. With
`trace_boundary`, they are all the points of `Σ` on the boundary of `𝒮`, which is here its head and its shaft (l.617, l.628). -/
theorem trace_rim {S₀ : Set M} {v R : ℝ} {φ₀ : S₀ ≃ₜ bspear v R} {Sig : Set M} {S : Set M} {R' : ℝ} {φ : S ≃ₜ bspear v R'} {τS : ℂ → ℝ}
    (h : IsReduction φ₀ Sig φ τS) :
    {x : ℝ × ℂ | ∃ s : S, (s : M) ∈ Sig ∧ (φ s : Mod0) ∈ bshaft v R' ∧ co (φ s) = x} = {x | ‖x.2‖ = R' ∧ x.1 = τS x.2} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, hsh, rfl⟩
    exact ⟨(mem_shaft_iff.1 hsh.1).1, ((Set.ext_iff.1 h.graph _).1 ⟨s, hs, rfl⟩).2⟩
  · rintro x ⟨h1, h2⟩
    obtain ⟨s, hs, rfl⟩ := (Set.ext_iff.1 h.graph x).2 ⟨⟨h1 ▸ h.isBluntSpearNbhd.pos, h1.le⟩, h2⟩
    exact ⟨s, hs, (trace_boundary h s hs).2 h1, rfl⟩

end Main

/-! ## 9. Instances -/

section Instances

/-- **An instance with a massive line.** For `α > 0`, `α ≠ 2π`: a globally hyperbolic `𝔼_{>0}`-manifold with points of type `α`, a Cauchy surface of it, and, for every
`R > 0`, a blunt spear neighbourhood of radius `R`: all the hypotheses of `btzlem_blunt_spear_neighborhood` at once. The manifold is `𝔼_α ⊔ reg(𝔼₀)`. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (D : Causal.Causality N) (Sig : Set N),
      IsSpacetime D ∧ D.GloballyHyperbolic ∧ BTZType.IsEManifold N {β | 0 < β} ∧ (singType N α).Nonempty ∧ D.IsCauchySurface Sig ∧
      ∀ R : ℝ, 0 < R → ∃ (S₀ : Set N) (v : ℝ) (φ₀ : S₀ ≃ₜ bspear v R), IsSingIso φ₀ := by
  obtain ⟨N, _, _, D, O, hD, hG, -, ⟨p, hp⟩, hO, hOE, hOα, hsp⟩ := EGeZeroSpears.exists_instance h0 h2
  have hOs := isSpacetime_opens hD O ((singularFlatAxioms hD).causallyArcConnected.absolutelyMinimalOn_all O)
  obtain ⟨hOG, -, -, Sig, hSig⟩ := btzrem_reg_GH hD hG hO
  refine ⟨O, _, _, _, Sig, hOs, hOG, hOE, hOα, hSig, fun R hR => ?_⟩
  obtain ⟨U, -, -, -, hU⟩ := hsp p hp R hR
  obtain ⟨-, v, φ₀, hφ₀⟩ := exists_iso hOE hU
  exact ⟨_, v, φ₀, hφ₀⟩

end Instances

/-! ## 10. « Smooth » -/

section Smoothness

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- **The lemma with « smooth » as printed, for a `Σ` that is a `C^n` spacelike surface at its regular points**, `1 ≤ n ≤ ω`: `τ_Σ` is `C^n` on the
punctured disc. This is l.227's « smooth and spacelike » Cauchy surface; nothing is asked where `Σ` meets a massive line. -/
theorem btzlem_blunt_spear_neighborhood_smooth (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hP : BTZType.IsEManifold M {β | 0 < β}) {Sig : Set M}
    (hS : C.IsCauchySurface Sig) {n : ℕ∞ω} (hn : n ≠ 0) (hSn : ∀ m ∈ Sig, m ∈ Reg 𝐆 𝐗 M → IsSpacelikeAt n Sig m)
    {S₀ : Set M} {v R : ℝ} (hR : 0 < R) (φ₀ : S₀ ≃ₜ bspear v R) (hφ₀ : IsSingIso φ₀) :
    ∃ (R' : ℝ) (S : Set M) (φ : S ≃ₜ bspear v R') (τS : ℂ → ℝ), 0 < R' ∧ IsReduction φ₀ Sig φ τS ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ R' → ContDiffAt ℝ n τS z := by
  obtain ⟨ρ, τS, hρ, hρR, -, h⟩ := exists_radius hM hG hP hS hR φ₀ hφ₀
  obtain ⟨φ, hφ⟩ := h ρ hρ le_rfl
  refine ⟨ρ, _, φ, τS, hρ, hφ, fun z h0 h1 => ?_⟩
  have hz : (τS z, z) ∈ {x : ℝ × ℂ | (0 < ‖x.2‖ ∧ ‖x.2‖ ≤ ρ) ∧ x.1 = τS x.2} := ⟨⟨h0, h1⟩, rfl⟩
  rw [← hφ.graph] at hz
  obtain ⟨s, hs, hsz⟩ := hz
  obtain ⟨Φ, hΦ, hΦφ⟩ := exists_isPar hM hR φ₀ hφ₀
  have h2 : Φ (co (φ s)) = s := by
    rw [hφ.eq s s.2 (hφ.subset s.2), hΦφ, φ₀.symm_apply_apply]
  have h3 : co (φ s) ∈ inn v R := by
    refine ⟨?_, (mem_bspear_co.1 (φ s).2).2.1, (mem_bspear_co.1 (φ s).2).2.2.trans_lt hρR⟩
    have h4 := hφ.shaft s hs
    have h5 := (mem_bspear_co.1 (φ s).2).2.2
    rw [E0.fcoord]; linarith
  have h4 := hφ.contDiffAt n hn s hs (hSn s hs (h2 ▸ hΦ.mem_reg h3))
  rwa [hsz] at h4

/-- The function `H(τ) = e^{-τ}(1 + (sin τ + cos τ)/2)`: `H > 0`, `H' = -e^{-τ}(1 + sin τ)`. -/
noncomputable def prof (t : ℝ) : ℝ := Real.exp (-t) * (1 + (Real.sin t + Real.cos t) / 2)

theorem hasDerivAt_prof (t : ℝ) : HasDerivAt prof (-(Real.exp (-t) * (1 + Real.sin t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by simpa using (hasDerivAt_neg t).exp
  have h2 : HasDerivAt (fun t : ℝ => 1 + (Real.sin t + Real.cos t) / 2) ((Real.cos t + -Real.sin t) / 2) t :=
    (((Real.hasDerivAt_sin t).add (Real.hasDerivAt_cos t)).div_const 2).const_add 1
  exact (h1.mul h2).congr_deriv (by ring)

theorem contDiff_prof : ContDiff ℝ ω prof := by unfold prof; fun_prop

theorem prof_bounds (t : ℝ) : Real.exp (-t) / 4 ≤ prof t ∧ prof t ≤ 2 * Real.exp (-t) := by
  have h := Real.exp_pos (-t)
  have h1 := Real.sin_sq_add_cos_sq t
  have h2 : -(3 / 2) ≤ Real.sin t + Real.cos t := by nlinarith [sq_nonneg (Real.sin t - Real.cos t), sq_nonneg (Real.sin t + Real.cos t)]
  have h3 : Real.sin t + Real.cos t ≤ 2 := by linarith [Real.sin_le_one t, Real.cos_le_one t]
  unfold prof
  constructor <;> nlinarith

theorem prof_pos (t : ℝ) : 0 < prof t := lt_of_lt_of_le (by positivity) (prof_bounds t).1

theorem prof_strictAnti : StrictAnti prof := by
  have ha : Antitone prof := antitone_of_deriv_nonpos (fun t => (hasDerivAt_prof t).differentiableAt) fun t => by
    rw [(hasDerivAt_prof t).deriv]
    have := Real.exp_pos (-t); nlinarith [Real.neg_one_le_sin t]
  intro a b hab
  refine lt_of_le_of_ne (ha hab.le) fun heq => ?_
  have hsin : ∀ t ∈ Ioo a b, Real.sin t = -1 := fun t ht => by
    have h1 : prof =ᶠ[𝓝 t] fun _ => prof a := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact le_antisymm (ha hs.1.le) (heq ▸ ha hs.2.le)
    have h2 := (hasDerivAt_prof t).unique ((hasDerivAt_const t (prof a)).congr_of_eventuallyEq h1)
    have h3 := Real.exp_pos (-t)
    have h4 : 1 + Real.sin t = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left h3.ne'
    linarith
  have hcos : ∀ t ∈ Ioo a b, Real.cos t = 0 := fun t ht => by
    have := Real.sin_sq_add_cos_sq t
    rw [hsin t ht] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab
  have h1 : Real.cos =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hcos s hs
  have h2 := (Real.hasDerivAt_cos t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h1)
  rw [hsin t ht] at h2; norm_num at h2

/-- `reg(𝔼₀)`, in the printed coordinates. -/
def offAxis : Opens E0 := ⟨{x | 0 < E0.rad x}, isOpen_lt continuous_const E0.continuous_rad⟩

/-- A causal curve of `reg(𝔼₀)` on which `τ` is bounded below and `r` bounded away from `0` can be extended to the past. -/
theorem pastExtensible_offAxis {J : Set ℝ} {γ : ℝ → E0} (hγ : E0.causality.CausalCurveIn offAxis J γ) (hJ : BddBelow J) {a c : ℝ} (hc : 0 < c)
    (hT : ∀ u ∈ J, a < (γ u).1 ∧ c ≤ E0.rad (γ u)) : E0.causality.PastExtensible offAxis J γ := by
  by_cases hmin : ∃ a', IsLeast J a'
  · obtain ⟨a', ha⟩ := hmin
    exact Causal.Causality.pastExtensible_of_isLeast E0.causallyArcConnected E0.isCausal hγ ha (E0.Jminus_ne_singleton (hγ.mem ha.1))
  have hglb : IsGLB J (sInf J) := isGLB_csInf hγ.nonempty hJ
  have hαJ : sInf J ∉ J := fun hα => hmin ⟨_, hα, hglb.1⟩
  have hgt : ∀ u ∈ J, sInf J < u := fun u hu => lt_of_le_of_ne (hglb.1 hu) fun he => hαJ (he ▸ hu)
  obtain ⟨p, hp⟩ := E0.exists_tendsto_of_bddBelow (fun u hu u' hu' h => E0.le_top_iff.1 (E0.causality.le_mono le_top (hγ.le_of_le hu hu' h)))
    hγ.nonempty hγ.ordConnected hglb hαJ ⟨a, by rintro _ ⟨u, hu, rfl⟩; exact (hT u hu).1.le⟩
  obtain ⟨u₀, hu₀⟩ := hγ.nonempty
  have hpr : c ≤ E0.rad p := ge_of_tendsto ((E0.continuous_rad.tendsto p).comp hp) (by
    filter_upwards [Ioo_mem_nhdsGT (hgt u₀ hu₀)] with u hu
    obtain ⟨u', hu', h'⟩ := (isGLB_lt_iff hglb).1 hu.1
    exact (hT u (hγ.ordConnected.out hu' hu₀ ⟨h'.le, hu.2.le⟩)).2)
  have hpO : p ∈ offAxis := hc.trans_le hpr
  exact Causal.Causality.pastExtensible_of_tendsto_opens E0.isClosed_Jminus E0.stronglyCausal E0.causallyArcConnected E0.isCausal hγ hpO hgt
    (Causal.Flat.ordConnected_insert_of_isGLB hγ.ordConnected hglb) hp (E0.Jminus_ne_singleton hpO)

/-- The same to the future, `r` being bounded away from `0` after `u₀`. -/
theorem futureExtensible_offAxis {J : Set ℝ} {γ : ℝ → E0} (hγ : E0.causality.CausalCurveIn offAxis J γ) (hJ : BddAbove J) {a c u₀ : ℝ} (hc : 0 < c)
    (hT : ∀ u ∈ J, (γ u).1 < a) (hu₀ : u₀ ∈ J) (hr : ∀ u ∈ J, u₀ ≤ u → c ≤ E0.rad (γ u)) : E0.causality.FutureExtensible offAxis J γ := by
  by_cases hmax : ∃ b', IsGreatest J b'
  · obtain ⟨b', hb⟩ := hmax
    exact Causal.Causality.futureExtensible_of_isGreatest E0.causallyArcConnected E0.isCausal hγ hb (E0.Jplus_ne_singleton (hγ.mem hb.1))
  have hlub : IsLUB J (sSup J) := isLUB_csSup hγ.nonempty hJ
  have hβJ : sSup J ∉ J := fun hβ => hmax ⟨_, hβ, hlub.1⟩
  have hlt : ∀ u ∈ J, u < sSup J := fun u hu => lt_of_le_of_ne (hlub.1 hu) fun he => hβJ (he ▸ hu)
  obtain ⟨p, hp⟩ := E0.exists_tendsto_of_bddAbove (fun u hu u' hu' h => E0.le_top_iff.1 (E0.causality.le_mono le_top (hγ.le_of_le hu hu' h)))
    hγ.nonempty hγ.ordConnected hlub hβJ ⟨a, by rintro _ ⟨u, hu, rfl⟩; exact (hT u hu).le⟩
  have hpr : c ≤ E0.rad p := ge_of_tendsto ((E0.continuous_rad.tendsto p).comp hp) (by
    filter_upwards [Ioo_mem_nhdsLT (hlt u₀ hu₀)] with u hu
    obtain ⟨u', hu', h'⟩ := (lt_isLUB_iff hlub).1 hu.2
    exact hr u (hγ.ordConnected.out hu₀ hu' ⟨hu.1.le, h'.le⟩) hu.1.le)
  have hpO : p ∈ offAxis := hc.trans_le hpr
  exact Causal.Causality.futureExtensible_of_tendsto_opens E0.isClosed_Jplus E0.stronglyCausal E0.causallyArcConnected E0.isCausal hγ hpO hlt
    (Causal.Flat.ordConnected_insert_of_isLUB hγ.ordConnected hlub) hp (E0.Jplus_ne_singleton hpO)

/-- `{r = H(τ)}` is a Cauchy surface of `reg(𝔼₀)`: `r - H(τ)` increases strictly along `≤`, and a curve on which it keeps one sign has `τ` bounded and `r` bounded
away from `0` on one side. -/
theorem isCauchySurfaceOn_prof : E0.causality.IsCauchySurfaceOn offAxis {x : E0 | E0.rad x = prof x.1} := by
  intro I γ hγ
  set k : E0 → ℝ := fun x => E0.rad x - prof x.1 with hk
  have hkc : Continuous k := E0.continuous_rad.sub (contDiff_prof.continuous.comp continuous_fst)
  have hle := fun u (hu : u ∈ I) u' (hu' : u' ∈ I) h => E0.causality.le_mono le_top (hγ.1.le_of_le hu hu' h)
  have hlt : ∀ x y : E0, E0.causality.le ⊤ x y → x ≠ y → k x < k y := fun x y h hne => by
    have h1 := (E0.calculus_le h).2.2.2.1
    have h2 := prof_strictAnti (E0Class.fst_lt_of_le h hne)
    simp only [hk]; linarith
  obtain ⟨u₀, hu₀⟩ := hγ.1.nonempty
  have hr₀ : 0 < E0.rad (γ u₀) := hγ.1.mem hu₀
  obtain ⟨hpi, hfi⟩ := Causal.Causality.inextensible_iff.1 hγ
  obtain ⟨hd, hsub, htan, hpast, hfut⟩ := hγ.1.arctanReparam
  have hbb : BddBelow (Real.arctan '' I) := ⟨-(Real.pi / 2), fun u hu => (hsub hu).1.le⟩
  have hba : BddAbove (Real.arctan '' I) := ⟨Real.pi / 2, fun u hu => (hsub hu).2.le⟩
  have hprof : ∀ s t : ℝ, prof s < prof t → t < s := fun s t h => prof_strictAnti.lt_iff_gt.1 h
  have hexp : ∀ c : ℝ, 0 < c → ∃ A B : ℝ, prof A ≤ c ∧ c ≤ prof B := fun c hc => by
    refine ⟨-Real.log (c / 2), -Real.log (4 * c), ?_, ?_⟩
    · have := (prof_bounds (-Real.log (c / 2))).2
      rw [neg_neg, Real.exp_log (by linarith)] at this; linarith
    · have := (prof_bounds (-Real.log (4 * c))).1
      rw [neg_neg, Real.exp_log (by linarith)] at this; linarith
  obtain ⟨A, B, hA, hB⟩ := hexp _ hr₀
  obtain ⟨s₁, hs₁, h₁⟩ : ∃ s ∈ I, k (γ s) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hb : ∀ s ∈ I, min B (γ u₀).1 - 1 < (γ s).1 ∧ min (prof (γ u₀).1) (E0.rad (γ u₀)) ≤ E0.rad (γ s) := fun s hs => by
      have h2 := hcon s hs
      simp only [hk] at h2
      rcases le_total s u₀ with h | h
      · have h1 := E0.calculus_le (hle s hs u₀ hu₀ h)
        have h3 := hprof (γ s).1 B (by linarith [h1.2.2.2.1])
        have h4 := prof_strictAnti.antitone h1.2.2.1
        exact ⟨by linarith [min_le_left B (γ u₀).1], (min_le_left _ _).trans (by linarith)⟩
      · have h1 := E0.calculus_le (hle u₀ hu₀ s hs h)
        exact ⟨by linarith [h1.2.2.1, min_le_right B (γ u₀).1], (min_le_right _ _).trans h1.2.2.2.1⟩
    exact hpi.2 (hpast (pastExtensible_offAxis hd hbb (lt_min (prof_pos _) hr₀) fun u hu => hb _ (htan u hu)))
  obtain ⟨s₂, hs₂, h₂⟩ : ∃ s ∈ I, 0 ≤ k (γ s) := by
    by_contra hcon
    push Not at hcon
    have hb : ∀ s ∈ I, (γ s).1 < max A (γ u₀).1 + 1 := fun s hs => by
      have h2 := hcon s hs
      simp only [hk] at h2
      rcases le_total u₀ s with h | h
      · have h1 := E0.calculus_le (hle u₀ hu₀ s hs h)
        linarith [hprof A (γ s).1 (by linarith [h1.2.2.2.1]), le_max_left A (γ u₀).1]
      · linarith [(E0.calculus_le (hle s hs u₀ hu₀ h)).2.2.1, le_max_right A (γ u₀).1]
    refine hfi.2 (hfut (futureExtensible_offAxis hd hba hr₀ (fun u hu => hb _ (htan u hu)) (mem_image_of_mem _ hu₀) ?_))
    rintro _ ⟨s, hs, rfl⟩ h
    show _ ≤ E0.rad (γ (Real.tan (Real.arctan s)))
    rw [Real.tan_arctan]
    exact (E0.calculus_le (hle u₀ hu₀ s hs (Real.arctan_strictMono.le_iff_le.1 h))).2.2.2.1
  have huniq : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → k (γ s) = 0 → k (γ t) = 0 → γ s = γ t := fun s hs t ht hst h1 h2 => by
    by_contra hne
    have := hlt _ _ (hle s hs t ht hst) hne
    rw [h1, h2] at this; exact lt_irrefl _ this
  obtain ⟨s, hs, hsc⟩ : ∃ s ∈ I, k (γ s) = 0 := by
    rcases le_total s₁ s₂ with h12 | h21
    · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc h12 (hkc.comp_continuousOn (hγ.1.continuousOn_Icc hs₁ hs₂)) ⟨h₁, h₂⟩
      exact ⟨s, hγ.1.ordConnected.out hs₁ hs₂ hs, hs0⟩
    · by_cases hne : γ s₂ = γ s₁
      · exact ⟨s₂, hs₂, le_antisymm (hne ▸ h₁) h₂⟩
      · exact ⟨s₂, hs₂, le_antisymm (by linarith [hlt _ _ (hle s₂ hs₂ s₁ hs₁ h21) hne]) h₂⟩
  refine ⟨γ s, ⟨⟨s, hs, rfl⟩, sub_eq_zero.1 hsc⟩, ?_⟩
  rintro _ ⟨⟨t, ht, rfl⟩, htc⟩
  have htc' : k (γ t) = 0 := sub_eq_zero.2 htc
  rcases le_total s t with h' | h'
  · exact (huniq s hs t ht h' hsc htc').symm
  · exact huniq t ht s hs h' htc' hsc

/-- The points where the tangent plane of `{r = H(τ)}` is light-like: `τ_k = -π/2 + 2πk`, `H'(τ_k) = 0`, and `H(τ_k) → 0`. -/
theorem exists_flat {ε : ℝ} (hε : 0 < ε) : ∃ t : ℝ, prof t < ε ∧ HasDerivAt prof 0 t := by
  have h1 : Tendsto (fun n : ℕ => 2 * Real.exp (-((n : ℝ) * (2 * π) - π / 2))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (2 * π) - π / 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul 2
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  refine ⟨(n : ℝ) * (2 * π) - π / 2, (prof_bounds _).2.trans_lt hn, ?_⟩
  have h3 := hasDerivAt_prof ((n : ℝ) * (2 * π) - π / 2)
  have h4 : Real.sin ((n : ℝ) * (2 * π) - π / 2) = -1 := by
    rw [Real.sin_sub_pi_div_two, Real.cos_nat_mul_two_pi]
  rwa [h4, add_neg_cancel, mul_zero, neg_zero] at h3

/-- **« Smooth », as printed, is false, and a smooth `Σ` is not enough.** `N = reg(𝔼₀)`, `Σ = {r = H(τ)}`: a Cauchy surface, the zero set of a real analytic
function with no critical point on it. For every blunt spear neighbourhood `φ₀ = id` of `N`, whatever `φ : 𝒮 → reg(𝔼₀)` and `τ_Σ` are taken in the lemma, `τ_Σ` is
not differentiable on the punctured disc. The tangent plane of `Σ` is light-like, and contains `∂_τ`, along circles as near to the axis as one wants. -/
theorem exists_nonsmooth : ∃ (O : Opens Mod0) (Sig : Set O), (O : Set Mod0) = Reg 𝐆 𝐗 Mod0 ∧ IsSpacetime (openCausality (modelCausality none) O) ∧
    (openCausality (modelCausality none) O).GloballyHyperbolic ∧ BTZType.IsEManifold O {β | 0 < β} ∧
    (openCausality (modelCausality none) O).IsCauchySurface Sig ∧
    (∃ F : ℝ × ℂ → ℝ, ContDiff ℝ ω F ∧ ∀ x : O, (x ∈ Sig ↔ F (co x) = 0) ∧ (x ∈ Sig → fderiv ℝ F (co x) ≠ 0)) ∧
    ∀ v R : ℝ, 0 < R → ∃ (S₀ : Set O) (φ₀ : S₀ ≃ₜ bspear v R), IsSingIso φ₀ ∧ (∀ s : S₀, (φ₀ s : Mod0) = (s : O)) ∧
      ∀ (S : Set O) (R' : ℝ) (φ : S ≃ₜ bspear v R') (τS : ℂ → ℝ), IsReduction φ₀ Sig φ τS →
        ∃ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ < R' ∧ ¬ DifferentiableAt ℝ τS z := by
  have hD := isSpacetime_model none
  have hRT : Reg 𝐆 𝐗 Mod0 = regType Mod0 {β | 0 < β} := by
    rw [regType_pos_eq hD.isEManifold]
    ext x
    refine ⟨fun h h' => h'.1 h, fun h => ?_⟩
    by_contra h'
    exact h ⟨h', hasType_model none x⟩
  let O : Opens Mod0 := ⟨Reg 𝐆 𝐗 Mod0, isOpen_reg 𝐆 𝐗 Mod0⟩
  obtain ⟨hG, hOs, hOE, -⟩ := btzrem_reg_GH hD (globallyHyperbolic_model none) (R := O) hRT
  haveI := hOs.isEManifold.locallyConnectedSpace
  set S' : Set Mod0 := {x | E0.rad (co x) = prof (co x).1} with hS'
  have hrad : ∀ x : O, 0 < E0.rad (co x) := fun x => E0.rad_pos.2 (mem_reg_iff0.1 x.2)
  refine ⟨O, Subtype.val ⁻¹' S', rfl, hOs, hG, hOE, ?_, ⟨fun x => ‖x.2‖ ^ 2 - prof x.1 ^ 2, ?_, fun x => ⟨?_, fun _ h => ?_⟩⟩, fun v R hR => ?_⟩
  · refine Causal.Causality.IsCauchySurfaceOn.toSubtype ((isCausalIso_modelIso none).isCauchySurfaceOn_image_iff.2 ?_)
    have h1 : (modelIso none).opensCongr O = offAxis := by
      ext y
      rw [Causal.coe_opensCongr]
      refine ⟨?_, fun hy => ⟨co.symm y, ?_, co.apply_symm_apply y⟩⟩
      · rintro ⟨x, hx, rfl⟩; exact hrad ⟨x, hx⟩
      · refine mem_reg_iff0.2 ?_
        rw [co.apply_symm_apply]; exact E0.rad_pos.1 hy
    have h2 : modelIso none '' S' = {x : E0 | E0.rad x = prof x.1} := by
      ext y
      refine ⟨?_, fun hy => ⟨co.symm y, ?_, co.apply_symm_apply y⟩⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
      · show E0.rad (co (co.symm y)) = prof (co (co.symm y)).1
        rw [co.apply_symm_apply]; exact hy
    rw [h1, h2]
    exact isCauchySurfaceOn_prof
  · exact (contDiff_norm_sq ℝ |>.comp contDiff_snd).sub ((contDiff_prof.comp contDiff_fst).pow 2)
  · show E0.rad (co x) = _ ↔ E0.rad (co x) ^ 2 - _ = 0
    rw [sub_eq_zero, pow_left_inj₀ (hrad x).le (prof_pos _).le two_ne_zero]
  · set y : ℝ × ℂ := co x with hy
    have hF : DifferentiableAt ℝ (fun x : ℝ × ℂ => ‖x.2‖ ^ 2 - prof x.1 ^ 2) y :=
      (((contDiff_norm_sq ℝ |>.comp contDiff_snd).sub ((contDiff_prof.comp contDiff_fst).pow 2)).differentiable (n := ω) (by simp)) y
    have hc : HasDerivAt (fun s : ℝ => ((y.1, s • y.2) : ℝ × ℂ)) (0, y.2) 1 := by
      simpa using (hasDerivAt_const (1 : ℝ) y.1).prodMk ((hasDerivAt_id (1 : ℝ)).smul_const y.2)
    have h1 : HasFDerivAt (fun x : ℝ × ℂ => ‖x.2‖ ^ 2 - prof x.1 ^ 2) (0 : ℝ × ℂ →L[ℝ] ℝ) ((y.1, (1 : ℝ) • y.2) : ℝ × ℂ) := by
      rw [one_smul, ← h]; exact hF.hasFDerivAt
    have h2 := h1.comp_hasDerivAt (1 : ℝ) hc
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2 * ‖y.2‖ ^ 2 - prof y.1 ^ 2) (2 * ‖y.2‖ ^ 2) 1 := by
      simpa using ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖y.2‖ ^ 2)).sub_const (prof y.1 ^ 2)
    have h4 := h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [mul_pow]))
    have h5 : 0 < ‖y.2‖ := hrad x
    have h6 : (0 : ℝ) = 2 * ‖y.2‖ ^ 2 := h4
    nlinarith [pow_pos h5 2]
  · have hW : bspear v R ⊆ O := fun x hx => hx.2
    obtain ⟨φ₀, hφ₀⟩ := exists_homeo (f := (id : O → O)) IsOpenEmbedding.id hW
    have hid : ∀ s, (φ₀ s : Mod0) = (s : O) := fun s => congrArg Subtype.val (hφ₀ s)
    refine ⟨_, φ₀, isSingIso_restrict isAEMorphism_id IsOpenEmbedding.id hW (isPortly_interior_bspear v hR) φ₀ hφ₀, hid, fun S R' φ τS h => ?_⟩
    obtain ⟨t, ht, htd⟩ := exists_flat h.isBluntSpearNbhd.pos
    have key : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ R' → prof (τS z) = ‖z‖ := fun z h0 h1 => by
      have hz : (τS z, z) ∈ {x : ℝ × ℂ | (0 < ‖x.2‖ ∧ ‖x.2‖ ≤ R') ∧ x.1 = τS x.2} := ⟨⟨h0, h1⟩, rfl⟩
      rw [← h.graph] at hz
      obtain ⟨s, hs, hsz⟩ := hz
      rw [h.eq s s.2 (h.subset s.2), hid] at hsz
      have h2 : E0.rad (co ((s : O) : Mod0)) = prof (co ((s : O) : Mod0)).1 := hs
      rw [hsz] at h2; exact h2.symm
    have hn : ∀ s : ℝ, 0 < s → ‖(s : ℂ)‖ = s := fun s hs => by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
    have hp := prof_pos t
    refine ⟨(prof t : ℂ), by rw [hn _ hp]; exact hp, by rw [hn _ hp]; exact ht, fun hd => ?_⟩
    have ht' : τS (prof t : ℂ) = t := prof_strictAnti.injective (by rw [key _ (by rw [hn _ hp]; exact hp) (by rw [hn _ hp]; exact ht.le), hn _ hp])
    have h1 : HasDerivAt (fun s : ℝ => τS (s : ℂ)) (fderiv ℝ τS (prof t : ℂ) 1) (prof t) :=
      hd.hasFDerivAt.comp_hasDerivAt _ Complex.ofRealCLM.hasDerivAt
    have h2 := HasDerivAt.comp (prof t) (h₂ := prof) (by rw [ht']; exact htd) h1
    have h3 : (prof ∘ fun s : ℝ => τS (s : ℂ)) =ᶠ[𝓝 (prof t)] fun s => s := by
      filter_upwards [Ioo_mem_nhds hp ht] with s hs
      show prof (τS (s : ℂ)) = s
      rw [key _ (by rw [hn _ hs.1]; exact hs.1) (by rw [hn _ hs.1]; exact hs.2.le), hn _ hs.1]
    have h4 := h2.unique ((hasDerivAt_id (prof t)).congr_of_eventuallyEq h3)
    rw [zero_mul] at h4
    exact zero_ne_one h4

end Smoothness

end EGeZeroBluntSpear

end GX
