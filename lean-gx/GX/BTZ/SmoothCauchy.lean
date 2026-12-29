import GX.BTZ.CuspCauchy
import GX.BTZ.EGeZeroAddParam

/-!
# btz l.227 for the `𝔼_{≥0}`-manifolds: « smooth » at the singular points too

`papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, standard axioms. No row is marked.

> Then, a $\mass{}$-manifold is called Cauchy-compact (resp. Cauchy-complete) if there exists a smooth spacelike Cauchy-surface $\Sigma$ in $M$ which is
> compact (resp. metrically complete). (l.227)
>
> A $\mass{\geq 0}$-manifold $M$ is smooth $3$-manifold (l.395)

`GX.CuspCauchy.IsCauchyCompact` and `IsCauchyComplete` ask nothing of `Σ` at the singular points of `M`. By l.395 « smooth » has a sense there:
`GX.EGeZeroAddParam.IsSurface`. Here are the two notions with this clause, and the theorem of `GX/BTZ/CuspCauchy.lean` for them.

* `IsSmoothCauchyCompact`, `IsSmoothCauchyComplete`: l.227, the singular points included. They imply the weak notions (`weak`), and are the same when `M`
  has no singular point (`isSmoothCauchyComplete_iff_of_sing_eq_empty`).
* `isSurfaceAt_of_isSpacelikeAt`, `isSurface_iff`: at a regular point « smooth and space-like » in a flat chart implies « smooth » in the sense of l.395.
* `isSurface_star`, `isSmoothCauchyComplete_reg`: `Σ*` is smooth at its massive points if `Σ` is; so `reg_{>0}(M)` is Cauchy-complete in the strong sense if `M` is
  Cauchy-complete or Cauchy-compact in the strong sense, the spears being given.
* `isGraphIn_of_isSpearMap`: the spears of `GX.EGeZeroAddParam.add_BTZ_param` satisfy the hypothesis of `GX.CuspCauchy.exists_star`.
* `isSpacelikeAt_iff`: the `IsSpacelikeAt` of the two files are the same.

« Space-like » is asked at the regular points only, the metric being undefined at the others. With the closed cones of l.568 one could ask that the tangent
plane at a singular point meets the cone at `0` only. This is more (by hand): in `𝔼_α`, `α ≠ 2π`, `t = k x/(1 + r²)`, `x = r cos θ`, `k = min(1, α/2π)`, is a
smooth Cauchy surface, space-like for `r > 0`, whose tangent plane at `r = 0` contains a limit of light-like vectors. `Σ*` is `Σ` near its massive
points (last clause of `GX.CuspCauchy.exists_star`), so what is asked of `Σ` there passes to `Σ*`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real ContDiff

namespace SmoothCauchy

open EGeZeroBridge EGeZeroCausality IsomFamily SingSubmanifold
open EGeZeroAddParam (IsSurface IsSurfaceAt)
open CuspCauchy (IsSmoothCauchySurface IsSpacelikeSurface SpearFamily IsMetricallyComplete IsGraphIn)

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u w

attribute [local instance] causalStr

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M} {x : M}

/-! ## 1. A space-like surface is a surface of the smooth 3-manifold `M` -/

/-- « Space-like at a regular point » is the same in the two files. -/
theorem isSpacelikeAt_iff {n : ℕ∞} : EGeZeroAddParam.IsSpacelikeAt n S x ↔ CuspCauchy.IsSpacelikeAt n S x := by
  constructor
  · rintro ⟨c, hc, hx, F, h1, -, h3, h4⟩; exact ⟨c, hc, hx, F, h1, h4, h3⟩
  · rintro ⟨c, hc, hx, F, h1, h2, h3⟩; exact ⟨c, hc, hx, F, h1, CuspCauchy.fderiv_ne_zero h2, h3, h2⟩

/-- A flat chart read in a chart into a model is analytic with invertible differential at each regular point, the axis of `𝔼_{2π}` included. -/
theorem diffeoAt_flat {a : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart a e) (hx : x ∈ e.source)
    {c : OpenPartialHomeomorph M 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 M) (hxc : x ∈ c.source) : DiffeoAt (fun q => c (e.symm q)) (e x) := by
  set S : Opens M := ⟨e.source, e.open_source⟩ with hS
  set f : S → EAll a := fun y => (eCoord a).symm (e y) with hf
  have hfo : IsOpenEmbedding f := by
    refine (eCoord a).symm.isOpenEmbedding.comp ?_
    exact e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding
  have hxr : (⟨x, hx⟩ : S) ∈ Reg 𝐆 𝐗 S := by
    rw [reg_opensSingular]; exact mem_support.2 ⟨c, hc, hxc⟩
  obtain ⟨d, hd, d', hd', h1, h2, g₁, hg₁⟩ := exists_charts (isAEMorphism_opensSingular_val S)
    S.isOpen.isOpenEmbedding_subtypeVal hxr
  obtain ⟨k, hk, k', hk', h3, h4, g₂, hg₂⟩ := exists_charts he hfo hxr
  obtain ⟨g₃, hg₃⟩ := EGeZeroSpears.eventually_chart_eq hd hk h1 h3
  obtain ⟨g₄, hg₄⟩ := EGeZeroSpears.eventually_chart_eq hd' hc h2 hxc
  have hev : ∀ᶠ y : S in 𝓝 ⟨x, hx⟩, c y = (g₄ * g₁ * g₃⁻¹ * g₂⁻¹) • k' ((eCoord a).symm (e y)) := by
    filter_upwards [hg₁, hg₂, hg₃, continuous_subtype_val.continuousAt.eventually hg₄] with y e1 e2 e3 e4
    rw [show k' ((eCoord a).symm (e y)) = g₂ • k y from e2, e3, e4, e1]
    simp only [mul_smul, inv_smul_smul]
  set g := g₄ * g₁ * g₃⁻¹ * g₂⁻¹
  have h7 := diffeoAt_chart hk' h4
  rw [show eCoord a (f ⟨x, hx⟩) = e x from (eCoord a).apply_symm_apply _] at h7
  refine ((diffeoAt_smul g _).comp h7).congr ?_
  have h5 : ∀ᶠ y in 𝓝 x, c y = g • k' ((eCoord a).symm (e y)) := by
    rw [← S.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩]
    exact hev
  have h6 : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have := e.continuousAt_symm (e.map_source hx)
    rwa [ContinuousAt, e.left_inv hx] at this
  filter_upwards [h6.eventually h5, e.open_target.mem_nhds (e.map_source hx)] with q hq hqt
  simp only [comp_apply]
  rw [hq, e.right_inv hqt]

/-- At a regular point a space-like surface of class `C^n` is a surface of class `C^n` of the smooth 3-manifold `M` (l.395). -/
theorem isSurfaceAt_of_isSpacelikeAt {n : ℕ∞} (hn : 1 ≤ n) (h : CuspCauchy.IsSpacelikeAt n S x) : IsSurfaceAt n S x := by
  obtain ⟨c, hc, hx, F, h1, h2, h3⟩ := h
  obtain ⟨e, he, hxe⟩ := exists_isEChart_of_mem_reg (mem_support.2 ⟨c, hc, hx⟩)
  obtain ⟨h4, L, hL⟩ := diffeoAt_flat he hxe hc hx
  have hp : c (e.symm (e x)) = c x := by rw [e.left_inv hxe]
  have h1' : ContDiffAt ℝ n F (c (e.symm (e x))) := by rw [hp]; exact h1
  refine ⟨twoPi, e, he, hxe, fun q => F (c (e.symm q)), h1'.comp (e x) (h4.of_le (by simp)), fun h0 => ?_, ?_⟩
  · have h5 : HasFDerivAt (fun q => F (c (e.symm q))) _ (e x) := (h1'.differentiableAt (CuspCauchy.ne_zero_of_one_le hn)).hasFDerivAt.comp (e x) hL
    rw [h5.fderiv, hp] at h0
    refine CuspCauchy.fderiv_ne_zero h2 (ContinuousLinearMap.ext fun w => ?_)
    have := congrArg (fun T : (ℝ × ℂ) →L[ℝ] ℝ => T (L.symm w)) h0
    simpa using this
  · filter_upwards [h3, e.open_source.mem_nhds hxe] with y hy hye
    rw [hy, e.left_inv hye]

/-- The notion is local. -/
theorem isSurfaceAt_congr {n : ℕ∞ω} {S' : Set M} (h : IsSurfaceAt n S x) (hS : ∀ᶠ y in 𝓝 x, y ∈ S' ↔ y ∈ S) : IsSurfaceAt n S' x := by
  obtain ⟨a, e, he, hx, F, h1, h2, h3⟩ := h
  exact ⟨a, e, he, hx, F, h1, h2, by filter_upwards [hS, h3] with y e1 e2 using e1.trans e2⟩

/-- So a space-like surface is a surface of `M` as soon as it is one at its singular points. -/
theorem isSurface_iff {n : ℕ∞} (hn : 1 ≤ n) (hS : IsSpacelikeSurface n S) : IsSurface n S ↔ ∀ x ∈ S, x ∈ Sing 𝐆 𝐗 M → IsSurfaceAt n S x := by
  refine ⟨fun h x hx _ => h x hx, fun h x hx => ?_⟩
  by_cases hr : x ∈ Reg 𝐆 𝐗 M
  · exact isSurfaceAt_of_isSpacelikeAt hn (hS x hx hr)
  · exact h x hx hr

/-! ## 2. The surface `Σ*` -/

/-- The notion passes to an open part. -/
theorem isSurfaceAt_opens {n : ℕ∞} (hn : 1 ≤ n) (O : Opens M) (hO : IsEGeZeroManifold O) {y : O} (h : IsSurfaceAt n S y) :
    IsSurfaceAt n (Subtype.val ⁻¹' S : Set O) y := by
  obtain ⟨a, e, he, hx, F, h1, h2, h3⟩ := h
  obtain ⟨e', ⟨b, he'⟩, hy⟩ := IsEGeZeroManifold.exists_chart hO y
  have hloc := O.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨h4, L, hL⟩ := diffeoAt_charts (isAEMorphism_opensSingular_val O) hloc.isLocalHomeomorph he' he hy hx
  have hp : (e ∘ Subtype.val ∘ e'.symm) (e' y) = e y := by simp only [comp_apply]; rw [e'.left_inv hy]
  have h1' : ContDiffAt ℝ n F ((e ∘ Subtype.val ∘ e'.symm) (e' y)) := by rw [hp]; exact h1
  refine ⟨b, e', he', hy, fun q => F ((e ∘ Subtype.val ∘ e'.symm) q), h1'.comp (e' y) (h4.of_le (by simp)), fun h0 => h2 ?_, ?_⟩
  · have h5 : HasFDerivAt (fun q => F ((e ∘ Subtype.val ∘ e'.symm) q)) _ (e' y) := (h1'.differentiableAt (CuspCauchy.ne_zero_of_one_le hn)).hasFDerivAt.comp (e' y) hL
    rw [h5.fderiv, hp] at h0
    refine ContinuousLinearMap.ext fun w => ?_
    have := congrArg (fun T : (ℝ × ℂ) →L[ℝ] ℝ => T (L.symm w)) h0
    simpa using this
  · filter_upwards [continuous_subtype_val.continuousAt.eventually h3, e'.open_source.mem_nhds hy] with z hz hze
    simp only [comp_apply, mem_preimage]
    rw [hz, e'.left_inv hze]

/-- **`Σ*` is smooth at its massive points too**, if `Σ` is. -/
theorem isSurface_star (F : SpearFamily.{u, w} S) (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : IsSmoothCauchySurface C S)
    (hS' : IsSurface ∞ S) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) : IsSurface ∞ (Subtype.val ⁻¹' F.star : Set O) := fun y hy =>
  isSurfaceAt_opens (n := ⊤) le_top O (btzrem_reg_GH hM hG hO).2.1.isEManifold (by
    refine (isSurface_iff (n := ⊤) le_top (F.isSpacelikeSurface_star hM hG le_top hS.spacelike)).2 (fun x hx hs => ?_) _ hy
    exact isSurfaceAt_congr (hS' x ((CuspCauchy.SpearFamily.mem_star_iff_of_not_tube (F.notMem_tube_of_sing hx hs)).1 hx))
      (F.eventually_star_iff_of_sing hM hG hx hs))

/-! ## 3. L.227, the singular points included -/

/-- **« there exists a smooth spacelike Cauchy-surface `Σ` in `M` which is compact »** (l.227), smooth in the smooth 3-manifold `M` (l.395). -/
def IsSmoothCauchyCompact (C : Causal.Causality M) : Prop := ∃ S : Set M, IsSmoothCauchySurface C S ∧ IsSurface ∞ S ∧ IsCompact S

/-- **« there exists a smooth spacelike Cauchy-surface `Σ` in `M` which is […] metrically complete »** (l.227), smooth in the smooth 3-manifold `M` (l.395). -/
def IsSmoothCauchyComplete (C : Causal.Causality M) : Prop := ∃ S : Set M, IsSmoothCauchySurface C S ∧ IsSurface ∞ S ∧ IsMetricallyComplete S

theorem IsSmoothCauchyCompact.weak (h : IsSmoothCauchyCompact C) : CuspCauchy.IsCauchyCompact C := h.imp fun _ h => ⟨h.1, h.2.2⟩

theorem IsSmoothCauchyComplete.weak (h : IsSmoothCauchyComplete C) : CuspCauchy.IsCauchyComplete C := h.imp fun _ h => ⟨h.1, h.2.2⟩

theorem IsSmoothCauchyCompact.isSmoothCauchyComplete (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (h : IsSmoothCauchyCompact C) :
    IsSmoothCauchyComplete C := h.imp fun _ h => ⟨h.1, h.2.1, h.1.isMetricallyComplete hM hG h.2.2⟩

/-- **When `M` has no singular point the two notions are the same**; so for `reg(M)`, `M` an `𝔼₀`-manifold. -/
theorem isSmoothCauchyComplete_iff_of_sing_eq_empty (h0 : Sing 𝐆 𝐗 M = ∅) : IsSmoothCauchyComplete C ↔ CuspCauchy.IsCauchyComplete C :=
  ⟨fun h => h.weak, fun ⟨S, h1, h2⟩ => ⟨S, h1, (isSurface_iff (n := ⊤) le_top h1.spacelike).2 fun x _ hx => by rw [h0] at hx; exact hx.elim, h2⟩⟩

/-- **A spear neighbourhood as `GX/BTZ/EGeZeroAddParam.lean` gives it is one in which `Σ` is a graph** in the sense of `GX.CuspCauchy.IsGraphIn`. -/
theorem isGraphIn_of_isSpearMap {Δ : Set M} {p : M} {v R : ℝ} {U : Set M} {φ : U ≃ₜ EGeZeroSpears.spear v R} {τ : ℂ → ℝ} (hR : 0 < R)
    (h : EGeZeroAddParam.IsSpearMap C Δ p φ) (hg : EGeZeroAddParam.IsGraph S φ τ) (hc : ContinuousOn τ (Metric.closedBall 0 R))
    (hpos : ∀ z : ℂ, ‖z‖ ≤ R → v + 2 * R < τ z) : IsGraphIn S R U := by
  refine ⟨hR, v, φ, τ, h.isSingIso, h.frontier_eq, hc, fun z hz => by linarith [hpos z hz], fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨z, -, hz⟩ := hg.subset ⟨φ.symm x, hx, rfl⟩
    simp only [φ.apply_symm_apply] at hz
    rw [← hz]
  · have hxR : ‖(EGeZeroSpears.co (x : EGeZeroSpears.Mod0)).2‖ ≤ R := x.2.2
    obtain ⟨q, hq, hqx⟩ := hg.superset ⟨(EGeZeroSpears.co (x : EGeZeroSpears.Mod0)).2, mem_closedBall_zero_iff.2 hxR, rfl⟩
    have h1 : φ q = x := Subtype.ext (EGeZeroSpears.co.injective (hqx.trans (Prod.ext hx.symm rfl)))
    rw [← h1, φ.symm_apply_apply]; exact hq

/-- **`reg_{>0}(M)` is Cauchy-complete in this sense**, from spear neighbourhoods, for an `M` that is Cauchy-complete or Cauchy-compact in this sense. -/
theorem isSmoothCauchyComplete_reg (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : IsSmoothCauchySurface C S) (hS' : IsSurface ∞ S)
    (hc : IsMetricallyComplete S ∨ IsCompact S) {ι : Type w} {U : ι → Set M} {R : ι → ℝ} (hU : ∀ i, IsGraphIn S (R i) (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hl : LocallyFinite U) (hcov : S ∩ singType M 0 ⊆ ⋃ i, interior (U i)) {O : Opens M}
    (hO : (O : Set M) = regType M {β | 0 < β}) : IsSmoothCauchyComplete (openCausality C O) := by
  obtain ⟨S', h1, h2, -, h3⟩ := CuspCauchy.exists_star hM hG hS hc hU hd hl hcov hO
  refine ⟨S', h1, (isSurface_iff (n := ⊤) le_top h1.spacelike).2 fun y hy hs => ?_, h2⟩
  have hys : (y : M) ∈ Sing 𝐆 𝐗 M := by rwa [sing_opensSingular] at hs
  have h4 := h3 y hy hys
  exact isSurfaceAt_congr (isSurfaceAt_opens (n := ⊤) le_top O (btzrem_reg_GH hM hG hO).2.1.isEManifold (hS' y (h4.self_of_nhds.1 hy))) h4

end SmoothCauchy

end GX
