import Lorentz.IsometryRigid.Morphism

/-!
# The pull-back of a C^n metric is C^n

Target T-lor-structure-glue (`programme/roadmap.toml`). No label is marked.

* `Metric.IsCkMetric.contMDiffAt_of_eventually_pullback`: a field of bilinear forms which near `x₀` is
  `ι^* gM`, `gM` of class C^n and `ι` of class C^k at `x₀` with `n + 1 ≤ k`, is of class C^n at `x₀`. `ι` need
  not be a local diffeomorphism; the dimensions may differ.
* `Metric.IsCkMetric.pullback`: so `Metric.pullback`, which `Lorentz.IsometricEmbedding` shows continuous
  only, is of class C^n when `ι` is of class C^k, `n + 1 ≤ k`.

The coefficients of `ι^* gM` in the charts at `x₀` and `ι x₀` are `B(Dφ ·, Dφ ·)`, `φ` the map read in these
charts and `B` the coefficients of `gM` (`Metric.coordIn_bilinearComp_fderiv`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `ι` smooth | weakened: C^k, `n + 1 ≤ k`; at the point only in the first item |
| `ι` a local diffeomorphism | only in the second, where `Metric.pullback` asks it |
| finite, equal dimensions; Hausdorff | not used |
| the manifolds | of class C¹ and C^n |

## SCOPE (disclosed)

* Lipschitz metrics are not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]

/-- `B, L ↦ B(L ·, L ·)` is of every class. For `E = E'`: `contDiff_bilinearComp_self`. -/
theorem contDiff_bilinearComp {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : (E' →L[ℝ] E' →L[ℝ] ℝ) × (E →L[ℝ] E') ↦ p.1.bilinearComp p.2 p.2) := by
  have h1 : ContDiff ℝ n (fun B : E' →L[ℝ] E →L[ℝ] ℝ ↦ B.flip) := by
    change ContDiff ℝ n (ContinuousLinearMap.flipₗᵢ ℝ E' E ℝ)
    exact LinearIsometryEquiv.contDiff _
  have h2 : ContDiff ℝ n (fun B : E →L[ℝ] E' →L[ℝ] ℝ ↦ B.flip) := by
    change ContDiff ℝ n (ContinuousLinearMap.flipₗᵢ ℝ E E' ℝ)
    exact LinearIsometryEquiv.contDiff _
  have h3 : ContDiff ℝ n (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B.flip) := by
    change ContDiff ℝ n (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ)
    exact LinearIsometryEquiv.contDiff _
  exact h3.comp ((h2.comp (contDiff_fst.clm_comp contDiff_snd)).clm_comp contDiff_snd)

/-- The coefficients, in the charts at `x₀` and `ι x₀`, of the pull-back of a metric by a map
differentiable at `x`. -/
theorem Metric.coordIn_bilinearComp_fderiv (gM : Metric E' M) {ι : N → M} {x₀ x : N}
    (hι : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') ι x)
    (hx : x ∈ (chartAt E x₀).source) (hy : ι x ∈ (chartAt E' (ι x₀)).source) (v w : E) :
    (gM.coordIn (chartAt E' (ι x₀)) (chartAt E' (ι x₀) (ι x))).bilinearComp
      (fderiv ℝ (fun z ↦ chartAt E' (ι x₀) (ι ((chartAt E x₀).symm z))) (chartAt E x₀ x))
      (fderiv ℝ (fun z ↦ chartAt E' (ι x₀) (ι ((chartAt E x₀).symm z))) (chartAt E x₀ x)) v w =
    gM.form (ι x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x (Metric.dsymm (chartAt E x₀) (chartAt E x₀ x) v) : E')
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x (Metric.dsymm (chartAt E x₀) (chartAt E x₀ x) w) : E') := by
  have hl : (chartAt E x₀).symm (chartAt E x₀ x) = x := (chartAt E x₀).left_inv hx
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm (chartAt E x₀ x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀)
      ((chartAt E x₀).map_source hx)).mdifferentiableAt one_ne_zero
  have hy' : chartAt E' (ι x₀) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 M :=
    IsManifold.chart_mem_maximalAtlas _
  have h3 : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') (chartAt E' (ι x₀)) (ι x) :=
    (contMDiffAt_of_mem_maximalAtlas hy' hy).mdifferentiableAt one_ne_zero
  set A : E →L[ℝ] E := Metric.dsymm (chartAt E x₀) (chartAt E x₀ x) with hA
  let dι : N → E →L[ℝ] E' := fun x ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x
  let dc : N → E →L[ℝ] E' := fun x ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (chartAt E' (ι x₀) ∘ ι) x
  let D' : E' →L[ℝ] E' := mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (chartAt E' (ι x₀)) (ι x)
  have h6 : fderiv ℝ (fun z ↦ chartAt E' (ι x₀) (ι ((chartAt E x₀).symm z))) (chartAt E x₀ x) =
      (D'.comp (dι x)).comp A := by
    have h4 := mfderiv_comp_of_eq (x := chartAt E x₀ x) (h3.comp x hι) h1 hl
    have h5 : dc x = D'.comp (dι x) := mfderiv_comp x h3 hι
    have h7 : dc ((chartAt E x₀).symm (chartAt E x₀ x)) = dc x := by rw [hl]
    rw [mfderiv_eq_fderiv] at h4
    refine Eq.trans h4 ?_
    exact congrArg (fun L : E →L[ℝ] E' ↦ L.comp A) (h7.trans h5)
  have h8 := gM.val_eq_coordIn hy' hy (dι x (A v)) (dι x (A w))
  rw [h6]
  exact h8.symm

/-- **The pull-back of a C^n metric by a map of class C^k, `n + 1 ≤ k`, is of class C^n**, at a point
and for the germ of the map: a field of bilinear forms which near `x₀` is `ι^* gM`. -/
theorem Metric.IsCkMetric.contMDiffAt_of_eventually_pullback {gM : Metric E' M} {n k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) n N] [IsManifold 𝓘(ℝ, E') n M] (hg : gM.IsCkMetric n)
    (hnk : n + 1 ≤ k) {ι : N → M} {x₀ : N}
    (hι : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') k ι x₀)
    {B : ∀ x : N, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ}
    (hB : ∀ᶠ x in 𝓝 x₀, ∀ v w : TangentSpace 𝓘(ℝ, E) x, B x v w =
      gM.val (ι x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x w)) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : N ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x (B x))
      x₀ := by
  have h1k : (1 : ℕ∞ω) ≤ k := le_trans (by simp) hnk
  have hnk' : n ≤ k := le_trans (by simp) hnk
  have hx₀ : x₀ ∈ (chartAt E x₀).source := mem_chart_source E x₀
  have hy₀ : ι x₀ ∈ (chartAt E' (ι x₀)).source := mem_chart_source E' (ι x₀)
  rw [contMDiffAt_section]
  have hF : ContDiffAt ℝ k (fun z ↦ chartAt E' (ι x₀) (ι ((chartAt E x₀).symm z)))
      (chartAt E x₀ x₀) := by
    have h1 := (contMDiffAt_iff.1 hι).2
    simp only [mfld_simps, contDiffWithinAt_univ] at h1
    exact h1
  have h1 : ContDiffAt ℝ n (gM.coordIn (chartAt E' (ι x₀))) (chartAt E' (ι x₀) (ι x₀)) :=
    (hg.contDiffAt_coord (ι x₀)).congr_of_eventuallyEq (gM.coordIn_chartAt_eventuallyEq (ι x₀))
  have hl : (chartAt E x₀).symm (chartAt E x₀ x₀) = x₀ := (chartAt E x₀).left_inv hx₀
  have h2 : ContDiffAt ℝ n (fun z ↦ gM.coordIn (chartAt E' (ι x₀))
      (chartAt E' (ι x₀) (ι ((chartAt E x₀).symm z)))) (chartAt E x₀ x₀) :=
    ContDiffAt.comp (g := gM.coordIn (chartAt E' (ι x₀))) (chartAt E x₀ x₀)
      (by simpa only [hl] using h1) (hF.of_le hnk')
  have h3 := contDiff_bilinearComp.contDiffAt.comp (chartAt E x₀ x₀)
    (h2.prodMk (hF.fderiv_right hnk))
  have h4 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n (chartAt E x₀) x₀ :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) hx₀
  refine (h3.contMDiffAt.comp x₀ h4).congr_of_eventuallyEq ?_
  have h5 : ∀ᶠ x in 𝓝 x₀, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') ι x := by
    have h6 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι x₀ := hι.of_le h1k
    obtain ⟨u, hu, hc⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 h6
    filter_upwards [eventually_mem_nhds_iff.2 hu] with x hx
    exact (hc.contMDiffAt hx).mdifferentiableAt one_ne_zero
  filter_upwards [hB, h5, (chartAt E x₀).open_source.mem_nhds hx₀,
    hι.continuousAt.preimage_mem_nhds ((chartAt E' (ι x₀)).open_source.mem_nhds hy₀)]
    with x hx hd hxs hxt
  ext v w
  refine (trivializationAt_form x₀ hxs (B x) v w).trans ?_
  refine (hx _ _).trans ?_
  have := (gM.coordIn_bilinearComp_fderiv hd hxs hxt v w).symm
  simp only [comp_apply, (chartAt E x₀).left_inv hxs]
  exact this

/-- **The pull-back of a C^n metric by a C^{n+1} local diffeomorphism is of class C^n.** -/
theorem Metric.IsCkMetric.pullback {gM : Metric E' M} {n k : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n N]
    [IsManifold 𝓘(ℝ, E') n M]
    (hg : gM.IsCkMetric n) (hnk : n + 1 ≤ k) {ι : N → M}
    (hι : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι) (hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') k ι) :
    (gM.pullback ι hι).IsCkMetric n :=
  fun x₀ ↦ hg.contMDiffAt_of_eventually_pullback hnk (hc x₀) (.of_forall fun _ _ _ ↦ rfl)

end Lorentz
