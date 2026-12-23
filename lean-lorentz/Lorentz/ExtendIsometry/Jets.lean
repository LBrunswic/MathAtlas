import Lorentz.IsometryRigid.Morphism
import Lorentz.Exp.Isometry

/-!
# The pull-back of a metric and its derivatives on the closure of an open set where the map is isometric

Target T-loc-vacuum-rigid-germ (`programme/roadmap.toml`; layer 3). No label is marked.

* `Metric.pullCoordIn g' φ e`: the coefficients of `φ^* g'` in the chart `e`; `pullCoordIn_apply`.
* `Metric.contDiffAt_pullCoordIn`: they are of class C^i for `φ` of class C^m, `i + 1 ≤ m`, and `g'` of class C^i.
* `Metric.IsIsometricOn.iteratedFDeriv_pullCoordIn_eq`: **if `φ = ψ` in the open `U`, where `ψ` is isometric, then
  `φ^* g' = g` with the derivatives of order `i ≤ m - 1` at the points of `closure U`** near which `φ` is C^m. By
  continuity: Sbierski uses it in Thm 3.6 (`Maximal_GHD2.tex:662–702`), for the first fundamental and second
  fundamental forms of a slice in `closure U`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| smooth | ⚠ weakened: `φ` C^m, metrics C^n, `m ≤ n`, manifolds C^{n+1} |
| dimensions, causality | ⚠ weakened: not used |

## SCOPE (disclosed)

* `pullCoordIn` is meaningful at the points of `e.target` where `φ ∘ e⁻¹` is differentiable.
* Nothing is said beyond `closure U`: there `φ` need not be isometric.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

/-- Two functions equal near every point of `T` have the same derivatives, up to the order of
differentiability, at the points of the closure of `T`. -/
theorem iteratedFDeriv_eq_of_mem_closure {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {T : Set X} {a : X} (ha : a ∈ closure T)
    (hT : ∀ y ∈ T, f =ᶠ[𝓝 y] g) {i : ℕ} (hf : ContDiffAt ℝ i f a) (hg : ContDiffAt ℝ i g a) :
    iteratedFDeriv ℝ i f a = iteratedFDeriv ℝ i g a := by
  haveI : NeBot (𝓝[T] a) := mem_closure_iff_nhdsWithin_neBot.1 ha
  have h1 := (hf.continuousAt_iteratedFDeriv le_rfl).tendsto.mono_left
    (nhdsWithin_le_nhds (s := T))
  have h2 := (hg.continuousAt_iteratedFDeriv le_rfl).tendsto.mono_left
    (nhdsWithin_le_nhds (s := T))
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hT y hy).iteratedFDeriv ℝ i |>.self_of_nhds

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]

namespace Metric

/-- The **coefficients in the chart `e` of the pull-back `φ^* g'`** of a metric by a map, at the points of
`e.target`: `(a, b) ↦ g'(dφ (de⁻¹ a), dφ (de⁻¹ b))` (`pullCoordIn_apply`). `Metric.coordIn` for `φ = id`. -/
def pullCoordIn (g' : Metric E' M) (φ : N → M) (e : OpenPartialHomeomorph N E) (y : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let D : E →L[ℝ] E' := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ (e.symm y) : E →L[ℝ] E') ∘L dsymm e y
  (g'.form (φ (e.symm y))).bilinearComp D D

variable {g' : Metric E' M} {g : Metric E N} {φ ψ : N → M} {e : OpenPartialHomeomorph N E}

omit [IsManifold 𝓘(ℝ, E) 1 N] in
theorem pullCoordIn_apply (y a b : E) : g'.pullCoordIn φ e y a b =
    g'.val (φ (e.symm y)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ (e.symm y) (dsymm e y a))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ (e.symm y) (dsymm e y b)) := rfl

/-- The coefficients of the pull-back by a map isometric on `W` are those of the metric. -/
theorem IsIsometricOn.pullCoordIn_eq {l : ℕ∞ω} {W : Opens N} (h : g.IsIsometricOn g' l W ψ) {y : E}
    (hy : e.symm y ∈ W) : g'.pullCoordIn ψ e y = g.coordIn e y := by
  ext a b
  exact h.val_mfderiv (e.symm y) hy (dsymm e y a) (dsymm e y b)

omit [IsManifold 𝓘(ℝ, E) 1 N] in
/-- The pull-back read in charts at both ends. -/
theorem pullCoordIn_eq_bilinearComp (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N)
    {e' : OpenPartialHomeomorph M E'} (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 M) {y : E}
    (hy : y ∈ e.target) (hy' : φ (e.symm y) ∈ e'.source)
    (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') φ (e.symm y)) :
    g'.pullCoordIn φ e y = (g'.coordIn e' (e' (φ (e.symm y)))).bilinearComp
      (fderiv ℝ (fun z ↦ e' (φ (e.symm z))) y) (fderiv ℝ (fun z ↦ e' (φ (e.symm z))) y) := by
  have h1 := ((mdifferentiable_of_mem_maximalAtlas he).mdifferentiableAt_symm hy).hasMFDerivAt
  have h3 := ((mdifferentiable_of_mem_maximalAtlas he').mdifferentiableAt hy').hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') (fun z ↦ e' (φ (e.symm z))) y _ :=
    h3.comp y (hφ.hasMFDerivAt.comp y h1)
  let D : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ (e.symm y)
  let D' : E' →L[ℝ] E' := mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') e' (φ (e.symm y))
  have h5 : fderiv ℝ (fun z ↦ e' (φ (e.symm z))) y = D' ∘L (D ∘L dsymm e y) := by
    rw [← mfderiv_eq_fderiv]; exact h4.mfderiv
  ext a b
  rw [h5]
  exact g'.val_eq_coordIn he' hy' _ _

/-- The coefficients of `φ^* g'` are of class C^i, for `φ` of class C^m, `i + 1 ≤ m`, `g'` of class C^i. -/
theorem contDiffAt_pullCoordIn {i m k : ℕ∞ω} (him : i + 1 ≤ m) (hmk : m ≤ k) (hg' : g'.IsCkMetric i)
    [IsManifold 𝓘(ℝ, E) k N] [IsManifold 𝓘(ℝ, E') k M]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k N) {y : E} (hy : y ∈ e.target)
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') m φ (e.symm y)) :
    ContDiffAt ℝ i (g'.pullCoordIn φ e) y := by
  have h1m : 1 ≤ m := le_add_self.trans him
  have h1k : 1 ≤ k := h1m.trans hmk
  have hik : i + 1 ≤ k := him.trans hmk
  have him' : i ≤ m := le_self_add.trans him
  haveI : IsManifold 𝓘(ℝ, E) m N := .of_le hmk
  haveI : IsManifold 𝓘(ℝ, E') m M := .of_le hmk
  set e' := chartAt E' (φ (e.symm y))
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') k M := IsManifold.chart_mem_maximalAtlas _
  have hy' : φ (e.symm y) ∈ e'.source := mem_chart_source E' _
  have hF : ContDiffAt ℝ m (fun z ↦ e' (φ (e.symm z))) y := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le hmk he') hy').comp y
      (hφ.comp y (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.maximalAtlas_subset_of_le hmk he) hy)))
  have hev : ∀ᶠ z in 𝓝 (e.symm y), MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') φ z := by
    have h2 := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hφ.of_le h1m)
    exact h2.mono fun z hz ↦ hz.mdifferentiableAt one_ne_zero
  have hc : ContinuousAt e.symm y := e.continuousAt_symm hy
  have h3 : g'.pullCoordIn φ e =ᶠ[𝓝 y] fun z ↦ (g'.coordIn e' (e' (φ (e.symm z)))).bilinearComp
      (fderiv ℝ (fun z ↦ e' (φ (e.symm z))) z) (fderiv ℝ (fun z ↦ e' (φ (e.symm z))) z) := by
    filter_upwards [e.open_target.mem_nhds hy, hc.eventually hev,
      hc.eventually (hφ.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hy'))]
      with z hz1 hz2 hz3
    exact pullCoordIn_eq_bilinearComp (IsManifold.maximalAtlas_subset_of_le h1k he)
      (IsManifold.maximalAtlas_subset_of_le h1k he') hz1 hz3 hz2
  refine ContDiffAt.congr_of_eventuallyEq ?_ h3
  have h4 : ContDiffAt ℝ i (fun z ↦ g'.coordIn e' (e' (φ (e.symm z)))) y :=
    (hg'.contDiffAt_coordIn hik he' (e'.map_source hy')).comp y
      (f := fun z ↦ e' (φ (e.symm z))) (hF.of_le him')
  have h5 : ContDiffAt ℝ i (fderiv ℝ (fun z ↦ e' (φ (e.symm z)))) y := hF.fderiv_right him
  have hflip₁ : ContDiff ℝ i (fun T : E →L[ℝ] E →L[ℝ] ℝ ↦ T.flip) := by
    change ContDiff ℝ i (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ)
    exact LinearIsometryEquiv.contDiff _
  have hflip₂ : ContDiff ℝ i (fun T : E →L[ℝ] E' →L[ℝ] ℝ ↦ T.flip) := by
    change ContDiff ℝ i (ContinuousLinearMap.flipₗᵢ ℝ E E' ℝ)
    exact LinearIsometryEquiv.contDiff _
  exact hflip₁.contDiffAt.comp y ((hflip₂.contDiffAt.comp y (h4.clm_comp h5)).clm_comp h5)

/-- **`φ^* g' = g` with all the derivatives on the closure of the open set `U`** where `φ = ψ` is isometric:
in every chart, at the points of `closure U` near which `φ` is of class C^m, the derivatives of order
`i`, `i + 1 ≤ m`, of the coefficients of `φ^* g'` are those of `g`. -/
theorem IsIsometricOn.iteratedFDeriv_pullCoordIn_eq {l m k n : ℕ∞ω} {U : Opens N}
    (h : g.IsIsometricOn g' l U ψ) (hmn : m ≤ n) (hk : n + 1 ≤ k) (hg : g.IsCkMetric n)
    (hg' : g'.IsCkMetric n) [IsManifold 𝓘(ℝ, E) k N] [IsManifold 𝓘(ℝ, E') k M]
    {O : Set N} (hO : IsOpen O) (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m φ O) (hφψ : EqOn φ ψ (O ∩ U))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k N) {x : N} (hx : x ∈ O ∩ closure (U : Set N))
    (hxe : x ∈ e.source) {i : ℕ} (hi : (i : ℕ∞ω) + 1 ≤ m) :
    iteratedFDeriv ℝ i (g'.pullCoordIn φ e) (e x) = iteratedFDeriv ℝ i (g.coordIn e) (e x) := by
  have hin : (i : ℕ∞ω) ≤ n := le_self_add.trans (hi.trans hmn)
  have hmk : m ≤ k := hmn.trans (le_self_add.trans hk)
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') m φ (e.symm (e x)) := by
    rw [e.left_inv hxe]; exact (hφ x hx.1).contMDiffAt (hO.mem_nhds hx.1)
  refine iteratedFDeriv_eq_of_mem_closure (T := e '' (e.source ∩ (O ∩ U))) ?_ ?_
    (contDiffAt_pullCoordIn hi hmk (hg'.of_le hin) he (e.map_source hxe) h1)
    ((hg.contDiffAt_coordIn hk he (e.map_source hxe)).of_le hin)
  · have h2 : x ∈ closure (e.source ∩ (O ∩ U)) := by
      rw [← inter_assoc]
      exact (e.open_source.inter hO).inter_closure ⟨⟨hxe, hx.1⟩, hx.2⟩
    exact ((e.continuousOn x hxe).mono inter_subset_left).mem_closure_image h2
  · rintro _ ⟨z, ⟨hz, hzO, hzU⟩, rfl⟩
    have h3 : e.symm ⁻¹' (O ∩ U) ∈ 𝓝 (e z) := (e.continuousAt_symm (e.map_source hz)).preimage_mem_nhds
      (by rw [e.left_inv hz]; exact (hO.inter U.isOpen).mem_nhds ⟨hzO, hzU⟩)
    filter_upwards [h3] with y hy
    have h4 : φ =ᶠ[𝓝 (e.symm y)] ψ := eventually_of_mem ((hO.inter U.isOpen).mem_nhds hy) hφψ
    rw [← h.pullCoordIn_eq hy.2]
    ext a b
    have key : ∀ (p q : M) (A B : E →L[ℝ] E'), p = q → A = B →
        g'.form p (A (dsymm e y a)) (A (dsymm e y b)) =
          g'.form q (B (dsymm e y a)) (B (dsymm e y b)) := by rintro p _ A _ rfl rfl; rfl
    exact key _ _ _ _ h4.self_of_nhds h4.mfderiv_eq

end Metric

end Lorentz
