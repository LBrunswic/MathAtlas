import Lorentz.C0Extension.Extension
import Lorentz.StructureGlue.Regularity

/-!
# Extendibility does not depend on the universes

Target T-loc-c0-extension (`programme/roadmap.toml`; layer 3, model C0), part 4, written by its auditor. No label is marked in this file. Source: Sbierski,
arXiv 1507.00601, Definition 2.15 (2) (`InexSchwarzschild2.tex:409`): « there exists a C^k-extension ».

`TimeOrientation.IsCkExtendible` asks for `M̃` in the universe of `M`, and for its model space in the universe of the model space of `M`. This is no
restriction: a second countable T0 space has a copy in every universe, and `M̃` has the dimension of `M`, so the model space of `M` serves.

* `small_of_secondCountable`: a second countable T0 space is small in every universe.
* `carriedChartedSpace H L`: the atlas of `M`, modelled on `E'`, carried to `Q` by a homeomorphism `H : M ≃ₜ Q` and to the model space `E` by
  `L : E' ≃L E`. `contMDiff_carried`: `H` is then a diffeomorphism.
* `TimeOrientation.IsCkExtension.isCkExtendible`: **an extension in any universes makes `(N, gN)` extendible**.
  `TimeOrientation.IsCkInextendible.not_isCkExtension`: an inextendible one has no extension in any universe.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `M̃` Hausdorff, second countable, of the dimension of `M` | ✓ carried by `IsCkExtension` |

## SCOPE (disclosed)

* The same for `HasCauchyHypersurface` is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v u' v'

/-! ## 1. Small copies of a manifold -/

/-- A second countable T0 space is as small as one likes: a point is determined by the sets of a countable basis that contain it. -/
theorem small_of_secondCountable (M : Type v') [TopologicalSpace M] [T0Space M] [SecondCountableTopology M] : Small.{v} M := by
  haveI : Countable (countableBasis M) := (countable_countableBasis M).to_subtype
  haveI : Small.{v} (countableBasis M → Prop) := inferInstance
  refine small_of_injective (f := fun x : M ↦ fun s : countableBasis M ↦ x ∈ s.1) fun x y h ↦ ?_
  refine TopologicalSpace.IsTopologicalBasis.eq_iff (isBasis_countableBasis M) |>.2 fun s hs ↦ ?_
  exact iff_of_eq (congrFun h ⟨s, hs⟩)

section Transport

variable {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type v} [TopologicalSpace Q] (H : M ≃ₜ Q) (L : E' ≃L[ℝ] E)

/-- The chart at `y` of the atlas carried by a homeomorphism `H : M ≃ₜ Q` and a change of model space `L`. -/
def carriedChart (y : Q) : OpenPartialHomeomorph Q E :=
  H.symm.toOpenPartialHomeomorph ≫ₕ chartAt E' (H.symm y) ≫ₕ L.toHomeomorph.toOpenPartialHomeomorph

/-- The atlas carried by `H` and `L`. -/
@[reducible] def carriedChartedSpace : ChartedSpace E Q where
  atlas := range (carriedChart H L)
  chartAt := carriedChart H L
  mem_chart_source y := by simp [carriedChart]
  chart_mem_atlas y := mem_range_self y

theorem carriedChartedSpace_isManifold [IsManifold 𝓘(ℝ, E') ∞ M] :
    letI := carriedChartedSpace H L; IsManifold 𝓘(ℝ, E) ∞ Q := by
  letI := carriedChartedSpace H L
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ Q ?_
  rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
  have h := (contDiffGroupoid ∞ 𝓘(ℝ, E')).compatible (chart_mem_atlas E' (H.symm y)) (chart_mem_atlas E' (H.symm z))
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 : ContDiffOn ℝ ∞ (chartAt E' (H.symm z) ∘ (chartAt E' (H.symm y)).symm)
      ((chartAt E' (H.symm y)).symm ≫ₕ chartAt E' (H.symm z)).source := by simpa [contDiffPregroupoid] using h.1
  refine ((L.contDiff.comp_contDiffOn (h1.comp L.symm.contDiff.contDiffOn (t := _) ?_))).congr_mono ?_ subset_rfl
  · intro x hx; simpa [carriedChart] using hx
  · intro x hx; simp [carriedChart]

/-- `H` is a diffeomorphism for the carried atlas. -/
theorem contMDiff_carried [IsManifold 𝓘(ℝ, E') ∞ M] :
    letI := carriedChartedSpace H L; ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ H ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ H.symm := by
  letI := carriedChartedSpace H L
  haveI := carriedChartedSpace_isManifold H L
  constructor
  · intro x
    have h1 : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ ((chartAt E (H x)).symm ∘ L ∘ chartAt E' x) (chartAt E' x).source := by
      refine (contMDiffOn_chart_symm (n := ∞)).comp (L.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (n := ∞))) fun y hy ↦ ?_
      change L (chartAt E' x y) ∈ (carriedChart H L (H x)).target
      simp [carriedChart, (chartAt E' x).map_source hy]
    refine (h1.congr fun y hy ↦ ?_).contMDiffAt ((chartAt E' x).open_source.mem_nhds (mem_chart_source E' x))
    change H y = (carriedChart H L (H x)).symm (L (chartAt E' x y))
    simp [carriedChart, (chartAt E' x).left_inv hy]
  · intro y
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ((chartAt E' (H.symm y)).symm ∘ L.symm ∘ chartAt E y) (chartAt E y).source := by
      refine (contMDiffOn_chart_symm (n := ∞)).comp (L.symm.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (n := ∞))) fun z hz ↦ ?_
      have hz : z ∈ (carriedChart H L y).source := hz
      change L.symm (carriedChart H L y z) ∈ (chartAt E' (H.symm y)).target
      simp only [carriedChart, mfld_simps] at hz ⊢
      simpa using (chartAt E' (H.symm y)).map_source (by simpa using hz)
    refine (h1.congr fun z hz ↦ ?_).contMDiffAt ((chartAt E y).open_source.mem_nhds (mem_chart_source E y))
    have hz : z ∈ (carriedChart H L y).source := hz
    change H.symm z = (chartAt E' (H.symm y)).symm (L.symm (carriedChart H L y z))
    simp only [carriedChart, mfld_simps] at hz ⊢
    simp [(chartAt E' (H.symm y)).left_inv hz]

end Transport

/-! ## 2. Extendibility does not depend on the universes -/

/-- **`IsCkExtendible` does not depend on the universes**: an extension `ι : N → M` with `M` and its model space in any universes gives one with
the carrier in the universe of `N` and the model space of `N`. So `IsCkInextendible` excludes the extensions of every universe. -/
theorem TimeOrientation.IsCkExtension.isCkExtendible {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
    {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
    {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {k : ℕ∞} {τ : TimeOrientation gN} (h : τ.IsCkExtension gM k ι) :
    τ.IsCkExtendible k := by
  haveI := h.setting_source.finiteDimensional
  haveI := h.setting.finiteDimensional
  haveI := h.setting.smooth
  haveI := h.setting.t2
  haveI := h.setting.secondCountable
  haveI := h.connected
  haveI : Small.{v} M := small_of_secondCountable M
  let Q := Shrink.{v} M
  letI : TopologicalSpace Q := TopologicalSpace.induced (equivShrink M).symm inferInstance
  let H : M ≃ₜ Q := (Equiv.toHomeomorphOfIsInducing (equivShrink M).symm ⟨rfl⟩).symm
  let L : E' ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq h.finrank_eq.symm
  letI := carriedChartedSpace H L
  haveI : IsManifold 𝓘(ℝ, E) ∞ Q := carriedChartedSpace_isManifold H L
  haveI : IsManifold 𝓘(ℝ, E) 1 Q := .of_le (n := ∞) (by simp)
  haveI : IsManifold 𝓘(ℝ, E) k Q := .of_le (n := ∞) (by exact_mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, E') k M := .of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨h1, h2⟩ := contMDiff_carried H L
  let Φ : Q ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ M := ⟨H.symm.toEquiv, h2, h1⟩
  have hΦ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') 1 Φ :=
    (⟨H.symm.toEquiv, h2.of_le (by simp), h1.of_le (by simp)⟩ : Q ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ M).isLocalDiffeomorph
  let g : Metric E Q := gM.pullback Φ hΦ
  have hg : g.IsCkMetric k := h.isCkMetric.pullback (k := ∞) (by exact_mod_cast le_top) hΦ Φ.contMDiff
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (H ∘ ι) := h1.comp h.contMDiff
  have hcomp : Φ ∘ (H ∘ ι) = ι := funext fun x ↦ H.symm_apply_apply (ι x)
  refine ⟨{ model := E, carrier := Q, metric := g, emb := H ∘ ι, isCkExtension := ?_ }⟩
  refine ⟨h.setting_source, h.connected_source, h.isCkMetric_source,
    ⟨inferInstance, H.t2Space, H.symm.isEmbedding.secondCountableTopology, h.setting_source.two_le_finrank⟩,
    H.surjective.connectedSpace H.continuous, hsm, H.isEmbedding.comp h.isEmbedding, fun x v w ↦ ?_, fun h3 ↦ h.range_ne_univ ?_, rfl, hg⟩
  · have hd : ∀ v : TangentSpace 𝓘(ℝ, E) x, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') Φ (H (ι x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (H ∘ ι) x v) : E') =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (Φ ∘ (H ∘ ι)) x v := fun v ↦ by
      rw [mfderiv_comp x (Φ.contMDiff.mdifferentiable (by simp) _) (hsm.mdifferentiable (by simp) _)]; rfl
    have key : ∀ (f : N → M) (p : M) (a b : E'), f = ι → p = ι x → a = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v →
        b = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w → gM.form p a b = gN.val x v w := by
      rintro f p a b rfl rfl rfl rfl; exact h.val_mfderiv x v w
    exact key _ _ _ _ hcomp (H.symm_apply_apply (ι x)) (hd v) (hd w)
  · rw [← hcomp, range_comp, h3, image_univ]; exact Φ.surjective.range_eq

/-- **A C^k-inextendible `(N, gN)` has no C^k-extension at all**, in any universe. -/
theorem TimeOrientation.IsCkInextendible.not_isCkExtension {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
    {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
    {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {k : ℕ∞} {τ : TimeOrientation gN} (h : τ.IsCkInextendible k) :
    ¬ τ.IsCkExtension gM k ι := fun h' ↦ h h'.isCkExtendible

end Lorentz
