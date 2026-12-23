import Lorentz.IsometryRigid.Morphism

/-!
# The atlas of a space covered by open embeddings of manifolds

Target T-lor-structure-glue (`programme/roadmap.toml`). No label is marked.

`Z` is covered by open embeddings `e i : M i → Z` of manifolds of class C^k modelled on `E`, with transitions
of class C^k in the form of the field `glue` of `Causal.CBG.Geometry` (`HasCkTransitions`).

* `gluedChartedSpace`: the atlas of `Z` whose charts are `e i⁻¹` followed by the preferred charts of `M i`.
* `gluedChartedSpace_isManifold`: it is a C^k atlas.
* `gluedChartedSpace_isLocalDiffeomorph`: the `e i` are local diffeomorphisms of class C^k.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `Z` Hausdorff, connected, second countable | not used |
| `E` finite-dimensional | not used |
| the pieces nonempty | not used: an empty piece gives no chart |
| `φ` an isometry | weakened: C^k on `e i ⁻¹' range (e j)` |

## SCOPE (disclosed)

* The pinned lean-causal has `Causal.CBG.gluedChartedSpace` (`Causal/CBG/FromModel.lean`), for a structure
  groupoid. It is not used here: it asks nonempty pieces and transitions stated by `LiftPropOn`, and its
  module imports the singular flat models. The construction is the same; this atlas has the charts of all the
  pieces, not one chosen chart per point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v v' w

variable {E : Type u} [NormedAddCommGroup E]
  {Z : Type v'} [TopologicalSpace Z] {ι : Type w} {M : ι → Type v} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] {e : ∀ i, M i → Z}

/-- The chart of `Z` given by a point `x` of the piece `M i`: the inverse of the open embedding `e i`,
then the preferred chart at `x`. -/
def pieceChart (he : ∀ i, IsOpenEmbedding (e i)) (i : ι) (x : M i) : OpenPartialHomeomorph Z E :=
  haveI : Nonempty (M i) := ⟨x⟩
  ((he i).toOpenPartialHomeomorph (e i)).symm.trans (chartAt E x)

variable (he : ∀ i, IsOpenEmbedding (e i))

theorem pieceChart_apply (i : ι) (x y : M i) : pieceChart (E := E) he i x (e i y) = chartAt E x y := by
  haveI : Nonempty (M i) := ⟨x⟩
  exact congrArg (chartAt E x) ((he i).toOpenPartialHomeomorph_left_inv (e i))

theorem pieceChart_symm_apply (i : ι) (x : M i) (a : E) :
    (pieceChart he i x).symm a = e i ((chartAt E x).symm a) := by
  haveI : Nonempty (M i) := ⟨x⟩
  simp [pieceChart]

theorem mem_pieceChart_source {i : ι} {x : M i} {z : Z} :
    z ∈ (pieceChart (E := E) he i x).source ↔ ∃ y ∈ (chartAt E x).source, e i y = z := by
  haveI : Nonempty (M i) := ⟨x⟩
  constructor
  · intro h
    have h1 : z ∈ range (e i) ∧ ((he i).toOpenPartialHomeomorph (e i)).symm z ∈ (chartAt E x).source := by
      simpa [pieceChart] using h
    obtain ⟨⟨y, rfl⟩, h2⟩ := h1
    rw [(he i).toOpenPartialHomeomorph_left_inv (e i)] at h2
    exact ⟨y, h2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have h1 : ((he i).toOpenPartialHomeomorph (e i)).symm (e i y) ∈ (chartAt E x).source := by
      rwa [(he i).toOpenPartialHomeomorph_left_inv (e i)]
    simpa [pieceChart] using h1

theorem pieceChart_target (i : ι) (x : M i) :
    (pieceChart he i x).target = (chartAt E x).target := by
  haveI : Nonempty (M i) := ⟨x⟩
  simp [pieceChart]

variable (E) in
/-- **The glued charted space**: `Z` is covered by the open embeddings `e i : M i → Z`, and its atlas is
that of all the `pieceChart`s. The preferred chart at `z` uses a chosen piece over `z`. -/
@[reducible] def gluedChartedSpace (hcov : ∀ z, ∃ i, z ∈ range (e i)) : ChartedSpace E Z where
  atlas := {c | ∃ (i : ι) (x : M i), c = pieceChart he i x}
  chartAt z := pieceChart he (hcov z).choose (hcov z).choose_spec.choose
  mem_chart_source z := (mem_pieceChart_source he).2
    ⟨_, mem_chart_source E _, (hcov z).choose_spec.choose_spec⟩
  chart_mem_atlas _ := ⟨_, _, rfl⟩

variable [NormedSpace ℝ E]

/-- The transitions of the pieces, as `Causal.CBG.Geometry.glue` gives them: `e j ∘ φ = e i` on the part
of `M i` which is over `M j`, with `φ` of class C^k there. -/
def HasCkTransitions (k : ℕ∞ω) : Prop :=
  ∀ i j, ∃ φ : M i → M j, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) k φ (e i ⁻¹' range (e j)) ∧
    ∀ x, e i x ∈ range (e j) → e j (φ x) = e i x

variable {k : ℕ∞ω} [∀ i, IsManifold 𝓘(ℝ, E) k (M i)]

/-- **The glued space is a manifold of class C^k.** -/
theorem gluedChartedSpace_isManifold (hcov : ∀ z, ∃ i, z ∈ range (e i))
    (ht : HasCkTransitions (E := E) (e := e) k) :
    @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) k Z _ (gluedChartedSpace E he hcov) := by
  letI := gluedChartedSpace E he hcov
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) k Z ?_
  rintro _ _ ⟨i, p, rfl⟩ ⟨j, q, rfl⟩
  obtain ⟨φ, hφ, hφe⟩ := ht i j
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id, preimage_id,
    range_id, inter_univ]
  intro a ha
  obtain ⟨ha1, ha2⟩ : a ∈ (chartAt E p).target ∧
      e i ((chartAt E p).symm a) ∈ (pieceChart (E := E) he j q).source := by
    simpa [pieceChart_target, pieceChart_symm_apply] using ha
  obtain ⟨y, hy, hya⟩ := (mem_pieceChart_source he).1 ha2
  have hr : e i ((chartAt E p).symm a) ∈ range (e j) := ⟨y, hya⟩
  have hφa : φ ((chartAt E p).symm a) = y := (he j).injective ((hφe _ hr).trans hya.symm)
  have ho : IsOpen (e i ⁻¹' range (e j)) := (he j).isOpen_range.preimage (he i).continuous
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) k (chartAt E p).symm a :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) ha1
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) k φ ((chartAt E p).symm a) :=
    hφ.contMDiffAt (ho.mem_nhds hr)
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) k (chartAt E q) (φ ((chartAt E p).symm a)) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) (by rwa [hφa])
  refine ContDiffAt.contDiffWithinAt ?_
  refine (contMDiffAt_iff_contDiffAt.1 (h3.comp a (h2.comp a h1))).congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.preimage_mem_nhds (ho.mem_nhds hr)] with b hb
  change pieceChart he j q ((pieceChart he i p).symm b) = _
  rw [pieceChart_symm_apply, ← hφe _ hb, pieceChart_apply]
  rfl

/-- **The embeddings of the pieces are local diffeomorphisms** for the glued atlas. -/
theorem gluedChartedSpace_isLocalDiffeomorph (hcov : ∀ z, ∃ i, z ∈ range (e i))
    (ht : HasCkTransitions (E := E) (e := e) k) (i : ι) :
    letI := gluedChartedSpace E he hcov
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) k (e i) := by
  letI := gluedChartedSpace E he hcov
  haveI := gluedChartedSpace_isManifold he hcov ht
  intro x
  have hm : pieceChart he i x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k Z :=
    IsManifold.subset_maximalAtlas ⟨i, x, rfl⟩
  have hc : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k (M i) :=
    IsManifold.chart_mem_maximalAtlas x
  set Φ := (chartAt E x).trans (pieceChart he i x).symm with hΦ
  have hs : ∀ y ∈ Φ.source, y ∈ (chartAt E x).source ∧ chartAt E x y ∈ (pieceChart he i x).target :=
    fun y hy ↦ by simpa [hΦ] using hy
  have ht : ∀ z ∈ Φ.target, z ∈ (pieceChart (E := E) he i x).source ∧
      pieceChart he i x z ∈ (chartAt E x).target := fun y hy ↦ by simpa [hΦ] using hy
  refine ⟨{ toPartialEquiv := Φ.toPartialEquiv
            open_source := Φ.open_source
            open_target := Φ.open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, fun y hy ↦ ?_⟩
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hm).comp
      ((contMDiffOn_of_mem_maximalAtlas hc).mono fun y hy ↦ (hs y hy).1) fun y hy ↦ (hs y hy).2
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
      ((contMDiffOn_of_mem_maximalAtlas hm).mono fun y hy ↦ (ht y hy).1) fun y hy ↦ (ht y hy).2
  · change x ∈ Φ.source
    simp [hΦ, pieceChart_target]
  · change e i y = (pieceChart he i x).symm (chartAt E x y)
    rw [pieceChart_symm_apply, (chartAt E x).left_inv (hs y hy).1]

end Lorentz
