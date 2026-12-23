import Lorentz.StructureGlue.Atlas
import Lorentz.StructureGlue.Descent
import Lorentz.SecondCountable

/-!
# Time-oriented Lorentzian structures: transport and gluing

Target T-lor-structure-glue (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.
The fields `transport`, `isMor_transport` and `glue` of the pinned `Causal.CBG.Geometry`.

* `LorentzStructure E k n M`: on a topological space `M`, an atlas of class C^k modelled on `E`, a metric of
  class C^n, a time orientation. `LorentzStructure.causality`, `LorentzStructure.IsMor`: the data of a
  `Causal.CBG.PreGeometry`.
* `LorentzStructure.transport`, `LorentzStructure.isMor_transport`: transport along a homeomorphism.
* `LorentzStructure.exists_glued_metric`: the atlas and the metric glue on any covered space.
* `LorentzStructure.glue_of_paracompact`: everything glues on a Hausdorff paracompact space, for all `n`.
* `LorentzStructure.glue`: everything glues on a Hausdorff preconnected space, for `n ≥ 2` and `E` of finite
  dimension.

**Why a connected space is enough.** The atlas and the metric come first. The metric makes `Z` second
countable (Geroch, `Metric.secondCountableTopology`), so paracompact, and a partition of unity then gives the
time orientation.

## Design

* **Two classes `k` and `n`**, not one: `k` is the class of the atlas and of the morphisms, `n` that of the
  metric. The theorems ask `n + 1 ≤ k`. The smooth geometry is `k = n = ∞`, a C^n one is `k = n + 1`.
* **The atlas is a field**, since a structure is put on a bare topological space. It is an atlas, not a maximal
  one. The structure is a `Type` with data: for one metric, two atlases with the same maximal C^k atlas, or two
  orienting fields with the same cones, are different structures. Morphisms do not see the difference: the
  identity is an isomorphism between them. `Causal.CBG.Geometry` never asks two structures to be equal.
* **Nothing is asked of the topology of `M`**: neither Hausdorff, nor second countable, nor connected, nor
  nonempty. `Causal.CBG.Geometry` puts these on the spaces, field by field.
* **`man1` is redundant** when `1 ≤ k`. It is a field, as in `campaign/T-loc-vacuum-rigid/Probe.lean`, because
  the type of `g` needs it and `k` is a variable. It is a proposition, so it adds no data.
* **No field equation.** A class of metrics is not part of the structure: it is a predicate on it, `InClass`, in `LocalClass.lean`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| smooth structures | weakened: C^k atlas, C^n metric, `n + 1 ≤ k` |
| `Z` Hausdorff, preconnected | carried, in `glue` |
| `E` finite-dimensional | carried, in `glue` only (Geroch's theorem) |
| `n ≥ 2` | in `glue` only (Geroch's theorem) |
| `Z` nonempty, the pieces nonempty | not used |
| homeomorphism only | carried, in `transport` |

## SCOPE (disclosed)

* `glue` for a C⁰, Lipschitz or C¹ metric asks `Z` paracompact (`glue_of_paracompact`): Geroch's theorem is
  proved for C² metrics.
* The glued structure is asserted to exist, as the field asks. The atlas and the orienting field are not
  determined. In finite dimension the identity is an isomorphism between any two solutions, by the laws of
  `IsMor`; this is not stated here.
* The other fields of `Causal.CBG.Geometry` are not here. `restrict` and the laws of `IsMor` are in
  `Lorentz/IsometryRigid/Morphism.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v v' w

/-- **A time-oriented Lorentzian structure of class C^n** on the topological space `M`: an atlas of
class C^k modelled on `E`, a metric of class C^n and a time orientation. Smooth: `k = n = ∞`. -/
structure LorentzStructure (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (k n : ℕ∞ω)
    (M : Type v) [TopologicalSpace M] where
  [cs : ChartedSpace E M]
  [man : IsManifold 𝓘(ℝ, E) k M]
  [man1 : IsManifold 𝓘(ℝ, E) 1 M]
  /-- The metric. -/
  g : Metric E M
  isCk : g.IsCkMetric n
  /-- The time orientation. -/
  τ : TimeOrientation g

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {k n : ℕ∞ω}

namespace LorentzStructure

/-- The causality of the piecewise C¹ causal curves. -/
def causality {M : Type v} [TopologicalSpace M] (s : LorentzStructure E k n M) : Causal.Causality M :=
  letI := s.cs; haveI := s.man1; s.τ.causality

/-- The morphisms on an open set: C^k, isometric, preserving the time orientation. -/
def IsMor {M : Type v} {N : Type v'} [TopologicalSpace M] [TopologicalSpace N]
    (s : LorentzStructure E k n M) (t : LorentzStructure E k n N) (W : Opens M) (f : M → N) : Prop :=
  letI := s.cs; haveI := s.man1; letI := t.cs; haveI := t.man1
  s.τ.IsMorOn t.τ k W f

end LorentzStructure

/-! ### Transport along a homeomorphism -/

section Transport

variable {M : Type v} [TopologicalSpace M] {M' : Type v'} [TopologicalSpace M']

variable (E) in
/-- The atlas carried by a homeomorphism: `gluedChartedSpace` for one piece. Its charts are `e⁻¹` followed
by the preferred charts of `M`. -/
@[reducible] def transportChartedSpace [ChartedSpace E M] (e : M ≃ₜ M') : ChartedSpace E M' :=
  gluedChartedSpace E (ι := PUnit.{1}) (M := fun _ ↦ M) (e := fun _ ↦ e) (fun _ ↦ e.isOpenEmbedding)
    fun z ↦ ⟨⟨⟩, e.symm z, e.apply_symm_apply z⟩

theorem hasCkTransitions_single [ChartedSpace E M] (e : M ≃ₜ M') :
    HasCkTransitions (E := E) (ι := PUnit.{1}) (M := fun _ ↦ M) (e := fun _ ↦ e) k :=
  fun _ _ ↦ ⟨id, contMDiffOn_id, fun _ _ ↦ rfl⟩

theorem transportChartedSpace_isManifold [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) k M] (e : M ≃ₜ M') :
    letI := transportChartedSpace E e
    IsManifold 𝓘(ℝ, E) k M' :=
  gluedChartedSpace_isManifold _ _ (hasCkTransitions_single e)

/-- The homeomorphism, as a diffeomorphism onto the transported manifold. -/
def transportDiffeomorph [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) k M] (e : M ≃ₜ M') :
    letI := transportChartedSpace E e
    M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M' := by
  letI := transportChartedSpace E e
  have h : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) k e :=
    gluedChartedSpace_isLocalDiffeomorph (ι := PUnit.{1}) (M := fun _ ↦ M) (e := fun _ ↦ e)
      _ _ (hasCkTransitions_single e) ⟨⟩
  exact
    { toEquiv := e.toEquiv
      contMDiff_toFun := h.contMDiff
      contMDiff_invFun := fun y ↦ by
        obtain ⟨x, rfl⟩ := e.surjective y
        refine (h x).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [(h x).localInverse.open_source.mem_nhds (h x).localInverse_mem_source]
          with y hy
        exact e.injective ((e.apply_symm_apply y).trans ((h x).localInverse_right_inv hy).symm) }

variable {N : Type v'} [TopologicalSpace N] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) 1 N] in
theorem mfderiv_symm_mfderiv (Φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) (hk : k ≠ 0) (x : M) (v : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v : E) : E) = v := by
  have h1 := mfderiv_comp x (Φ.symm.mdifferentiable hk (Φ x)) (Φ.mdifferentiable hk x)
  have h2 : (Φ.symm ∘ Φ : M → M) = id := funext Φ.symm_apply_apply
  rw [h2, mfderiv_id] at h1
  exact (congrArg (fun A : E →L[ℝ] E ↦ A v) h1).symm

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) 1 N] in
/-- A local diffeomorphism of class C^k is one of every smaller class. -/
theorem isLocalDiffeomorphAt_of_le {m : ℕ∞ω} (hmk : m ≤ k) {f : M → N} {x : M}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) k f x) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) m f x := by
  obtain ⟨Ψ, hx, hf⟩ := h
  exact ⟨{ toPartialEquiv := Ψ.toPartialEquiv
           open_source := Ψ.open_source
           open_target := Ψ.open_target
           contMDiffOn_toFun := Ψ.contMDiffOn_toFun.of_le hmk
           contMDiffOn_invFun := Ψ.contMDiffOn_invFun.of_le hmk }, hx, hf⟩

/-- The metric carried by a diffeomorphism. -/
def Metric.pushforward (g : Metric E M) (Φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) (hk : 1 ≤ k) : Metric E N :=
  g.pullback Φ.symm fun y ↦ isLocalDiffeomorphAt_of_le hk (Φ.symm.isLocalDiffeomorph y)

theorem Metric.isIsometricMap_pushforward (g : Metric E M) (Φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
    (hk : 1 ≤ k) : g.IsIsometricMap (g.pushforward Φ hk) Φ := by
  refine ⟨Φ.contMDiff.of_le hk, fun x v w ↦ ?_⟩
  have h0 : k ≠ 0 := by rintro rfl; simp at hk
  change g.form (Φ.symm (Φ x))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v : E) : E)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w : E) : E) = g.form x v w
  rw [mfderiv_symm_mfderiv Φ h0, mfderiv_symm_mfderiv Φ h0, Φ.symm_apply_apply]

/-- The time orientation carried by a diffeomorphism: the push-forward of the field. -/
def TimeOrientation.pushforward {g : Metric E M} (τ : TimeOrientation g)
    (Φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) (hk : 1 ≤ k) : TimeOrientation (g.pushforward Φ hk) where
  field y := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm y) (τ.field (Φ.symm y)) : E)
  continuous_field := by
    refine (((Φ.contMDiff.of_le hk).continuous_tangentMap le_rfl).comp
      (τ.continuous_field.comp Φ.symm.contMDiff.continuous)).congr fun y ↦ ?_
    have h : ∀ (z : N) (v : E), z = y →
        (⟨z, v⟩ : TangentBundle 𝓘(ℝ, E) N) = ⟨y, v⟩ := by rintro _ v rfl; rfl
    exact h _ _ (Φ.apply_symm_apply y)
  timelike y := by
    have h0 : k ≠ 0 := by rintro rfl; simp at hk
    have h := (g.isIsometricMap_pushforward Φ hk).isTimelike_iff.2 (τ.timelike (Φ.symm y))
    have h1 : ∀ (z : N) (v : E), z = y →
        (g.pushforward Φ hk).form z v v < 0 → (g.pushforward Φ hk).form y v v < 0 := by
      rintro _ v rfl h; exact h
    exact h1 _ _ (Φ.apply_symm_apply y) h

theorem TimeOrientation.isMorOn_pushforward {g : Metric E M} (τ : TimeOrientation g)
    (Φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) (hk : 1 ≤ k) (W : Opens M) :
    τ.IsMorOn (τ.pushforward Φ hk) k W Φ := by
  refine ⟨.of_isIsometricMap (g.isIsometricMap_pushforward Φ hk) Φ.contMDiff W, fun x _ ↦ ?_⟩
  have h1 : ∀ z : M, z = x → (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z (τ.field z) : E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (τ.field x) : E) := by rintro _ rfl; rfl
  change (g.pushforward Φ hk).form (Φ x)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm (Φ x)) (τ.field (Φ.symm (Φ x))) : E)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (τ.field x) : E) < 0
  rw [h1 _ (Φ.symm_apply_apply x)]
  exact (g.isIsometricMap_pushforward Φ hk).isTimelike_iff.2 (τ.timelike x)

end Transport

namespace LorentzStructure

/-- **Transport of a structure along a homeomorphism**: the field `transport` of
`Causal.CBG.Geometry`. -/
def transport (hnk : n + 1 ≤ k) {M : Type v} {M' : Type v'} [TopologicalSpace M] [TopologicalSpace M']
    (e : M ≃ₜ M') (s : LorentzStructure E k n M) : LorentzStructure E k n M' :=
  letI := s.cs; haveI := s.man; haveI := s.man1
  letI := transportChartedSpace E e
  haveI h : IsManifold 𝓘(ℝ, E) k M' := transportChartedSpace_isManifold e
  haveI h1 : IsManifold 𝓘(ℝ, E) 1 M' := .of_le (le_trans (by simp) hnk)
  haveI : IsManifold 𝓘(ℝ, E) n M := .of_le (le_trans (by simp) hnk)
  haveI : IsManifold 𝓘(ℝ, E) n M' := .of_le (le_trans (by simp) hnk)
  { cs := transportChartedSpace E e
    man := h
    man1 := h1
    g := s.g.pushforward (transportDiffeomorph e) (le_trans (by simp) hnk)
    isCk := s.isCk.pullback hnk _ (transportDiffeomorph e).symm.contMDiff
    τ := s.τ.pushforward (transportDiffeomorph e) (le_trans (by simp) hnk) }

/-- The field `isMor_transport` of `Causal.CBG.Geometry`: the homeomorphism is a morphism. -/
theorem isMor_transport (hnk : n + 1 ≤ k) {M : Type v} {M' : Type v'} [TopologicalSpace M]
    [TopologicalSpace M'] (e : M ≃ₜ M') (s : LorentzStructure E k n M) :
    s.IsMor (s.transport hnk e) ⊤ e := by
  letI := s.cs; haveI := s.man; haveI := s.man1
  letI := transportChartedSpace E e
  haveI h : IsManifold 𝓘(ℝ, E) k M' := transportChartedSpace_isManifold e
  haveI h1 : IsManifold 𝓘(ℝ, E) 1 M' := .of_le (le_trans (by simp) hnk)
  exact s.τ.isMorOn_pushforward (transportDiffeomorph e) (le_trans (by simp) hnk) ⊤

/-! ### Gluing -/

/-- **The atlas and the metric glue**, on any covered space `Z`: no separation, connectedness or
dimension is used. The time orientations of the pieces then agree on `Z`. -/
theorem exists_glued_metric (hnk : n + 1 ≤ k) {Z : Type v'} [TopologicalSpace Z] {ι : Type w}
    (M : ι → Type v) [∀ i, TopologicalSpace (M i)] (s : ∀ i, LorentzStructure E k n (M i))
    (e : ∀ i, M i → Z) (he : ∀ i, IsOpenEmbedding (e i)) (hcov : ∀ z, ∃ i, z ∈ range (e i))
    (htrans : ∀ i j, ∃ φ : M i → M j, (s i).IsMor (s j)
      ⟨e i ⁻¹' range (e j), (he j).isOpen_range.preimage (he i).continuous⟩ φ ∧
        ∀ x, e i x ∈ range (e j) → e j (φ x) = e i x) :
    letI := fun i ↦ (s i).cs; haveI := fun i ↦ (s i).man1
    ∃ (_ : ChartedSpace E Z) (_ : IsManifold 𝓘(ℝ, E) k Z) (_ : IsManifold 𝓘(ℝ, E) 1 Z)
      (gZ : Metric E Z), gZ.IsCkMetric n ∧ (∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) k (e i)) ∧
        (∀ i, (s i).g.IsIsometricMap gZ (e i)) ∧ OrientationsAgree e fun i ↦ (s i).τ := by
  letI := fun i ↦ (s i).cs; haveI := fun i ↦ (s i).man1; haveI := fun i ↦ (s i).man
  have h1k : 1 ≤ k := le_trans (by simp) hnk
  have hnk' : n ≤ k := le_trans (by simp) hnk
  have hk : k ≠ 0 := by rintro rfl; simp at h1k
  have ht : HasCkTransitions (E := E) (e := e) k := fun i j ↦ by
    obtain ⟨φ, hφ, h⟩ := htrans i j
    have hφ' : (s i).τ.IsMorOn (s j).τ k _ φ := hφ
    exact ⟨φ, hφ'.contMDiffOn, h⟩
  letI := gluedChartedSpace E he hcov
  haveI hm : IsManifold 𝓘(ℝ, E) k Z := gluedChartedSpace_isManifold he hcov ht
  haveI hm1 : IsManifold 𝓘(ℝ, E) 1 Z := .of_le h1k
  haveI : IsManifold 𝓘(ℝ, E) n Z := .of_le hnk'
  haveI : ∀ i, IsManifold 𝓘(ℝ, E) n (M i) := fun i ↦ .of_le hnk'
  have hd : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) k (e i) :=
    gluedChartedSpace_isLocalDiffeomorph he hcov ht
  -- two vectors with the same image in `Z` correspond by the derivative of a morphism
  have key : ∀ (i j : ι) (x : M i) (y : M j), e i x = e j y → ∃ (W : Opens (M i)) (φ : M i → M j),
      x ∈ W ∧ (s i).τ.IsMorOn (s j).τ k W φ ∧ φ x = y ∧ ∀ v v' : E,
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x v : E) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e j) y v' : E) →
          v' = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v : E) := by
    intro i j x y hxy
    obtain ⟨φ, hφ, h⟩ := htrans i j
    set W : Opens (M i) := ⟨e i ⁻¹' range (e j), (he j).isOpen_range.preimage (he i).continuous⟩
    have hφ' : (s i).τ.IsMorOn (s j).τ k W φ := hφ
    have hx : x ∈ W := ⟨y, hxy.symm⟩
    obtain rfl : φ x = y := (he j).injective ((h x hx).trans hxy)
    refine ⟨W, φ, hx, hφ, rfl, fun v v' hv ↦ ?_⟩
    have h1 := mfderiv_comp x ((hd j (φ x)).mdifferentiableAt hk)
      (hφ'.mdifferentiableAt hk hx)
    have h2 : (e j ∘ φ) =ᶠ[𝓝 x] e i := eventually_of_mem (W.isOpen.mem_nhds hx) h
    have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e j ∘ φ) x : E →L[ℝ] E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x :=
      h2.mfderiv_eq
    have h4 := congrArg (fun A : E →L[ℝ] E ↦ A v) (h3.symm.trans h1)
    exact ((hd j).mfderivToContinuousLinearEquiv hk (φ x)).injective (hv.symm.trans h4)
  obtain ⟨gZ, hgZ, hi⟩ := exists_metric_of_metricsAgree hnk hd hcov (fun i ↦ (s i).isCk)
    (fun i j x y hxy v w v' w' hv hw ↦ by
      obtain ⟨W, φ, hx, hφ, rfl, hD⟩ := key i j x y hxy
      rw [hD v v' hv, hD w w' hw]
      exact (hφ.val_mfderiv x hx v w).symm)
  refine ⟨_, hm, hm1, gZ, hgZ, hd, hi, fun i j x y hxy v v' hv hf ↦ ?_⟩
  obtain ⟨W, φ, hx, hφ, rfl, hD⟩ := key i j x y hxy
  rw [hD v v' hv]
  exact (hφ.isFutureTimelike_iff hk hx).2 hf

/-- **Gluing on a Hausdorff paracompact space**, for a metric of any class C^n, `n = 0` included, on a
manifold of any dimension. -/
theorem glue_of_paracompact (hnk : n + 1 ≤ k) {Z : Type v'} [TopologicalSpace Z] [T2Space Z]
    [ParacompactSpace Z] {ι : Type w}
    (M : ι → Type v) [∀ i, TopologicalSpace (M i)] (s : ∀ i, LorentzStructure E k n (M i))
    (e : ∀ i, M i → Z) (he : ∀ i, IsOpenEmbedding (e i)) (hcov : ∀ z, ∃ i, z ∈ range (e i))
    (htrans : ∀ i j, ∃ φ : M i → M j, (s i).IsMor (s j)
      ⟨e i ⁻¹' range (e j), (he j).isOpen_range.preimage (he i).continuous⟩ φ ∧
        ∀ x, e i x ∈ range (e j) → e j (φ x) = e i x) :
    ∃ t : LorentzStructure E k n Z, ∀ i, (s i).IsMor t ⊤ (e i) := by
  letI := fun i ↦ (s i).cs; haveI := fun i ↦ (s i).man1
  obtain ⟨_, _, _, gZ, hgZ, hd, hi, ho⟩ := exists_glued_metric hnk M s e he hcov htrans
  have hk : k ≠ 0 := by rintro rfl; simp at hnk
  obtain ⟨τZ, hτ⟩ := exists_timeOrientation_of_orientationsAgree hk hd hcov hi ho
  exact ⟨⟨gZ, hgZ, τZ⟩, fun i ↦
    ⟨.of_isIsometricMap (hi i) (hd i).contMDiff ⊤, fun x _ ↦ hτ i x⟩⟩

/-- **Gluing**: the field `glue` of `Causal.CBG.Geometry`, for metrics of class C^n, `n ≥ 2`, in finite
dimension. The glued space `Z` is Hausdorff and preconnected, possibly empty. It is second countable by
Geroch's theorem for the glued metric, which precedes the glued time orientation. -/
theorem glue [FiniteDimensional ℝ E] (hn : 2 ≤ n) (hnk : n + 1 ≤ k) {Z : Type v'} [TopologicalSpace Z]
    [T2Space Z] [PreconnectedSpace Z] {ι : Type w}
    (M : ι → Type v) [∀ i, TopologicalSpace (M i)] (s : ∀ i, LorentzStructure E k n (M i))
    (e : ∀ i, M i → Z) (he : ∀ i, IsOpenEmbedding (e i)) (hcov : ∀ z, ∃ i, z ∈ range (e i))
    (htrans : ∀ i j, ∃ φ : M i → M j, (s i).IsMor (s j)
      ⟨e i ⁻¹' range (e j), (he j).isOpen_range.preimage (he i).continuous⟩ φ ∧
        ∀ x, e i x ∈ range (e j) → e j (φ x) = e i x) :
    ∃ t : LorentzStructure E k n Z, ∀ i, (s i).IsMor t ⊤ (e i) := by
  haveI : ParacompactSpace Z := by
    letI := fun i ↦ (s i).cs; haveI := fun i ↦ (s i).man1
    obtain ⟨_, _, _, gZ, hgZ, -⟩ := exists_glued_metric hnk M s e he hcov htrans
    haveI : IsManifold 𝓘(ℝ, E) 3 Z := .of_le (n := k)
      (le_trans (by simpa [two_add_one_eq_three] using add_le_add_left hn 1) hnk)
    haveI : SecondCountableTopology Z := Metric.secondCountableTopology (hgZ.of_le hn)
    haveI : LocallyCompactSpace Z := ChartedSpace.locallyCompactSpace E Z
    infer_instance
  exact glue_of_paracompact hnk M s e he hcov htrans

end LorentzStructure

end Lorentz
