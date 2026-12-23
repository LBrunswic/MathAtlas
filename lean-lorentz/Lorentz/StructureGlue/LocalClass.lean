import Lorentz.StructureGlue.Structure

/-!
# Local classes of metrics pass to glued and transported structures

Target T-lor-structure-glue (`programme/roadmap.toml`). No label is marked.

`IsLocalClass k n P`: the property `P` of metrics modelled on `E` is local and kept by isometries. The Ricci-flat
metrics are one (`isLocalClass_isRicciFlat`, `Lorentz/Ricci/Class.lean`); the structures of a class are
`LorentzStructure.InClass`, and `Lorentz.classPreGeometry` for `Causal.CBG`.

* `IsLocalClass.of_cover`, `LorentzStructure.InClass.of_cover`: a metric covered by isometric open embeddings
  of metrics of the class is in the class. It holds for **every** such metric, not only for the one that
  `LorentzStructure.glue` builds.
* `LorentzStructure.InClass.transport`, `LorentzStructure.InClass.glue`: the two fields for structures whose
  metric is in the class.
* `isLocalClass_isLocallyIsometricTo`: the metrics locally isometric to a given one are a local class.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `P` local, kept by isometries | `IsLocalClass`, asked of C^n metrics on C^k manifolds only |
| `E` finite-dimensional | carried, in `of_cover` and the two fields: an isometric bijection is a diffeomorphism |
| `k ≠ 0` | carried, in `of_cover` and the instance |
| `Z` Hausdorff, preconnected; `n ≥ 2`, `n + 1 ≤ k` | in `InClass.glue` only; `InClass.transport` asks `n + 1 ≤ k` |

## SCOPE (disclosed)

* `IsLocalClass` does not ask that `P` pass to an open subset, the proofs do not use it, and it does not follow:
  « every point has a compact open neighbourhood » is such a class, and a ball of a torus is not in it. The field
  `restrict` of `Causal.CBG.Geometry` needs this third property for structures in a class: it is `PassesToOpens`
  (`Lorentz/VacuumGeometry/Opens.lean`).
* `P` speaks of metrics on types of one universe.
* The class of the Ricci-flat metrics is not in this file: see `Lorentz/Ricci/Class.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w u' v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {k n : ℕ∞ω}

/-- **A local class of metrics**, kept by isometries: a property `P` of the metrics modelled on `E` which
holds for a C^n metric when it holds near each point, and passes from a C^n metric to an isometric one, by
a diffeomorphism of class C^k. -/
structure IsLocalClass (k n : ℕ∞ω) (P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop) : Prop where
  of_locally : ∀ {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [IsManifold 𝓘(ℝ, E) k M] (g : Metric E M), g.IsCkMetric n →
    (∀ x, ∃ U : Opens M, x ∈ U ∧ P U (g.restrict U)) → P M g
  of_isometry : ∀ {M N : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [IsManifold 𝓘(ℝ, E) k M] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
    [IsManifold 𝓘(ℝ, E) k N] (gM : Metric E M) (gN : Metric E N), gM.IsCkMetric n → gN.IsCkMetric n →
    ∀ Φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N, gM.IsIsometricMap gN Φ → P M gM → P N gN

/-- A bijective isometric map of class C^k, in finite dimension, is a diffeomorphism of class C^k. -/
theorem Metric.IsIsometricOn.exists_diffeomorph [FiniteDimensional ℝ E] {M N : Type v}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) k M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E) k N]
    {gM : Metric E M} {gN : Metric E N} (hk : k ≠ 0) {f : M → N} (h : gM.IsIsometricOn gN k ⊤ f)
    (hf : Bijective f) : ∃ Φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N, ⇑Φ = f := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨{ toEquiv := Equiv.ofBijective f hf
            contMDiff_toFun := fun x ↦ h.contMDiffAt trivial
            contMDiff_invFun := fun y ↦ ?_ }, rfl⟩
  obtain ⟨x, rfl⟩ := hf.surjective y
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x
  have hA : Injective (A : E →ₗ[ℝ] E) := h.mfderiv_injective (x := x) trivial
  let L : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveOfFinrankEq (A : E →ₗ[ℝ] E) hA rfl).toContinuousLinearEquiv
  exact contMDiffAt_of_leftInvOn (W := ⊤) hk trivial (h.contMDiffAt trivial) L (by ext v; rfl)
    fun z _ ↦ (Equiv.ofBijective f hf).symm_apply_apply z

/-- **A local class passes to a metric covered by isometric open embeddings** of metrics of the class. The
metric of `Z` is any one, however it was built. -/
theorem IsLocalClass.of_cover [FiniteDimensional ℝ E]
    {P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M],
      Metric E M → Prop} (hP : IsLocalClass k n P) (hk : k ≠ 0)
    {Z : Type v} [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) 1 Z]
    [IsManifold 𝓘(ℝ, E) k Z] {gZ : Metric E Z} (hgZ : gZ.IsCkMetric n)
    {ι : Type w} {M : ι → Type v} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) 1 (M i)] [∀ i, IsManifold 𝓘(ℝ, E) k (M i)] {g : ∀ i, Metric E (M i)}
    (hg : ∀ i, (g i).IsCkMetric n) {e : ∀ i, M i → Z} (he : ∀ i, IsOpenEmbedding (e i))
    (hcov : ∀ z, ∃ i, z ∈ range (e i)) (hi : ∀ i, (g i).IsIsometricOn gZ k ⊤ (e i))
    (h : ∀ i, P (M i) (g i)) : P Z gZ := by
  refine hP.of_locally gZ hgZ fun z ↦ ?_
  obtain ⟨i, x, rfl⟩ := hcov z
  let U : Opens Z := ⟨range (e i), (he i).isOpen_range⟩
  let f : M i → U := fun y ↦ ⟨e i y, y, rfl⟩
  have hf : (g i).IsIsometricOn (gZ.restrict U) k ⊤ f := by
    have hc : ∀ y, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) k f y := fun y ↦
      contMDiffAt_opens_val_comp_iff.1 ((hi i).contMDiffAt (x := y) trivial)
    refine ⟨fun y _ ↦ (hc y).contMDiffWithinAt, fun y _ v w ↦ ?_⟩
    have h1 : ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) y v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y v :=
      fun v ↦ mfderiv_opens_val_comp ((hc y).mdifferentiableAt hk) v
    change gZ.form (e i y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y v : E) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y w : E) = _
    rw [← h1, ← h1]
    exact (hi i).val_mfderiv y trivial v w
  have hb : Bijective f := ⟨fun a b hab ↦ (he i).injective (congrArg Subtype.val hab),
    fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩
  obtain ⟨Φ, hΦ⟩ := hf.exists_diffeomorph hk hb
  refine ⟨U, ⟨x, rfl⟩, hP.of_isometry (g i) (gZ.restrict U) (hg i) (hgZ.restrict U) Φ ?_ (h i)⟩
  rw [hΦ]
  exact ⟨(contMDiffOn_univ.1 hf.contMDiffOn).of_le (ENat.one_le_iff_ne_zero_withTop.2 hk),
    fun y ↦ hf.val_mfderiv y trivial⟩

/-! ### Structures whose metric is in the class -/

namespace LorentzStructure

/-- The metric of the structure is in the class `P`. -/
def InClass (P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M],
    Metric E M → Prop) {M : Type v} [TopologicalSpace M] (s : LorentzStructure E k n M) : Prop :=
  letI := s.cs; haveI := s.man1; P M s.g

variable [FiniteDimensional ℝ E]
  {P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M],
    Metric E M → Prop}

/-- **A local class passes to every structure glued from structures of the class.** -/
theorem InClass.of_cover (hP : IsLocalClass k n P) (hk : k ≠ 0) {Z : Type v} [TopologicalSpace Z]
    (t : LorentzStructure E k n Z) {ι : Type w} {M : ι → Type v} [∀ i, TopologicalSpace (M i)]
    {s : ∀ i, LorentzStructure E k n (M i)} {e : ∀ i, M i → Z} (he : ∀ i, IsOpenEmbedding (e i))
    (hcov : ∀ z, ∃ i, z ∈ range (e i)) (hi : ∀ i, (s i).IsMor t ⊤ (e i))
    (h : ∀ i, (s i).InClass P) : t.InClass P := by
  letI := t.cs; haveI := t.man; haveI := t.man1
  letI := fun i ↦ (s i).cs; haveI := fun i ↦ (s i).man; haveI := fun i ↦ (s i).man1
  exact hP.of_cover hk t.isCk (fun i ↦ (s i).isCk) he hcov
    (fun i ↦ TimeOrientation.IsMorOn.toIsIsometricOn (hi i)) h

/-- **A local class passes to the transported structure.** -/
theorem InClass.transport (hP : IsLocalClass k n P) (hnk : n + 1 ≤ k) {M M' : Type v}
    [TopologicalSpace M] [TopologicalSpace M'] (e : M ≃ₜ M') {s : LorentzStructure E k n M}
    (h : s.InClass P) : (s.transport hnk e).InClass P :=
  .of_cover hP (by rintro rfl; simp at hnk) _ (ι := PUnit.{1}) (M := fun _ ↦ M) (s := fun _ ↦ s)
    (e := fun _ ↦ e) (fun _ ↦ e.isOpenEmbedding) (fun z ↦ ⟨⟨⟩, e.symm z, e.apply_symm_apply z⟩)
    (fun _ ↦ isMor_transport hnk e s) fun _ ↦ h

/-- **Gluing in a local class of metrics.** -/
theorem InClass.glue (hP : IsLocalClass k n P) (hn : 2 ≤ n) (hnk : n + 1 ≤ k) {Z : Type v}
    [TopologicalSpace Z] [T2Space Z] [PreconnectedSpace Z] {ι : Type w}
    (M : ι → Type v) [∀ i, TopologicalSpace (M i)] (s : ∀ i, LorentzStructure E k n (M i))
    (hs : ∀ i, (s i).InClass P)
    (e : ∀ i, M i → Z) (he : ∀ i, IsOpenEmbedding (e i)) (hcov : ∀ z, ∃ i, z ∈ range (e i))
    (htrans : ∀ i j, ∃ φ : M i → M j, (s i).IsMor (s j)
      ⟨e i ⁻¹' range (e j), (he j).isOpen_range.preimage (he i).continuous⟩ φ ∧
        ∀ x, e i x ∈ range (e j) → e j (φ x) = e i x) :
    ∃ t : LorentzStructure E k n Z, t.InClass P ∧ ∀ i, (s i).IsMor t ⊤ (e i) := by
  obtain ⟨t, ht⟩ := LorentzStructure.glue hn hnk M s e he hcov htrans
  exact ⟨t, .of_cover hP (by rintro rfl; simp at hnk) t he hcov ht hs, ht⟩

end LorentzStructure

/-! ### An instance: the metrics locally isometric to a given one -/

section LocallyIsometric

variable {E₀ : Type u'} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {M₀ : Type v'} [TopologicalSpace M₀]
  [ChartedSpace E₀ M₀] [IsManifold 𝓘(ℝ, E₀) 1 M₀]

/-- Every point has a neighbourhood with a C^k isometric map to `(M₀, g₀)`. When `E₀` and `E` have the same
finite dimension the map is a local isometry, and for Minkowski space these are the flat metrics. The
dimensions are not asked to be equal: into a larger Minkowski space there are curved examples. -/
def Metric.IsLocallyIsometricTo (g₀ : Metric E₀ M₀) (k : ℕ∞ω) (M : Type v) [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M) : Prop :=
  ∀ x : M, ∃ (W : Opens M) (f : M → M₀), x ∈ W ∧ g.IsIsometricOn g₀ k W f

/-- **The metrics locally isometric to a given one are a local class.** With Minkowski space of the same
dimension, the flat metrics. -/
theorem isLocalClass_isLocallyIsometricTo (g₀ : Metric E₀ M₀) (hk : k ≠ 0) :
    IsLocalClass.{u, v} (E := E) k n (fun M _ _ _ g ↦ g₀.IsLocallyIsometricTo k M g) where
  of_locally {M} _ _ _ _ g _ h x := by
    classical
    obtain ⟨U, hxU, hU⟩ := h x
    obtain ⟨W, f, hxW, hf⟩ := hU ⟨x, hxU⟩
    let f' : M → M₀ := fun y ↦ if hy : y ∈ U then f ⟨y, hy⟩ else f ⟨x, hxU⟩
    have hff : (fun y : U ↦ f' y) = f := funext fun y ↦ dif_pos y.2
    have hc : ∀ y : U, y ∈ W → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E₀) k f' y := fun y hy ↦
      contMDiffAt_subtype_iff.1 (by rw [hff]; exact hf.contMDiffAt hy)
    refine ⟨Causal.imageOpens W, f', ⟨⟨x, hxU⟩, hxW, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (hc y hy).contMDiffWithinAt
    · rintro _ ⟨y, hy, rfl⟩ v w
      have h1 : ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) f' y v : E₀) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) f y v :=
        fun v ↦ by
          rw [← mfderiv_comp_opens_val ((hc y hy).mdifferentiableAt hk), hff]
          rfl
      have h2 : f' y = f y := congrFun hff y
      have h3 : ∀ (a b : M₀) (v w : E₀), a = b → g₀.form a v w = g₀.form b v w := by
        rintro a _ v w rfl; rfl
      change g₀.form (f' y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) f' y v : E₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) f' y w : E₀) = _
      rw [h1, h1, h3 _ _ _ _ h2]
      exact hf.val_mfderiv y hy v w
  of_isometry {M N} _ _ _ _ _ _ _ _ gM gN _ _ Φ hΦ h y := by
    obtain ⟨W, f, hxW, hf⟩ := h (Φ.symm y)
    refine ⟨⟨Φ.symm ⁻¹' W, W.isOpen.preimage Φ.symm.contMDiff.continuous⟩, f ∘ Φ.symm, hxW,
      hf.contMDiffOn.comp Φ.symm.contMDiff.contMDiffOn fun _ h ↦ h, fun z hz v w ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Φ.surjective z
    have hz' : Φ.symm (Φ x) ∈ W := hz
    obtain ⟨v, rfl⟩ := ((Φ.isLocalDiffeomorph).mfderivToContinuousLinearEquiv hk x).surjective v
    obtain ⟨w, rfl⟩ := ((Φ.isLocalDiffeomorph).mfderivToContinuousLinearEquiv hk x).surjective w
    have h1 := mfderiv_comp (Φ x) (hf.mdifferentiableAt hk hz') (Φ.symm.mdifferentiable hk (Φ x))
    have h2 : ∀ u : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) (f ∘ Φ.symm) (Φ x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u : E) : E₀) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) f (Φ.symm (Φ x)) u :=
      fun u ↦ (congrArg (fun A : E →L[ℝ] E₀ ↦ A (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u : E)) h1).trans
        (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) f (Φ.symm (Φ x)) : E →L[ℝ] E₀)
          (mfderiv_symm_mfderiv Φ hk x u))
    have h3 : ∀ (a b : M) (v w : E), a = b → gM.form a v w = gM.form b v w := by
      rintro a _ v w rfl; rfl
    change g₀.form (f (Φ.symm (Φ x))) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) (f ∘ Φ.symm) (Φ x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v : E) : E₀)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) (f ∘ Φ.symm) (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w : E) : E₀) =
      gN.val (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w)
    rw [h2, h2, hΦ.val_mfderiv]
    exact (hf.val_mfderiv _ hz' v w).trans (h3 _ _ v w (Φ.symm_apply_apply x))

end LocallyIsometric

end Lorentz
