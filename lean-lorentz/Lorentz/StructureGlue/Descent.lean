import Lorentz.StructureGlue.Regularity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Metrics and time orientations descend along local diffeomorphisms

Target T-lor-structure-glue (`programme/roadmap.toml`). No label is marked.

`Z` is a manifold covered by local diffeomorphisms `e i : M i → Z` of class C^k.

* `exists_metric_of_metricsAgree`: metrics of class C^n on the pieces, `n + 1 ≤ k`, which agree on `Z`
  (`MetricsAgree`) are the pull-backs of one metric of class C^n on `Z`.
* `TimeOrientation.convex_isFutureTimelike`: the future timelike vectors at a point are a convex set.
* `exists_continuous_field_forall_mem_convex_of_local`: a continuous vector field with values in given
  convex sets, from local ones, by a partition of unity.
* `exists_timeOrientation_of_orientationsAgree`: time orientations of the pieces with the same future cones on
  `Z` (`OrientationsAgree`) come from a time orientation of `Z`, for `Z` Hausdorff and paracompact.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the `e i` injective | not used |
| `Z` Hausdorff, second countable | not used for the metric; Hausdorff and paracompact for the orientation |
| `E` finite-dimensional | not used |
| the metrics smooth | weakened: C^n, `n = 0` included |

## SCOPE (disclosed)

* The glued field does not in general restrict to the fields of the pieces: only the cones descend. A `TimeOrientation` is
  continuous, so the glued field is only continuous.
* That `Z` must be separated for the orientation is not proved here (see the SCOPE of
  `Lorentz/IsometryRigid/Morphism.lean`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v v' w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Z : Type v'} [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) 1 Z]
  {ι : Type w} {M : ι → Type v} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) 1 (M i)] {e : ∀ i, M i → Z} {k : ℕ∞ω}

omit [IsManifold 𝓘(ℝ, E) 1 Z] [∀ i, IsManifold 𝓘(ℝ, E) 1 (M i)] in
theorem exists_mfderiv_eq (hd : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) k (e i)) (hk : k ≠ 0) (i : ι)
    (x : M i) (v : E) : ∃ u : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x u : E) = v :=
  ⟨((hd i).mfderivToContinuousLinearEquiv hk x).symm v,
    ((hd i).mfderivToContinuousLinearEquiv hk x).apply_symm_apply v⟩

/-! ### The metric -/

/-- The metrics of the pieces **agree on `Z`**: two pairs of vectors with the same images in `Z` have
the same product. -/
def MetricsAgree (e : ∀ i, M i → Z) (g : ∀ i, Metric E (M i)) : Prop :=
  ∀ (i j : ι) (x : M i) (y : M j), e i x = e j y → ∀ v w v' w' : E,
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x v : E) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e j) y v' : E) →
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x w : E) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e j) y w' : E) →
      (g i).form x v w = (g j).form y v' w'

/-- **Descent of metrics along local diffeomorphisms.** Metrics of class C^n on pieces `M i` whose
C^{n+1} local diffeomorphisms `e i` cover `Z`, and which agree on `Z`, are the pull-backs of one metric
of class C^n on `Z`. Neither injectivity of the `e i` nor separation of `Z` is used. -/
theorem exists_metric_of_metricsAgree {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n Z]
    [∀ i, IsManifold 𝓘(ℝ, E) n (M i)] (hnk : n + 1 ≤ k)
    (hd : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) k (e i)) (hcov : ∀ z, ∃ i, z ∈ range (e i))
    {g : ∀ i, Metric E (M i)} (hg : ∀ i, (g i).IsCkMetric n) (ha : MetricsAgree e g) :
    ∃ gZ : Metric E Z, gZ.IsCkMetric n ∧ ∀ i, (g i).IsIsometricMap gZ (e i) := by
  have h1k : (1 : ℕ∞ω) ≤ k := le_trans (by simp) hnk
  have hk : k ≠ 0 := by rintro rfl; simp at h1k
  choose a p hp using hcov
  let L : ∀ i (x : M i), E ≃L[ℝ] E := fun i x ↦ (hd i).mfderivToContinuousLinearEquiv hk x
  have hL : ∀ i (x : M i) (v : E), L i x v = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x v : E) := fun _ _ _ ↦ rfl
  let B : Z → E →L[ℝ] E →L[ℝ] ℝ := fun z ↦ ((g (a z)).form (p z)).bilinearComp
    ((L (a z) (p z)).symm : E →L[ℝ] E) ((L (a z) (p z)).symm : E →L[ℝ] E)
  have hB : ∀ i (x : M i) (v w : E), B (e i x) (L i x v) (L i x w) = (g i).form x v w := by
    intro i x v w
    refine ha _ _ _ _ (hp (e i x)) _ _ _ _ ?_ ?_
    · exact (L (a (e i x)) (p (e i x))).apply_symm_apply (L i x v)
    · exact (L (a (e i x)) (p (e i x))).apply_symm_apply (L i x w)
  have hB' : ∀ i (x : M i) (v w : E),
      B (e i x) v w = (g i).form x ((L i x).symm v) ((L i x).symm w) := fun i x v w ↦ by
    rw [← hB, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hsm : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : Z ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) z (B z)) := by
    intro z₀
    obtain ⟨i, x, rfl⟩ : ∃ i x, e i x = z₀ := ⟨_, _, hp z₀⟩
    have hl := hd i x
    have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) k hl.localInverse (e i x) := hl.localInverse_contMDiffAt
    refine (hg i).contMDiffAt_of_eventually_pullback hnk hs ?_
    have hO : hl.localInverse.source ∈ 𝓝 (e i x) :=
      hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source
    filter_upwards [eventually_mem_nhds_iff.2 hO] with z hz v w
    set s := hl.localInverse
    have hz' : e i (s z) = z := hl.localInverse_right_inv (mem_of_mem_nhds hz)
    let ds : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s z
    have hds : ∀ v : E, L i (s z) (ds v) = v := fun v ↦ by
      have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) s z :=
        ((hl.localInverse_contMDiffOn).contMDiffAt hz).mdifferentiableAt hk
      have h2 := mfderiv_comp z ((hd i (s z)).mdifferentiableAt hk) h1
      have h3 : (e i ∘ s) =ᶠ[𝓝 z] _root_.id := by
        filter_upwards [hz] with y hy using hl.localInverse_right_inv hy
      have h4 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i ∘ s) z : E →L[ℝ] E) = .id ℝ E :=
        h3.mfderiv_eq.trans mfderiv_id
      exact congrArg (fun A : E →L[ℝ] E ↦ A v) (h2.symm.trans h4)
    change B z v w = (g i).form (s z) (ds v) (ds w)
    rw [← hB, hds, hds, hz']
  refine ⟨{ val := B, symm := fun z v w ↦ ?_, signature := fun z ↦ ?_, contMDiff_zero := ?_ },
    hsm, fun i ↦ ⟨(hd i).contMDiff.of_le h1k, fun x v w ↦ hB i x v w⟩⟩
  · exact (g (a z)).symm (p z) _ _
  · obtain ⟨t, ht, hpos⟩ := (g (a z)).signature (p z)
    refine ⟨L (a z) (p z) t, ?_, fun v hv hv0 ↦ ?_⟩
    · change (g (a z)).form (p z) ((L (a z) (p z)).symm (L (a z) (p z) t))
        ((L (a z) (p z)).symm (L (a z) (p z) t)) < 0
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact ht
    · change (g (a z)).form (p z) ((L (a z) (p z)).symm (L (a z) (p z) t))
        ((L (a z) (p z)).symm v) = 0 at hv
      rw [ContinuousLinearEquiv.symm_apply_apply] at hv
      exact hpos _ hv fun h0 ↦ hv0 ((L (a z) (p z)).symm.injective (h0.trans (map_zero _).symm))
  · exact hsm.of_le (by simp)

/-! ### The time orientation -/

/-- The time orientations of the pieces **agree on `Z`**: they have the same future timelike vectors. -/
def OrientationsAgree (e : ∀ i, M i → Z) {g : ∀ i, Metric E (M i)}
    (τ : ∀ i, TimeOrientation (g i)) : Prop :=
  ∀ (i j : ι) (x : M i) (y : M j), e i x = e j y → ∀ v v' : E,
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x v : E) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e j) y v' : E) →
      (τ i).IsFutureTimelike (x := x) v → (τ j).IsFutureTimelike (x := y) v'

/-- **The cone of the future timelike vectors is convex.** -/
theorem TimeOrientation.convex_isFutureTimelike {N : Type v} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) 1 N] {g : Metric E N} (τ : TimeOrientation g) (x : N) :
    Convex ℝ {v : TangentSpace 𝓘(ℝ, E) x | τ.IsFutureTimelike v} := by
  intro v hv w hw a b ha hb hab
  have h1 : g.val x v w < 0 :=
    g.val_neg_of_val_neg (τ.timelike x) hv.1 hv.2 hw.1.isCausalVector hw.2
  have hv1 : g.val x v v < 0 := hv.1
  have hw1 : g.val x w w < 0 := hw.1
  have hv2 := hv.2
  have hw2 := hw.2
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using hw
  refine ⟨?_, ?_⟩
  · have h2 : g.val x (a • v + b • w) (a • v + b • w) =
        a ^ 2 * g.val x v v + 2 * (a * b) * g.val x v w + b ^ 2 * g.val x w w := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.symm x w v]
      ring
    unfold Metric.IsTimelike
    rw [h2]
    nlinarith [mul_neg_of_pos_of_neg (pow_pos ha 2) hv1, mul_nonneg ha.le hb, sq_nonneg b,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le hb) h1.le,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hw1.le]
  · simp only [map_add, map_smul, smul_eq_mul]
    nlinarith [mul_neg_of_pos_of_neg ha hv2, mul_nonpos_of_nonneg_of_nonpos hb hw2.le]

omit [IsManifold 𝓘(ℝ, E) 1 Z] in
/-- **A continuous vector field in given convex sets, from local ones**: `Z` Hausdorff and paracompact.
Mathlib's `exists_contMDiffSection_forall_mem_convex_of_local` asks a smooth manifold of finite
dimension. -/
theorem exists_continuous_field_forall_mem_convex_of_local [IsManifold 𝓘(ℝ, E) 1 Z] [T2Space Z]
    [ParacompactSpace Z] (C : ∀ z : Z, Set (TangentSpace 𝓘(ℝ, E) z)) (hC : ∀ z, Convex ℝ (C z))
    (h : ∀ z₀ : Z, ∃ U ∈ 𝓝 z₀, ∃ X : ∀ z : Z, TangentSpace 𝓘(ℝ, E) z,
      ContinuousOn (fun z ↦ (⟨z, X z⟩ : TangentBundle 𝓘(ℝ, E) Z)) U ∧ ∀ z ∈ U, X z ∈ C z) :
    ∃ X : ∀ z : Z, TangentSpace 𝓘(ℝ, E) z,
      Continuous (fun z ↦ (⟨z, X z⟩ : TangentBundle 𝓘(ℝ, E) Z)) ∧ ∀ z, X z ∈ C z := by
  choose W hW X hX hXC using h
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (s := univ) isClosed_univ
    (fun z ↦ interior (W z)) (fun _ ↦ isOpen_interior)
    fun z _ ↦ mem_iUnion.2 ⟨z, mem_interior_iff_mem_nhds.2 (hW z)⟩
  refine ⟨fun z ↦ ∑ᶠ j, ρ j z • X j z, ?_, fun z ↦ ?_⟩
  · have h1 : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0
        (fun z ↦ (⟨z, ρ j z • X j z⟩ : TangentBundle 𝓘(ℝ, E) Z)) := fun j ↦
      ContMDiffOn.smul_section_of_tsupport (V := fun z : Z ↦ TangentSpace 𝓘(ℝ, E) z)
        (contMDiff_zero_iff.2 (ρ j).continuous).contMDiffOn isOpen_interior (hρ j)
        ((contMDiffOn_zero_iff.2 (hX j)).mono interior_subset)
    refine (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).1
      (ContMDiff.finsum_section_of_locallyFinite (V := fun z : Z ↦ TangentSpace 𝓘(ℝ, E) z)
        (ρ.locallyFinite.subset fun j z hz ↦ ?_) h1)
    exact left_ne_zero_of_smul hz
  · refine (hC z).finsum_mem (ρ.nonneg · z) (ρ.sum_eq_one (mem_univ z)) fun j hj ↦ ?_
    exact hXC j z (interior_subset (hρ j (subset_closure hj)))

/-- **Descent of time orientations, by a partition of unity.** `Z` is Hausdorff and paracompact; its
metric pulls back to those of the pieces, whose time orientations have the same
future cones on `Z`. Then `Z` has a time orientation with these cones. Its field need not be that
of the pieces: only the cones are. -/
theorem exists_timeOrientation_of_orientationsAgree [T2Space Z] [ParacompactSpace Z]
    (hk : k ≠ 0)
    (hd : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) k (e i)) (hcov : ∀ z, ∃ i, z ∈ range (e i))
    {g : ∀ i, Metric E (M i)} {gZ : Metric E Z} (hg : ∀ i, (g i).IsIsometricMap gZ (e i))
    {τ : ∀ i, TimeOrientation (g i)} (ha : OrientationsAgree e τ) :
    ∃ τZ : TimeOrientation gZ, ∀ i, (τ i).PreservesTimeOrientation τZ (e i) := by
  let C : ∀ z : Z, Set (TangentSpace 𝓘(ℝ, E) z) := fun z ↦ {v | ∃ (i : ι) (x : M i) (u : E),
    e i x = z ∧ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x u : E) = v ∧ (τ i).IsFutureTimelike (x := x) u}
  -- read in any piece
  have hC : ∀ (i : ι) (x : M i) (v : E), v ∈ C (e i x) →
      ∃ u : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x u : E) = v ∧ (τ i).IsFutureTimelike (x := x) u := by
    rintro i x v ⟨j, y, u, hy, rfl, hu⟩
    obtain ⟨u', hu'⟩ := exists_mfderiv_eq hd hk i x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e j) y u : E)
    exact ⟨u', hu', ha j i y x hy _ _ hu'.symm hu⟩
  have hconv : ∀ z, Convex ℝ (C z) := by
    intro z v hv w hw a b h0 h1 hab
    obtain ⟨i, x, rfl⟩ := hcov z
    obtain ⟨u, rfl, hu⟩ := hC i x v hv
    obtain ⟨u', rfl, hu'⟩ := hC i x w hw
    refine ⟨i, x, a • u + b • u', rfl, ?_, (τ i).convex_isFutureTimelike x hu hu' h0 h1 hab⟩
    exact (map_add (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x) _ _).trans
      (congrArg₂ (· + ·) (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x) _ _)
        (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x) _ _))
  obtain ⟨s, hsc, hs⟩ := exists_continuous_field_forall_mem_convex_of_local C hconv (by
      intro z₀
      obtain ⟨i, x, rfl⟩ := hcov z₀
      have hl := hd i x
      set r := hl.localInverse with hr
      let X : ∀ z : Z, TangentSpace 𝓘(ℝ, E) z := fun z ↦
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) (r z) ((τ i).field (r z)) : E)
      refine ⟨r.source, r.open_source.mem_nhds hl.localInverse_mem_source, X, ?_, fun z hz ↦
        ⟨i, r z, (τ i).field (r z), hl.localInverse_right_inv hz, rfl,
          (τ i).isFutureTimelike_field _⟩⟩
      have h1 : Continuous (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (e i)) :=
        ((hd i).contMDiff.of_le (ENat.one_le_iff_ne_zero_withTop.2 hk)).continuous_tangentMap le_rfl
      refine ((h1.comp (τ i).continuous_field).comp_continuousOn
        hl.localInverse_contMDiffOn.continuousOn).congr fun z hz ↦ ?_
      have h2 : ∀ (y : Z) (v : E), z = y →
          (⟨z, v⟩ : TangentBundle 𝓘(ℝ, E) Z) = ⟨y, v⟩ := by rintro _ v rfl; rfl
      exact h2 _ _ (hl.localInverse_right_inv hz).symm)
  have hneg : ∀ (i : ι) (x : M i) (v : E), v ∈ C (e i x) → ∀ w : E, (τ i).IsFutureTimelike (x := x) w →
      gZ.form (e i x) v (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e i) x w : E) < 0 := by
    intro i x v hv w hw
    obtain ⟨u, rfl, hu⟩ := hC i x v hv
    refine lt_of_eq_of_lt ((hg i).val_mfderiv x u w) ?_
    exact (g i).val_neg_of_val_neg ((τ i).timelike x) hu.1 hu.2 hw.1.isCausalVector hw.2
  refine ⟨⟨s, hsc, fun z ↦ ?_⟩, fun i x ↦ ?_⟩
  · obtain ⟨i, x, rfl⟩ := hcov z
    obtain ⟨u, hu, hu'⟩ := hC i x _ (hs (e i x))
    have := hneg i x _ (hs (e i x)) u hu'
    rwa [hu] at this
  · exact hneg i x _ (hs (e i x)) _ ((τ i).isFutureTimelike_field x)

end Lorentz
