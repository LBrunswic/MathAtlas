import Lorentz.Hypersurface.LevelSet
import Lorentz.IsometricEmbedding
import Lorentz.Exp.Manifold

/-!
# A spacelike hypersurface is locally a level set, and locally acausal

Target T-lor-hypersurfaces (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), part 4. No label
is marked. The metric is continuous, `ι` of class C¹.

* `Metric.IsSpacelikeHypersurface.exists_local_time`: near `ι x₀` there is a C¹ function `f` whose
  derivative is positive on the future causal vectors and which vanishes on `ι(S)` near `x₀`.
* `Metric.IsSpacelikeHypersurface.exists_isAcausalOn`: **a spacelike hypersurface is locally acausal**:
  each `x₀ ∈ S` has a neighbourhood `O`, and `ι x₀` an open neighbourhood `U`, with `ι(O)` acausal in `U`.
* `Metric.IsSpacelikeHypersurface.exists_isAcausalOn_range`: for a topological embedding, `ι(S) ∩ U` is
  acausal in an open neighbourhood `U` of `ι x₀`.
* `TimeOrientation.eventually_mfderiv_pos`: a C¹ function whose derivative is positive on the future
  causal vectors at one point has this property near the point.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `E` finite-dimensional | ✓ carried: compactness of the unit sphere |
| `ι` an embedding | ⚠ weakened: used by `exists_isAcausalOn_range` only; without it `O` is a neighbourhood in `S` |

## SCOPE (disclosed)

* Acausal in `U`, that is for the causal curves of `U`. In a spacetime that is not strongly causal a
  causal curve may leave `U` and come back.
* `ι(O)` is not shown to be `U ∩ ι(S)`: for an immersion that is not an embedding it is false.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type w'} [TopologicalSpace S] [ChartedSpace F S]
  {g : Metric E M} {ι : S → M}

/-- The derivative of a real function in coordinates at `x₀`. -/
theorem diffCoord_real_apply {f : M → ℝ} {x₀ x : M} (hx : x ∈ (chartAt E x₀).source) (v : E) :
    diffCoord ℝ E f x₀ x v = diffAt ℝ E f x (fromCoord x₀ x v) := by
  rw [diffCoord_apply hx (mem_univ _)]
  unfold toCoord
  rw [tangentBundleCore_coordChange_model_space]
  rfl

/-- **Positivity on the future cone is an open condition**: if `f` is C¹ at `x₀` and `df` is positive on
the future causal vectors at `x₀`, then it is at the points near `x₀`. -/
theorem TimeOrientation.eventually_mfderiv_pos [FiniteDimensional ℝ E] (τ : TimeOrientation g) {f : M → ℝ}
    {x₀ : M} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f x₀)
    (h : ∀ v : TangentSpace 𝓘(ℝ, E) x₀, τ.IsFutureCausal v →
      (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x₀ v) :
    ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v →
      (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v := by
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := formCoord E g (id : M → M) x₀
  let T : M → E := fun x ↦ toCoord x₀ x (τ.field x)
  let D : M → E →L[ℝ] ℝ := diffCoord ℝ E f x₀
  have hB : ContinuousAt B x₀ := (contMDiffAt_formCoord g.isCkMetric_zero contMDiff_id x₀).continuousAt
  have hT : ContinuousAt T x₀ :=
    ((contMDiffAt_section (E := TangentSpace 𝓘(ℝ, E)) x₀).1 ((contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).2
      τ.continuous_field x₀)).continuousAt
  have hD : ContinuousAt D x₀ := (ContMDiffAt.mfderiv_const (m := 0) hf (by simp)).continuousAt
  -- a vector in coordinates
  have hcoord : ∀ x ∈ (chartAt E x₀).source, ∀ u : E,
      g.form x (fromCoord x₀ x u) (fromCoord x₀ x u) = B x u u ∧
        g.form x (τ.field x) (fromCoord x₀ x u) = B x (T x) u ∧
        diffAt ℝ E f x (fromCoord x₀ x u) = D x u := fun x hx u ↦ by
    refine ⟨(formCoord_apply (ι := (id : M → M)) hx u u).symm, ?_, (diffCoord_real_apply hx u).symm⟩
    refine Eq.trans ?_ (formCoord_apply (ι := (id : M → M)) hx (T x) u).symm
    change _ = g.form x (fromCoord x₀ x (toCoord x₀ x (τ.field x))) _
    rw [fromCoord_toCoord hx]
    rfl
  have hx₀ : x₀ ∈ (chartAt E x₀).source := mem_chart_source E x₀
  have key : ∀ᶠ x in 𝓝 x₀, ∀ u ∈ _root_.Metric.sphere (0 : E) 1,
      B x u u ≤ 0 → B x (T x) u ≤ 0 → 0 < D x u := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun u hu ↦ ?_
    have hB' : ContinuousAt (fun z : M × E ↦ B z.1) (x₀, u) :=
      ContinuousAt.comp_of_eq (g := B) hB continuousAt_fst rfl
    have hT' : ContinuousAt (fun z : M × E ↦ T z.1) (x₀, u) :=
      ContinuousAt.comp_of_eq (g := T) hT continuousAt_fst rfl
    have hD' : ContinuousAt (fun z : M × E ↦ D z.1) (x₀, u) :=
      ContinuousAt.comp_of_eq (g := D) hD continuousAt_fst rfl
    have c1 := (hB'.clm_apply continuousAt_snd).clm_apply continuousAt_snd
    have c2 := (hB'.clm_apply hT').clm_apply continuousAt_snd
    have c3 := hD'.clm_apply continuousAt_snd
    by_cases h1 : 0 < B x₀ u u
    · filter_upwards [continuousAt_const.eventually_lt c1 h1] with z hz h
      exact absurd hz (not_lt.2 h)
    by_cases h2 : 0 < B x₀ (T x₀) u
    · filter_upwards [continuousAt_const.eventually_lt c2 h2] with z hz _ h
      exact absurd hz (not_lt.2 h)
    have h3 : 0 < D x₀ u := by
      obtain ⟨e1, e2, e3⟩ := hcoord x₀ hx₀ u
      rw [← e1] at h1
      rw [← e2] at h2
      rw [← e3]
      have hv : g.IsCausalVector (x := x₀) (fromCoord (E := E) x₀ x₀ u) := by
        refine ⟨fun h0 ↦ ?_, not_lt.1 h1⟩
        have hu0 : u = 0 := by
          rw [← toCoord_fromCoord hx₀ u]
          exact (congrArg (fun a : E ↦ toCoord (E := E) x₀ x₀ a) h0).trans (map_zero _)
        rw [hu0] at hu
        simp at hu
      exact h (fromCoord (E := E) x₀ x₀ u) ⟨hv, lt_of_le_of_ne (not_lt.1 h2) (τ.val_field_ne_zero hv)⟩
    filter_upwards [continuousAt_const.eventually_lt c3 h3] with z hz _ _
    exact hz
  filter_upwards [key, (chartAt E x₀).open_source.mem_nhds hx₀] with x hx hxs v hv
  set u : E := toCoord x₀ x v with hu
  have huv : fromCoord x₀ x u = v := fromCoord_toCoord hxs v
  obtain ⟨e1, e2, e3⟩ := hcoord x hxs u
  rw [huv] at e1 e2 e3
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 fun h0 ↦ hv.1.1 (by
    rw [← huv, h0]; exact map_zero _)
  have hi := inv_pos.2 hu0
  have h1 := hx (‖u‖⁻¹ • u) (by simp [norm_smul, hu0.ne']) ?_ ?_
  · rw [map_smul, smul_eq_mul, ← e3] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 hi
  · simp only [map_smul, _root_.smul_apply, smul_eq_mul, ← e1]
    exact mul_nonpos_of_nonneg_of_nonpos hi.le (mul_nonpos_of_nonneg_of_nonpos hi.le hv.1.2)
  · simp only [map_smul, smul_eq_mul, ← e2]
    exact mul_nonpos_of_nonneg_of_nonpos hi.le hv.2.le

namespace Metric.IsSpacelikeHypersurface

variable [IsManifold 𝓘(ℝ, F) 1 S] [FiniteDimensional ℝ E]

/-- **A spacelike hypersurface is locally a level set of a time function**: near `ι x₀` there is a C¹
function with positive derivative on the future causal vectors, zero on `ι(S)` near `x₀`. -/
theorem exists_local_time (h : g.IsSpacelikeHypersurface F ι) (τ : TimeOrientation g) (x₀ : S) :
    ∃ (U : Opens M) (f : M → ℝ), ι x₀ ∈ U ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f U ∧
      (∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v →
        (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v) ∧ ∀ᶠ y in 𝓝 x₀, f (ι y) = 0 := by
  haveI : Nonempty S := ⟨x₀⟩
  haveI := h.finiteDimensional_model
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  set p := ι x₀ with hp
  set e := chartAt E p with he
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas p
  have hps : p ∈ e.source := mem_chart_source E p
  have hed : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) e p (.id ℝ E) := by
    have h1 := ((mdifferentiable_of_mem_maximalAtlas hea).mdifferentiableAt hps).hasMFDerivAt
    have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p = .id ℝ E := dchart_chartAt p
    rwa [h2] at h1
  have hec : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e p := contMDiffAt_of_mem_maximalAtlas hea hps
  let A : F →L[ℝ] E := diffAt E F ι x₀
  have hιd : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀ A :=
    (h.contMDiff.mdifferentiable one_ne_zero x₀).hasMFDerivAt
  -- the projection to the tangent hyperplane, and the coordinate along the normal
  obtain ⟨P', hP'⟩ := LinearMap.exists_leftInverse_of_injective (A : F →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot.2 (h.mfderiv_injective x₀))
  let P : E →L[ℝ] F := LinearMap.toContinuousLinearMap P'
  have hP : P.comp A = .id ℝ F := by
    ext v
    exact congrArg (fun L ↦ L v) hP'
  have hν := h.isFutureUnitNormal_unitNormal τ x₀
  let ℓ : E →L[ℝ] ℝ := -g.form p (h.unitNormal τ x₀)
  have hℓA : ∀ v, ℓ (A v) = 0 := fun v ↦ by
    exact neg_eq_zero.2 (hν.orthogonal (A v) ⟨v, rfl⟩)
  -- `S` is parametrised by the hyperplane
  let Q : S → F := fun y ↦ P (e (ι y))
  have hQc : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) 1 Q x₀ :=
    P.contDiff.contMDiff.contMDiffAt.comp x₀ (hec.comp x₀ (h.contMDiff x₀))
  have hQd : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F) Q x₀ (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) := by
    have h1 := (P.hasMFDerivAt (x := e p)).comp x₀ (hed.comp x₀ hιd)
    have h2 : P.comp ((ContinuousLinearMap.id ℝ E).comp A) = (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) := by
      rw [ContinuousLinearMap.id_comp, hP]; rfl
    rw [← h2]
    exact h1
  have hQl : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) 1 Q x₀ :=
    isLocalDiffeomorphAt_of_mfderiv hQc (.refl ℝ F) hQd.mfderiv.symm
  let σ : F → S := hQl.localInverse
  have hσc : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) 1 σ (Q x₀) := hQl.localInverse_contMDiffAt
  have hσ₀ : σ (Q x₀) = x₀ := hQl.localInverse_left_inv hQl.localInverse_mem_target
  -- the function
  let k : M → S := fun x ↦ σ (P (e x))
  have hkc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 k p :=
    ContMDiffAt.comp (g := σ) p hσc (P.contDiff.contMDiff.contMDiffAt.comp p hec)
  have hk₀ : k p = x₀ := hσ₀
  let r : M → E := fun x ↦ e (ι (k x))
  have hrc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 r p :=
    ContMDiffAt.comp_of_eq (g := fun y ↦ e (ι y)) (hec.comp x₀ (h.contMDiff x₀)) hkc hk₀
  let f : M → ℝ := fun x ↦ ℓ (e x) - ℓ (r x)
  have hfc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f p :=
    (ℓ.contDiff.contMDiff.contMDiffAt.comp p hec).sub (ℓ.contDiff.contMDiff.contMDiffAt.comp p hrc)
  have hfd : ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p : E →L[ℝ] ℝ) v = ℓ v := fun v ↦ by
    have h1 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) (fun y ↦ e (ι y)) (k p) A := by
      rw [hk₀]
      exact (hed.comp x₀ hιd).congr_mfderiv (ContinuousLinearMap.id_comp A)
    let Dk : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) k p
    have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) r p (A.comp Dk) :=
      h1.comp p (hkc.mdifferentiableAt one_ne_zero).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p
        (ℓ.comp (.id ℝ E) - ℓ.comp (A.comp Dk)) :=
      ((ℓ.hasMFDerivAt (x := e p)).comp p hed).sub ((ℓ.hasMFDerivAt (x := r p)).comp p h2)
    refine (congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h3.mfderiv).trans ?_
    change ℓ v - ℓ (A (Dk v)) = ℓ v
    rw [hℓA, sub_zero]
  have hpos : ∀ v : TangentSpace 𝓘(ℝ, E) p, τ.IsFutureCausal v →
      (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p v := fun v hv ↦ by
    refine lt_of_lt_of_eq ?_ (hfd v).symm
    have h1 := (h.unitNormal_spec τ x₀).2.2
    have h2 : g.form p (h.unitNormal τ x₀) v < 0 :=
      g.val_neg_of_val_neg (τ.timelike p) h1.1 h1.2 hv.1 hv.2
    change 0 < -(g.form p (h.unitNormal τ x₀) v)
    linarith
  obtain ⟨V, hV, hVc⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hfc
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.mem_nhds_iff.1
    (inter_mem hV (τ.eventually_mfderiv_pos hfc hpos))
  refine ⟨⟨U, hUo⟩, f, hpU, hVc.mono fun x hx ↦ (hU hx).1, fun x hx ↦ (hU hx).2, ?_⟩
  filter_upwards [hQl.localInverse.open_target.mem_nhds hQl.localInverse_mem_target] with y hy
  have h1 : k (ι y) = y := hQl.localInverse_left_inv hy
  change ℓ (e (ι y)) - ℓ (e (ι (k (ι y)))) = 0
  rw [h1, sub_self]

/-- **A spacelike hypersurface is locally acausal.** -/
theorem exists_isAcausalOn (h : g.IsSpacelikeHypersurface F ι) (τ : TimeOrientation g) (x₀ : S) :
    ∃ O ∈ 𝓝 x₀, ∃ U : Opens M, ι x₀ ∈ U ∧ ι '' O ⊆ U ∧ τ.causality.IsAcausalOn U (ι '' O) := by
  obtain ⟨U, f, hU, hfc, hpos, hf0⟩ := h.exists_local_time τ x₀
  have h1 : ∀ᶠ y in 𝓝 x₀, ι y ∈ U :=
    h.contMDiff.continuous.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hU)
  refine ⟨_, inter_mem h1 hf0, U, hU, by rintro _ ⟨y, hy, rfl⟩; exact hy.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  exact τ.isAcausalOn_level (fun z hz ↦ (hfc.contMDiffAt (U.isOpen.mem_nhds hz)).mdifferentiableAt
    one_ne_zero) hpos 0 _ ⟨hx.1, hx.2⟩ _ ⟨hy.1, hy.2⟩ hxy

/-- **An embedded spacelike hypersurface is locally acausal in `M`**: each of its points has an open
neighbourhood `U` in `M` with `ι(S) ∩ U` acausal in `U`. -/
theorem exists_isAcausalOn_range (h : g.IsSpacelikeHypersurface F ι)
    (hι : IsEmbedding ι) (τ : TimeOrientation g) (x₀ : S) :
    ∃ U : Opens M, ι x₀ ∈ U ∧ τ.causality.IsAcausalOn U (range ι ∩ U) := by
  obtain ⟨O, hO, U, hU, -, hac⟩ := h.exists_isAcausalOn τ x₀
  rw [hι.isInducing.nhds_eq_comap] at hO
  obtain ⟨V, hV, hVO⟩ := hO
  obtain ⟨V', hV'V, hV'o, hxV'⟩ := _root_.mem_nhds_iff.1 hV
  refine ⟨⟨V', hV'o⟩ ⊓ U, ⟨hxV', hU⟩, ?_⟩
  rintro _ ⟨⟨x, rfl⟩, hx⟩ _ ⟨⟨y, rfl⟩, hy⟩ hxy
  exact hac _ ⟨x, hVO (hV'V hx.1), rfl⟩ _ ⟨y, hVO (hV'V hy.1), rfl⟩
    (τ.causality.le_mono inf_le_right hxy)

end Metric.IsSpacelikeHypersurface

end Lorentz
