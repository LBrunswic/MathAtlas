import Lorentz.ChronalNeighbours
import Lorentz.OpenFields
import Causal.C0ExtensionSkeleton
import Causal.CausalIsoInvariance
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Isometric embeddings of the same dimension are causal isomorphisms onto their images

Programme target `T-loc-c0-metric-causality`, part 2 (layer 3, model `C0`; DEC-310). Source:
Sbierski, arXiv 1507.00601, Definition 2.15 (`InexSchwarzschild2.tex:406`), Remarks 2.3 and 2.16,
Lemma 2.17 (`:425`).
No label is marked. Definition 2.15 and Lemma 2.17 as printed, with no time orientation of `M̃`, are in
`Lorentz.C0Extension.Extension`, marked there.

> A $C^k$-extension of $(M,g)$ is a smooth isometric embedding $\iota : M \hookrightarrow \tilde{M}$
> of $M$ into a proper subset of a Lorentzian manifold $(\tilde{M}, \tilde{g})$, where $\tilde{M}$
> is of the same dimension as $M$, and $\tilde{g}$ is a $C^k$-regular metric.

**What "isometric embedding" assumes here.** `Metric.IsIsometricMap gN gM ι` is: `ι` is C¹ and
`ι^* gM = gN`. The rest of the word is a hypothesis or a theorem:

* immersion: derived, `IsIsometricMap.mfderiv_injective`, by the nondegeneracy of `gN`;
* local diffeomorphism: derived, `IsIsometricMap.isLocalDiffeomorph`, from
  `finrank E = finrank E'`, by the inverse function theorem on manifolds
  (`isLocalDiffeomorphAt_of_mfderiv`, absent from mathlib at the pin);
* injectivity: **assumed**; it cannot be derived (`exists_isIsometricMap_not_injective`);
* open embedding, so a homeomorphism onto the image: derived, `IsIsometricMap.isOpenEmbedding`;
  the equality of the dimensions cannot be dropped (`timeAxis_isIsometricMap_not_isOpenEmbedding`);
* time orientation: `PreservesTimeOrientation`, **assumed** (`g(T_M, dι T_N) < 0`). It says that
  `dι` maps future cones to future cones (`preservesTimeOrientation_iff`). On a connected `N`, `ι`
  preserves it for `τM` or for `τM.reverse` (`preserves_or_reverses`).

**Results.** For an injective isometric `ι : N → M` of the same finite dimension preserving the time
orientation, both metrics continuous: `rel_iff` (`≤_U`, `≪_U` are `≤_{ι(U)}`, `≪_{ι(U)}` for every
open `U`), `chartIso` (`Causal.ChartIso`), `isSpacetimeExtension` (`Causal.IsSpacetimeExtension`
when `range ι ≠ univ`), `isCausalIso` (`Causal.IsCausalIso`, `ι` a homeomorphism),
`isSpacetimeExtension_or_dual` (`N` connected, no hypothesis on the orientations). `le_map`,
`lt_map` need neither injectivity nor the dimensions. `exists_timelikeArc_leaving` is Sbierski's
Lemma 2.17 with a C¹ timelike arc, for a time-oriented `M`; `exists_leaving` is lean-causal's form
of it, with a chronal curve.

`Metric.pullback` and `TimeOrientation.pullback` are `ι^* g` and `ι^* T` for a local diffeomorphism.
For the inclusion of an open subset they are the `restrict` of `Lorentz.OpenFields`
(`Metric.restrict_eq_pullback`, `TimeOrientation.restrict_causality_eq_pullback`).
The instances are an open subset `U ≠ M` (`opens_isSpacetimeExtension`) and the slab `0 < t < 1` of
Minkowski space (`minkowskiSlab_isSpacetimeExtension`).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `g` smooth, `g̃` of class C^k | ⚠ weakened: both continuous |
| `ι` smooth | ⚠ weakened: C¹ |
| `ι` an embedding | ⚠ weakened: injective |
| the same dimension | ✓ carried: `finrank E = finrank E'`, both finite; `E`, `E'` may differ |
| `M` connected | ⚠ weakened: only in `preserves_or_reverses`, `isSpacetimeExtension_or_dual` |
| `M̃` connected | ⚠ weakened: only in `exists_timelikeArc_leaving`, `exists_leaving` |
| `ι(M)` a proper subset | ✓ carried: `range ι ≠ univ` |
| `M̃` not assumed time-oriented | ⚠ strengthened: a `TimeOrientation` of `M̃` (OQ-115). Not asked in `Lorentz.C0Extension` |

## SCOPE (disclosed)

* `M̃` carries a time orientation: the binder's reading R3, OQ-115, open. That `ι` preserves it is a
  hypothesis; for a connected `M` it holds up to reversing the orientation of `M̃`. The passage from
  a non-orientable `M̃` to a double cover is not here.
* `N` is non-empty in `chartIso` and `isSpacetimeExtension`, as lean-causal's definition asks, and
  in `exists_timelikeArc_leaving` and `exists_leaving`.
* Lemma 2.17 is here for a time-oriented `M̃` only. Without a time orientation, as printed, it is
  `TimeOrientation.IsCkExtension.exists_timelikeCurve_leaving` (`Lorentz.C0Extension.Extension`), whose
  proof orients a neighbourhood of a boundary point. The curve of `exists_leaving` is chronal in lean-causal's sense, not C¹.
* `≤` and `≪` are those of piecewise C¹ curves (docs/DESIGN.md, § 4).
* `Metric.pullback` is shown continuous only. That it is C^n for `gM` of class C^n and `ι` of class C^{n+1} is
  `Metric.IsCkMetric.pullback` (`Lorentz/StructureGlue/Regularity.lean`); Lipschitz regularity is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set TopologicalSpace Relation Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {ι : N → M}

/-! ### The inverse function theorem on manifolds -/

section InverseFunction

/-- **The inverse function theorem on manifolds**, C¹: a map which is C¹ at `x` and whose
derivative there is a linear equivalence is a local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_mfderiv [CompleteSpace E] {x : N}
    (hι : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι x) (L : E ≃L[ℝ] E')
    (hL : (L : E →L[ℝ] E') = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι x := by
  set e := chartAt E x with he
  set e' := chartAt E' (ι x) with he'
  have hxs : x ∈ e.source := mem_chart_source E x
  have hys : ι x ∈ e'.source := mem_chart_source E' (ι x)
  obtain ⟨hc, hF⟩ := contMDiffAt_iff.1 hι
  have hD : HasFDerivAt (e' ∘ ι ∘ e.symm) (L : E →L[ℝ] E') (e x) := by
    have h1 := (hι.mdifferentiableAt one_ne_zero).hasMFDerivAt.2
    rw [← hL] at h1
    simp only [writtenInExtChartAt, mfld_simps, hasFDerivWithinAt_univ] at h1
    exact h1
  replace hF : ContDiffAt ℝ 1 (e' ∘ ι ∘ e.symm) (e x) := by
    simpa [contDiffWithinAt_univ] using hF
  set Ψ := hF.toOpenPartialHomeomorph _ hD one_ne_zero with hΨ
  have hΨs : e x ∈ Ψ.source := hF.mem_toOpenPartialHomeomorph_source hD one_ne_zero
  have hΨc : ∀ z, Ψ z = e' (ι (e.symm z)) := fun z ↦ rfl
  have hl : e.symm (e x) = x := e.left_inv hxs
  have hΨx : Ψ (e x) = e' (ι x) := by rw [hΨc, hl]
  set Θ : OpenPartialHomeomorph N M := (e.trans Ψ).trans e'.symm with hΘ
  have hxΘ : x ∈ Θ.source := by
    simp only [hΘ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    exact ⟨⟨hxs, hΨs⟩, by rw [hΨx]; exact e'.map_source hys⟩
  have hΘx : Θ x = ι x := by
    change e'.symm (Ψ (e x)) = _
    rw [hΨx, e'.left_inv hys]
  -- the inverse is C¹ near `ι x`
  have hinv : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) 1 Θ.symm (ι x) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') 1 e' (ι x) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hys
    have h2 : ContDiffAt ℝ 1 Ψ.symm (e' (ι x)) := by
      have := hF.to_localInverse hD one_ne_zero
      have e1 : (e' ∘ ι ∘ e.symm) (e x) = e' (ι x) := hΨx
      rw [e1] at this
      exact this
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm (Ψ.symm (e' (ι x))) := by
      have e1 : Ψ.symm (e' (ι x)) = e x := by rw [← hΨx, Ψ.left_inv hΨs]
      rw [e1]
      exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        (e.map_source hxs)
    exact ContMDiffAt.comp (g := e.symm) (f := fun y ↦ Ψ.symm (e' y)) (ι x) h3
      (ContMDiffAt.comp (ι x) h2.contMDiffAt h1)
  obtain ⟨W, hW, hWc⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hinv
  obtain ⟨V, hV, hVc⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hι
  have hS : ∀ᶠ z in 𝓝 x, Θ z ∈ W ∧ z ∈ V ∧ ι z ∈ e'.source := by
    have h1 : ∀ᶠ z in 𝓝 x, Θ z ∈ W :=
      (Θ.continuousAt hxΘ).preimage_mem_nhds (by rwa [hΘx])
    have h2 : ∀ᶠ z in 𝓝 x, ι z ∈ e'.source := hc.preimage_mem_nhds (e'.open_source.mem_nhds hys)
    have h3 : ∀ᶠ z in 𝓝 x, z ∈ V := hV
    exact h1.and (h3.and h2)
  obtain ⟨S, hS, hSo, hxS⟩ := eventually_nhds_iff.1 hS
  set Φ := Θ.restrOpen S hSo with hΦ
  have hEq : EqOn ι Φ Φ.source := by
    intro z hz
    have hz' : z ∈ Θ.source ∧ z ∈ S := by simpa [hΦ] using hz
    have hze : z ∈ e.source := by
      have := hz'.1
      simp only [hΘ, OpenPartialHomeomorph.trans_source, mem_inter_iff] at this
      exact this.1.1
    change ι z = e'.symm (e' (ι (e.symm (e z))))
    rw [e.left_inv hze, e'.left_inv (hS z hz'.2).2.2]
  refine ⟨{ toPartialEquiv := Φ.toPartialEquiv
            open_source := Φ.open_source
            open_target := Φ.open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, hEq⟩
  · refine (hVc.mono fun z hz ↦ ?_).congr fun z hz ↦ (hEq hz).symm
    have hz' : z ∈ Θ.source ∧ z ∈ S := by simpa [hΦ] using hz
    exact (hS z hz'.2).2.1
  · refine hWc.mono fun y hy ↦ ?_
    have h1 : Φ.symm y ∈ Θ.source ∧ Φ.symm y ∈ S := by simpa [hΦ] using Φ.map_target hy
    have h2 := (hS _ h1.2).1
    have h3 : Φ (Φ.symm y) = y := Φ.right_inv hy
    rwa [show Θ (Φ.symm y) = y from h3] at h2
  · change x ∈ Φ.source
    simpa [hΦ] using ⟨hxΘ, hxS⟩

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M] in
/-- A left inverse of an injective local diffeomorphism is C¹ at the points of its image. -/
theorem contMDiffAt_leftInverse {x : N} (hι : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι x)
    {s : M → N} (hs : Function.LeftInverse s ι) :
    ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) 1 s (ι x) := by
  refine hι.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hι.localInverse.open_source.mem_nhds hι.localInverse_mem_source] with y hy
  have h := hι.localInverse_right_inv hy
  conv_lhs => rw [← h]
  exact hs _

omit [IsManifold 𝓘(ℝ, E') 1 M] in
/-- The inclusion of an open set is a local diffeomorphism. -/
theorem isLocalDiffeomorph_subtype_val (U : Opens M) :
    IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E') 1 (Subtype.val : U → M) := by
  intro x
  haveI : Nonempty U := ⟨x⟩
  set Φ := U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val with hΦ
  have hs : ∀ y : U, Φ.symm y = y := fun y ↦
    U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv Subtype.val
  refine ⟨{ toPartialEquiv := Φ.toPartialEquiv
            open_source := Φ.open_source
            open_target := Φ.open_target
            contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
            contMDiffOn_invFun := ?_ }, mem_univ _, fun _ _ ↦ rfl⟩
  intro y hy
  have hy' : y ∈ U := by simpa [hΦ] using hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy'⟩)).1 ?_
  exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall hs)

end InverseFunction

/-! ### Isometric maps -/

/-- An **isometric map** `ι : (N, gN) → (M, gM)`: of class C¹, with `ι^* gM = gN`. Nothing else is
assumed: neither that it is an immersion (`IsIsometricMap.mfderiv_injective`), nor that it is
injective, nor any relation between the dimensions. -/
structure Metric.IsIsometricMap (gN : Metric E N) (gM : Metric E' M) (ι : N → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι
  val_mfderiv : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E) x),
    gM.val (ι x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x w) = gN.val x v w

/-- `ι` **preserves the time orientation**: `dι` maps the orienting field of `N` to a
future-directed vector. For an isometric map it is equivalent that `dι` map the future cones to the
future cones (`preservesTimeOrientation_iff`). -/
def TimeOrientation.PreservesTimeOrientation {gN : Metric E N} {gM : Metric E' M}
    (τN : TimeOrientation gN) (τM : TimeOrientation gM) (ι : N → M) : Prop :=
  ∀ x : N, gM.val (ι x) (τM.field (ι x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x (τN.field x)) < 0

variable {gN : Metric E N} {gM : Metric E' M}

/-- The metric is nondegenerate: a vector orthogonal to every vector is zero. -/
theorem Metric.eq_zero_of_forall_val_eq_zero (g : Metric E N) {x : N} {v : TangentSpace 𝓘(ℝ, E) x}
    (h : ∀ w, g.val x v w = 0) : v = 0 := by
  by_contra hv
  obtain ⟨t, -, ht⟩ := g.signature x
  have h1 := ht v (by rw [g.symm]; exact h t) hv
  exact h1.ne' (h v)

/-- Two timelike vectors `t, t'` with `g(t, t') < 0` have the same future causal vectors. -/
theorem Metric.val_neg_of_val_neg (g : Metric E N) {x : N} {t t' v : TangentSpace 𝓘(ℝ, E) x}
    (ht : g.IsTimelike t) (ht' : g.IsTimelike t') (h : g.val x t t' < 0) (hv : g.IsCausalVector v)
    (htv : g.val x t v < 0) : g.val x t' v < 0 := by
  by_contra hn
  have hne : g.val x t' v ≠ 0 := fun h0 ↦ absurd (ht'.pos_of_orthogonal h0 hv.1) (not_lt.2 hv.2)
  have hpos : 0 < g.val x t' v := lt_of_le_of_ne (not_lt.1 hn) hne.symm
  set a := g.val x t' v with ha
  set b := -g.val x t v with hb
  have hb0 : 0 < b := neg_pos.2 htv
  unfold Metric.IsTimelike at ht ht'
  have hu : g.IsTimelike (a • t + b • t') := by
    have : g.val x (a • t + b • t') (a • t + b • t') =
        a ^ 2 * g.val x t t + 2 * (a * b) * g.val x t t' + b ^ 2 * g.val x t' t' := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.symm x t' t]
      ring
    unfold Metric.IsTimelike
    rw [this]
    nlinarith [mul_neg_of_pos_of_neg (pow_pos hpos 2) ht, mul_neg_of_pos_of_neg (pow_pos hb0 2) ht',
      mul_neg_of_pos_of_neg (mul_pos hpos hb0) h]
  have ho : g.val x (a • t + b • t') v = 0 := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← ha]
    rw [hb]; ring
  exact absurd (hu.pos_of_orthogonal ho hv.1) (not_lt.2 hv.2)

namespace Metric.IsIsometricMap

variable (h : gN.IsIsometricMap gM ι)
include h

/-- **An isometric map is an immersion**: the metric of the source is nondegenerate. -/
theorem mfderiv_injective (x : N) : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ gN.eq_zero_of_forall_val_eq_zero fun w ↦ ?_
  rw [← h.val_mfderiv, hv]
  simp

/-- **In equal finite dimension an isometric map is a local diffeomorphism.** -/
theorem isLocalDiffeomorph [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hd : Module.finrank ℝ E = Module.finrank ℝ E') :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι := by
  intro x
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x
  have hA : Function.Injective (A : E →ₗ[ℝ] E') := h.mfderiv_injective x
  let L : E ≃ₗ[ℝ] E' := LinearEquiv.ofInjectiveOfFinrankEq (A : E →ₗ[ℝ] E') hA hd
  exact isLocalDiffeomorphAt_of_mfderiv (h.contMDiff x) L.toContinuousLinearEquiv
    (by ext v; rfl)

theorem isTimelike_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} :
    gM.IsTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) ↔ gN.IsTimelike v := by
  unfold Metric.IsTimelike
  rw [h.val_mfderiv]

theorem isCausalVector_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} :
    gM.IsCausalVector (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) ↔ gN.IsCausalVector v := by
  unfold Metric.IsCausalVector
  rw [h.val_mfderiv, Ne, Ne, map_eq_zero_iff _ (h.mfderiv_injective x)]

variable {τN : TimeOrientation gN} {τM : TimeOrientation gM}
  (ho : τN.PreservesTimeOrientation τM ι)

section Orientation
include ho

theorem val_field_neg_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} (hv : gN.IsCausalVector v) :
    gM.val (ι x) (τM.field (ι x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) < 0 ↔
      gN.val x (τN.field x) v < 0 := by
  have h1 := h.isTimelike_iff.2 (τN.timelike x)
  have h2 := h.isCausalVector_iff.2 hv
  rw [← h.val_mfderiv x (τN.field x) v]
  refine ⟨gM.val_neg_of_val_neg (τM.timelike _) h1 (ho x) h2,
    gM.val_neg_of_val_neg h1 (τM.timelike _) ?_ h2⟩
  rw [gM.symm]
  exact ho x

/-- `dι` preserves and reflects the future causal vectors. -/
theorem isFutureCausal_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} :
    τM.IsFutureCausal (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) ↔ τN.IsFutureCausal v := by
  unfold TimeOrientation.IsFutureCausal
  rw [h.isCausalVector_iff]
  exact and_congr_right fun hv ↦ h.val_field_neg_iff ho hv

/-- `dι` preserves and reflects the future timelike vectors. -/
theorem isFutureTimelike_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} :
    τM.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) ↔ τN.IsFutureTimelike v := by
  unfold TimeOrientation.IsFutureTimelike
  rw [h.isTimelike_iff]
  exact and_congr_right fun hv ↦ h.val_field_neg_iff ho hv.isCausalVector

end Orientation

/-- Preserving the time orientation is mapping the future cones into the future cones. -/
theorem preservesTimeOrientation_iff : τN.PreservesTimeOrientation τM ι ↔
    ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x), τN.IsFutureCausal v →
      τM.IsFutureCausal (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) :=
  ⟨fun ho _ _ hv ↦ (h.isFutureCausal_iff ho).2 hv,
    fun H x ↦ (H x _ (τN.isFutureTimelike_field x).isFutureCausal).2⟩

/-- **On a connected `N` an isometric map preserves the time orientation or reverses it.** -/
theorem preserves_or_reverses [PreconnectedSpace N] (τN : TimeOrientation gN)
    (τM : TimeOrientation gM) :
    τN.PreservesTimeOrientation τM ι ∨ τN.PreservesTimeOrientation τM.reverse ι := by
  set f : N → ℝ := fun x ↦
    gM.val (ι x) (τM.field (ι x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x (τN.field x)) with hf
  have hc : Continuous f :=
    τM.continuous_val_field.comp ((h.contMDiff.continuous_tangentMap le_rfl).comp
      τN.continuous_field)
  have hne : ∀ x, f x ≠ 0 := fun x ↦
    τM.val_field_ne_zero (h.isCausalVector_iff.2 (τN.isFutureTimelike_field x).isFutureCausal.1)
  by_cases hneg : ∀ x, f x < 0
  · exact Or.inl hneg
  · right
    push Not at hneg
    obtain ⟨x₀, hx₀⟩ := hneg
    intro x
    have hpos : 0 < f x := by
      by_contra hx
      obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨x, not_lt.1 hx⟩ ⟨x₀, hx₀⟩
      exact hne z hz
    simpa [TimeOrientation.reverse] using hpos

end Metric.IsIsometricMap

/-! ### Arcs -/

section Arcs

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M]

/-- The velocity of `ι ∘ γ` is `dι` of the velocity of `γ`. -/
theorem velocity_comp {γ : ℝ → N} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hι : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') ι (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t) :
    velocity (E := E') (ι ∘ γ) t =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι (γ t) (velocity (E := E) γ t) := by
  have h := mfderiv_comp_mfderivWithin t hι hγ (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt
  exact congrArg (fun L ↦ L (1 : ℝ)) h

variable {P : ∀ {x : N}, TangentSpace 𝓘(ℝ, E) x → Prop}
  {Q : ∀ {x : M}, TangentSpace 𝓘(ℝ, E') x → Prop}

/-- The image of an arc. -/
theorem TimeOrientation.IsArc.map (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι)
    (hPQ : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x), P v → Q (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v))
    {U : Opens N} {W : Opens M} (hUW : MapsTo ι U W) {γ : ℝ → N} {x y : N}
    (h : IsArc P U γ x y) : IsArc Q W (ι ∘ γ) (ι x) (ι y) where
  contMDiffOn := hι.comp_contMDiffOn h.contMDiffOn
  mem t ht := hUW (h.mem t ht)
  velocity t ht := by
    rw [velocity_comp ht (hι.mdifferentiable one_ne_zero _)
      ((h.contMDiffOn t ht).mdifferentiableWithinAt one_ne_zero)]
    exact hPQ _ _ (h.velocity t ht)
  source := congrArg ι h.source
  target := congrArg ι h.target

/-- An arc of `ι(U)` comes from an arc of `U`, by an injective local diffeomorphism. -/
theorem TimeOrientation.IsArc.lift (hι : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι) {s : M → N}
    (hs : Function.LeftInverse s ι)
    (hPQ : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x), Q (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) → P v)
    {U : Opens N} {W : Opens M} (hUW : (W : Set M) = ι '' U) {γ : ℝ → M} {p q : M}
    (h : IsArc Q W γ p q) : IsArc P U (s ∘ γ) (s p) (s q) := by
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, s (γ t) ∈ U ∧ ι (s (γ t)) = γ t := fun t ht ↦ by
    have : γ t ∈ ι '' U := hUW ▸ h.mem t ht
    obtain ⟨z, hz, hzt⟩ := this
    rw [← hzt, hs z]
    exact ⟨hz, rfl⟩
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (s ∘ γ) (Icc 0 1) := fun t ht ↦ by
    have h1 := contMDiffAt_leftInverse (hι (s (γ t))) hs
    rw [(hW t ht).2] at h1
    exact h1.comp_contMDiffWithinAt t (h.contMDiffOn t ht)
  refine ⟨hc, fun t ht ↦ (hW t ht).1, fun t ht ↦ hPQ _ _ ?_, congrArg s h.source,
    congrArg s h.target⟩
  have h1 := velocity_comp (ι := ι) (γ := s ∘ γ) ht (hι.mdifferentiable one_ne_zero _)
    ((hc t ht).mdifferentiableWithinAt one_ne_zero)
  have h3 := (h.congr (γ' := ι ∘ s ∘ γ) fun t ht ↦ (hW t ht).2).velocity t ht
  rw [h1] at h3
  exact h3

end Arcs

/-! ### The relations -/

namespace Metric.IsIsometricMap

variable {τN : TimeOrientation gN} {τM : TimeOrientation gM} {U : Opens N} {W : Opens M} {x y : N}

section Map

variable (h : gN.IsIsometricMap gM ι) (ho : τN.PreservesTimeOrientation τM ι)
include h ho

/-- **An isometric map preserving the time orientation carries `≤_U` into `≤_W`** when it maps `U`
into `W`, in any dimensions and without injectivity. -/
theorem le_map (hUW : MapsTo ι U W) (hxy : τN.causality.le U x y) :
    τM.causality.le W (ι x) (ι y) := by
  rcases hxy with ⟨rfl, hx⟩ | hxy
  · exact Or.inl ⟨rfl, hUW hx⟩
  · refine Or.inr (TransGen.lift ι (fun a b ⟨γ, hγ⟩ ↦ ⟨ι ∘ γ, ?_⟩) hxy)
    exact hγ.map h.contMDiff (fun _ _ hv ↦ (h.isFutureCausal_iff ho).2 hv) hUW

/-- An isometric map preserving the time orientation carries `≪_U` into `≪_W`. -/
theorem lt_map (hUW : MapsTo ι U W) (hxy : τN.causality.lt U x y) :
    τM.causality.lt W (ι x) (ι y) := by
  refine TransGen.lift ι (fun a b ⟨γ, hγ⟩ ↦ ⟨ι ∘ γ, ?_⟩) hxy
  exact hγ.map h.contMDiff (fun _ _ hv ↦ (h.isFutureTimelike_iff ho).2 hv) hUW

variable (hd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι) (hinj : Function.Injective ι)
include hd hinj

/-- `≤_U` is `≤_{ι(U)}` along an injective isometric local diffeomorphism. -/
theorem le_iff_of_isLocalDiffeomorph (hUW : (W : Set M) = ι '' U) :
    τN.causality.le U x y ↔ τM.causality.le W (ι x) (ι y) := by
  have hmaps : MapsTo ι U W := fun z hz ↦ by
    rw [hUW]; exact mem_image_of_mem ι hz
  refine ⟨h.le_map ho hmaps, ?_⟩
  haveI : Nonempty N := ⟨x⟩
  have hs := Function.leftInverse_invFun hinj
  rintro (⟨hxy, hx⟩ | hxy)
  · have hx' : ι x ∈ ι '' U := hUW ▸ hx
    exact Or.inl ⟨hinj hxy, (hinj.mem_set_image).1 hx'⟩
  · have h1 := TransGen.lift (p := τN.CausalStep U) (Function.invFun ι)
      (fun a b ⟨γ, hγ⟩ ↦ ⟨Function.invFun ι ∘ γ,
        hγ.lift hd hs (fun _ _ hv ↦ (h.isFutureCausal_iff ho).1 hv) hUW⟩) hxy
    rw [hs x, hs y] at h1
    exact Or.inr h1

/-- `≪_U` is `≪_{ι(U)}` along an injective isometric local diffeomorphism. -/
theorem lt_iff_of_isLocalDiffeomorph (hUW : (W : Set M) = ι '' U) :
    τN.causality.lt U x y ↔ τM.causality.lt W (ι x) (ι y) := by
  have hmaps : MapsTo ι U W := fun z hz ↦ by
    rw [hUW]; exact mem_image_of_mem ι hz
  refine ⟨h.lt_map ho hmaps, fun hxy ↦ ?_⟩
  haveI : Nonempty N := ⟨x⟩
  have hs := Function.leftInverse_invFun hinj
  have h1 := TransGen.lift (p := τN.TimelikeStep U) (Function.invFun ι)
    (fun a b ⟨γ, hγ⟩ ↦ ⟨Function.invFun ι ∘ γ,
      hγ.lift hd hs (fun _ _ hv ↦ (h.isFutureTimelike_iff ho).1 hv) hUW⟩) hxy
  rw [hs x, hs y] at h1
  exact h1

end Map

/-! ### Equal finite dimension: open embeddings, causal isomorphisms, extensions -/

section EqualDimension

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  (h : gN.IsIsometricMap gM ι) (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
include h hdim

theorem isLocalHomeomorph : IsLocalHomeomorph ι := (h.isLocalDiffeomorph hdim).isLocalHomeomorph

/-- **An injective isometric map in equal finite dimension is an open embedding.** That it is a
homeomorphism onto its image is not assumed. -/
theorem isOpenEmbedding (hinj : Function.Injective ι) : IsOpenEmbedding ι :=
  (h.isLocalHomeomorph hdim).isOpenEmbedding_of_injective hinj

variable (ho : τN.PreservesTimeOrientation τM ι) (hinj : Function.Injective ι)
include ho hinj

/-- **The relations of `U` are those of `ι(U)`**, for every open `U` of `N`. -/
theorem rel_iff (hUW : (W : Set M) = ι '' U) :
    (τN.causality.le U x y ↔ τM.causality.le W (ι x) (ι y)) ∧
      (τN.causality.lt U x y ↔ τM.causality.lt W (ι x) (ι y)) :=
  ⟨h.le_iff_of_isLocalDiffeomorph ho (h.isLocalDiffeomorph hdim) hinj hUW,
    h.lt_iff_of_isLocalDiffeomorph ho (h.isLocalDiffeomorph hdim) hinj hUW⟩

/-- **An isometric embedding is a causal isomorphism onto its image** (`Causal.ChartIso` along
`ι`). -/
theorem chartIso [Nonempty N] : Causal.ChartIso τN.causality τM.causality
    ((h.isOpenEmbedding hdim hinj).toOpenPartialHomeomorph ι) := fun U _ x _ y _ ↦
  h.rel_iff hdim ho hinj (by simp [Causal.coe_chartImage])

/-- **An isometric embedding onto a proper subset is an extension of spacetimes**, in lean-causal's
sense (Sbierski's Definition 2.15, read causally). -/
theorem isSpacetimeExtension [Nonempty N] (hproper : range ι ≠ univ) :
    Causal.IsSpacetimeExtension τN.causality τM.causality ι :=
  ⟨h.isOpenEmbedding hdim hinj, hproper, h.chartIso hdim ho hinj⟩

end EqualDimension

/-- A surjective isometric embedding is a causal isomorphism (`Causal.IsCausalIso`). -/
theorem isCausalIso [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {e : N ≃ₜ M}
    (h : gN.IsIsometricMap gM e) (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    (ho : τN.PreservesTimeOrientation τM e) :
    Causal.IsCausalIso τN.causality τM.causality e :=
  Causal.isCausalIso_iff.2 fun U _ _ ↦
    h.rel_iff hdim ho e.injective (Causal.coe_opensCongr e U)

/-- **Without the hypothesis on the time orientation**, on a connected `N`: an isometric embedding
onto a proper subset is an extension of `N` by `M` or by `M` with the opposite orientation. -/
theorem isSpacetimeExtension_or_dual [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [ConnectedSpace N] (h : gN.IsIsometricMap gM ι)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (hinj : Function.Injective ι)
    (hproper : range ι ≠ univ) (τN : TimeOrientation gN) (τM : TimeOrientation gM) :
    Causal.IsSpacetimeExtension τN.causality τM.causality ι ∨
      Causal.IsSpacetimeExtension τN.causality τM.causality.dual ι := by
  rcases h.preserves_or_reverses τN τM with ho | ho
  · exact Or.inl (h.isSpacetimeExtension hdim ho hinj hproper)
  · right
    rw [← TimeOrientation.reverse_causality]
    exact h.isSpacetimeExtension hdim ho hinj hproper

/-- **Sbierski's Lemma 2.17**, for a time-oriented `M`: `N` embeds isometrically onto a proper
subset of a connected `M` of the same dimension, `gM` continuous; then a C¹ timelike arc `γ` of `M`,
future-directed for `τM` or for the opposite orientation, lies in `ι(N)` on `[0, 1)` and ends
outside `ι(N)`, on its boundary. No hypothesis on the time orientation of `N`. -/
theorem exists_timelikeArc_leaving [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [Nonempty N]
    [PreconnectedSpace M] (h : gN.IsIsometricMap gM ι)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (hinj : Function.Injective ι)
    (hproper : range ι ≠ univ) (τM : TimeOrientation gM) :
    ∃ σ : TimeOrientation gM, (σ = τM ∨ σ = τM.reverse) ∧ ∃ (γ : ℝ → M) (x y : M),
      TimeOrientation.IsArc (fun v ↦ σ.IsFutureTimelike v) ⊤ γ x y ∧
      (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ range ι) ∧ y ∉ range ι ∧ y ∈ frontier (range ι) :=
  τM.exists_timelikeArc_leaving_of_isOpen (h.isOpenEmbedding hdim hinj).isOpen_range
    (range_nonempty ι) hproper

/-- The abstract form of `exists_timelikeArc_leaving`, by lean-causal's
`exists_leaving_of_isOpenEmbedding_of_chronalNeighbours`: a **chronal curve**
(`Causal.Causality.ChronalCurveOn`), future or past, lies in `ι(N)` on `[0, 1)`, is chronal in
`ι(N)` there, and ends on its boundary. -/
theorem exists_leaving [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [Nonempty N]
    [PreconnectedSpace M] (h : gN.IsIsometricMap gM ι)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (hinj : Function.Injective ι)
    (hproper : range ι ≠ univ) (τM : TimeOrientation gM) :
    ∃ D : Causal.Causality M, (D = τM.causality ∨ D = τM.causality.dual) ∧
      ∃ γ : ℝ → M, D.ChronalCurveOn ⊤ γ 0 1 ∧ (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ range ι) ∧
        γ 1 ∉ range ι ∧ γ 1 ∈ frontier (range ι) ∧
        ∀ s ∈ Ico (0 : ℝ) 1, D.ChronalCurveOn
          ⟨range ι, (h.isOpenEmbedding hdim hinj).isOpen_range⟩ γ 0 s :=
  Causal.Causality.exists_leaving_of_isOpenEmbedding_of_chronalNeighbours
    (h.isOpenEmbedding hdim hinj) hproper τM.causality_causallyArcConnected
    τM.causality_chronalNeighbours

end Metric.IsIsometricMap

/-! ### The pulled back metric -/

section Pullback

/-- A bilinear form on `T_x N` in the trivialization at `x₀`: its pull-back by the derivative of
the inverse of the chart. -/
theorem trivializationAt_form (x₀ : N) {x : N} (hx : x ∈ (chartAt E x₀).source)
    (B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (v w : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : N ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀ ⟨x, B⟩).2 v w =
      (B : E →L[ℝ] E →L[ℝ] ℝ)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm (chartAt E x₀ x) v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm (chartAt E x₀ x) w) := by
  have h1 := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hx
  have h2 := TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, E)) hx
  have h3 : ∀ u : E,
      ((tangentBundleCore 𝓘(ℝ, E) N).coordChange (achart E x₀) (achart E x) x u : E) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm (chartAt E x₀ x) u := fun u ↦ by
    have := congrArg (fun L ↦ L u) (h2.symm.trans h1)
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ, mfld_simps] at this
    exact this
  refine (trivializationAt_form_apply x₀ x hx B v w).trans ?_
  exact congrArg₂ (fun a b : E ↦ (B : E →L[ℝ] E →L[ℝ] ℝ) a b) (h3 v) (h3 w)

/-- The derivative of `ι`, on the model spaces. -/
private def dmap (ι : N → M) (x : N) : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x

/-- The pull-back of a bilinear form, on the model spaces. -/
private def pullForm (B : E' →L[ℝ] E' →L[ℝ] ℝ) (D : E →L[ℝ] E') : E →L[ℝ] E →L[ℝ] ℝ :=
  B.bilinearComp D D

private theorem continuousAt_pullForm {X : Type*} [TopologicalSpace X]
    {B : X → E' →L[ℝ] E' →L[ℝ] ℝ} {D : X → E →L[ℝ] E'} {x : X} (hB : ContinuousAt B x)
    (hD : ContinuousAt D x) : ContinuousAt (fun x ↦ pullForm (B x) (D x)) x := by
  have h1 : ContinuousAt (fun x ↦ ((B x).comp (D x)).flip) x :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E' ℝ).continuous.continuousAt.comp (hB.clm_comp hD)
  have h2 : ContinuousAt (fun x ↦ (((B x).comp (D x)).flip.comp (D x)).flip) x :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.continuousAt.comp (h1.clm_comp hD)
  exact h2

omit [IsManifold 𝓘(ℝ, E) 1 N] in
/-- The coefficients of the pulled back form in the charts at `x₀` and `ι x₀` are continuous. -/
private theorem continuousAt_pull_coord (gM : Metric E' M)
    (hι : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι) (x₀ : N) :
    ContinuousAt (fun x ↦ pullForm (gM.coordIn (chartAt E' (ι x₀)) (chartAt E' (ι x₀) (ι x)))
      (fderiv ℝ (fun z ↦ chartAt E' (ι x₀) (ι ((chartAt E x₀).symm z))) (chartAt E x₀ x))) x₀ := by
  have hx₀ : x₀ ∈ (chartAt E x₀).source := mem_chart_source E x₀
  have hy₀ : ι x₀ ∈ (chartAt E' (ι x₀)).source := mem_chart_source E' (ι x₀)
  have hF : ContDiffAt ℝ 1 (fun z ↦ chartAt E' (ι x₀) (ι ((chartAt E x₀).symm z)))
      (chartAt E x₀ x₀) := by
    have h1 := (contMDiffAt_iff.1 (hι x₀).contMDiffAt).2
    simp only [mfld_simps, contDiffWithinAt_univ] at h1
    exact h1
  have h1 : ContinuousAt (fun x ↦ gM.coordIn (chartAt E' (ι x₀)) (chartAt E' (ι x₀) (ι x))) x₀ :=
    ContinuousAt.comp (f := fun x ↦ chartAt E' (ι x₀) (ι x))
      (gM.continuousAt_coordIn_chartAt (ι x₀))
      (ContinuousAt.comp (f := ι) ((chartAt E' (ι x₀)).continuousAt hy₀)
        (hι x₀).contMDiffAt.continuousAt)
  have h2 : ContinuousAt (fun x ↦ fderiv ℝ
      (fun z ↦ chartAt E' (ι x₀) (ι ((chartAt E x₀).symm z))) (chartAt E x₀ x)) x₀ :=
    ContinuousAt.comp (f := chartAt E x₀)
      (hF.fderiv_right (m := 0) (by rw [zero_add])).continuousAt ((chartAt E x₀).continuousAt hx₀)
  exact continuousAt_pullForm h1 h2

/-- The coefficients of the pulled back form in a chart. -/
private theorem pull_coord_eq (gM : Metric E' M) (hι : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι)
    {x₀ x : N} (hx : x ∈ (chartAt E x₀).source) (hy : ι x ∈ (chartAt E' (ι x₀)).source) (v w : E) :
    pullForm (gM.coordIn (chartAt E' (ι x₀)) (chartAt E' (ι x₀) (ι x)))
      (fderiv ℝ (fun z ↦ chartAt E' (ι x₀) (ι ((chartAt E x₀).symm z))) (chartAt E x₀ x)) v w =
    pullForm (gM.form (ι x)) (dmap ι x) (Metric.dsymm (chartAt E x₀) (chartAt E x₀ x) v)
      (Metric.dsymm (chartAt E x₀) (chartAt E x₀ x) w) := by
  have hl : (chartAt E x₀).symm (chartAt E x₀ x) = x := (chartAt E x₀).left_inv hx
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm (chartAt E x₀ x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀)
      ((chartAt E x₀).map_source hx)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') ι x := (hι x).mdifferentiableAt one_ne_zero
  have hy' : chartAt E' (ι x₀) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 M :=
    IsManifold.chart_mem_maximalAtlas _
  have h3 : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') (chartAt E' (ι x₀)) (ι x) :=
    (contMDiffAt_of_mem_maximalAtlas hy' hy).mdifferentiableAt one_ne_zero
  set A : E →L[ℝ] E := Metric.dsymm (chartAt E x₀) (chartAt E x₀ x) with hA
  set D' : E' →L[ℝ] E' := dmap (E := E') (E' := E') (chartAt E' (ι x₀)) (ι x) with hD'
  have h6 : fderiv ℝ (fun z ↦ chartAt E' (ι x₀) (ι ((chartAt E x₀).symm z))) (chartAt E x₀ x) =
      (D'.comp (dmap ι x)).comp A := by
    have h4 := mfderiv_comp_of_eq (x := chartAt E x₀ x) (h3.comp x h2) h1 hl
    have h5 : dmap (E := E) (E' := E') (chartAt E' (ι x₀) ∘ ι) x = D'.comp (dmap ι x) :=
      mfderiv_comp x h3 h2
    have h7 : dmap (E := E) (E' := E') (chartAt E' (ι x₀) ∘ ι)
        ((chartAt E x₀).symm (chartAt E x₀ x)) =
        dmap (E := E) (E' := E') (chartAt E' (ι x₀) ∘ ι) x := by rw [hl]
    rw [mfderiv_eq_fderiv] at h4
    refine Eq.trans h4 ?_
    exact congrArg (fun L : E →L[ℝ] E' ↦ L.comp A) (h7.trans h5)
  have h8 := gM.val_eq_coordIn hy' hy (dmap (E := E) (E' := E') ι x (A v))
    (dmap (E := E) (E' := E') ι x (A w))
  rw [h6]
  unfold pullForm
  rw [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.bilinearComp_apply]
  exact h8.symm

/-- **The pulled back metric** `ι^* gM` by a local diffeomorphism, continuous as `gM` is. -/
def Metric.pullback (gM : Metric E' M) (ι : N → M)
    (hι : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι) : Metric E N where
  val x := pullForm (E := E) (gM.form (ι x)) (dmap ι x)
  symm x v w := gM.symm (ι x) _ _
  signature x := by
    obtain ⟨t, ht, hpos⟩ := gM.signature (ι x)
    let L := hι.mfderivToContinuousLinearEquiv one_ne_zero x
    have hL : ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v = L v := fun v ↦ rfl
    refine ⟨L.symm t, ?_, fun v hv hv0 ↦ ?_⟩
    · change gM.val (ι x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x (L.symm t))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x (L.symm t)) < 0
      rw [hL, L.apply_symm_apply]
      exact ht
    · change gM.val (ι x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x (L.symm t))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) = 0 at hv
      rw [hL, L.apply_symm_apply] at hv
      exact hpos _ hv fun h0 ↦ hv0 (L.injective (h0.trans (map_zero L).symm))
  contMDiff_zero := by
    refine contMDiff_zero_iff.2 (continuous_iff_continuousAt.2 fun x₀ ↦ ?_)
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, (continuousAt_pull_coord gM hι x₀).congr ?_⟩
    filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀),
      (hι x₀).contMDiffAt.continuousAt.preimage_mem_nhds
        ((chartAt E' (ι x₀)).open_source.mem_nhds (mem_chart_source E' (ι x₀)))] with x hx hy
    ext v w
    exact (pull_coord_eq gM hι hx hy v w).trans (trivializationAt_form x₀ hx _ v w).symm

/-- `ι` is isometric for the pulled back metric. -/
theorem Metric.pullback_isIsometricMap (gM : Metric E' M)
    (hι : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι) :
    (gM.pullback ι hι).IsIsometricMap gM ι :=
  ⟨hι.contMDiff, fun _ _ _ ↦ rfl⟩

/-- **The pulled back time orientation**, by the field `(dι)⁻¹ T`. -/
def TimeOrientation.pullback (τM : TimeOrientation gM) (ι : N → M)
    (hι : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι) : TimeOrientation (gM.pullback ι hι) where
  field x := (hι.mfderivToContinuousLinearEquiv one_ne_zero x).symm (τM.field (ι x))
  continuous_field := by
    rw [continuous_iff_continuousAt]
    intro x₀
    set Φ := (hι x₀).localInverse with hΦ
    have hc : ContinuousOn (tangentMapWithin 𝓘(ℝ, E') 𝓘(ℝ, E) Φ Φ.source)
        (TotalSpace.proj ⁻¹' Φ.source) :=
      (hι x₀).localInverse_contMDiffOn.continuousOn_tangentMapWithin le_rfl
        Φ.open_source.uniqueMDiffOn
    have hf : ContinuousAt (fun x ↦ (⟨ι x, τM.field (ι x)⟩ : TangentBundle 𝓘(ℝ, E') M)) x₀ :=
      (τM.continuous_field.comp hι.contMDiff.continuous).continuousAt
    have hs : (TotalSpace.proj ⁻¹' Φ.source : Set (TangentBundle 𝓘(ℝ, E') M)) ∈
        𝓝 (⟨ι x₀, τM.field (ι x₀)⟩ : TangentBundle 𝓘(ℝ, E') M) :=
      (Φ.open_source.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
        (hι x₀).localInverse_mem_source
    have h1 := ContinuousAt.comp (f := fun x ↦
      (⟨ι x, τM.field (ι x)⟩ : TangentBundle 𝓘(ℝ, E') M)) (hc.continuousAt hs) hf
    refine h1.congr ?_
    filter_upwards [Φ.open_target.mem_nhds (hι x₀).localInverse_mem_target,
      hι.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (Φ.open_source.mem_nhds (hι x₀).localInverse_mem_source)] with x hx hx'
    have hl : Φ (ι x) = x := (hι x₀).localInverse_left_inv hx
    have hd : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E) Φ (ι x) :=
      ((hι x₀).localInverse_contMDiffOn.contMDiffAt
        (Φ.open_source.mem_nhds hx')).mdifferentiableAt one_ne_zero
    set L := hι.mfderivToContinuousLinearEquiv one_ne_zero x with hL
    -- `dΦ` is a left inverse of `dι`
    have hinv : ∀ v : E, (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ (ι x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) : E)
        = v := fun v ↦ by
      have h2 := mfderiv_comp x hd ((hι x).mdifferentiableAt one_ne_zero)
      have h3 : (Φ ∘ ι) =ᶠ[𝓝 x] id := by
        filter_upwards [Φ.open_target.mem_nhds hx] with z hz
        exact (hι x₀).localInverse_left_inv hz
      have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ ∘ ι) x = ContinuousLinearMap.id ℝ E :=
        h3.mfderiv_eq.trans mfderiv_id
      exact congrArg (fun A : E →L[ℝ] E ↦ A v) (h2.symm.trans h4)
    have h5 : (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ (ι x) (τM.field (ι x)) : E) =
        L.symm (τM.field (ι x)) := by
      have h6 := hinv (L.symm (τM.field (ι x)))
      have h7 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x (L.symm (τM.field (ι x))) = τM.field (ι x) :=
        L.apply_symm_apply _
      rw [h7] at h6
      exact h6
    have h8 := tangentMapWithin_eq_tangentMap
      (p := (⟨ι x, τM.field (ι x)⟩ : TangentBundle 𝓘(ℝ, E') M))
      (Φ.open_source.uniqueMDiffOn _ hx') hd
    refine Eq.trans h8 ?_
    exact TotalSpace.ext hl (heq_of_eq h5)
  timelike x := by
    refine ((gM.pullback_isIsometricMap hι).isTimelike_iff).1 ?_
    have : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x
        ((hι.mfderivToContinuousLinearEquiv one_ne_zero x).symm (τM.field (ι x))) =
        τM.field (ι x) := (hι.mfderivToContinuousLinearEquiv one_ne_zero x).apply_symm_apply _
    rw [this]
    exact τM.timelike _

theorem TimeOrientation.pullback_preservesTimeOrientation (τM : TimeOrientation gM)
    (hι : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ι) :
    (τM.pullback ι hι).PreservesTimeOrientation τM ι := fun x ↦ by
  have : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x ((τM.pullback ι hι).field x) = τM.field (ι x) :=
    (hι.mfderivToContinuousLinearEquiv one_ne_zero x).apply_symm_apply _
  rw [this]
  exact τM.timelike _

/-- The derivative of the inclusion of an open subset is the identity. -/
theorem mfderiv_opens_val (W : Opens M) (x : W) (v : E') :
    (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (Subtype.val : W → M) x v : E') = v := by
  have h : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') (Subtype.val : W → M) x :=
    (isLocalDiffeomorph_subtype_val W x).mdifferentiableAt one_ne_zero
  have h2 : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (Subtype.val : W → M) x =
      (tangentBundleCore 𝓘(ℝ, E') M).coordChange (achart E' x.1) (achart E' x.1) x.1 := by
    rw [tangentBundleCore_coordChange_achart, mfderiv, if_pos h]
    simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [chartAt_opens_symm_eventuallyEq x x (mem_chart_source E' x.1)] with y hy
    exact congrArg _ hy
  rw [h2]
  exact (tangentBundleCore 𝓘(ℝ, E') M).coordChange_self _ _ (mem_chart_source E' x.1) v

/-- **The restriction of a metric to an open subset is its pull-back by the inclusion.** -/
theorem Metric.restrict_eq_pullback (g : Metric E' M) (W : Opens M) :
    g.restrict W = g.pullback Subtype.val (isLocalDiffeomorph_subtype_val W) := by
  refine Metric.ext_form fun x ↦ ?_
  ext v w
  have h := (g.pullback_isIsometricMap (isLocalDiffeomorph_subtype_val W)).val_mfderiv x v w
  refine Eq.trans ?_ h
  change (g.form x.1 : E' →L[ℝ] E' →L[ℝ] ℝ) v w = (g.form x.1 : E' →L[ℝ] E' →L[ℝ] ℝ)
    (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (Subtype.val : W → M) x v : E')
    (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (Subtype.val : W → M) x w : E')
  rw [mfderiv_opens_val, mfderiv_opens_val]

/-- The inclusion of an open subset is isometric for the restricted metric. -/
theorem Metric.restrict_isIsometricMap (g : Metric E' M) (W : Opens M) :
    (g.restrict W).IsIsometricMap g Subtype.val := by
  rw [restrict_eq_pullback]
  exact g.pullback_isIsometricMap _

/-- The inclusion of an open subset preserves the restricted time orientation. -/
theorem TimeOrientation.restrict_preservesTimeOrientation (τM : TimeOrientation gM)
    (W : Opens M) : (τM.restrict W).PreservesTimeOrientation τM Subtype.val := fun x ↦ by
  change (gM.form x.1 : E' →L[ℝ] E' →L[ℝ] ℝ) (τM.field x.1)
    (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (Subtype.val : W → M) x (τM.field x.1) : E') < 0
  rw [mfderiv_opens_val]
  exact τM.timelike _

/-- The restricted orienting field is the pulled back one. -/
theorem TimeOrientation.pullback_field_eq_restrict (τM : TimeOrientation gM) (W : Opens M)
    (x : W) : ((τM.pullback Subtype.val (isLocalDiffeomorph_subtype_val W)).field x : E') =
      (τM.restrict W).field x := by
  have h : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (Subtype.val : W → M) x
      ((τM.pullback Subtype.val (isLocalDiffeomorph_subtype_val W)).field x) = τM.field x.1 :=
    ((isLocalDiffeomorph_subtype_val W).mfderivToContinuousLinearEquiv
      one_ne_zero x).apply_symm_apply _
  exact (mfderiv_opens_val W x _).symm.trans h

/-- The restriction and the pull-back by the inclusion have the same causality. -/
theorem TimeOrientation.restrict_causality_eq_pullback (τM : TimeOrientation gM) (W : Opens M) :
    (τM.restrict W).causality =
      (τM.pullback Subtype.val (isLocalDiffeomorph_subtype_val W)).causality := by
  refine Causal.causality_eq_of_toPrecausality ?_
  ext V x y
  · exact (τM.restrict_precausality_le_iff V x y).trans
      ((gM.pullback_isIsometricMap _).le_iff_of_isLocalDiffeomorph
        (τM.pullback_preservesTimeOrientation _) (isLocalDiffeomorph_subtype_val W)
        Subtype.val_injective rfl).symm
  · exact (τM.restrict_precausality_lt_iff V x y).trans
      ((gM.pullback_isIsometricMap _).lt_iff_of_isLocalDiffeomorph
        (τM.pullback_preservesTimeOrientation _) (isLocalDiffeomorph_subtype_val W)
        Subtype.val_injective rfl).symm

end Pullback

/-! ### Instances -/

section Instances

/-- **A proper non-empty open subset `U` of `M`**, with the restricted metric and time orientation,
is extended by `M`. -/
theorem opens_isSpacetimeExtension [FiniteDimensional ℝ E'] (τM : TimeOrientation gM)
    (U : Opens M) [Nonempty U] (hU : (U : Set M) ≠ univ) :
    Causal.IsSpacetimeExtension (τM.restrict U).causality τM.causality (Subtype.val : U → M) :=
  (gM.restrict_isIsometricMap U).isSpacetimeExtension rfl (τM.restrict_preservesTimeOrientation U)
    Subtype.val_injective (by rw [Subtype.range_coe]; exact hU)

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The slab `0 < t < 1` of Minkowski space. -/
def minkowskiSlab : Opens (ℝ × F) := ⟨{x | 0 < x.1 ∧ x.1 < 1},
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)⟩

instance : Nonempty (minkowskiSlab F) := ⟨⟨(1 / 2, 0), by constructor <;> norm_num⟩⟩

omit [InnerProductSpace ℝ F] in
theorem minkowskiSlab_ne_univ : (minkowskiSlab F : Set (ℝ × F)) ≠ univ := fun h ↦ by
  have h0 : ((0 : ℝ), (0 : F)) ∈ (minkowskiSlab F : Set (ℝ × F)) := h ▸ mem_univ _
  exact lt_irrefl _ h0.1

/-- **The instance**: Minkowski space is an extension of its slab `0 < t < 1`. The slab has chronal
neighbours, and a chronal curve of Minkowski space leaves it. -/
theorem minkowskiSlab_isSpacetimeExtension [FiniteDimensional ℝ F] :
    Causal.IsSpacetimeExtension ((minkowskiTime F).restrict (minkowskiSlab F)).causality
        (minkowskiTime F).causality (Subtype.val : minkowskiSlab F → ℝ × F) ∧
      ((minkowskiTime F).restrict (minkowskiSlab F)).causality.ChronalNeighbours ∧
      ∃ γ : ℝ → ℝ × F, ((minkowskiTime F).causality.ChronalCurveOn ⊤ γ 0 1 ∨
          (minkowskiTime F).causality.dual.ChronalCurveOn ⊤ γ 0 1) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ (minkowskiSlab F : Set (ℝ × F))) ∧
        γ 1 ∉ (minkowskiSlab F : Set (ℝ × F)) ∧ γ 1 ∈ frontier (minkowskiSlab F : Set (ℝ × F)) := by
  refine ⟨opens_isSpacetimeExtension (minkowskiTime F) (minkowskiSlab F) (minkowskiSlab_ne_univ F),
    TimeOrientation.causality_chronalNeighbours _, ?_⟩
  exact (minkowskiTime F).exists_leaving_of_isOpen (minkowskiSlab F).isOpen
    (nonempty_coe_sort.1 (inferInstanceAs (Nonempty (minkowskiSlab F)))) (minkowskiSlab_ne_univ F)

/-- `ℂ` has real dimension 2. -/
private theorem finrank_complex : Module.finrank ℝ ℂ = 2 :=
  (Module.finrank_eq_card_basis Complex.basisOneI).trans (by simp)

/-- The polar map `z ↦ e^z` of the plane, valued in `ℝ × ℝ`. -/
def expPlane (z : ℂ) : ℝ × ℝ := Complex.equivRealProdCLM (Complex.exp z)

theorem expPlane_isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) 1 expPlane := by
  intro z
  have h1 : HasFDerivAt expPlane ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
      (((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp z)).restrictScalars ℝ))) z :=
    Complex.equivRealProdCLM.hasFDerivAt.comp z
      ((Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ)
  have hinj : Function.Injective ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
      (((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp z)).restrictScalars ℝ))) := by
    intro v w hvw
    have h2 := Complex.equivRealProdCLM.injective hvw
    have h3 : v * Complex.exp z = w * Complex.exp z := by simpa using h2
    exact mul_right_cancel₀ (Complex.exp_ne_zero z) h3
  have hc : ContDiff ℝ 1 expPlane :=
    Complex.equivRealProdCLM.contDiff.comp (Complex.contDiff_exp (𝕜 := ℝ))
  refine isLocalDiffeomorphAt_of_mfderiv hc.contMDiff.contMDiffAt
    (LinearEquiv.ofInjectiveOfFinrankEq _ hinj
      (by simp [finrank_complex])).toContinuousLinearEquiv ?_
  rw [mfderiv_eq_fderiv, h1.fderiv]
  ext v <;> rfl

/-- **Injectivity cannot be derived**: an isometric map between connected manifolds of dimension 2,
preserving the time orientation, a local diffeomorphism, and not injective. The witness is `e^z`
(`expPlane`, `expPlane_isLocalDiffeomorph`), with the pulled back Minkowski metric
(`Metric.pullback`) on `ℂ`. -/
theorem exists_isIsometricMap_not_injective :
    ∃ (g : Metric ℂ ℂ) (τ : TimeOrientation g) (f : ℂ → ℝ × ℝ),
      g.IsIsometricMap (minkowski ℝ) f ∧ τ.PreservesTimeOrientation (minkowskiTime ℝ) f ∧
        Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) ∧
        IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) 1 f ∧ ¬ Function.Injective f := by
  refine ⟨_, (minkowskiTime ℝ).pullback expPlane expPlane_isLocalDiffeomorph, expPlane,
    (minkowski ℝ).pullback_isIsometricMap _, TimeOrientation.pullback_preservesTimeOrientation _ _,
    by simp [finrank_complex], expPlane_isLocalDiffeomorph, fun h ↦ ?_⟩
  have h1 : expPlane (2 * Real.pi * Complex.I) = expPlane 0 := by
    simp [expPlane, Complex.exp_two_pi_mul_I]
  have h2 := h h1
  simp [Real.pi_ne_zero] at h2

/-- The time axis `(t, *) ↦ (t, 0)` of the Minkowski plane, from Minkowski space of dimension 1. -/
def timeAxis : ℝ × PUnit.{1} →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ PUnit).prod 0

/-- **The equality of the dimensions cannot be dropped**: the time axis of the Minkowski plane is
isometric, preserves the time orientation, is injective, and is not an open embedding. -/
theorem timeAxis_isIsometricMap_not_isOpenEmbedding :
    (minkowski PUnit.{1}).IsIsometricMap (minkowski ℝ) timeAxis ∧
      (minkowskiTime PUnit.{1}).PreservesTimeOrientation (minkowskiTime ℝ) timeAxis ∧
      Function.Injective timeAxis ∧ ¬ IsOpenEmbedding timeAxis := by
  have hd : ∀ x v : ℝ × PUnit.{1}, (mfderiv 𝓘(ℝ, ℝ × PUnit.{1}) 𝓘(ℝ, ℝ × ℝ) timeAxis x v : ℝ × ℝ) =
      (v.1, 0) := fun x v ↦ by
    rw [mfderiv_eq_fderiv, timeAxis.fderiv]; rfl
  refine ⟨⟨timeAxis.contDiff.contMDiff, fun x v w ↦ ?_⟩, fun x ↦ ?_, fun v w hvw ↦ ?_, fun h ↦ ?_⟩
  · change minkowskiForm ℝ (mfderiv 𝓘(ℝ, ℝ × PUnit.{1}) 𝓘(ℝ, ℝ × ℝ) timeAxis x v : ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ × PUnit.{1}) 𝓘(ℝ, ℝ × ℝ) timeAxis x w : ℝ × ℝ) = minkowskiForm PUnit v w
    rw [hd, hd, minkowskiForm_apply, minkowskiForm_apply]
    simp
  · change minkowskiForm ℝ (1, 0) (mfderiv 𝓘(ℝ, ℝ × PUnit.{1}) 𝓘(ℝ, ℝ × ℝ) timeAxis x
      ((1, 0) : ℝ × PUnit.{1}) : ℝ × ℝ) < 0
    rw [hd]
    simp
  · have h1 : (timeAxis v).1 = (timeAxis w).1 := by rw [hvw]
    exact Prod.ext h1 (Subsingleton.elim _ _)
  · have h1 : range timeAxis ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      h.isOpen_range.mem_nhds ⟨0, map_zero _⟩
    have h2 : Tendsto (fun s : ℝ ↦ ((0 : ℝ), s)) (𝓝[≠] 0) (𝓝 (0, 0)) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ ((0 : ℝ), s)).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨z, hz⟩, hs⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
    exact hs (congrArg Prod.snd hz).symm

end Instances

end Lorentz
