import Lorentz.PrecompactDiameter.Param
import Lorentz.PrecompactDiameter.Bound

/-!
# The hypotheses of Theorem 5.7, in the form that the proof uses

Programme target T-loc-c0-spacelike-diameter (`programme/roadmap.toml`; layer 3, model C0). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, Theorem 5.7, `:1241–1245`, and its proof, `:1249–1421`. Line numbers refer to this file.
**No label is marked.**

* `IsSmoothBallEmbedding`: `ψ` is a smooth embedding of `B_2(0)`: smooth, an embedding of topological spaces, an immersion.
* `IsPrecompactSlice`: what the proof uses, the same for both senses of time (`IsPrecompactSlice.reverse`).
* **`IsPrecompactSlice.of_isCauchyHypersurface`**: it follows from the hypotheses of the print. The tangent vectors of `ψ` over the **closed** ball are not timelike, by continuity (`:1331`, with the footnote `:1179`).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `ψ : B_2(0) → M` | ✓ a function on `ℝ^d` of which only the values on the ball are used |
| `ψ|_{B_1(0)}` a Cauchy hypersurface of `(N, g)` | ✓ Definition 2.12, for `κ : B_1(0) → N` |

## SCOPE (disclosed)

* `IsPrecompactSlice` does not say that `N` is globally hyperbolic for ETT.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {d : ℕ}
  {g : Metric E M} {τ : TimeOrientation g} {N : Opens M} {ψ : EuclideanSpace ℝ (Fin d) → M}

/-- For a map `f` of class C¹ on an open set of a vector space, `y ↦ g(df_y(v), df_y(v))` is continuous. -/
theorem Metric.continuousOn_val_mfderiv (g : Metric E M) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → M} {s : Set V} (hs : IsOpen s) (hf : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) 1 f s) (v : V) :
    ContinuousOn (fun y ↦ g.val (f y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f y v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f y v)) s := by
  have h1 := hf.continuousOn_tangentMapWithin le_rfl hs.uniqueMDiffOn
  have h0 : Continuous fun y : V ↦ (⟨y, v⟩ : TangentBundle 𝓘(ℝ, V) V) := by
    have := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp (Continuous.prodMk continuous_id continuous_const : Continuous fun y : V ↦ (y, v))
    exact this
  have h2 := g.continuous_val_self.comp_continuousOn (h1.comp h0.continuousOn fun z hz ↦ hz)
  refine h2.congr fun z hz ↦ ?_
  change _ = g.val (f z) (mfderivWithin 𝓘(ℝ, V) 𝓘(ℝ, E) f s z v) (mfderivWithin 𝓘(ℝ, V) 𝓘(ℝ, E) f s z v)
  rw [mfderivWithin_of_isOpen hs hz]

/-- **`ψ` is a smooth embedding of the ball `B_2(0)` of `ℝ^d` in `M`** (`:1242`); outside the ball `ψ` is any function. -/
structure IsSmoothBallEmbedding (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] (ψ : EuclideanSpace ℝ (Fin d) → M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ ψ (_root_.Metric.ball 0 2)
  isEmbedding : IsEmbedding ((_root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2).restrict ψ)
  mfderiv_injective : ∀ y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y)

namespace IsSmoothBallEmbedding

variable (h : IsSmoothBallEmbedding E ψ)
include h

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem contMDiffAt {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ ψ y := h.contMDiffOn.contMDiffAt (_root_.Metric.isOpen_ball.mem_nhds hy)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem injOn : InjOn ψ (_root_.Metric.ball 0 2) := injOn_iff_injective.2 h.isEmbedding.injective

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- If `ψ(y')` is near `ψ(y)` then `y'` is near `y`. -/
theorem exists_nhds {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) {W : Set (EuclideanSpace ℝ (Fin d))} (hW : W ∈ 𝓝 y) :
    ∃ V ∈ 𝓝 (ψ y), ∀ y' ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, ψ y' ∈ V → y' ∈ W := by
  have h1 : (Subtype.val ⁻¹' W : Set (_root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) ∈ 𝓝 (⟨y, hy⟩ : _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hW
  rw [h.isEmbedding.isInducing.nhds_eq_comap, mem_comap] at h1
  obtain ⟨V, hV, h2⟩ := h1
  exact ⟨V, hV, fun y' hy' hV' ↦ h2 (show (⟨y', hy'⟩ : _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) ∈ _ from hV')⟩

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The closure of `Σ = ψ(B_1(0))` is `ψ` of the closed ball. -/
theorem closure_image [T2Space M] : closure (ψ '' _root_.Metric.ball 0 1) = ψ '' _root_.Metric.closedBall 0 1 := by
  have hsub : _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ _root_.Metric.ball 0 2 := _root_.Metric.closedBall_subset_ball (by norm_num)
  have hc : ContinuousOn ψ (_root_.Metric.closedBall 0 1) := h.contMDiffOn.continuousOn.mono hsub
  refine subset_antisymm (closure_minimal (image_mono _root_.Metric.ball_subset_closedBall) ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed) ?_
  rw [← closure_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero] at hc ⊢
  exact hc.image_closure

/-- `ψ` over `B_1(0)`, with values in the open set `N`, is a smooth embedded hypersurface of `N`. -/
theorem isEmbeddedHypersurface (hd : finrank ℝ E = d + 1) {κ : openUnitBall (EuclideanSpace ℝ (Fin d)) → N} (hκ : ∀ y, (κ y).1 = ψ y) :
    IsEmbeddedHypersurface E (EuclideanSpace ℝ (Fin d)) κ := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hsub : _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ _root_.Metric.ball 0 2 := _root_.Metric.ball_subset_ball (by norm_num)
  have he : (fun y ↦ (κ y).1) = ψ ∘ Subtype.val := funext hκ
  refine IsEmbeddedHypersurface.codRestrict ⟨inferInstance, ?_, ?_, fun y ↦ ?_, by rw [finrank_euclideanSpace_fin, hd]⟩
  · rw [he]; exact h.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun y ↦ hsub y.2
  · rw [he]
    exact h.isEmbedding.comp (IsEmbedding.inclusion hsub)
  · have h1 := ((h.contMDiffAt (hsub y.2)).mdifferentiableAt hn).hasMFDerivAt.comp y ((contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (n := 1)).mdifferentiable one_ne_zero y).hasMFDerivAt
    let B : EuclideanSpace ℝ (Fin d) →L[ℝ] E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y.1
    have h2 : ∀ v : EuclideanSpace ℝ (Fin d), (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) (fun y ↦ (κ y).1) y v : E) = B v := fun v ↦ by
      rw [he, h1.mfderiv]
      exact congrArg B (mfderiv_opens_val (openUnitBall (EuclideanSpace ℝ (Fin d))) y v)
    exact fun v w hvw ↦ h.mfderiv_injective _ (hsub y.2) ((h2 v).symm.trans (Eq.trans hvw (h2 w)))

end IsSmoothBallEmbedding

/-- **The situation of Theorem 5.7, in the form that the proof uses**, for either sense of time: `N` has a compact closure, `ψ` embeds `B_2(0)`, `Σ = ψ(B_1(0))` is met exactly once by every inextendible timelike
curve of `N`, no point of `Σ` is in the future of another in `N`, and the tangent vectors of `ψ` over the closed ball are not timelike. -/
structure IsPrecompactSlice (τ : TimeOrientation g) (N : Opens M) (ψ : EuclideanSpace ℝ (Fin d) → M) : Prop where
  isCompact : IsCompact (closure (N : Set M))
  embedding : IsSmoothBallEmbedding E ψ
  subset : ψ '' _root_.Metric.ball 0 1 ⊆ N
  cauchy : τ.IsTimelikeCauchyOn ∞ N (ψ '' _root_.Metric.ball 0 1)
  achronal : ∀ x ∈ ψ '' _root_.Metric.ball 0 1, ∀ y ∈ ψ '' _root_.Metric.ball 0 1, ¬ τ.causality.lt N x y
  nonneg : ∀ y ∈ _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ∀ v : EuclideanSpace ℝ (Fin d),
    0 ≤ g.val (ψ y) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y v) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y v)

namespace IsPrecompactSlice

theorem reverse (h : IsPrecompactSlice τ N ψ) : IsPrecompactSlice τ.reverse N ψ :=
  ⟨h.isCompact, h.embedding, h.subset, h.cauchy.reverse (by simp), fun x hx y hy hxy ↦ h.achronal y hy x hx (TimeOrientation.reverse_lt_iff.1 hxy), h.nonneg⟩

/-- A timelike vector is not tangent to `ψ`. -/
theorem ne_of_isTimelike (h : IsPrecompactSlice τ N ψ) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    {w : TangentSpace 𝓘(ℝ, E) (ψ y)} (hw : g.IsTimelike w) (v : EuclideanSpace ℝ (Fin d)) : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y v ≠ w := fun he ↦ by
  have h1 := h.nonneg y hy v
  rw [he] at h1
  exact absurd h1 (not_le.2 hw)

/-- **From the hypotheses of the print**: a Cauchy hypersurface of `(N, g)` in the sense of Definition 2.12, given by `ψ` over `B_1(0)`. -/
theorem of_isCauchyHypersurface [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace N] (hE : 2 ≤ finrank ℝ E) (hN : IsCompact (closure (N : Set M)))
    (hψ : IsSmoothBallEmbedding E ψ) {κ : openUnitBall (EuclideanSpace ℝ (Fin d)) → N} (hκ : ∀ y, (κ y).1 = ψ y) (hC : (τ.restrict N).IsCauchyHypersurface (EuclideanSpace ℝ (Fin d)) κ) :
    IsPrecompactSlice τ N ψ := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hS := hC.isEmbeddedHypersurface.preperfect hE
  have hr : Subtype.val '' range κ = ψ '' _root_.Metric.ball 0 1 := by
    rw [← range_comp]
    ext p
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, (hκ y).symm⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, hκ ⟨y, hy⟩⟩
  haveI : Nonempty N := ⟨κ ⟨0, _root_.Metric.mem_ball_self one_pos⟩⟩
  refine ⟨hN, hψ, ?_, ?_, ?_, ?_⟩
  · rw [← hr]; rintro _ ⟨q, -, rfl⟩; exact q.2
  · rw [← hr]
    exact ((TimeOrientation.isMetOnce_iff_isTimelikeCauchyOn (n := ⊤) (by simp) hS).1 hC.isMetOnce).image rfl hn (TimeOrientation.IsMorOn.val τ ∞ hn N ⊤) Subtype.val_injective.injOn
      (V := N) (by ext p; simp) (subset_univ _)
  · rw [← hr]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    refine hC.isMetOnce.not_lt hS hx hy ((τ.restrict_precausality_lt_iff ⊤ x y).2 ?_)
    have hle : N ≤ Causal.imageOpens (⊤ : Opens N) := fun p hp ↦ ⟨⟨p, hp⟩, trivial, rfl⟩
    exact τ.causality.lt_mono hle hxy
  · -- over the open ball, then by continuity
    haveI := hC.isEmbeddedHypersurface.smooth
    have hin : ∀ y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ∀ v : EuclideanSpace ℝ (Fin d),
        0 ≤ g.val (ψ y) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y v) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y v) := fun y hy v ↦ by
      let y' : openUnitBall (EuclideanSpace ℝ (Fin d)) := ⟨y, hy⟩
      have a1 := hC.val_mfderiv_nonneg hE y' v
      have a2 := mfderiv_opens_val_comp ((hC.isEmbeddedHypersurface.contMDiff y').mdifferentiableAt hn) v
      let B : EuclideanSpace ℝ (Fin d) →L[ℝ] E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y
      let C : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (Subtype.val : openUnitBall (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) y'
      have a3 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) (fun z ↦ (κ z).1) y' (B ∘L C) := by
        rw [show (fun z ↦ (κ z).1) = ψ ∘ Subtype.val from funext hκ]
        exact HasMFDerivAt.comp y' ((hψ.contMDiffAt (_root_.Metric.ball_subset_ball (by norm_num) hy)).mdifferentiableAt hn).hasMFDerivAt
          (((contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (n := 1))).mdifferentiable one_ne_zero y').hasMFDerivAt
      have a4 := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] E ↦ L v) a3.mfderiv
      have a5 := mfderiv_opens_val (openUnitBall (EuclideanSpace ℝ (Fin d))) y' v
      have a6 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) κ y' v : E) = B v := a2.symm.trans (a4.trans (congrArg B a5))
      have key : ∀ (p : M) (a b : E), p = ψ y → a = b → 0 ≤ (g.val p : E →L[ℝ] E →L[ℝ] ℝ) a a → 0 ≤ (g.val (ψ y) : E →L[ℝ] E →L[ℝ] ℝ) b b := by
        rintro _ a _ rfl rfl h; exact h
      exact key _ _ _ (hκ y') a6 a1
    intro y hy v
    have hc := g.continuousOn_val_mfderiv _root_.Metric.isOpen_ball (hψ.contMDiffOn.of_le (n := ∞) (m := 1) (by simp)) v
    have hy2 := _root_.Metric.closedBall_subset_ball (show (1 : ℝ) < 2 by norm_num) hy
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero] at hy
    have hcy := hc.continuousAt (_root_.Metric.isOpen_ball.mem_nhds hy2)
    haveI := mem_closure_iff_nhdsWithin_neBot.1 hy
    exact ge_of_tendsto (hcy.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[_root_.Metric.ball 0 1] y) _)
      (by filter_upwards [self_mem_nhdsWithin] with z hz using hin z hz v)

end IsPrecompactSlice

end Lorentz
