import Lorentz.RegularFlowCharts.Assembly
import Lorentz.CauchyNotions
import Lorentz.QuasilinearSlice

/-!
# An instance of Step 3 in Minkowski space

Programme target T-lor-regular-flow-charts (`programme/roadmap.toml`; layer 3, model C0). **No label is marked**: the lemmas have no ledger row. Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, the proof of Theorem 4.11, Step 3, `:1922–1991`. Line numbers refer to this file.

* `IsEmbeddedHypersurface.codRestrict`, `comp_val`: embedded hypersurfaces and open sets.
* **`HalfSpaceInstance.spacelikeDiam_cone_lt_top`**: all the hypotheses of `spacelikeDiam_lt_top_of_boundaryChart` hold for `M = {t < 1}` in Minkowski space of any dimension `d + 1 ≥ 2`, with
  `N = {‖x‖ + |t| < 1}`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| those of `spacelikeDiam_lt_top_of_boundaryChart` | ✓ all proved for the instance |

## SCOPE (disclosed)

* One isometry is enough in the instance, the identity: `N ⊆ I⁺(w)`. The use of several is `exists_regular_translates`, with no instance of its own.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module Relation
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w w'

/-! ### Embedded hypersurfaces and open sets -/

section Open

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig]

/-- An embedded hypersurface of `M` with values in an open set `W` is one of `W`. -/
theorem IsEmbeddedHypersurface.codRestrict {W : Opens M} {κ : Sig → W} (h : IsEmbeddedHypersurface E F fun x ↦ (κ x).1) : IsEmbeddedHypersurface E F κ := by
  have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ κ := fun x ↦ contMDiffAt_opens_val_comp_iff.1 (h.contMDiff x)
  haveI := h.smooth
  haveI : IsManifold 𝓘(ℝ, F) 1 Sig := .of_le (n := ∞) (by simp)
  refine ⟨h.smooth, hs, .of_comp hs.continuous continuous_subtype_val h.isEmbedding, fun x v w hvw ↦ h.mfderiv_injective x ?_, h.finrank_add_one⟩
  have h1 := mfderiv_opens_val_comp ((hs x).mdifferentiableAt (by simp))
  exact (h1 v).trans (Eq.trans hvw (h1 w).symm)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- An open part of an embedded hypersurface. -/
theorem IsEmbeddedHypersurface.comp_val {κ : Sig → M} (h : IsEmbeddedHypersurface E F κ) (P : Opens Sig) : IsEmbeddedHypersurface E F fun x : P ↦ κ x := by
  haveI := h.smooth
  haveI : IsManifold 𝓘(ℝ, F) 1 Sig := .of_le (n := ∞) (by simp)
  refine ⟨inferInstance, h.contMDiff.comp contMDiff_subtype_val, h.isEmbedding.comp IsEmbedding.subtypeVal, fun x v w hvw ↦ ?_, h.finrank_add_one⟩
  have h3 := mfderiv_comp x ((h.contMDiff x.1).mdifferentiableAt (by simp))
    (((contMDiff_subtype_val (I := 𝓘(ℝ, F)) (n := 1) (U := P))).mdifferentiable one_ne_zero x)
  have h4 : ∀ v : F, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (fun x : P ↦ κ x) x v : E) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) κ x.1 v := fun v ↦ by
    let A : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) κ x.1
    exact (congrArg (fun L : F →L[ℝ] E ↦ L v) h3).trans (congrArg A (mfderiv_opens_val P x v))
  exact h.mfderiv_injective x.1 ((h4 v).symm.trans (Eq.trans hvw (h4 w)))

/-- The identity is an isometric map. -/
theorem Metric.isIsometricMap_id (g : Metric E M) : g.IsIsometricMap g id :=
  ⟨contMDiff_id, fun x v w ↦ by rw [mfderiv_id]; rfl⟩

end Open

namespace HalfSpaceInstance

/-! ### The half-space `{t < 1}` of Minkowski space, in Minkowski space -/

variable {d : ℕ}

/-- `ℝ^d`. -/
abbrev Sp (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- `M = {t < 1}`. -/
abbrev Half (d : ℕ) : Opens (ℝ × Sp d) := halfSpace (Sp d) 1

/-- Its time orientation. -/
abbrev halfTime (d : ℕ) : TimeOrientation ((minkowski (Sp d)).restrict (Half d)) := (minkowskiTime (Sp d)).restrict (Half d)

theorem half_lt_iff {x y : Half d} : (halfTime d).causality.lt ⊤ x y ↔ ‖y.1.2 - x.1.2‖ < y.1.1 - x.1.1 := by
  refine ((minkowskiTime (Sp d)).restrict_precausality_lt_iff ⊤ x y).trans ⟨minkowskiTime_norm_lt_of_lt, fun h ↦ ?_⟩
  refine TransGen.single ⟨fun t ↦ x.1 + t • (y.1 - x.1), contMDiffOn_iff_contDiffOn.2 (by fun_prop), fun t ht ↦ ?_, fun t ht ↦ ?_, by simp, by simp⟩
  · have hx : x.1.1 < 1 := x.2
    have hy : y.1.1 < 1 := y.2
    have h1 : x.1 + t • (y.1 - x.1) ∈ Half d := by
      change x.1.1 + t * (y.1.1 - x.1.1) < 1
      nlinarith [ht.1, ht.2, norm_nonneg (y.1.2 - x.1.2)]
    exact ⟨⟨_, h1⟩, trivial, rfl⟩
  have hv := velocity_segment x.1 y.1 ht
  constructor
  · change minkowskiForm (Sp d) (velocity (E := ℝ × Sp d) _ t : ℝ × Sp d) (velocity (E := ℝ × Sp d) _ t : ℝ × Sp d) < 0
    rw [hv]
    simp only [minkowskiForm_apply, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_mul_norm]
    nlinarith [norm_nonneg (y.1.2 - x.1.2)]
  · change minkowskiForm (Sp d) (1, 0) (velocity (E := ℝ × Sp d) _ t : ℝ × Sp d) < 0
    rw [hv]
    simpa using (norm_nonneg _).trans_lt h

theorem half_norm_le {x y : Half d} (h : (halfTime d).causality.le ⊤ x y) : ‖y.1.2 - x.1.2‖ ≤ y.1.1 - x.1.1 :=
  minkowskiTime_norm_le_of_le (((minkowskiTime (Sp d)).restrict_precausality_le_iff ⊤ x y).1 h)

/-- `N = {‖x‖ + |t| < 1}`. -/
def cone (d : ℕ) : Opens (Half d) := ⟨{x | ‖x.1.2‖ + |x.1.1| < 1}, isOpen_lt (by fun_prop) continuous_const⟩

theorem cone_causallyConvexIn : (halfTime d).causality.CausallyConvexIn (cone d : Set (Half d)) ⊤ := by
  refine ⟨subset_univ _, fun p hp q hq z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
  have h1 := half_norm_le h1
  have h2 := half_norm_le h2
  have hp : ‖p.1.2‖ + |p.1.1| < 1 := hp
  have hq : ‖q.1.2‖ + |q.1.1| < 1 := hq
  change ‖z.1.2‖ + |z.1.1| < 1
  rcases le_total 0 z.1.1 with h | h
  · rw [abs_of_nonneg h]
    have h3 := norm_le_norm_add_norm_sub q.1.2 z.1.2
    linarith [le_abs_self q.1.1]
  · rw [abs_of_nonpos h]
    have h3 := norm_le_norm_add_norm_sub' z.1.2 p.1.2
    linarith [neg_abs_le p.1.1]

instance cone_connectedSpace : ConnectedSpace (cone d) := by
  refine isConnected_iff_connectedSpace.1 ?_
  have h0 : (0 : ℝ × Sp d) ∈ Half d := by change (0 : ℝ) < 1; norm_num
  have hc : Convex ℝ {x : ℝ × Sp d | ‖x.2‖ + |x.1| < 1} := by
    have h1 : ConvexOn ℝ univ fun x : ℝ × Sp d ↦ ‖x.2‖ + |x.1| :=
      ((convexOn_norm convex_univ).comp_linearMap (LinearMap.snd ℝ ℝ (Sp d))).add ((convexOn_norm (E := ℝ) convex_univ).comp_linearMap (LinearMap.fst ℝ ℝ (Sp d)))
    simpa using h1.convex_lt 1
  refine ⟨⟨⟨0, h0⟩, by change ‖(0 : Sp d)‖ + |(0 : ℝ)| < 1; simp⟩, ?_⟩
  refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
  convert hc.isPreconnected using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx
    have hx' : ‖x.2‖ + |x.1| < 1 := hx
    have h1 : x ∈ Half d := by change x.1 < 1; linarith [norm_nonneg x.2, le_abs_self x.1]
    exact ⟨⟨x, h1⟩, hx, rfl⟩

/-- `Σ̂ = {t = 0}`. -/
def slice (x : Sp d) : Half d := ⟨(0, x), by change (0 : ℝ) < 1; norm_num⟩

theorem slice_isEmbedded : IsEmbeddedHypersurface (ℝ × Sp d) (Sp d) (slice (d := d)) :=
  IsEmbeddedHypersurface.codRestrict (isEmbeddedHypersurface_graph (f := fun _ : Sp d ↦ (0 : ℝ)) contDiff_const)

theorem range_slice : range (slice (d := d)) = {x | x.1.1 = 0} := by
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; rfl, fun hx ↦ ⟨x.1.2, Subtype.ext (Prod.ext (Eq.symm hx) rfl)⟩⟩

theorem slice_isCauchySurface : (halfTime d).causality.IsCauchySurface (range (slice (d := d))) := by
  rw [range_slice, TimeOrientation.restrict_causality]
  exact (halfSpace_slice_isCauchySurfaceOn (F := Sp d) one_pos).toSubtype

/-- `Σ = {t = 0} ∩ N`, over the unit ball. -/
def coneSlice (x : openUnitBall (Sp d)) : cone d := ⟨slice x.1, by
  have h : ‖x.1‖ < 1 := mem_ball_zero_iff.1 x.2
  change ‖x.1‖ + |(0 : ℝ)| < 1; simpa using h⟩

theorem coneSlice_isEmbedded : IsEmbeddedHypersurface (ℝ × Sp d) (Sp d) (coneSlice (d := d)) :=
  IsEmbeddedHypersurface.codRestrict (slice_isEmbedded.comp_val (openUnitBall (Sp d)))

theorem coneSlice_isCauchySurface : ((halfTime d).restrict (cone d)).causality.IsCauchySurface (range (coneSlice (d := d))) := by
  have h1 : (halfTime d).causality.IsCauchySurfaceOn (cone d) (range (slice (d := d))) := by
    refine Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn_of_related (B := ⊤) slice_isCauchySurface cone_causallyConvexIn ?_
    rintro _ ⟨y, rfl⟩ x hx h
    have hx : ‖x.1.2‖ + |x.1.1| < 1 := hx
    change ‖y‖ + |(0 : ℝ)| < 1
    rw [abs_zero, add_zero]
    rcases h with h | h
    · have h2 := half_norm_le h
      change ‖x.1.2 - y‖ ≤ x.1.1 - 0 at h2
      linarith [norm_le_norm_add_norm_sub x.1.2 y, le_abs_self x.1.1]
    · have h2 := half_norm_le h
      change ‖y - x.1.2‖ ≤ 0 - x.1.1 at h2
      linarith [norm_le_norm_add_norm_sub' y x.1.2, neg_abs_le x.1.1]
  have h3 : range (coneSlice (d := d)) = Subtype.val ⁻¹' range (slice (d := d)) := ?_
  · rw [TimeOrientation.restrict_causality, h3]
    exact h1.toSubtype
  ext x
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y.1, rfl⟩
  · rintro ⟨y, hy⟩
    have h2 : ‖x.1.1.2‖ + |x.1.1.1| < 1 := x.2
    rw [← hy] at h2
    exact ⟨⟨y, mem_ball_zero_iff.2 (by change ‖y‖ + |(0 : ℝ)| < 1 at h2; simpa using h2)⟩, Subtype.ext hy⟩

/-! ### The chart -/

/-- `ψ̃`: the coordinates of `ℝ × ℝ^d` on `]-6, 6[ × B_3`. -/
def boxChart (d : ℕ) : OpenPartialHomeomorph (ℝ × Sp d) (CoordSpace d) :=
  (timeSpaceEquiv d).toHomeomorph.toOpenPartialHomeomorph.restrOpen (Ioo (-6 : ℝ) 6 ×ˢ _root_.Metric.ball 0 3) (isOpen_Ioo.prod _root_.Metric.isOpen_ball)

theorem mem_boxChart_source {x : ℝ × Sp d} : x ∈ (boxChart d).source ↔ x.1 ∈ Ioo (-6 : ℝ) 6 ∧ x.2 ∈ _root_.Metric.ball (0 : Sp d) 3 := by
  simp [boxChart]

theorem boxChart_apply (x : ℝ × Sp d) : boxChart d x = flowPoint x.1 x.2 := rfl

theorem boxChart_symm (x : CoordSpace d) : (boxChart d).symm x = (x 0, spacePart d x) := rfl

theorem mem_boxChart_target {x : CoordSpace d} : x ∈ (boxChart d).target ↔ x 0 ∈ Ioo (-6 : ℝ) 6 ∧ spacePart d x ∈ _root_.Metric.ball (0 : Sp d) 3 := by
  have h : x ∈ (boxChart d).target ↔ (boxChart d).symm x ∈ (boxChart d).source := by
    refine ⟨(boxChart d).map_target, fun h ↦ ?_⟩
    have := (boxChart d).map_source h
    rwa [boxChart_symm, boxChart_apply, flowPoint_spacePart] at this
  rw [h, boxChart_symm, mem_boxChart_source]

theorem boxChart_components (x : CoordSpace d) (μ ν : Fin (d + 1)) : (minkowski (Sp d)).components (boxChart d) x μ ν =
    minkowskiForm _ ((timeSpaceEquiv d).symm (stdVec μ)) ((timeSpaceEquiv d).symm (stdVec ν)) := by
  have h : ∀ X : CoordSpace d, (chartVector (E := ℝ × Sp d) (boxChart d) x X : ℝ × Sp d) = (timeSpaceEquiv d).symm X := fun X ↦ by
    have h4 : HasMFDerivAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, ℝ × Sp d) (boxChart d).symm x ((timeSpaceEquiv d).symm : CoordSpace d →L[ℝ] ℝ × Sp d) :=
      (timeSpaceEquiv d).symm.hasFDerivAt.hasMFDerivAt
    exact congrArg (fun L : CoordSpace d →L[ℝ] ℝ × Sp d ↦ L X) h4.mfderiv
  change minkowskiForm _ (chartVector (E := ℝ × Sp d) (boxChart d) x (stdVec μ) : ℝ × Sp d) (chartVector (E := ℝ × Sp d) (boxChart d) x (stdVec ν) : ℝ × Sp d) = _
  rw [h, h]

theorem boxChart_isBoundaryChart : IsBoundaryChart (minkowski (Sp d)) (Subtype.val : Half d → ℝ × Sp d) (boxChart d) 6 (-5) (_root_.Metric.ball 0 3) where
  contMDiffOn := (timeSpaceEquiv d).contDiff.contMDiff.contMDiffOn
  contMDiffOn_symm := (timeSpaceEquiv d).symm.contDiff.contMDiff.contMDiffOn
  mem_target _ := mem_boxChart_target
  isOpen := _root_.Metric.isOpen_ball
  bounds := by
    refine ⟨∑ μ : Fin (d + 1), ∑ ν : Fin (d + 1), |minkowskiForm (Sp d) ((timeSpaceEquiv d).symm (stdVec μ)) ((timeSpaceEquiv d).symm (stdVec ν))|, -1, by norm_num,
      fun x _ ↦ ⟨fun μ ν ↦ ?_, ?_⟩⟩
    · rw [boxChart_components]
      exact (Finset.single_le_sum (f := fun ν ↦ |minkowskiForm (Sp d) ((timeSpaceEquiv d).symm (stdVec μ)) ((timeSpaceEquiv d).symm (stdVec ν))|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ν)).trans
        (Finset.single_le_sum (f := fun μ ↦ ∑ ν : Fin (d + 1), |minkowskiForm (Sp d) ((timeSpaceEquiv d).symm (stdVec μ)) ((timeSpaceEquiv d).symm (stdVec ν))|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ μ))
    · rw [boxChart_components, timeSpaceEquiv_symm_apply, spacePart_stdVec_zero]
      simp
  mem_slab := by constructor <;> norm_num
  slab x _ hx := by
    rw [Subtype.range_coe, boxChart_symm]
    change x 0 < 1; linarith

/-- The point `w = (-1, 0)`. -/
def base (d : ℕ) : Half d := ⟨(-1, 0), by change (-1 : ℝ) < 1; norm_num⟩

/-- **An instance of `spacelikeDiam_lt_top_of_boundaryChart`**, in every dimension `d + 1 ≥ 2`: `M = {t < 1}` in Minkowski space `M̃`, `ι` the inclusion, `ψ̃` the coordinates on `]-6, 6[ × B_3`,
`w = (-1, 0)`, `N = {‖x‖ + |t| < 1}`, `Σ̂ = {t = 0}`, one isometry, the identity. All the hypotheses hold. -/
theorem spacelikeDiam_cone_lt_top (hd1 : 1 ≤ d) : ((halfTime d).restrict (cone d)).spacelikeDiam < ⊤ := by
  haveI : Nontrivial (Sp d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hfr : finrank ℝ (ℝ × Sp d) = d + 1 := by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm]
  have h2 := two_le_finrank_prod (Sp d)
  haveI : LocallyCompactSpace (Half d) := (Half d).isOpen.locallyCompactSpace
  have hcw : ∀ p : cone d, (halfTime d).causality.lt ⊤ (base d) p.1 := fun p ↦ half_lt_iff.2 (by
    have hp : ‖p.1.1.2‖ + |p.1.1.1| < 1 := p.2
    change ‖p.1.1.2 - 0‖ < p.1.1.1 - -1
    rw [sub_zero]; linarith [neg_abs_le p.1.1.1])
  refine (spacelikeDiam_lt_top_of_boundaryChart (τ := halfTime d) (P₀ := _root_.Metric.closedBall 0 2) (w := base d) (N := cone d) (σ := slice) (σN := coneSlice)
    (K := Unit) (A := fun _ ↦ id) hfr hfr hd1 (fun x h ↦ ?_) contMDiff_subtype_val ((minkowski (Sp d)).restrict_isIsometricMap (Half d)) Subtype.val_injective
    boxChart_isBoundaryChart (convex_ball _ _).isPreconnected (isCompact_closedBall _ _) (_root_.Metric.closedBall_subset_ball (by norm_num)) ?_ ?_ ?_
    cone_causallyConvexIn ?_ (TimeOrientation.isCauchyHypersurface_of_isCauchySurface h2 slice_isEmbedded slice_isCauchySurface) ?_ ?_
    (TimeOrientation.isCauchyHypersurface_of_isCauchySurface h2 coneSlice_isEmbedded coneSlice_isCauchySurface) (fun x ↦ ⟨x.1, rfl⟩) (fun _ ↦ contMDiff_id) (fun _ ↦ Metric.isIsometricMap_id _)
    (fun _ ↦ bijective_id) (fun p ↦ ⟨(), hcw p⟩)).2
  · have := half_lt_iff.1 h; simp at this
  · -- property 3
    intro x hx hx5
    obtain ⟨-, h3⟩ := mem_boxChart_target.1 hx
    have h3 : ‖spacePart d x‖ < 3 := mem_ball_zero_iff.1 h3
    refine ⟨⟨(x 0, spacePart d x), by change x 0 < 1; linarith⟩, half_lt_iff.2 ?_, rfl⟩
    change ‖0 - spacePart d x‖ < -1 - x 0
    rw [zero_sub, norm_neg]; linarith
  · -- property 4
    refine fun y _ ↦ ⟨2, by constructor <;> norm_num, ?_⟩
    rw [Subtype.range_coe, boxChart_symm]
    change ¬ (flowPoint 2 y : CoordSpace d) 0 < 1
    simp
  · -- property 2, and the lines below a point of the future of `w`
    intro p hp
    have h1 := half_lt_iff.1 hp
    change ‖p.1.2 - 0‖ < p.1.1 - -1 at h1
    have h2 : p.1.1 < 1 := p.2
    rw [sub_zero] at h1
    have h3 := norm_nonneg p.1.2
    refine ⟨mem_boxChart_source.2 ⟨⟨by linarith, by linarith⟩, mem_ball_zero_iff.2 (by linarith)⟩, ?_, fun s hs ↦ ?_⟩
    · rw [boxChart_apply, spacePart_flowPoint]
      exact mem_closedBall_zero_iff.2 (by linarith)
    · rw [boxChart_apply, flowPoint_zero] at hs
      rw [Subtype.range_coe, boxChart_symm]
      exact (hs.2.trans_lt h2 : s < 1)
  · -- `N` is not in the past of `w`
    intro p hp h
    have hp : ‖p.1.2‖ + |p.1.1| < 1 := hp
    have h1 := half_lt_iff.1 h
    change ‖0 - p.1.2‖ < -1 - p.1.1 at h1
    linarith [norm_nonneg (0 - p.1.2), neg_abs_le p.1.1, norm_nonneg p.1.2]
  · exact ⟨0, half_lt_iff.2 (by change ‖(0 : Sp d) - 0‖ < 0 - -1; simp)⟩
  · refine fun z ↦ ⟨_root_.Metric.ball 0 1, convex_ball _ _, fun x _ ↦ ?_⟩
    change ‖x‖ + |(0 : ℝ)| < 1 ↔ x ∈ _
    rw [abs_zero, add_zero, mem_ball_zero_iff]

end HalfSpaceInstance

end Lorentz
