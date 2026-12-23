import Lorentz.RegularFlowCharts.Restrict

/-!
# Finitely many regular flow charts for a causally convex open set

Programme target T-lor-regular-flow-charts (`programme/roadmap.toml`; layer 3, model C0). **No label is marked**: the lemmas have no ledger row. Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, the proof of Theorem 4.11, Step 3, `:1922–1991`. Line numbers refer to this file.

* **`exists_pathDiam_image_lt_top`**: small pieces of the hypersurface have a finite coordinate diameter (`:1941–1974`), without a manifold with boundary: in a chart a piece is the trace of a ball on a
  convex set, and the map is Lipschitz there.
* `injOn_spacePart`, `isOpen_image_spacePart`: on a Cauchy hypersurface the space part of the chart is injective and open; this replaces the parametrisation `ω` of `:1937`.
* **`Metric.IsVerticalChart.exists_regular_cover`**: finitely many restrictions of the chart are regular flow charts of `N`, and cover its points over a compact part of the base.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `Σ = ]t₀ - λ, t₀ + λ[ × {r₁} × S^{d-1}`, its closure a compact manifold with boundary (`:1941`) | ⚠ replaced by `hconv`: in each preferred chart of `Σ̂` the part in `N` is the trace of a convex set. No compactness of the closure |
| `Σ` a Cauchy hypersurface of `N`, `{r = r₁}` one of `M_int` | ✓ carried, Definition 2.12 |
| `Σ ⊆ {r = r₁}` | ✓ carried (`hsub`) |
| the closed ball of radius `ρ` | any compact set of the base |

## SCOPE (disclosed)

* The Cauchy hypersurfaces are those of Definition 2.12 (OQ-114). An embedded hypersurface that is a Cauchy surface for ETT is one: `TimeOrientation.isCauchyHypersurface_of_isCauchySurface`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w w' z'

/-! ### Finite diameters for the curves of a set, locally -/

section Diameter

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Small pieces have a finite diameter for their curves** (the part of `:1941–1974` on the diameters, without a manifold with boundary). `q` is a smooth map on an open set
`O ∋ z`, and in the preferred chart at `z` the open set `Ω` is the trace of a convex set. Then `z` has an open neighbourhood `W ⊆ O` such that `q(W ∩ Ω)` has a finite diameter for the curves
in it. `z` may be a boundary point of `Ω`. -/
theorem exists_pathDiam_image_lt_top [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ Sig] {q : Sig → G} {O Ω : Set Sig} (hO : IsOpen O) (hq : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ q O)
    (hΩ : IsOpen Ω) {z : Sig} (hz : z ∈ O) {C : Set F} (hC : Convex ℝ C) (hCΩ : ∀ x ∈ (chartAt F z).source, x ∈ Ω ↔ chartAt F z x ∈ C) :
    ∃ W : Set Sig, IsOpen W ∧ z ∈ W ∧ W ⊆ O ∧ pathDiam (normSpeed G) (q '' (W ∩ Ω)) < ⊤ := by
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  set κ := chartAt F z with hκ
  have hzκ : z ∈ κ.source := mem_chart_source F z
  let f : F → G := fun x ↦ q (κ.symm x)
  let P : Set F := κ.target ∩ κ.symm ⁻¹' O
  have hP : IsOpen P := κ.isOpen_inter_preimage_symm hO
  have hzP : κ z ∈ P := ⟨κ.map_source hzκ, by change κ.symm (κ z) ∈ O; rwa [κ.left_inv hzκ]⟩
  have hκs : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ κ.symm κ.target := contMDiffOn_chart_symm
  have hf : ContDiffOn ℝ ∞ f P := contMDiffOn_iff_contDiffOn.1 (hq.comp (hκs.mono inter_subset_left) fun x hx ↦ hx.2)
  obtain ⟨ε, hε, hεP⟩ := _root_.Metric.nhds_basis_closedBall.mem_iff.1 (hP.mem_nhds hzP)
  -- the derivative is bounded on the closed ball
  have hfd : ContinuousOn (fun x ↦ ‖fderiv ℝ f x‖) (_root_.Metric.closedBall (κ z) ε) :=
    ((hf.continuousOn_fderiv_of_isOpen hP (by simp)).mono hεP).norm
  obtain ⟨K, hK⟩ := (isCompact_closedBall (κ z) ε).bddAbove_image hfd
  let S : Set F := _root_.Metric.ball (κ z) ε ∩ C
  have hballP : _root_.Metric.ball (κ z) ε ⊆ P := _root_.Metric.ball_subset_closedBall.trans hεP
  have hSC : S = _root_.Metric.ball (κ z) ε ∩ (κ.target ∩ κ.symm ⁻¹' Ω) := by
    ext x
    refine and_congr_right fun hx ↦ ?_
    have hxt := (hballP hx).1
    rw [mem_inter_iff, and_iff_right hxt, mem_preimage, hCΩ _ (κ.map_target hxt), κ.right_inv hxt]
  have hS : IsOpen S := by rw [hSC]; exact _root_.Metric.isOpen_ball.inter (κ.isOpen_inter_preimage_symm hΩ)
  have hSconv : Convex ℝ S := (convex_ball _ _).inter hC
  refine ⟨κ.source ∩ κ ⁻¹' _root_.Metric.ball (κ z) ε, κ.isOpen_inter_preimage _root_.Metric.isOpen_ball, ⟨hzκ, _root_.Metric.mem_ball_self hε⟩, fun x hx ↦ ?_, ?_⟩
  · have := (hballP hx.2).2
    rwa [mem_preimage, κ.left_inv hx.1] at this
  have himg : q '' (κ.source ∩ κ ⁻¹' _root_.Metric.ball (κ z) ε ∩ Ω) = f '' S := by
    ext y
    constructor
    · rintro ⟨x, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨κ x, ⟨h2, (hCΩ x h1).1 h3⟩, by simp only [f, κ.left_inv h1]⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      have hxt := (hballP h1).1
      have h3 : κ (κ.symm x) = x := κ.right_inv hxt
      exact ⟨κ.symm x, ⟨⟨κ.map_target hxt, by rw [mem_preimage, h3]; exact h1⟩, (hCΩ _ (κ.map_target hxt)).2 (by rwa [h3])⟩, rfl⟩
  rw [himg]
  have hle := pathDiam_image_le (K := Real.toNNReal K + 1) (f := f) (ℓ := normSpeed F) (ℓ' := normSpeed G) (by positivity) hS
    (contMDiffOn_iff_contDiffOn.2 (hf.mono (inter_subset_left.trans hballP))) fun x hx v ↦ by
      have h1 : ‖fderiv ℝ f x‖ ≤ K := hK (mem_image_of_mem _ (_root_.Metric.ball_subset_closedBall hx.1))
      have h2 : ‖fderiv ℝ f x v‖ ≤ (Real.toNNReal K + 1 : NNReal) * ‖v‖ := by
        refine ((fderiv ℝ f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
        rw [NNReal.coe_add, NNReal.coe_one]
        linarith [Real.le_coe_toNNReal K]
      exact (congrArg (fun L : F →L[ℝ] G ↦ ‖L v‖) (mfderiv_eq_fderiv (f := f) (x := x))).trans_le h2
  refine hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
  rw [pathDiam_eq_ediam_of_convex hSconv]
  exact lt_top_iff_ne_top.2 (_root_.Metric.isBounded_ball.subset inter_subset_left).ediam_ne_top

end Diameter

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {τ : TimeOrientation g} [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig] {ι : Sig → M}
  {d : ℕ} {ψ : OpenPartialHomeomorph M (CoordSpace d)}

/-! ### A Cauchy hypersurface in a chart with timelike lines -/

namespace Metric.IsVerticalChart

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- The space part of the chart, on `Σ`. -/
theorem contMDiffOn_spacePart (hψ : g.IsVerticalChart ψ) (h : τ.IsCauchyHypersurface F ι) :
    ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (fun z ↦ spacePart d (ψ (ι z))) (ι ⁻¹' ψ.source) :=
  (contMDiff_iff_contDiff.2 (spacePart d).contDiff).comp_contMDiffOn (hψ.contMDiffOn.comp h.isEmbeddedHypersurface.contMDiff.contMDiffOn fun _ hz ↦ hz)

/-- **The space part of the chart is injective on `Σ`**: a line meets `Σ` at most once. -/
theorem injOn_spacePart (hψ : g.IsVerticalChart ψ) (hd : finrank ℝ E = d + 1) (hd1 : 1 ≤ d) (h : τ.IsCauchyHypersurface F ι) :
    InjOn (fun z ↦ spacePart d (ψ (ι z))) (ι ⁻¹' ψ.source) := by
  intro z hz z' hz' he
  have hS := h.isEmbeddedHypersurface.preperfect (E := E) (by omega)
  obtain ⟨a1, a2⟩ := chartLine_apply hz
  obtain ⟨b1, b2⟩ := chartLine_apply hz'
  simp only at he
  rw [← he] at b1 b2
  have hno : ∀ x y : Sig, ¬ τ.causality.lt ⊤ (ι x) (ι y) := fun x y ↦ h.isMetOnce.not_lt hS (mem_range_self x) (mem_range_self y)
  refine h.isEmbeddedHypersurface.isEmbedding.injective ?_
  rcases lt_trichotomy (ψ (ι z) 0) (ψ (ι z') 0) with h1 | h1 | h1
  · rcases hψ.lt_or_lt τ a1 b1 h1 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [a2, b2] at h2 <;> exact absurd h2 (hno _ _)
  · rw [← a2, ← b2, h1]
  · rcases hψ.lt_or_lt τ b1 a1 h1 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [a2, b2] at h2 <;> exact absurd h2 (hno _ _)

/-- **The space part of the chart is an open map on `Σ`.** -/
theorem isOpen_image_spacePart (hψ : g.IsVerticalChart ψ) (hd : finrank ℝ E = d + 1) (hd1 : 1 ≤ d) (h : τ.IsCauchyHypersurface F ι) {W : Set Sig} (hW : IsOpen W)
    (hWs : W ⊆ ι ⁻¹' ψ.source) : IsOpen ((fun z ↦ spacePart d (ψ (ι z))) '' W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨s, h1, h2, h3, -⟩ := h.exists_section (by omega) hd hψ.contMDiffOn hψ.contMDiffOn_symm (hWs hz) (hψ.isTimelike (ψ.map_source (hWs hz)))
  have h4 : ∀ᶠ y in 𝓝 (spacePart d (ψ (ι z))), s y ∈ W := by
    refine h1.continuousAt.eventually (p := fun x ↦ x ∈ W) ?_
    rw [h2]; exact hW.mem_nhds hz
  filter_upwards [h3, h4] with y hy hy'
  exact ⟨s y, hy', hy⟩

end Metric.IsVerticalChart

/-! ### Finitely many regular flow charts -/

variable {FN : Type w} [NormedAddCommGroup FN] [NormedSpace ℝ FN] {SigN : Type z'} [TopologicalSpace SigN] [ChartedSpace FN SigN]

/-- **Finitely many regular flow charts for a causally convex open set `N`** (the general form of `:1936–1985`). The data:

* a chart `ψ` of `M` with timelike lines, none of which has an end point in `N`;
* a Cauchy hypersurface `Σ̂ = ι(Sig)` of `M`, in the paper `{r = r₁}`, and a Cauchy hypersurface `Σ` of `N` contained in it;
* in each preferred chart of `Sig`, the part of `Σ̂` in `N` is the trace of a convex set;
* a compact set `P₀` of the base, in the paper a closed ball, whose lines all meet `Σ̂`.

Then finitely many restrictions of `ψ` are regular flow charts of `(N, g|_N)`, and they cover the points of `N` that lie in the domain of `ψ` over `P₀`. No compactness of the closure of `Σ`
is asked. -/
theorem Metric.IsVerticalChart.exists_regular_cover (hψ : g.IsVerticalChart ψ) (hd : finrank ℝ E = d + 1) (hd1 : 1 ≤ d) {N : Opens M} [Nonempty N]
    (hN : τ.causality.CausallyConvexIn (N : Set M) ⊤) (hend : ∀ y, ∀ p ∈ N, ¬ IsFutureEnd (lineTimes ψ y) (chartLine ψ y) p ∧ ¬ IsPastEnd (lineTimes ψ y) (chartLine ψ y) p)
    (h : τ.IsCauchyHypersurface F ι) (hconv : ∀ z : Sig, ∃ C : Set F, Convex ℝ C ∧ ∀ x ∈ (chartAt F z).source, ι x ∈ N ↔ chartAt F z x ∈ C)
    {ιN : SigN → N} (hNC : (τ.restrict N).IsCauchyHypersurface FN ιN) (hsub : ∀ x, (ιN x).1 ∈ range ι)
    {P₀ : Set (EuclideanSpace ℝ (Fin d))} (hP₀ : IsCompact P₀) (hmeet : ∀ y ∈ P₀, ∃ s ∈ lineTimes ψ y, chartLine ψ y s ∈ range ι) :
    ∃ (J : Type) (_ : Finite J) (χ : J → OpenPartialHomeomorph N (CoordSpace d)), (∀ j, (g.restrict N).IsRegularFlowChart (χ j)) ∧
      ∀ p : N, p.1 ∈ ψ.source → spacePart d (ψ p.1) ∈ P₀ → ∃ j, p ∈ (χ j).source := by
  classical
  haveI := h.isEmbeddedHypersurface.smooth
  have hF := h.isEmbeddedHypersurface.finrank_add_one
  haveI : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  set q : Sig → EuclideanSpace ℝ (Fin d) := fun z ↦ spacePart d (ψ (ι z)) with hq
  have hιc : Continuous ι := h.isEmbeddedHypersurface.contMDiff.continuous
  have hO : IsOpen (ι ⁻¹' ψ.source) := ψ.open_source.preimage hιc
  have hΩ : IsOpen (ι ⁻¹' N) := N.isOpen.preimage hιc
  -- the lines over `P₀` meet `Σ̂` in the domain of `ψ`
  have hz : ∀ y : P₀, ∃ z : Sig, ι z ∈ ψ.source ∧ q z = y := fun y ↦ by
    obtain ⟨s, hs, z, hzs⟩ := hmeet y y.2
    have h1 : ψ.symm (flowPoint s y.1) = ι z := hzs.symm
    refine ⟨z, h1 ▸ ψ.map_target hs, ?_⟩
    simp only [hq]
    rw [← h1, ψ.right_inv hs, spacePart_flowPoint]
  choose z hzs hzy using hz
  -- a small piece of `Σ̂` for each of them
  have hW : ∀ y : P₀, ∃ W : Set Sig, IsOpen W ∧ z y ∈ W ∧ W ⊆ ι ⁻¹' ψ.source ∧ pathDiam (normSpeed (EuclideanSpace ℝ (Fin d))) (q '' (W ∩ ι ⁻¹' N)) < ⊤ := fun y ↦ by
    obtain ⟨C, hC, hCN⟩ := hconv (z y)
    exact exists_pathDiam_image_lt_top hO (hψ.contMDiffOn_spacePart h) hΩ (hzs y) hC hCN
  choose W hWo hzW hWs hWd using hW
  obtain ⟨t, ht⟩ := hP₀.elim_finite_subcover (fun y : P₀ ↦ q '' W y) (fun y ↦ hψ.isOpen_image_spacePart hd hd1 h (hWo y) (hWs y)) fun y hy ↦
    mem_iUnion.2 ⟨⟨y, hy⟩, z ⟨y, hy⟩, hzW _, hzy _⟩
  -- the charts
  have hχ : ∀ y : P₀, ∃ χ : OpenPartialHomeomorph N (CoordSpace d), IsPullChart g (g.restrict N) Subtype.val ψ {x | spacePart d x ∈ q '' (W y ∩ ι ⁻¹' N)} χ ∧
      (g.restrict N).IsFlowLineChart χ (q '' (W y ∩ ι ⁻¹' N)) fun y ↦ {s | s ∈ lineTimes ψ y ∧ chartLine ψ y s ∈ N} := fun y ↦ by
    refine hψ.exists_isFlowLineChart hd hN (hψ.isOpen_image_spacePart hd hd1 h ((hWo y).inter hΩ) (inter_subset_left.trans (hWs y))) ?_ fun y _ ↦ hend y
    rintro _ ⟨x, ⟨hx, hxN⟩, rfl⟩
    obtain ⟨h1, h2⟩ := chartLine_apply (hWs y hx)
    exact ⟨_, h1, by rw [h2]; exact hxN⟩
  choose χ hχ1 hχ2 using hχ
  refine ⟨t, inferInstance, fun y ↦ χ y, fun y ↦ ⟨_, _, hχ2 y, hWd y⟩, fun p hp hpP ↦ ?_⟩
  -- the line of `p` meets `Σ` in `N`
  obtain ⟨x, hxN, hxs, hxq⟩ : ∃ x : Sig, ι x ∈ N ∧ ι x ∈ ψ.source ∧ q x = spacePart d (ψ p.1) := by
    let B : Set (EuclideanSpace ℝ (Fin d)) := {y | ∃ s, s ∈ lineTimes ψ y ∧ chartLine ψ y s ∈ N}
    have hB : IsOpen B := by
      have h1 : IsOpen (ψ.target ∩ ψ.symm ⁻¹' N) := ψ.isOpen_inter_preimage_symm N.isOpen
      have h2 : B = ⋃ s : ℝ, {y : EuclideanSpace ℝ (Fin d) | (flowPoint s y : CoordSpace d) ∈ ψ.target ∩ ψ.symm ⁻¹' N} := by
        ext y; simp only [mem_iUnion]; rfl
      rw [h2]
      refine isOpen_iUnion fun s ↦ h1.preimage ?_
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ by simpa using (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous) i)
    obtain ⟨χ₀, h1, h2⟩ := hψ.exists_isFlowLineChart hd hN hB (fun y hy ↦ hy) fun y _ ↦ hend y
    obtain ⟨a1, a2⟩ := chartLine_apply hp
    have hpB : spacePart d (ψ p.1) ∈ B := ⟨_, a1, by rw [a2]; exact p.2⟩
    haveI : IsManifold 𝓘(ℝ, E) ∞ N := inferInstance
    haveI : ProperSpace E := FiniteDimensional.proper ℝ E
    haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
    haveI : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
    haveI : SecondCountableTopology E := inferInstance
    haveI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
    haveI : SigmaCompactSpace N := inferInstance
    obtain ⟨I', c', hc', -⟩ := TimeOrientation.exists_isInextendibleTimelike_through_of_continuous (τ.restrict N) p
    haveI : Nonempty SigN := by
      have hC := (TimeOrientation.isMetOnce_iff_isTimelikeCauchyOn (n := ⊤) (by simp) (hNC.isEmbeddedHypersurface.preperfect (E := E) (by omega))).1 hNC.isMetOnce
      obtain ⟨_, ⟨-, x, -⟩, -⟩ := hC I' c' hc'
      exact ⟨x⟩
    obtain ⟨-, gr, -, himg, hgr⟩ := h2.exists_graph hd hd1 hNC
    have h3 : gr (spacePart d (ψ p.1)) ∈ ιN ⁻¹' χ₀.source := himg ▸ mem_image_of_mem gr hpB
    have h4 := (h1.mem_source _).1 h3
    have h5 := hgr _ hpB
    rw [h1.apply] at h5
    obtain ⟨x, hx⟩ := hsub (gr (spacePart d (ψ p.1)))
    refine ⟨x, hx ▸ (ιN _).2, hx ▸ h4.1, ?_⟩
    simp only [hq]; rw [hx]; exact h5
  obtain ⟨y, hyt, x', hx', hx'q⟩ := mem_iUnion₂.1 (ht hpP)
  have hxx : x' = x := hψ.injOn_spacePart hd hd1 h (hWs y hx') hxs (hx'q.trans hxq.symm)
  subst hxx
  exact ⟨⟨y, hyt⟩, ((hχ1 y).mem_source p).2 ⟨hp, x', ⟨hx', hxN⟩, hxq⟩⟩

end Lorentz
