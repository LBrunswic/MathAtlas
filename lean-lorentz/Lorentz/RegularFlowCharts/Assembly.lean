import Lorentz.RegularFlowCharts.Cover

/-!
# Step 3 of Theorem 4.11 for any spacetime

Programme target T-lor-regular-flow-charts (`programme/roadmap.toml`; layer 3, model C0). **No label is marked**: the lemmas have no ledger row. Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, the proof of Theorem 4.11, Step 3, `:1922–1991`. Line numbers refer to this file.

* `TimeOrientation.IsMetOnce.exists_mem_of_lt`: a timelike curve without future end point that starts in the past of a Cauchy hypersurface meets it (`:1937`).
* `IsBoundaryChart`: the chart of Step 1. `lowerSet`: the set `D_{ρ+δ}` (`:1931`), open (`isOpen_lowerSet`). **`IsBoundaryChart.exists_isVerticalChart`**: the chart `ψ_{ρ+δ}` of `M`.
* `exists_finset_forall_mem`: finitely many translates of an open set cover a compact space. `exists_regular_translates`: translates of regular flow charts (`:1987–1991`).
* **`spacelikeDiam_lt_top_of_boundaryChart`**: from the data of Steps 1 and 2, `N` has a finite cover by regular flow charts and `diam_s(N) < ∞`.

## Hypothesis checklist, for `spacelikeDiam_lt_top_of_boundaryChart`

| paper hypothesis | here |
|---|---|
| the chart of Step 1 and property 1 | ✓ `IsBoundaryChart`; `]-ε, -19ε/20]` is `]-ε, b]`, the ball of radius `ρ + δ` a connected open set `P` |
| property 2, `ρ` | ✓ in `h25`, with a compact `P₀ ⊆ P` for the ball of radius `ρ` |
| properties 3 and 4 | ✓ `h3`, `h4` |
| « `D_{ρ+δ}` is a connected component » (`:1933`), used at `:1982` | ⚠ replaced, in `h25`: the line below a point of `I⁺(γ(-μ))` stays in `ι(M)`. Properties 1 to 4 as stated do not say it; Step 1 can give it |
| `N`, `Σ`, `{r = r₁}` of Step 2 | ✓ carried: `N` connected, causally convex; the two Cauchy hypersurfaces; `Σ ⊆ {r = r₁}` |
| the lines are inextendible in `N` to the past (`:1974`, « obvious ») | ⚠ `hNw`: no point of `N` is in `I⁻(γ(-μ))`. Not in the print; in `M_int` it follows from the monotony of `r` and a rotation |
| each line meets `{r = r₁}` (`:1937`) | ⚠ `hσw`: a point of `{r = r₁}` is in `I⁺(γ(-μ))`; it follows from (BlockContained), `:1869` |
| `Σ̄` a compact manifold with boundary (`:1941`) | ⚠ replaced by `hconv`, as in `RegularFlowCharts.Cover` |
| `B_κ(ω₀)` and the rotations `R_k` | finitely many isometries of `N`; each point of `N` is sent into `I⁺(γ(-μ))` by one of them, by (BlockContained). They need not keep the time orientation |
| `M_int` chronological | ⚠ `hchron`, used without a word in the print |

## SCOPE (disclosed)

* `D_{ρ+δ}` is only shown open and connected: that it is a connected component is not proved.
* That Step 1 and Step 2 satisfy the hypotheses is not proved here. An instance in Minkowski space: `RegularFlowCharts.Examples`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v' w w' z'

/-! ### A future inextendible timelike curve that starts in the past of a Cauchy hypersurface -/

section Meet

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {τ : TimeOrientation g} [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **A timelike curve without future end point, one of whose points is in the past of a point of `S`, meets `S`**, if `S` is met exactly once by every inextendible timelike curve (`:1937`,
« Hence, each of these curves intersects `{r = r₁}` exactly once »). The metric is only continuous. -/
theorem TimeOrientation.IsMetOnce.exists_mem_of_lt {S : Set M} (hS : Preperfect S) (h : τ.IsMetOnce ∞ S) {I : Set ℝ} {c : ℝ → M} (hc : τ.IsPiecewiseTimelike ∞ I c)
    (hend : ∀ p, ¬ IsFutureEnd I c p) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x : M} (hx : x ∈ S) (hlt : τ.causality.lt ⊤ (c t₀) x) : ∃ t ∈ I, c t ∈ S := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hC := (TimeOrientation.isMetOnce_iff_isTimelikeCauchyOn (n := ⊤) (by simp) hS).1 h
  obtain ⟨I₁, c₁, h₁, h01, hx₁⟩ := TimeOrientation.exists_isInextendibleTimelike_through_of_continuous τ (c t₀)
  -- the past half of a curve through `c(t₀)`, then the future half of `c`
  have hP := h₁.toIsPiecewiseTimelike.mono inter_subset_left (h₁.ordConnected.inter (ordConnected_Iic (a := (0 : ℝ))))
  have hF := hc.mono (I' := I ∩ Ici t₀) inter_subset_left (hc.ordConnected.inter ordConnected_Ici)
  have hG : IsGreatest (I₁ ∩ Iic 0) (0 : ℝ) := ⟨⟨h01, self_mem_Iic⟩, fun s hs ↦ hs.2⟩
  have hL : IsLeast (I ∩ Ici t₀) t₀ := ⟨⟨ht₀, self_mem_Ici⟩, fun s hs ↦ hs.2⟩
  obtain ⟨f, hf, hf1, hf2, hfL⟩ := hP.exists_glue hn hF hG hL hx₁
  set Q : Set ℝ := (fun s ↦ s + (t₀ - 0)) ⁻¹' (I ∩ Ici t₀) with hQ
  have hin : τ.IsInextendibleTimelike ∞ ⊤ (I₁ ∩ Iic 0 ∪ Q) f := by
    refine ⟨hf, ⟨0, .inl hG.1⟩, fun _ _ ↦ trivial, fun q _ hq ↦ ?_, fun q _ hq ↦ ?_⟩
    · have h1 := hq.of_tail (J := Q) subset_union_right hfL.1 (fun s hs hs' ↦ by
        rcases hs with hs | hs
        · rw [le_antisymm (hG.2 hs) hs']; exact hfL.1
        · exact hs) hf2.symm
      refine hend q (IsFutureEnd.of_subset (J := I ∩ Ici t₀) (c' := c) ?_ inter_subset_left (fun j hj s hs hjs ↦ ⟨hs, le_trans (show t₀ ≤ j from hj.2) hjs⟩) fun _ _ ↦ rfl)
      intro O hO
      obtain ⟨t, ht, h2⟩ := h1 O hO
      refine ⟨_, ht, fun s hs hts ↦ ?_⟩
      have h3 := h2 (s - (t₀ - 0)) (by
        change s - (t₀ - 0) + (t₀ - 0) ∈ I ∩ Ici t₀
        rwa [sub_add_cancel]) (by simp only at hts; linarith)
      simpa only [sub_add_cancel] using h3
    · have h1 := hq.of_tail (J := I₁ ∩ Iic 0) (c' := c₁) subset_union_left hG.1 (fun s hs hs' ↦ by
        rcases hs with hs | hs
        · exact hs
        · rw [le_antisymm hs' (hfL.2 hs)]; exact hG.1) hf1.symm
      exact h₁.not_isPastEnd q trivial (IsPastEnd.of_subset (J := I₁ ∩ Iic 0) (c' := c₁) h1 inter_subset_left
        (fun j hj s hs hjs ↦ ⟨hs, le_trans hjs (show j ≤ (0 : ℝ) from hj.2)⟩) fun _ _ ↦ rfl)
  obtain ⟨s, ⟨hs, hsS⟩, -⟩ := hC.existsUnique_time hn hS hin
  rcases hs with hs | hs
  · -- a point of `S` in the past of `c(t₀)`: impossible
    exfalso
    have hs' : f s = c₁ s := hf1 hs
    rw [hs'] at hsS
    rcases (show s ≤ 0 from hs.2).eq_or_lt with h0 | h0
    · rw [h0, hx₁] at hsS; exact h.not_lt hS hsS hx hlt
    · have h1 := h₁.toIsPiecewiseTimelike.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs.1 h01 h0
      rw [hx₁] at h1
      exact h.not_lt hS hsS hx (τ.causality.lt_trans h1 hlt)
  · exact ⟨_, hs.1, by rw [hf2 hs] at hsS; exact hsS⟩

end Meet

/-! ### The chart `ψ̃ ∘ ι` of a boundary point -/

section Lower

variable {M : Type v}
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M' : Type v'} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M']
  {g' : Metric E' M'} {ι : M → M'} {d : ℕ} {ε b : ℝ} {P : Set (EuclideanSpace ℝ (Fin d))} {ψ : OpenPartialHomeomorph M' (CoordSpace d)}

/-- **The data of a chart at a boundary point of `ι(M)`** (`:1564–1570`): a smooth chart `ψ̃` of the extension onto `]-ε, ε[ × P`, with the bounds of property 1, whose bottom slab
`{x₀ ≤ b}` is in `ι(M)`, which is a part of property 3. That `ι(M)` has a boundary point in the chart is not asked. -/
structure IsBoundaryChart (g' : Metric E' M') (ι : M → M') (ψ : OpenPartialHomeomorph M' (CoordSpace d)) (ε b : ℝ) (P : Set (EuclideanSpace ℝ (Fin d))) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, CoordSpace d) ∞ ψ ψ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E') ∞ ψ.symm ψ.target
  mem_target : ∀ x, x ∈ ψ.target ↔ x 0 ∈ Ioo (-ε) ε ∧ spacePart d x ∈ P
  isOpen : IsOpen P
  bounds : ∃ C c : ℝ, c < 0 ∧ ∀ x ∈ ψ.target, (∀ μ ν, |g'.components ψ x μ ν| ≤ C) ∧ g'.components ψ x 0 0 ≤ c
  mem_slab : b ∈ Ioo (-ε) ε
  slab : ∀ x ∈ ψ.target, x 0 ≤ b → ψ.symm x ∈ range ι

/-- **The set `D`** (`:1931`, `D_{ρ+δ}`): the points `(s, y)` of the image such that the line of `y` is in `ι(M)` up to the time `s`. -/
def lowerSet (ι : M → M') (ψ : OpenPartialHomeomorph M' (CoordSpace d)) (ε : ℝ) : Set (CoordSpace d) :=
  {x | x ∈ ψ.target ∧ ∀ s ∈ Ioc (-ε) (x 0), ψ.symm (flowPoint s (spacePart d x)) ∈ range ι}

namespace IsBoundaryChart

variable (h : IsBoundaryChart g' ι ψ ε b P)
include h

theorem flowPoint_mem {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ P) {s : ℝ} (hs : s ∈ Ioo (-ε) ε) : (flowPoint s y : CoordSpace d) ∈ ψ.target :=
  (h.mem_target _).2 ⟨hs, by rwa [spacePart_flowPoint]⟩

theorem mem_lowerSet_iff {y : EuclideanSpace ℝ (Fin d)} {s : ℝ} : (flowPoint s y : CoordSpace d) ∈ lowerSet ι ψ ε ↔
    y ∈ P ∧ s ∈ Ioo (-ε) ε ∧ ∀ r ∈ Ioc (-ε) s, ψ.symm (flowPoint r y) ∈ range ι := by
  change flowPoint s y ∈ ψ.target ∧ (∀ r ∈ Ioc (-ε) s, ψ.symm (flowPoint r (spacePart d (flowPoint s y))) ∈ range ι) ↔ _
  rw [h.mem_target, spacePart_flowPoint]
  exact ⟨fun h ↦ ⟨h.1.2, h.1.1, h.2⟩, fun h ↦ ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩

theorem slab_mem {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ P) {s : ℝ} (hs : -ε < s) (hsb : s ≤ b) : (flowPoint s y : CoordSpace d) ∈ lowerSet ι ψ ε :=
  h.mem_lowerSet_iff.2 ⟨hy, ⟨hs, hsb.trans_lt h.mem_slab.2⟩, fun _ hr ↦ h.slab _ (h.flowPoint_mem hy ⟨hr.1, (hr.2.trans hsb).trans_lt h.mem_slab.2⟩) (hr.2.trans hsb)⟩

omit h in
theorem _root_.Lorentz.continuous_flowPoint₂ : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (flowPoint p.1 p.2 : CoordSpace d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ Fin.cases continuous_fst
    (fun j ↦ (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp continuous_snd) i)

/-- **`D` is open** (`:1933`, « and hence open »), directly: no connected component is used. -/
theorem isOpen_lowerSet (hι : IsOpen (range ι)) : IsOpen (lowerSet ι ψ ε) := by
  have hU : IsOpen (ψ.target ∩ ψ.symm ⁻¹' range ι) := ψ.isOpen_inter_preimage_symm hι
  have hfp := continuous_flowPoint₂ (d := d)
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  have hx' : flowPoint (x 0) (spacePart d x) ∈ lowerSet ι ψ ε := by rwa [flowPoint_spacePart]
  obtain ⟨hyP, hx0, hr⟩ := h.mem_lowerSet_iff.1 hx'
  set y := spacePart d x with hy
  set m := max b (x 0) with hm
  have hmI : m ∈ Ioo (-ε) ε := ⟨h.mem_slab.1.trans_le (le_max_left _ _), max_lt h.mem_slab.2 hx0.2⟩
  -- the line up to `m`, then a little further
  have hseg : ∀ s ∈ Icc b m, flowPoint s y ∈ ψ.target ∩ ψ.symm ⁻¹' range ι := fun s hs ↦ by
    have hsI : s ∈ Ioo (-ε) ε := ⟨h.mem_slab.1.trans_le hs.1, hs.2.trans_lt hmI.2⟩
    refine ⟨h.flowPoint_mem hyP hsI, ?_⟩
    rcases le_or_gt s b with h1 | h1
    · exact h.slab _ (h.flowPoint_mem hyP hsI) h1
    · refine hr s ⟨hsI.1, ?_⟩
      rcases le_max_iff.1 hs.2 with h2 | h2
      exacts [absurd h1 (not_lt.2 h2), h2]
  obtain ⟨η, hη, hηU⟩ : ∃ η > 0, ∀ s ∈ Icc b (m + η), flowPoint s y ∈ ψ.target ∩ ψ.symm ⁻¹' range ι := by
    have h1 : {s | flowPoint s y ∈ ψ.target ∩ ψ.symm ⁻¹' range ι} ∈ 𝓝 m :=
      (hU.preimage (hfp.comp (Continuous.prodMk_left y))).mem_nhds (hseg m ⟨le_max_left _ _, le_rfl⟩)
    obtain ⟨η, hη, h2⟩ := _root_.Metric.mem_nhds_iff.1 h1
    refine ⟨η / 2, by linarith, fun s hs ↦ ?_⟩
    rcases le_or_gt s m with h3 | h3
    · exact hseg s ⟨hs.1, h3⟩
    · exact h2 (by rw [_root_.Metric.mem_ball, Real.dist_eq, abs_of_pos] <;> linarith [hs.2])
  have htube : ∀ᶠ y' : EuclideanSpace ℝ (Fin d) in 𝓝 y, ∀ s ∈ Icc b (m + η), flowPoint s y' ∈ ψ.target ∩ ψ.symm ⁻¹' range ι := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs ↦ ?_
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (flowPoint p.2 p.1 : CoordSpace d) := hfp.comp continuous_swap
    exact (hU.preimage h1).mem_nhds (show (y, s) ∈ _ from hηU s hs)
  have h0 : ∀ᶠ x' : CoordSpace d in 𝓝 x, x' 0 ∈ Ioo (-ε) (m + η) :=
    (by fun_prop : Continuous fun x : CoordSpace d ↦ x 0).continuousAt.eventually (Ioo_mem_nhds hx0.1 (by linarith [le_max_right b (x 0)]))
  filter_upwards [h0, (spacePart d).continuous.continuousAt.eventually htube] with x' h1 h2
  have hbI : flowPoint b (spacePart d x') ∈ ψ.target := (h2 b ⟨le_rfl, by linarith [le_max_left b (x 0)]⟩).1
  have hP' : spacePart d x' ∈ P := by have := ((h.mem_target _).1 hbI).2; rwa [spacePart_flowPoint] at this
  have hall : ∀ r ∈ Ioc (-ε) (x' 0), flowPoint r (spacePart d x') ∈ ψ.target ∩ ψ.symm ⁻¹' range ι := fun r hr ↦ by
    rcases le_or_gt r b with h3 | h3
    · have h4 := h.flowPoint_mem hP' ⟨hr.1, h3.trans_lt h.mem_slab.2⟩
      exact ⟨h4, h.slab _ h4 h3⟩
    · exact h2 r ⟨h3.le, hr.2.trans h1.2.le⟩
  refine ⟨?_, fun r hr ↦ (hall r hr).2⟩
  have := (hall (x' 0) ⟨h1.1, le_rfl⟩).1
  rwa [flowPoint_spacePart] at this

/-- `D` is connected when `P` is. -/
theorem isPreconnected_lowerSet (hP : IsPreconnected P) : IsPreconnected (lowerSet ι ψ ε) := by
  refine isPreconnected_of_forall_pair fun x hx x' hx' ↦ ?_
  have hx1 : flowPoint (x 0) (spacePart d x) ∈ lowerSet ι ψ ε := by rwa [flowPoint_spacePart]
  have hx1' : flowPoint (x' 0) (spacePart d x') ∈ lowerSet ι ψ ε := by rwa [flowPoint_spacePart]
  obtain ⟨hy, hs, hr⟩ := h.mem_lowerSet_iff.1 hx1
  obtain ⟨hy', hs', hr'⟩ := h.mem_lowerSet_iff.1 hx1'
  -- down to the height `b`, across the slab, and up
  have hS : IsPreconnected ((fun y : EuclideanSpace ℝ (Fin d) ↦ (flowPoint b y : CoordSpace d)) '' P) :=
    hP.image _ (continuous_flowPoint₂.comp (Continuous.prodMk_right b)).continuousOn
  have hL : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin d)), IsPreconnected ((fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) '' uIcc b s) := fun s y ↦
    isPreconnected_uIcc.image _ (contDiff_flowPoint_line y).continuous.continuousOn
  have hsub : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin d)), y ∈ P → s ∈ Ioo (-ε) ε → (∀ r ∈ Ioc (-ε) s, ψ.symm (flowPoint r y) ∈ range ι) →
      (fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) '' uIcc b s ⊆ lowerSet ι ψ ε := by
    rintro s y hy hs hr _ ⟨r, hrs, rfl⟩
    rcases le_or_gt r b with h1 | h1
    · exact h.slab_mem hy ((lt_min h.mem_slab.1 hs.1).trans_le hrs.1) h1
    · have h2 : r ≤ s := (le_max_iff.1 hrs.2).resolve_left (not_le.2 h1)
      exact h.mem_lowerSet_iff.2 ⟨hy, ⟨h.mem_slab.1.trans h1, h2.trans_lt hs.2⟩, fun r' hr'' ↦ hr r' ⟨hr''.1, hr''.2.trans h2⟩⟩
  have m1 : (flowPoint b (spacePart d x) : CoordSpace d) ∈ (fun y : EuclideanSpace ℝ (Fin d) ↦ (flowPoint b y : CoordSpace d)) '' P := ⟨_, hy, rfl⟩
  have m1' : (flowPoint b (spacePart d x') : CoordSpace d) ∈ (fun y : EuclideanSpace ℝ (Fin d) ↦ (flowPoint b y : CoordSpace d)) '' P := ⟨_, hy', rfl⟩
  have m2 : (flowPoint b (spacePart d x) : CoordSpace d) ∈ (fun s : ℝ ↦ (flowPoint s (spacePart d x) : CoordSpace d)) '' uIcc b (x 0) := ⟨b, left_mem_uIcc, rfl⟩
  have m2' : (flowPoint b (spacePart d x') : CoordSpace d) ∈ (fun s : ℝ ↦ (flowPoint s (spacePart d x') : CoordSpace d)) '' uIcc b (x' 0) := ⟨b, left_mem_uIcc, rfl⟩
  refine ⟨_, union_subset (union_subset (hsub _ _ hy hs hr) ?_) (hsub _ _ hy' hs' hr'), .inl (.inl ⟨x 0, right_mem_uIcc, flowPoint_spacePart x⟩),
    .inr ⟨x' 0, right_mem_uIcc, flowPoint_spacePart x'⟩, ((hL (x 0) (spacePart d x)).union _ m2 m1 hS).union _ (.inr m1') m2' (hL (x' 0) (spacePart d x'))⟩
  rintro _ ⟨y, hy, rfl⟩
  exact h.slab_mem hy h.mem_slab.1 le_rfl

end IsBoundaryChart

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}

/-- **The chart `ψ_{ρ+δ} = ψ̃ ∘ ι` on `D`** (`:1933–1936`): it is a chart of `M` with timelike lines; the times of the line of `y ∈ P` are those up to the first exit from `ι(M)`; if the line leaves `ι(M)`
(property 4, `:1569`) it has no future end point in `M`. -/
theorem IsBoundaryChart.exists_isVerticalChart [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E) ∞ M] [Nonempty M] [T2Space M'] (h : IsBoundaryChart g' ι ψ ε b P)
    (hd : finrank ℝ E = d + 1) (hd' : finrank ℝ E' = d + 1) (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ι) (hiso : g.IsIsometricMap g' ι) (hinj : Injective ι)
    (hleave : ∀ y ∈ P, ∃ s ∈ Ioo (-ε) ε, ψ.symm (flowPoint s y) ∉ range ι) :
    ∃ χ : OpenPartialHomeomorph M (CoordSpace d), IsPullChart g' g ι ψ (lowerSet ι ψ ε) χ ∧ g.IsVerticalChart χ ∧ χ.target = lowerSet ι ψ ε ∧
      ∀ y p, ¬ IsFutureEnd (lineTimes χ y) (chartLine χ y) p := by
  have hemb := hiso.isOpenEmbedding (hd.trans hd'.symm) hinj
  obtain ⟨χ, hχ⟩ := exists_isPullChart hd' hd hι hiso hinj h.contMDiffOn h.contMDiffOn_symm (h.isOpen_lowerSet hemb.isOpen_range)
  have ht : χ.target = lowerSet ι ψ ε := by
    ext x
    rw [hχ.mem_target]
    refine ⟨fun h ↦ h.2.2, fun hx ↦ ⟨hx.1, ?_, hx⟩⟩
    have h1 := hx.2 (x 0) ⟨((h.mem_target x).1 hx.1).1.1, le_rfl⟩
    rwa [flowPoint_spacePart] at h1
  have hlt : ∀ y s, s ∈ lineTimes χ y ↔ y ∈ P ∧ s ∈ Ioo (-ε) ε ∧ ∀ r ∈ Ioc (-ε) s, ψ.symm (flowPoint r y) ∈ range ι := fun y s ↦ by
    change flowPoint s y ∈ χ.target ↔ _
    rw [ht, h.mem_lowerSet_iff]
  have hoc : ∀ y, (lineTimes χ y).OrdConnected := fun y ↦ ⟨fun a ha c hc s hs ↦ by
    obtain ⟨a1, a2, -⟩ := (hlt y a).1 ha
    obtain ⟨-, c2, c3⟩ := (hlt y c).1 hc
    exact (hlt y s).2 ⟨a1, ⟨a2.1.trans_le hs.1, hs.2.trans_lt c2.2⟩, fun r hr ↦ c3 r ⟨hr.1, hr.2.trans hs.2⟩⟩⟩
  refine ⟨χ, hχ, ⟨hχ.contMDiffOn, hχ.contMDiffOn_symm, hχ.bounds h.bounds, hoc⟩, ht, fun y p hp ↦ ?_⟩
  -- the last time `m`
  obtain ⟨t, htJ, -⟩ := hp univ univ_mem
  obtain ⟨hy, htI, -⟩ := (hlt y t).1 htJ
  obtain ⟨s₀, hs₀, hs₀'⟩ := hleave y hy
  have hbd : ∀ s ∈ lineTimes χ y, s < s₀ := fun s hs ↦ not_le.1 fun hle ↦ hs₀' (((hlt y s).1 hs).2.2 s₀ ⟨hs₀.1, hle⟩)
  have hBA : BddAbove (lineTimes χ y) := ⟨s₀, fun s hs ↦ (hbd s hs).le⟩
  set m := sSup (lineTimes χ y) with hm
  have hmI : m ∈ Ioo (-ε) ε := ⟨htI.1.trans_le (le_csSup hBA htJ), (csSup_le ⟨t, htJ⟩ fun s hs ↦ (hbd s hs).le).trans_lt hs₀.2⟩
  have hmem : ∀ s ∈ Ioo (-ε) m, s ∈ lineTimes χ y := fun s hs ↦ by
    obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup ⟨t, htJ⟩ hs.2
    obtain ⟨-, r2, r3⟩ := (hlt y r).1 hr
    exact (hlt y s).2 ⟨hy, ⟨hs.1, hsr.trans r2.2⟩, fun r' hr' ↦ r3 r' ⟨hr'.1, hr'.2.trans hsr.le⟩⟩
  have hmn : m ∉ lineTimes χ y := fun hmJ ↦ by
    obtain ⟨η, hη, h1⟩ := _root_.Metric.isOpen_iff.1 (isOpen_lineTimes χ y) m hmJ
    have h2 : m + η / 2 ∈ lineTimes χ y := h1 (by rw [_root_.Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith)
    linarith [le_csSup hBA h2]
  -- the two limits of the line in the extension
  have hcont : ContinuousAt (chartLine ψ y) m := (continuousOn_chartLine ψ y).continuousAt ((isOpen_lineTimes ψ y).mem_nhds (h.flowPoint_mem hy hmI))
  have hpι := hp.map (hι.continuous.continuousAt (x := p))
  have heq : chartLine ψ y m = ι p := by
    by_contra hne
    obtain ⟨A, B, hA, hB, hmA, hpB, hAB⟩ := t2_separation hne
    obtain ⟨s, hs, h1⟩ := hpι B (hB.mem_nhds hpB)
    obtain ⟨η, hη, h2⟩ := _root_.Metric.mem_nhds_iff.1 (hcont (hA.mem_nhds hmA))
    have hsm : s < m := lt_of_le_of_ne (le_csSup hBA hs) fun h ↦ hmn (h ▸ hs)
    obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt hsm (by linarith : m - η < m))
    have hrJ : r ∈ lineTimes χ y := hmem r ⟨(((hlt y s).1 hs).2.1.1).trans ((le_max_left _ _).trans_lt hr1), hr2⟩
    have h3 := h1 r hrJ ((le_max_left _ _).trans hr1.le)
    simp only at h3
    rw [hχ.map_chartLine hrJ] at h3
    refine Set.disjoint_left.1 hAB (h2 ?_) h3
    rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right s (m - η)).trans_lt hr1], by linarith⟩
  refine hmn ((hlt y m).2 ⟨hy, hmI, fun r hr ↦ ?_⟩)
  rcases hr.2.eq_or_lt with h1 | h1
  · rw [h1]; exact ⟨p, heq.symm⟩
  · exact ((hlt y r).1 (hmem r ⟨hr.1, h1⟩)).2.2 r ⟨hr.1, le_rfl⟩

end Lower

/-! ### Finitely many isometries -/

/-- **Finitely many maps are enough on a compact space** (`:1987`, « there is a finite number of rotations `R_k` »): if every point is sent into the open set `V` by one of the continuous maps
`R_k`, then finitely many of them are enough. -/
theorem exists_finset_forall_mem {X K : Type*} [TopologicalSpace X] [CompactSpace X] {R : K → X → X} (hR : ∀ k, Continuous (R k)) {V : Set X} (hV : IsOpen V)
    (h : ∀ x, ∃ k, R k x ∈ V) : ∃ t : Finset K, ∀ x, ∃ k ∈ t, R k x ∈ V := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun k ↦ R k ⁻¹' V) (fun k ↦ hV.preimage (hR k)) fun x _ ↦ mem_iUnion.2 (h x)
  refine ⟨t, fun x ↦ ?_⟩
  obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact ⟨k, hk, hx⟩

section Translates

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {g : Metric E N} [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [Nonempty N] {d : ℕ}

/-- **A regular flow chart composed with an isometry `A` of the spacetime is a regular flow chart**, on `A⁻¹(U)` (`:1987`, with `A = R_k⁻¹`). -/
theorem Metric.IsRegularFlowChart.exists_comp (hd : finrank ℝ E = d + 1) {ψ : OpenPartialHomeomorph N (CoordSpace d)} (hψ : g.IsRegularFlowChart ψ) {A : N → N}
    (hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ A) (hiso : g.IsIsometricMap g A) (hbij : Bijective A) :
    ∃ χ : OpenPartialHomeomorph N (CoordSpace d), g.IsRegularFlowChart χ ∧ (∀ p, χ p = ψ (A p)) ∧ ∀ p, p ∈ χ.source ↔ A p ∈ ψ.source := by
  obtain ⟨B, I, h1, h2⟩ := hψ
  obtain ⟨χ, hχ⟩ := exists_isPullChart (g := g) (gN := g) hd hd hA hiso hbij.1 h1.contMDiffOn h1.contMDiffOn_symm isOpen_univ
  exact ⟨χ, ⟨B, I, hχ.isFlowLineChart hA.continuous hbij.2 h1, h2⟩, hχ.apply, fun p ↦ by rw [hχ.mem_source]; simp⟩

/-- **Translates of finitely many regular flow charts** by finitely many isometries that cover (`:1989`). -/
theorem exists_regular_translates (hd : finrank ℝ E = d + 1) {J K : Type} [Finite J] [Finite K] {χ : J → OpenPartialHomeomorph N (CoordSpace d)}
    (hχ : ∀ j, g.IsRegularFlowChart (χ j)) {A : K → N → N} (hA : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (A k)) (hiso : ∀ k, g.IsIsometricMap g (A k)) (hbij : ∀ k, Bijective (A k))
    (hcov : ∀ p, ∃ k j, A k p ∈ (χ j).source) :
    ∃ ψ : J × K → OpenPartialHomeomorph N (CoordSpace d), (∀ i, g.IsRegularFlowChart (ψ i)) ∧ ⋃ i, (ψ i).source = univ := by
  choose ψ h1 _ h3 using fun i : J × K ↦ (hχ i.1).exists_comp hd (hA i.2) (hiso i.2) (hbij i.2)
  refine ⟨ψ, h1, eq_univ_of_forall fun p ↦ ?_⟩
  obtain ⟨k, j, h⟩ := hcov p
  exact mem_iUnion.2 ⟨(j, k), (h3 _ _).2 h⟩

end Translates

/-! ### Step 3 -/

section Main

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {τ : TimeOrientation g} [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {M' : Type v'} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M'] [T2Space M']
  {g' : Metric E' M'} {ι : M → M'} {d : ℕ} {ε b : ℝ} {P P₀ : Set (EuclideanSpace ℝ (Fin d))} {ψ : OpenPartialHomeomorph M' (CoordSpace d)}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig] {σ : Sig → M}
  {FN : Type w} [NormedAddCommGroup FN] [NormedSpace ℝ FN] {SigN : Type z'} [TopologicalSpace SigN] [ChartedSpace FN SigN]

/-- **Step 3 of the proof of Theorem 4.11 of Sbierski 1507.00601** (`:1922–1991`), for any spacetime `M`, in the form that needs no Schwarzschild. An extension `ι : M → M̃` with a chart `ψ̃` at a boundary
point as in Step 1, and an open set `N` as in Step 2, give `diam_s(N) < ∞`.

From Step 1, with `w = γ(-μ)`: `hψ`, property 1 and the shape of the chart; `h3`, property 3; `h4`, property 4; `h25`, property 2 and the fact that the vertical line below a point of
`I⁺(w)` stays in `ι(M)`, which properties 1 to 4 do not give. `M` is chronological. From Step 2: `N`, connected, causally convex, disjoint from `I⁻(w)`; `Σ̂`, a Cauchy hypersurface of `M` with a point in the future of
`w`, whose part in `N` is convex in the preferred charts; `Σ`, a Cauchy hypersurface of `N` contained in it; finitely many isometries of `N` that send every point of `N` into `I⁺(w)`. -/
theorem spacelikeDiam_lt_top_of_boundaryChart (hd : finrank ℝ E = d + 1) (hd' : finrank ℝ E' = d + 1) (hd1 : 1 ≤ d) (hchron : ∀ x : M, ¬ τ.causality.lt ⊤ x x)
    (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ι) (hiso : g.IsIsometricMap g' ι) (hinj : Injective ι)
    (hψ : IsBoundaryChart g' ι ψ ε b P) (hP : IsPreconnected P) (hP₀ : IsCompact P₀) (hP₀P : P₀ ⊆ P) {w : M}
    (h3 : ∀ x ∈ ψ.target, x 0 ≤ b → ∃ p, τ.causality.lt ⊤ p w ∧ ι p = ψ.symm x)
    (h4 : ∀ y ∈ P, ∃ s ∈ Ioo (-ε) ε, ψ.symm (flowPoint s y) ∉ range ι)
    (h25 : ∀ p, τ.causality.lt ⊤ w p → ι p ∈ ψ.source ∧ spacePart d (ψ (ι p)) ∈ P₀ ∧
      ∀ s ∈ Ioc (-ε) (ψ (ι p) 0), ψ.symm (flowPoint s (spacePart d (ψ (ι p)))) ∈ range ι)
    {N : Opens M} [ConnectedSpace N] (hN : τ.causality.CausallyConvexIn (N : Set M) ⊤) (hNw : ∀ p ∈ N, ¬ τ.causality.lt ⊤ p w)
    (hσ : τ.IsCauchyHypersurface F σ) (hσw : ∃ z, τ.causality.lt ⊤ w (σ z))
    (hconv : ∀ z : Sig, ∃ C : Set F, Convex ℝ C ∧ ∀ x ∈ (chartAt F z).source, σ x ∈ N ↔ chartAt F z x ∈ C)
    {σN : SigN → N} (hσN : (τ.restrict N).IsCauchyHypersurface FN σN) (hsub : ∀ x, (σN x).1 ∈ range σ)
    {K : Type} [Finite K] {A : K → N → N} (hA : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (A k)) (hAiso : ∀ k, (g.restrict N).IsIsometricMap (g.restrict N) (A k)) (hAbij : ∀ k, Bijective (A k))
    (hAw : ∀ p : N, ∃ k, τ.causality.lt ⊤ w (A k p).1) :
    (∃ (J : Type) (_ : Finite J) (χ : J → OpenPartialHomeomorph N (CoordSpace d)), (∀ j, (g.restrict N).IsRegularFlowChart (χ j)) ∧ ⋃ j, (χ j).source = univ) ∧
      (τ.restrict N).spacelikeDiam < ⊤ := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  haveI : Nonempty M := ⟨w⟩
  obtain ⟨χ, hχ, hv, ht, hfut⟩ := hψ.exists_isVerticalChart hd hd' hι hiso hinj h4
  have hS := hσ.isEmbeddedHypersurface.preperfect (E := E) (by omega)
  have hts : ∀ y s, s ∈ lineTimes χ y ↔ y ∈ P ∧ s ∈ Ioo (-ε) ε ∧ ∀ r ∈ Ioc (-ε) s, ψ.symm (flowPoint r y) ∈ range ι := fun y s ↦ by
    change flowPoint s y ∈ χ.target ↔ _
    rw [ht, hψ.mem_lowerSet_iff]
  -- the slab is in the past of `w`
  have hslab : ∀ y ∈ P, ∀ s ∈ Ioc (-ε) b, s ∈ lineTimes χ y ∧ τ.causality.lt ⊤ (chartLine χ y s) w := fun y hy s hs ↦ by
    have h1 : s ∈ lineTimes χ y := by change flowPoint s y ∈ χ.target; rw [ht]; exact hψ.slab_mem hy hs.1 hs.2
    obtain ⟨p, hp, hpe⟩ := h3 (flowPoint s y) (hψ.flowPoint_mem hy ⟨hs.1, hs.2.trans_lt hψ.mem_slab.2⟩) hs.2
    refine ⟨h1, ?_⟩
    have h2 : chartLine χ y s = p := hinj ((hχ.map_chartLine h1).trans hpe.symm)
    rwa [h2]
  -- a point in the future of `w` is in the domain of the chart
  have hsrc : ∀ p, τ.causality.lt ⊤ w p → p ∈ χ.source ∧ spacePart d (χ p) ∈ P₀ := fun p hp ↦ by
    obtain ⟨a1, a2, a3⟩ := h25 p hp
    rw [hχ.apply]
    exact ⟨(hχ.mem_source p).2 ⟨a1, ψ.map_source a1, a3⟩, a2⟩
  -- `∂/∂x₀` is future-directed
  have hor : ∀ x ∈ χ.target, τ.IsFutureTimelike (chartVector (E := E) χ x (stdVec 0)) := by
    obtain ⟨p⟩ : Nonempty N := inferInstance
    obtain ⟨k, hk⟩ := hAw p
    obtain ⟨b1, b2⟩ := hsrc _ hk
    obtain ⟨c1, c2⟩ := chartLine_apply b1
    set q := (A k p).1 with hq
    set y := spacePart d (χ q) with hy
    obtain ⟨e1, e2⟩ := hslab y (hP₀P b2) b ⟨hψ.mem_slab.1, le_rfl⟩
    have hbs : b < χ q 0 := not_le.1 fun hle ↦ by
      have h1 := (hslab y (hP₀P b2) (χ q 0) ⟨((hts y _).1 c1).2.1.1, hle⟩).2
      rw [c2] at h1
      exact hchron w (τ.causality.lt_trans hk h1)
    rcases hv.future_or_past τ (A := χ.target) (by rw [ht]; exact hψ.isPreconnected_lowerSet hP) subset_rfl with h | h
    · exact h
    · exfalso
      have h1 := (hv.isPiecewiseTimelike_of_future (τ := τ.reverse) (y := y) fun s hs ↦ h _ hs).lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) e1 c1 hbs
      rw [TimeOrientation.reverse_causality] at h1
      have h2 : τ.causality.lt ⊤ (chartLine χ y (χ q 0)) (chartLine χ y b) := h1
      rw [c2] at h2
      exact hchron _ (τ.causality.lt_trans h2 (τ.causality.lt_trans e2 hk))
  -- the lines have no end point in `N`
  have hend : ∀ y, ∀ p ∈ N, ¬ IsFutureEnd (lineTimes χ y) (chartLine χ y) p ∧ ¬ IsPastEnd (lineTimes χ y) (chartLine χ y) p := fun y p hp ↦ by
    refine ⟨hfut y p, fun hpe ↦ ?_⟩
    obtain ⟨s, hs, h1⟩ := hpe N (N.isOpen.mem_nhds hp)
    obtain ⟨hy, hsI, -⟩ := (hts y s).1 hs
    obtain ⟨r, hr1, hr2⟩ := exists_between (lt_min hsI.1 hψ.mem_slab.1)
    obtain ⟨c1, c2⟩ := hslab y hy r ⟨hr1, (hr2.trans_le (min_le_right _ _)).le⟩
    exact hNw _ (h1 r c1 (hr2.trans_le (min_le_left _ _)).le) c2
  -- the lines meet `Σ̂`
  have hmeet : ∀ y ∈ P₀, ∃ s ∈ lineTimes χ y, chartLine χ y s ∈ range σ := fun y hy ↦ by
    obtain ⟨z, hz⟩ := hσw
    obtain ⟨c1, c2⟩ := hslab y (hP₀P hy) b ⟨hψ.mem_slab.1, le_rfl⟩
    exact hσ.isMetOnce.exists_mem_of_lt hS (hv.isPiecewiseTimelike_of_future fun s hs ↦ hor _ hs) (hfut y) c1 (mem_range_self z) (τ.causality.lt_trans c2 hz)
  obtain ⟨J, hJ, φ, hφ1, hφ2⟩ := hv.exists_regular_cover hd hd1 hN hend hσ hconv hσN hsub hP₀ hmeet
  obtain ⟨Φ, hΦ1, hΦ2⟩ := exists_regular_translates hd hφ1 hA hAiso hAbij fun p ↦ by
    obtain ⟨k, hk⟩ := hAw p
    obtain ⟨b1, b2⟩ := hsrc _ hk
    obtain ⟨j, hj⟩ := hφ2 (A k p) b1 b2
    exact ⟨k, j, hj⟩
  refine ⟨⟨J × K, inferInstance, Φ, hΦ1, hΦ2⟩, ?_⟩
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  haveI : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
  haveI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨C, hC, h⟩ := exists_hypersurfaceDiam_le.{u, v, u, v} hd hd1 hΦ1 hΦ2
  exact (TimeOrientation.spacelikeDiam_le fun F _ _ Sig _ _ ι hι ↦ h (τ.restrict N) F Sig ι hι).trans_lt hC

end Main

end Lorentz
