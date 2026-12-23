import Lorentz.SpacelikeDiameter

/-!
# The pull-back of a chart by an isometric map, and charts with timelike lines

Programme target T-lor-regular-flow-charts (`programme/roadmap.toml`; layer 3, model C0). **No label is marked**: the lemmas have no ledger row. Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, the proof of Theorem 4.11, Step 3, `:1922–1991`. Line numbers refer to this file.

* `IsPullChart`: the chart `ψ ∘ ι`, on the points sent to a set `T`. **`exists_isPullChart`**: it exists for a smooth injective isometric map `ι` between manifolds of the same dimension and `T` open; the
  components of the metric do not change. With `ι = Subtype.val` it is the restriction of `ψ` to an open set.
* `lineTimes`, `chartLine`: the times and the points of the line of `y`. `Metric.IsVerticalChart`: Definition 5.2 without the ends of the lines and without the coordinate diameter.
* `Metric.IsVerticalChart.future_or_past`: over a connected set `∂/∂x₀` is future-directed everywhere or past-directed everywhere. `ordConnected_times`: the times that a line spends in a causally convex
  set are an interval.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| the metric is continuous | ✓ carried (`Metric`) |
| `M_int`, `r`, the sphere | not there: any spacetime |

## SCOPE (disclosed)

* The charts are smooth, as in the paper.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {N : Type v'} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') 1 N]
  {g : Metric E M} {gN : Metric E' N} {ι : N → M} {d : ℕ}

/-! ### End points -/

theorem IsFutureEnd.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {J : Set ℝ} {c : ℝ → X} {p : X} {f : X → Y} (hf : ContinuousAt f p)
    (h : IsFutureEnd J c p) : IsFutureEnd J (fun s ↦ f (c s)) (f p) := fun _ hO ↦ h _ (hf hO)

theorem IsPastEnd.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {J : Set ℝ} {c : ℝ → X} {p : X} {f : X → Y} (hf : ContinuousAt f p)
    (h : IsPastEnd J c p) : IsPastEnd J (fun s ↦ f (c s)) (f p) := fun _ hO ↦ h _ (hf hO)

theorem IsFutureEnd.congr {X : Type*} [TopologicalSpace X] {J : Set ℝ} {c c' : ℝ → X} {p : X} (h : IsFutureEnd J c p) (he : EqOn c' c J) :
    IsFutureEnd J c' p := fun O hO ↦ by
  obtain ⟨t, ht, h1⟩ := h O hO
  exact ⟨t, ht, fun s hs hts ↦ by rw [he hs]; exact h1 s hs hts⟩

theorem IsPastEnd.congr {X : Type*} [TopologicalSpace X] {J : Set ℝ} {c c' : ℝ → X} {p : X} (h : IsPastEnd J c p) (he : EqOn c' c J) :
    IsPastEnd J c' p := fun O hO ↦ by
  obtain ⟨t, ht, h1⟩ := h O hO
  exact ⟨t, ht, fun s hs hts ↦ by rw [he hs]; exact h1 s hs hts⟩

/-! ### The pull-back of a chart -/

/-- `χ` is the chart `ψ ∘ ι`, on the points of `N` that `ψ ∘ ι` sends to `T`: its domain, its values, its image, its inverse, its regularity, and the
components of the metric, which are those of `g` in `ψ`. -/
structure IsPullChart (g : Metric E M) (gN : Metric E' N) (ι : N → M) (ψ : OpenPartialHomeomorph M (CoordSpace d)) (T : Set (CoordSpace d))
    (χ : OpenPartialHomeomorph N (CoordSpace d)) : Prop where
  mem_source : ∀ p, p ∈ χ.source ↔ ι p ∈ ψ.source ∧ ψ (ι p) ∈ T
  apply : ∀ p, χ p = ψ (ι p)
  mem_target : ∀ x, x ∈ χ.target ↔ x ∈ ψ.target ∧ ψ.symm x ∈ range ι ∧ x ∈ T
  symm_apply : ∀ x ∈ χ.target, ι (χ.symm x) = ψ.symm x
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, CoordSpace d) ∞ χ χ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E') ∞ χ.symm χ.target
  components : ∀ x ∈ χ.target, ∀ μ ν, gN.components χ x μ ν = g.components ψ x μ ν

/-- **A smooth chart of `M` pulls back by a smooth, injective, isometric map `ι : N → M`** between manifolds of the same dimension, to a smooth chart of `N` in which the metric
has the same components. `T` is an open set to which the image is restricted. With `ι` the inclusion of an open set this is the restriction of a chart, with `ι` an isometry of `M`
the composition with it, with `ι` an extension the chart `ψ̃ ∘ ι` of Step 3 of Theorem 4.11 of Sbierski 1507.00601 (`:1936`). -/
theorem exists_isPullChart [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ N] [Nonempty N] (hd : finrank ℝ E = d + 1) (hd' : finrank ℝ E' = d + 1)
    (hι : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ ι) (hiso : gN.IsIsometricMap g ι) (hinj : Injective ι) {ψ : OpenPartialHomeomorph M (CoordSpace d)}
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) ∞ ψ ψ.source) (hψs : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ ψ.symm ψ.target)
    {T : Set (CoordSpace d)} (hT : IsOpen T) : ∃ χ, IsPullChart g gN ι ψ T χ := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hemb := hiso.isOpenEmbedding (hd'.trans hd.symm) hinj
  let e : OpenPartialHomeomorph N M := hemb.toOpenPartialHomeomorph ι
  let χ : OpenPartialHomeomorph N (CoordSpace d) := (e.trans ψ).trans (OpenPartialHomeomorph.ofSet T hT)
  have hs : ∀ p, p ∈ χ.source ↔ ι p ∈ ψ.source ∧ ψ (ι p) ∈ T := fun p ↦ by
    simp [χ, e]
  have ha : ∀ p, χ p = ψ (ι p) := fun p ↦ rfl
  have ht : ∀ x, x ∈ χ.target ↔ x ∈ ψ.target ∧ ψ.symm x ∈ range ι ∧ x ∈ T := fun x ↦ by
    constructor
    · intro hx
      have h1 := (hs _).1 (χ.map_target hx)
      have h2 : ψ (ι (χ.symm x)) = x := χ.right_inv hx
      refine ⟨h2 ▸ ψ.map_source h1.1, ⟨χ.symm x, ?_⟩, h2 ▸ h1.2⟩
      rw [← ψ.left_inv h1.1, h2]
    · rintro ⟨h1, ⟨p, hp⟩, h3⟩
      have h4 : ψ (ι p) = x := by rw [hp, ψ.right_inv h1]
      rw [← h4]
      exact χ.map_source ((hs p).2 ⟨hp ▸ ψ.map_target h1, h4 ▸ h3⟩)
  have hsy : ∀ x ∈ χ.target, ι (χ.symm x) = ψ.symm x := fun x hx ↦ by
    have h1 := (hs _).1 (χ.map_target hx)
    have h2 : ψ (ι (χ.symm x)) = x := χ.right_inv hx
    rw [← ψ.left_inv h1.1, h2]
  have hsm : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, CoordSpace d) ∞ χ χ.source := hψ.comp hι.contMDiffOn fun p hp ↦ ((hs p).1 hp).1
  -- the differential of `ψ ∘ ι` is injective
  have hsms : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E') ∞ χ.symm χ.target := by
    intro x hx
    set p := χ.symm x with hp
    have hps : p ∈ χ.source := χ.map_target hx
    have hpx : χ p = x := χ.right_inv hx
    have hιp := ((hs p).1 hps).1
    have h1 := (hsm.contMDiffAt (χ.open_source.mem_nhds hps))
    have hinj' : Injective (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, CoordSpace d) χ p) := by
      have a1 := ((hψ.contMDiffAt (ψ.open_source.mem_nhds hιp)).mdifferentiableAt hn).hasMFDerivAt
      have a2 := ((hι p).mdifferentiableAt hn).hasMFDerivAt
      have a3 : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, CoordSpace d) χ p = _ := (a1.comp p a2).mfderiv
      let A : E' →L[ℝ] E := mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) ι p
      let D : E →L[ℝ] CoordSpace d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) ψ (ι p)
      have hD : Injective D := fun v w hvw ↦ by
        have b := chartVector_mfderiv hψ hψs hιp
        exact (b v).symm.trans ((congrArg (fun X : CoordSpace d ↦ (chartVector (E := E) ψ (ψ (ι p)) X : E)) hvw).trans (b w))
      rw [a3]
      exact hD.comp (hiso.mfderiv_injective p)
    obtain ⟨s, b1, -, -, b4⟩ := exists_local_section h1 hinj' (by rw [hd', finrank_euclideanSpace_fin])
    rw [hpx] at b1
    refine (b1.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have b5 : ContinuousAt χ.symm x := χ.continuousAt_symm hx
    filter_upwards [b5.eventually b4, χ.open_target.mem_nhds hx] with y hy hyt
    rw [χ.right_inv hyt] at hy
    exact hy.symm
  refine ⟨χ, hs, ha, ht, hsy, hsm, hsms, fun x hx μ ν ↦ ?_⟩
  have hxψ := ((ht x).1 hx).1
  have h1 := ((hsms.contMDiffAt (χ.open_target.mem_nhds hx)).mdifferentiableAt hn).hasMFDerivAt
  have h2 := ((hι (χ.symm x)).mdifferentiableAt hn).hasMFDerivAt
  have h3 := h2.comp x h1
  have h4 : HasMFDerivAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (ι ∘ χ.symm) x (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ψ.symm x) :=
    ((hψs.contMDiffAt (ψ.open_target.mem_nhds hxψ)).mdifferentiableAt hn).hasMFDerivAt.congr_of_eventuallyEq
      (by filter_upwards [χ.open_target.mem_nhds hx] with z hz using hsy z hz)
  have h5 := hasMFDerivAt_unique h3 h4
  have h6 : ∀ X : CoordSpace d, (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) ι (χ.symm x) (chartVector (E := E') χ x X) : E) = (chartVector (E := E) ψ x X : E) := fun X ↦
    congrArg (fun L : CoordSpace d →L[ℝ] E ↦ L X) h5
  have h7 : ∀ (p : M) (a b a' b' : E), p = ψ.symm x → a = a' → b = b' → (g.val p : E →L[ℝ] E →L[ℝ] ℝ) a b = (g.val (ψ.symm x) : E →L[ℝ] E →L[ℝ] ℝ) a' b' := by
    rintro _ a b _ _ rfl rfl rfl; rfl
  exact (hiso.val_mfderiv (χ.symm x) (chartVector χ x (stdVec μ)) (chartVector χ x (stdVec ν))).symm.trans (h7 _ _ _ _ _ (hsy x hx) (h6 _) (h6 _))

/-! ### The lines of a chart -/

/-- The times at which the line `ℝ × {y}` is in the image of the chart. -/
def lineTimes (ψ : OpenPartialHomeomorph M (CoordSpace d)) (y : EuclideanSpace ℝ (Fin d)) : Set ℝ := {s | flowPoint s y ∈ ψ.target}

/-- The line `σ_y(s) = ψ⁻¹(s, y)` of the chart. -/
def chartLine (ψ : OpenPartialHomeomorph M (CoordSpace d)) (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) : M := ψ.symm (flowPoint s y)

theorem contDiff_flowPoint_line (y : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ ∞ fun s : ℝ ↦ (flowPoint s y : CoordSpace d) := by
  have h3 : (fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) = fun s ↦ flowPoint 0 y + s • stdVec 0 := by
    ext1 s; rw [← flowPoint_add, zero_add]
  rw [h3]; fun_prop

theorem isOpen_lineTimes (ψ : OpenPartialHomeomorph M (CoordSpace d)) (y : EuclideanSpace ℝ (Fin d)) : IsOpen (lineTimes ψ y) :=
  ψ.open_target.preimage (contDiff_flowPoint_line y).continuous

theorem continuousOn_chartLine (ψ : OpenPartialHomeomorph M (CoordSpace d)) (y : EuclideanSpace ℝ (Fin d)) : ContinuousOn (chartLine ψ y) (lineTimes ψ y) :=
  ψ.symm.continuousOn.comp (contDiff_flowPoint_line y).continuous.continuousOn fun _ hs ↦ hs

theorem chartLine_apply {ψ : OpenPartialHomeomorph M (CoordSpace d)} {p : M} (hp : p ∈ ψ.source) :
    ψ p 0 ∈ lineTimes ψ (spacePart d (ψ p)) ∧ chartLine ψ (spacePart d (ψ p)) (ψ p 0) = p := by
  constructor
  · change flowPoint _ _ ∈ ψ.target; rw [flowPoint_spacePart]; exact ψ.map_source hp
  · rw [chartLine, flowPoint_spacePart, ψ.left_inv hp]

/-- **A chart with timelike lines**: a smooth chart with bounded components and `g_{00} ≤ c < 0`, whose image meets every line `ℝ × {y}` in an interval. These are the conditions of
Definition 5.2 of Sbierski 1507.00601, but for the ends of the lines and the coordinate diameter. -/
structure Metric.IsVerticalChart (g : Metric E M) (ψ : OpenPartialHomeomorph M (CoordSpace d)) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) ∞ ψ ψ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ ψ.symm ψ.target
  bounds : ∃ C c : ℝ, c < 0 ∧ ∀ x ∈ ψ.target, (∀ μ ν, |g.components ψ x μ ν| ≤ C) ∧ g.components ψ x 0 0 ≤ c
  ordConnected : ∀ y, (lineTimes ψ y).OrdConnected

namespace Metric.IsVerticalChart

variable {ψ : OpenPartialHomeomorph M (CoordSpace d)} (hψ : g.IsVerticalChart ψ)
include hψ

theorem isTimelike {x : CoordSpace d} (hx : x ∈ ψ.target) : g.IsTimelike (chartVector (E := E) ψ x (stdVec 0)) := by
  obtain ⟨C, c, hc, hb⟩ := hψ.bounds
  exact ((hb x hx).2).trans_lt hc

/-- The lines are smooth, with velocity `∂/∂x₀`. -/
theorem velocityOn_chartLine {y : EuclideanSpace ℝ (Fin d)} {J : Set ℝ} {s : ℝ} (hs : s ∈ lineTimes ψ y) (hJ : UniqueDiffWithinAt ℝ J s) :
    (Metric.velocityOn (E := E) (chartLine ψ y) J s : E) = chartVector (E := E) ψ (flowPoint s y) (stdVec 0) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hline : HasDerivAt (fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) (stdVec 0) s := by
    have h3 : (fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) = fun s ↦ flowPoint 0 y + s • stdVec 0 := by
      ext1 s; rw [← flowPoint_add, zero_add]
    rw [h3]
    exact ((((hasDerivAt_id s).smul_const (stdVec 0 : CoordSpace d)).const_add (flowPoint 0 y))).congr_deriv (one_smul ℝ _)
  have h1 := ((hψ.contMDiffOn_symm.contMDiffAt (ψ.open_target.mem_nhds hs)).mdifferentiableAt hn).hasMFDerivAt
  have h2 := (HasMFDerivAt.comp s h1 hline.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt (s := J)
  refine Metric.velocityOn_of_hasMFDerivWithinAt (E := E) hJ (h2.congr_mfderiv ?_)
  refine ContinuousLinearMap.ext_ring ?_
  change mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ψ.symm (flowPoint s y) (ContinuousLinearMap.toSpanSingleton ℝ (stdVec 0) (1 : ℝ)) =
    ContinuousLinearMap.toSpanSingleton ℝ (chartVector (E := E) ψ (flowPoint s y) (stdVec 0) : E) (1 : ℝ)
  rw [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_smul]
  rfl

theorem contMDiffOn_chartLine (y : EuclideanSpace ℝ (Fin d)) : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (chartLine ψ y) (lineTimes ψ y) :=
  hψ.contMDiffOn_symm.comp (contMDiffOn_iff_contDiffOn.2 (contDiff_flowPoint_line y).contDiffOn) fun _ hs ↦ hs

/-- If `∂/∂x₀` is future-directed along the line, the line is a timelike curve. -/
theorem isPiecewiseTimelike_of_future {τ : TimeOrientation g} {y : EuclideanSpace ℝ (Fin d)}
    (h : ∀ s ∈ lineTimes ψ y, τ.IsFutureTimelike (chartVector (E := E) ψ (flowPoint s y) (stdVec 0))) : τ.IsPiecewiseTimelike ∞ (lineTimes ψ y) (chartLine ψ y) := by
  have hseg : ∀ a ∈ lineTimes ψ y, ∀ b ∈ lineTimes ψ y, a < b → τ.IsTimelikeSegment ∞ (chartLine ψ y) a b := fun a ha b hb hab ↦ by
    have hsub := (hψ.ordConnected y).out ha hb
    refine ⟨(hψ.contMDiffOn_chartLine y).mono hsub, fun t ht ↦ ?_⟩
    exact (iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike (x := chartLine ψ y t) q) (hψ.velocityOn_chartLine (hsub ht) (uniqueDiffOn_Icc hab t ht)))).2 (h t (hsub ht))
  exact ⟨hψ.ordConnected y, fun t ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r hr t ht hrt⟩, fun t ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t ht r hr hrt⟩⟩

/-- **The direction of `∂/∂x₀` is constant on a preconnected image**: future-directed everywhere, or past-directed everywhere. -/
theorem future_or_past (τ : TimeOrientation g) {A : Set (CoordSpace d)} (hA : IsPreconnected A) (hAt : A ⊆ ψ.target) :
    (∀ x ∈ A, τ.IsFutureTimelike (chartVector (E := E) ψ x (stdVec 0))) ∨ ∀ x ∈ A, τ.reverse.IsFutureTimelike (chartVector (E := E) ψ x (stdVec 0)) := by
  have hcont : ContinuousOn (fun x ↦ g.val (ψ.symm x) (τ.field (ψ.symm x)) (chartVector (E := E) ψ x (stdVec 0))) A := by
    have h1 := (continuousOn_chartVector₂ (E := E) (n := ∞) (by simp) hψ.contMDiffOn_symm).comp
      (f := fun x : CoordSpace d ↦ (x, (stdVec 0 : CoordSpace d))) (by fun_prop) (s := A) fun x hx ↦ ⟨hAt hx, mem_univ _⟩
    exact τ.continuous_val_field.comp_continuousOn h1
  have hne : ∀ x ∈ A, g.val (ψ.symm x) (τ.field (ψ.symm x)) (chartVector (E := E) ψ x (stdVec 0)) ≠ 0 := fun x hx ↦
    τ.val_field_ne_zero (hψ.isTimelike (hAt hx)).isCausalVector
  by_cases h : ∀ x ∈ A, g.val (ψ.symm x) (τ.field (ψ.symm x)) (chartVector (E := E) ψ x (stdVec 0)) < 0
  · exact .inl fun x hx ↦ ⟨hψ.isTimelike (hAt hx), h x hx⟩
  · push Not at h
    obtain ⟨a, ha, h0⟩ := h
    refine .inr fun x hx ↦ TimeOrientation.reverse_isFutureTimelike_iff_isPastTimelike.2 ⟨hψ.isTimelike (hAt hx), ?_⟩
    by_contra h1
    obtain ⟨z, hz, hz0⟩ := hA.intermediate_value hx ha hcont ⟨not_lt.1 h1, h0⟩
    exact hne z hz hz0

/-- **Two points of a line at different times are related by `≪`**, in one of the two orders. -/
theorem lt_or_lt (τ : TimeOrientation g) {y : EuclideanSpace ℝ (Fin d)} {a b : ℝ} (ha : a ∈ lineTimes ψ y) (hb : b ∈ lineTimes ψ y) (hab : a < b) :
    (∀ s ∈ Icc a b, (s = a ∨ τ.causality.lt ⊤ (chartLine ψ y a) (chartLine ψ y s)) ∧ (s = b ∨ τ.causality.lt ⊤ (chartLine ψ y s) (chartLine ψ y b))) ∧
        τ.causality.lt ⊤ (chartLine ψ y a) (chartLine ψ y b) ∨
      (∀ s ∈ Icc a b, (s = a ∨ τ.causality.lt ⊤ (chartLine ψ y s) (chartLine ψ y a)) ∧ (s = b ∨ τ.causality.lt ⊤ (chartLine ψ y b) (chartLine ψ y s))) ∧
        τ.causality.lt ⊤ (chartLine ψ y b) (chartLine ψ y a) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hpre : IsPreconnected ((fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) '' lineTimes ψ y) :=
    (hψ.ordConnected y).isPreconnected.image _ (contDiff_flowPoint_line y).continuous.continuousOn
  have key : ∀ σ : TimeOrientation g, (∀ x ∈ (fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) '' lineTimes ψ y, σ.IsFutureTimelike (chartVector (E := E) ψ x (stdVec 0))) →
      ∀ s ∈ lineTimes ψ y, ∀ t ∈ lineTimes ψ y, s < t → σ.causality.lt ⊤ (chartLine ψ y s) (chartLine ψ y t) := fun σ h s hs t ht hst ↦
    (hψ.isPiecewiseTimelike_of_future fun r hr ↦ h _ (mem_image_of_mem _ hr)).lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs ht hst
  have hsub := (hψ.ordConnected y).out ha hb
  rcases hψ.future_or_past τ hpre (by rintro _ ⟨s, hs, rfl⟩; exact hs) with h | h
  · have h1 := key τ h
    exact .inl ⟨fun s hs ↦ ⟨hs.1.eq_or_lt.imp Eq.symm (h1 a ha s (hsub hs)), hs.2.eq_or_lt.imp id (h1 s (hsub hs) b hb)⟩, h1 a ha b hb hab⟩
  · have h1 : ∀ s ∈ lineTimes ψ y, ∀ t ∈ lineTimes ψ y, s < t → τ.causality.lt ⊤ (chartLine ψ y t) (chartLine ψ y s) := fun s hs t ht hst ↦ by
      have := key τ.reverse h s hs t ht hst
      rwa [TimeOrientation.reverse_causality] at this
    exact .inr ⟨fun s hs ↦ ⟨hs.1.eq_or_lt.imp Eq.symm (h1 a ha s (hsub hs)), hs.2.eq_or_lt.imp id (h1 s (hsub hs) b hb)⟩, h1 a ha b hb hab⟩

/-- **The times that a line spends in a causally convex set are an interval.** -/
theorem ordConnected_times {τ : TimeOrientation g} {N : Set M} (hN : τ.causality.CausallyConvexIn N ⊤) (y : EuclideanSpace ℝ (Fin d)) :
    {s | s ∈ lineTimes ψ y ∧ chartLine ψ y s ∈ N}.OrdConnected := by
  refine ⟨fun a ha b hb s hs ↦ ⟨(hψ.ordConnected y).out ha.1 hb.1 hs, ?_⟩⟩
  have hle : ∀ {p q : M}, τ.causality.lt ⊤ p q → τ.causality.le ⊤ p q := fun h ↦ τ.causality.le_of_lt h
  rcases hs.1.eq_or_lt with rfl | h1
  · exact ha.2
  rcases hs.2.eq_or_lt with rfl | h2
  · exact hb.2
  rcases hψ.lt_or_lt τ ha.1 hb.1 (h1.trans h2) with ⟨h, -⟩ | ⟨h, -⟩
  · exact hN.2 _ ha.2 _ hb.2 (Causal.Causality.mem_diamond.2 ⟨hle ((h s hs).1.resolve_left h1.ne'), hle ((h s hs).2.resolve_left h2.ne)⟩)
  · exact hN.2 _ hb.2 _ ha.2 (Causal.Causality.mem_diamond.2 ⟨hle ((h s hs).2.resolve_left h2.ne), hle ((h s hs).1.resolve_left h1.ne')⟩)

end Metric.IsVerticalChart

end Lorentz
