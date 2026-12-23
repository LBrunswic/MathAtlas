import Lorentz.BoundaryGraph.Lift
import Lorentz.ChartDiameter

/-!
# The future boundary of a globally hyperbolic spacetime is locally a Lipschitz graph

Programme target T-loc-c0-boundary-graph (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the papers have no ledger. Sources: Sbierski, arXiv 1711.11380, Proposition 2.2, quoted by
the lines of `references/sbierski/text/sbierski2017proof.txt`, and arXiv 2312.07443, Proposition 2.1, `references/sbierski/text/sbierski2023c.txt`.

* **`IsFutureBoundaryChart`**: the conclusion of Proposition 2.1 of 2312.07443, with (2.2), (2.3), the achronality of the graph, (2.4) for timelike curves, and the agreement of the time orientations.
* `isSweep_of_chart`: the chart satisfies the hypotheses of `BoundaryGraph.Sweep`. `below_of_lt`, `not_lt_of_graph`, `graph_mem_futureBoundary`: (2.4), the achronality, (2.3).
* **`exists_isFutureBoundaryChart`**: the proposition.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `(M, g)` globally hyperbolic, `Σ` a Cauchy hypersurface | a set `S` met exactly once by every inextendible timelike curve (`IsMetOnce`), without isolated point |
| `g ∈ C²` | not used: `g` continuous |
| `p ∈ ∂⁺ι(M)`, `δ > 0` | carried |
| the constants `-½ dx₀² + … ≺ g̃` (`:149`) | the cones of `Lorentz.C0ConeSandwich`, `|g̃ - m| < 7/(32(d+1))`; segments of slope `|u'| ≤ (33/50) u₀` |
| `ε₁ < ½ ε₀` (`:155`) | the cube is in the ball of radius `(33/100) ε₀` |

## SCOPE (disclosed)

* (2.4) of 2312.07443 is printed for causal curves, after the proposition; `stays_below` is for timelike ones, as in Remark 2.5 of 1711.11380. The proof of (4.2), for Theorem 1.5, uses it for timelike ones only.
* More than the print: the chart is in a given neighbourhood of `p`, it exists for every small `ε₁`, and `f(0) = 0`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN} {d : ℕ}

private theorem inf_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-- The cube `]-ε₁, ε₁[^d`. -/
def spaceCube (d : ℕ) (ε₁ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, y i ∈ Ioo (-ε₁) ε₁}

theorem convex_spaceCube (d : ℕ) (ε₁ : ℝ) : Convex ℝ (spaceCube d ε₁) := by
  have : spaceCube d ε₁ = ⋂ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ⁻¹' Ioo (-ε₁) ε₁ := by ext; simp [spaceCube]
  rw [this]
  exact convex_iInter fun i ↦ (convex_Ioo _ _).linear_preimage (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap

theorem isOpen_spaceCube (d : ℕ) (ε₁ : ℝ) : IsOpen (spaceCube d ε₁) := by
  have : spaceCube d ε₁ = ⋂ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ⁻¹' Ioo (-ε₁) ε₁ := by ext; simp [spaceCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous

/-- A small cube is in a small ball. -/
theorem exists_spaceCube_norm_lt (d : ℕ) {r : ℝ} (hr : 0 < r) : ∃ ε₁ > 0, ε₁ < r ∧ ∀ y ∈ spaceCube d ε₁, ‖y‖ < r := by
  have hd : (0 : ℝ) < √(d + 1) := by positivity
  have hd1 : 1 ≤ √((d : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  refine ⟨r / (2 * √(d + 1)), by positivity, ?_, fun y hy ↦ ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · set e := r / (2 * √((d : ℝ) + 1)) with he
    have he0 : 0 < e := by positivity
    refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
    have h1 : ‖y‖ ^ 2 ≤ d * e ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_card_nsmul _ _ (e ^ 2) fun i _ ↦ ?_).trans (by simp)
      rw [Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' (hy i).1.le (hy i).2.le
    have h2 : e ^ 2 * (4 * (d + 1)) = r ^ 2 := by
      rw [he, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
    nlinarith [sq_nonneg e, pow_pos hr 2]

/-! ### The boundary chart -/

variable (gM ι τ) in
/-- **A future boundary chart around `p`** (2312.07443, Proposition 2.1 and the lines after it, `:328–356`): a smooth chart `ψ : Ũ → ]-ε₀, ε₀[ × ]-ε₁, ε₁[^d` of `M`, `ψ(p) = 0`, `|g̃_{μν} - m_{μν}| < δ`, and
a Lipschitz `f : ]-ε₁, ε₁[^d → ]-ε₀, ε₀[` such that

* `below`, (2.2): the points under the graph of `f` are in `ι(I⁺(Σ, N))`; `orientation`: there `∂/∂x₀` is future-directed for the time orientation of `N`;
* `graph`, (2.3): the points of the graph are in `∂⁺ι(N)`;
* `achronal`: no timelike curve of `Ũ` has both ends on the graph;
* `stays_below`, (2.4) for timelike curves: if the end with the greater `x₀` of a timelike curve of `Ũ` is under the graph, so is the other; whatever the direction of the parameter.

`Σ` is a set `S` of points of `N`. -/
structure IsFutureBoundaryChart (S : Set N) (δ ε₀ ε₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : OpenPartialHomeomorph M (CoordSpace d)) (p : M) : Prop where
  pos₀ : 0 < ε₀
  pos₁ : 0 < ε₁
  mem_source : p ∈ ψ.source
  apply_eq_zero : ψ p = 0
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, CoordSpace d) ∞ ψ ψ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E') ∞ ψ.symm ψ.target
  mem_target : ∀ x, x ∈ ψ.target ↔ x 0 ∈ Ioo (-ε₀) ε₀ ∧ spacePart d x ∈ spaceCube d ε₁
  near : ∀ x ∈ ψ.target, ∀ μ ν, |gM.components ψ x μ ν - minkowskiMatrix d μ ν| < δ
  lipschitz : ∃ K, LipschitzOnWith K f (spaceCube d ε₁)
  mem_Ioo : ∀ y ∈ spaceCube d ε₁, f y ∈ Ioo (-ε₀) ε₀
  zero : f 0 = 0
  below : ∀ x ∈ ψ.target, x 0 < f (spacePart d x) → ∃ q, (∃ z ∈ S, τ.causality.lt ⊤ z q) ∧ ι q = ψ.symm x
  orientation : ∀ q, ι q ∈ ψ.source → ψ (ι q) 0 < f (spacePart d (ψ (ι q))) →
    gM.form (ι q) (chartVector (E := E') ψ (ψ (ι q)) (stdVec 0)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι q (τ.field q) : E') < 0
  graph : ∀ x ∈ ψ.target, x 0 = f (spacePart d x) → ψ.symm x ∈ τ.futureBoundary gM ι
  achronal : ∀ c : ℝ → M, gM.IsPiecewiseTimelikeCurve ∞ (Icc 0 1) c → MapsTo c (Icc 0 1) ψ.source → ψ (c 0) 0 = f (spacePart d (ψ (c 0))) → ψ (c 1) 0 ≠ f (spacePart d (ψ (c 1)))
  stays_below : ∀ c : ℝ → M, gM.IsPiecewiseTimelikeCurve ∞ (Icc 0 1) c → MapsTo c (Icc 0 1) ψ.source →
    (ψ (c 0) 0 < ψ (c 1) 0 → ψ (c 1) 0 < f (spacePart d (ψ (c 1))) → ψ (c 0) 0 < f (spacePart d (ψ (c 0)))) ∧
      (ψ (c 1) 0 < ψ (c 0) 0 → ψ (c 0) 0 < f (spacePart d (ψ (c 0))) → ψ (c 1) 0 < f (spacePart d (ψ (c 1))))

section Construction

variable {ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)} {σ : TimeOrientation (gM.restrict (chartDomain φ))} {S : Set N}

/-- `(s, y)`, a map to the coordinate space. -/
private abbrev fp (z : ℝ × EuclideanSpace ℝ (Fin d)) : CoordSpace d := flowPoint z.1 z.2

private theorem fp_seg (x y : ℝ × EuclideanSpace ℝ (Fin d)) (t : ℝ) : (fp (x + t • (y - x)) : CoordSpace d) = fp x + t • (fp y - fp x) := by
  ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [fp]

private theorem fp_sub_mem {x y : ℝ × EuclideanSpace ℝ (Fin d)} (h : y - x ∈ slopeCone (33 / 50)) : (fp y - fp x : CoordSpace d) ∈ conePlus d (5 / 6) := by
  have h1 : (fp y - fp x : CoordSpace d) 0 = y.1 - x.1 := rfl
  refine mem_conePlus_56_of_le (by rw [h1]; exact h.1) ?_
  rw [h1, map_sub, spacePart_flowPoint, spacePart_flowPoint]; exact h.2

private theorem norm_fp_sub_le (x : ℝ × EuclideanSpace ℝ (Fin d)) (s : ℝ) : ‖(fp x - s • stdVec 0 : CoordSpace d)‖ ≤ |x.1 - s| + ‖x.2‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h0 : (fp x - s • stdVec 0 : CoordSpace d) 0 = x.1 - s := by simp [fp]
  have h1 : spacePart d (fp x - s • stdVec 0 : CoordSpace d) = x.2 := by rw [map_sub, map_smul, spacePart_stdVec_zero, spacePart_flowPoint]; simp
  rw [norm_sq_eq_spacePart, h0, h1, ← sq_abs (x.1 - s)]
  nlinarith [abs_nonneg (x.1 - s), norm_nonneg x.2]

variable (X : τ.IsExtensionOfClass gM l k ι) (hφ : gM.IsNearMinkowskiChart ∞ (coneDelta d) ε φ) (hσ : TimeOrientation.IsChartOrientation φ σ) (hS : Preperfect S) (hSm : τ.IsMetOnce ∞ S)
include X hφ hσ hS hSm

/-- **The chart gives a sweep**, on a box `]-ε₀, ε₀[ × B` of the coordinates whose bottom is in `ι(I⁺(Σ))`. -/
theorem isSweep_of_chart {ε₀ s₀ : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Convex ℝ B) (hs₀ : s₀ ∈ Ioo (-ε₀) ε₀)
    (hbox : ∀ z ∈ Ioo (-ε₀) ε₀ ×ˢ B, fp z ∈ coordBox d ε) (hslab : ∀ s ∈ Ioc (-ε₀) s₀, ∀ y ∈ B, fp (s, y) ∈ futureTrace ι τ ε φ σ S) :
    IsSweep (33 / 50) ε₀ s₀ B (fp ⁻¹' futureTrace ι τ ε φ σ S) (fp ⁻¹' rangeTrace ι ε φ) where
  slope_nonneg := by norm_num
  convex := hB
  subset := fun _ hz ↦ futureTrace_subset hz
  isOpen := (isOpen_rangeTrace X hφ).preimage continuous_flowPoint₂
  bottom := hs₀
  slab := hslab
  transport x hx y hy hxy hxP hall := by
    obtain ⟨δ, hδ, h1⟩ := exists_segment_curve hφ hσ (hbox x hx) (hbox y hy) (fp_sub_mem hxy)
    have h2 := mem_futureTrace_of_curve X hφ hσ hδ (fun t ht ↦ by rw [(h1 t ht).1, ← fp_seg]; exact (hall t ht).2) (by rw [(h1 0 (by simp)).2]; simpa using hxP) 1 (by simp)
    rw [(h1 1 (by simp)).2] at h2
    simpa using h2
  closed_down x hx y hy hxy hall := by
    obtain ⟨δ, hδ, h1⟩ := exists_segment_curve hφ hσ (hbox x hx) (hbox y hy) (fp_sub_mem hxy)
    have h2 := mem_range_of_curve X hφ hσ hS hSm hδ fun t ht ↦ by rw [(h1 t (Ioc_subset_Icc_self ht)).2, ← fp_seg]; exact hall t ht
    rw [(h1 0 (by simp)).1] at h2
    exact ⟨hbox x hx, by simpa using h2⟩

variable {ε₀ s₀ : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))} (h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ B) (hbox : ∀ z ∈ Ioo (-ε₀) ε₀ ×ˢ B, fp z ∈ coordBox d ε)
  (h : IsSweep (33 / 50) ε₀ s₀ B (fp ⁻¹' futureTrace ι τ ε φ σ S) (fp ⁻¹' rangeTrace ι ε φ)) (h0 : φ.symm 0 ∉ range ι)
  (hlt : ∀ y ∈ B, graphFun ε₀ B (fp ⁻¹' futureTrace ι τ ε φ σ S) y < ε₀)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N] X hφ hσ hS hSm in
private theorem zero_notMem (h0 : φ.symm 0 ∉ range ι) : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) ∉ (fp ⁻¹' rangeTrace ι ε φ : Set _) := fun h1 ↦ h0 (by
  have h2 := h1.2
  have e : (fp ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) : CoordSpace d) = 0 := by ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [fp]
  rwa [e] at h2)

include h0B h h0 hlt

/-- **A future timelike curve of the box that ends under the graph starts under the graph**: otherwise, at the last time it is on the graph, `mem_range_of_curve` puts a point of the graph in `ι(N)`. -/
theorem below_of_lt {V : Opens (chartDomain φ)} (hV : ∀ q ∈ V, φ q 0 ∈ Ioo (-ε₀) ε₀ ∧ spacePart d (φ q) ∈ B) {q r : chartDomain φ} (hqr : σ.causality.lt V q r)
    (hr : φ r 0 < graphFun ε₀ B (fp ⁻¹' futureTrace ι τ ε φ σ S) (spacePart d (φ r))) : φ q 0 < graphFun ε₀ B (fp ⁻¹' futureTrace ι τ ε φ σ S) (spacePart d (φ q)) := by
  haveI := X.setting.smooth
  haveI := X.setting.t2
  haveI := X.setting.finiteDimensional
  have hc : (0 : ℝ) < 33 / 50 := by norm_num
  have h0' := zero_notMem (ε := ε) h0
  set f := graphFun ε₀ B (fp ⁻¹' futureTrace ι τ ε φ σ S) with hf
  by_contra hq
  push Not at hq
  obtain ⟨δ, hδ, hδV, rfl, rfl⟩ := (TimeOrientation.causality_lt_iff_exists_curveOn_Icc (n := ∞) inf_ne_zero zero_lt_one).1 hqr
  have hφc : ContinuousOn (fun t ↦ φ (δ t)) (Icc 0 1) :=
    φ.continuousOn.comp (continuous_subtype_val.comp_continuousOn (hδ.continuousOn inf_ne_zero)) fun t _ ↦ (δ t).2
  have hgc : ContinuousOn (fun t ↦ φ (δ t) 0 - f (spacePart d (φ (δ t)))) (Icc 0 1) :=
    ((by fun_prop : Continuous fun x : CoordSpace d ↦ x 0).comp_continuousOn hφc).sub
      ((h.lipschitzOnWith_graphFun hc h0B h0').continuousOn.comp ((spacePart d).continuous.comp_continuousOn hφc) fun t ht ↦ (hV _ (hδV ht)).2)
  -- the last time on or over the graph
  have hT : IsCompact (Icc (0 : ℝ) 1 ∩ (fun t ↦ φ (δ t) 0 - f (spacePart d (φ (δ t)))) ⁻¹' Ici 0) := isCompact_Icc.of_isClosed_subset (hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t, ⟨ht, htg⟩, hmax⟩ := hT.exists_isGreatest ⟨0, by simp, sub_nonneg.2 hq⟩
  have htg : 0 ≤ φ (δ t) 0 - f (spacePart d (φ (δ t))) := htg
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun e ↦ by rw [e] at htg; linarith
  have hafter : ∀ u ∈ Ioc t 1, φ (δ u) 0 < f (spacePart d (φ (δ u))) := fun u hu ↦ by
    by_contra h1
    exact absurd (hmax ⟨⟨ht.1.trans hu.1.le, hu.2⟩, sub_nonneg.2 (not_lt.1 h1)⟩) (not_le.2 hu.1)
  have heq : φ (δ t) 0 = f (spacePart d (φ (δ t))) := by
    refine le_antisymm (sub_nonpos.1 ?_) (sub_nonneg.1 htg)
    have h1 : ContinuousWithinAt (fun t ↦ φ (δ t) 0 - f (spacePart d (φ (δ t)))) (Ioc t 1) t := (hgc t ht).mono fun u hu ↦ ⟨ht.1.trans hu.1.le, hu.2⟩
    have h2 : t ∈ closure (Ioc t 1) := by rw [closure_Ioc ht1.ne]; exact left_mem_Icc.2 ht1.le
    exact closure_minimal (s := Iio (0 : ℝ)) (t := Iic 0) Iio_subset_Iic_self isClosed_Iic (h1.mem_closure h2 fun u hu ↦ sub_neg.2 (hafter u hu))
  -- the rest of the curve, over `[0, 1]`
  have hk : 0 < 1 - t := sub_pos.2 ht1
  have hδ' := (hδ.mono (Icc_subset_Icc_left ht.1) ordConnected_Icc).comp_affine inf_ne_zero hk t
  have e : (fun u : ℝ ↦ (1 - t) * u + t) ⁻¹' Icc t 1 = Icc 0 1 := by
    ext u; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  rw [e] at hδ'
  have h3 := mem_range_of_curve X hφ hσ hS hSm hδ' fun u hu ↦ by
    have hu' : (1 - t) * u + t ∈ Ioc t 1 := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have h4 := hV _ (hδV ⟨ht.1.trans hu'.1.le, hu'.2⟩)
    have h5 := (h.mem_lowerRegion_iff hc h0B h0' h4.2 h4.1.1 (hlt _ h4.2)).2 (hafter _ hu')
    have h6 : fp (φ (δ ((1 - t) * u + t)) 0, spacePart d (φ (δ ((1 - t) * u + t)))) ∈ futureTrace ι τ ε φ σ S := h5.2 _ ⟨h4.1.1, le_rfl⟩
    rwa [show fp (φ (δ ((1 - t) * u + t)) 0, spacePart d (φ (δ ((1 - t) * u + t)))) = φ (δ ((1 - t) * u + t)) from flowPoint_spacePart _] at h6
  rw [mul_zero, zero_add] at h3
  have h4 := hV _ (hδV ht)
  refine h.graph_notMem hc h0B h0' h4.2 (hlt _ h4.2) ?_
  rw [← hf, ← heq]
  change fp (φ (δ t) 0, spacePart d (φ (δ t))) ∈ rangeTrace ι ε φ
  rw [show fp (φ (δ t) 0, spacePart d (φ (δ t))) = φ (δ t) from flowPoint_spacePart _]
  exact ⟨hφ.mem_target.1 (φ.map_source (δ t).2), by rw [φ.left_inv (δ t).2]; exact h3⟩

/-- **The graph is achronal** in the box: a point of the graph is not in the past of another. -/
theorem not_lt_of_graph {V : Opens (chartDomain φ)} (hV : ∀ q, q ∈ V ↔ φ q 0 ∈ Ioo (-ε₀) ε₀ ∧ spacePart d (φ q) ∈ B) {q r : chartDomain φ}
    (hq : φ q 0 = graphFun ε₀ B (fp ⁻¹' futureTrace ι τ ε φ σ S) (spacePart d (φ q))) (hr : φ r 0 = graphFun ε₀ B (fp ⁻¹' futureTrace ι τ ε φ σ S) (spacePart d (φ r))) :
    ¬ σ.causality.lt V q r := fun hqr ↦ by
  -- `r` is moved down a bit
  have hrV := σ.causality.lt_mem_right hqr
  have h1 := σ.causality.isOpen_lt_right V q
  have hrt := φ.map_source r.2
  have hcont : Tendsto (fun u : ℝ ↦ φ r - u • stdVec 0) (𝓝 0) (𝓝 (φ r)) := by
    have := (by fun_prop : Continuous fun u : ℝ ↦ φ r - u • stdVec 0).tendsto 0
    simpa using this
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 h1
  have hrO : r.1 ∈ O := by have : r ∈ Subtype.val ⁻¹' O := hOe ▸ hqr; exact this
  have h2 : ∀ᶠ u in 𝓝[>] (0 : ℝ), φ r - u • stdVec 0 ∈ φ.target ∧ φ.symm (φ r - u • stdVec 0) ∈ O := by
    have h3 : ∀ᶠ x in 𝓝 (φ r), x ∈ φ.target := φ.open_target.mem_nhds hrt
    have h4 : ∀ᶠ x in 𝓝 (φ r), φ.symm x ∈ O := (φ.continuousAt_symm hrt).eventually (hO.mem_nhds (by rwa [φ.left_inv r.2]))
    exact (hcont.mono_left nhdsWithin_le_nhds).eventually (h3.and h4)
  obtain ⟨u, ⟨h3, h4⟩, hu⟩ := (h2.and self_mem_nhdsWithin).exists
  have hu : 0 < u := hu
  let r' : chartDomain φ := ⟨φ.symm (φ r - u • stdVec 0), φ.map_target h3⟩
  have h5 : σ.causality.lt V q r' := by have : r' ∈ {y | σ.causality.lt V q y} := hOe ▸ h4; exact this
  have e1 : φ r' = φ r - u • stdVec 0 := φ.right_inv h3
  have e2 : φ r' 0 = φ r 0 - u := by rw [e1]; simp
  have e3 : spacePart d (φ r') = spacePart d (φ r) := by rw [e1, map_sub, map_smul, spacePart_stdVec_zero]; simp
  have h6 := below_of_lt X hφ hσ hS hSm h0B h h0 hlt (fun q hq ↦ (hV q).1 hq) h5 (by rw [e2, e3, ← hr]; linarith)
  exact absurd hq h6.ne

include hbox in
omit hS hSm in
/-- **The graph is in `∂⁺ι(N)`** ((2.4) of 1711.11380, « immediate »): a point of the graph is not in `ι(N)`, and the vertical line below it is a timelike curve of `ι(N)`. -/
theorem graph_mem_futureBoundary {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ B) : φ.symm (flowPoint (graphFun ε₀ B (fp ⁻¹' futureTrace ι τ ε φ σ S) y) y) ∈ τ.futureBoundary gM ι := by
  haveI := X.setting.smooth
  have hc : (0 : ℝ) < 33 / 50 := by norm_num
  have h0' := zero_notMem (ε := ε) h0
  have hf1 := hlt y hy
  have hf2 := h.bottom.1.trans_le (h.le_graphFun hc h0B h0' hy)
  have hno := h.graph_notMem hc h0B h0' hy hf1
  have hlow : ∀ s, -ε₀ < s → s < graphFun ε₀ B (fp ⁻¹' futureTrace ι τ ε φ σ S) y → fp (s, y) ∈ futureTrace ι τ ε φ σ S := fun s h1 h2 ↦
    (h.mem_lowerRegion_of_lt hy h1 h2).2 s ⟨h1, le_rfl⟩
  set f := graphFun ε₀ B (fp ⁻¹' futureTrace ι τ ε φ σ S) y with hf
  have hx1 : fp (f, y) ∈ coordBox d ε := hbox _ ⟨⟨hf2, hf1⟩, hy⟩
  have hno : φ.symm (flowPoint f y) ∉ range ι := fun h1 ↦ hno ⟨hx1, h1⟩
  set η := (ε₀ + f) / 2 with hη
  have hη0 : 0 < η := by linarith
  have hx0 : fp (f - η, y) ∈ coordBox d ε := hbox _ ⟨⟨by change -ε₀ < f - η; linarith, by change f - η < ε₀; linarith⟩, hy⟩
  obtain ⟨δ, hδ, hδe⟩ := exists_segment_curve hφ hσ hx0 hx1 (fp_sub_mem (x := (f - η, y)) (y := (f, y)) ⟨by change 0 < f - (f - η); linarith, by
    change ‖y - y‖ ≤ 33 / 50 * (f - (f - η)); rw [sub_self, norm_zero]; linarith⟩)
  have hseg : ∀ t : ℝ, (fp (f - η, y) : CoordSpace d) + t • (fp (f, y) - fp (f - η, y)) = fp (f - η + t * η, y) := fun t ↦ by
    rw [← fp_seg]
    exact congrArg fp (Prod.ext (by change f - η + t * (f - (f - η)) = f - η + t * η; ring) (by change y + t • (y - y) = y; simp))
  have hP : ∀ t ∈ Ico (0 : ℝ) 1, φ (δ t) ∈ futureTrace ι τ ε φ σ S := fun t ht ↦ by
    rw [(hδe t (Ico_subset_Icc_self ht)).2, hseg]
    exact hlow _ (by nlinarith [ht.1]) (by nlinarith [ht.2])
  have i0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := by simp
  have hr : ∀ t ∈ Ico (0 : ℝ) 1, (δ t).1 ∈ range ι := fun t ht ↦ by
    have := (futureTrace_subset (hP t ht)).2; rwa [φ.left_inv (δ t).2] at this
  obtain ⟨-, q, hq, -, hqe⟩ := hP 0 i0
  rw [φ.left_inv (δ 0).2] at hqe
  obtain ⟨c, hcc, -, hce⟩ := exists_lift_of_agree X hφ hσ ordConnected_Ico ⟨0, i0, 1 / 2, by norm_num, by norm_num⟩ (hδ.mono Ico_subset_Icc_self ordConnected_Ico) hr hq i0 hqe
  have hI1 : (fun s : ℝ ↦ s + 1) ⁻¹' Icc 0 1 = Icc (-1) 0 := by ext s; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hI2 : (fun s : ℝ ↦ s + 1) ⁻¹' Ico 0 1 = Ico (-1) 0 := by ext s; simp only [mem_preimage, mem_Ico]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hδ1 := hδ.comp_add inf_ne_zero 1
  have hc1 := hcc.comp_add inf_ne_zero 1
  rw [hI1] at hδ1; rw [hI2] at hc1
  have e1 : (δ 1).1 = φ.symm (flowPoint f y) := by
    rw [(hδe 1 (by simp)).1, hseg]
    rw [show f - η + 1 * η = f by ring]
  have hT : gM.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) fun s ↦ (δ (s + 1)).1 :=
    ((Metric.isPiecewiseTimelikeCurve_iff σ inf_ne_zero).2 ⟨⟨-1, by norm_num, 0, by norm_num, by norm_num⟩, .inl hδ1⟩).opens_val
  refine ⟨?_, fun s ↦ (δ (s + 1)).1, ?_, hT, by simp only [zero_add]; exact e1, fun s ↦ c (s + 1),
    (TimeOrientation.isFutureDirectedCurve_iff inf_ne_zero).2 ⟨⟨-1, by norm_num, -1 / 2, by norm_num, by norm_num⟩, hc1⟩,
    fun s hs ↦ (hce (s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.symm⟩
  · rw [X.isOpenEmbedding.isOpen_range.frontier_eq]
    refine ⟨?_, hno⟩
    have h1 := (continuous_subtype_val.comp_continuousOn (hδ.continuousOn inf_ne_zero)) 1 (by simp)
    have h2 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by rw [closure_Ico zero_ne_one]; simp
    rw [← e1]
    exact (h1.mono Ico_subset_Icc_self).mem_closure h2 hr
  · have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') ∞ (fun s : ℝ ↦ φ.symm (fp (f - η, y) + (s + 1) • (fp (f, y) - fp (f - η, y)))) (Icc (-1) 0) :=
      hφ.contMDiffOn_symm.comp (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) fun s hs ↦
        hφ.mem_target.2 ((convex_coordBox d ε).add_smul_sub_mem hx0 hx1 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact h1.congr fun s hs ↦ (hδe (s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1

end Construction

/-! ### Existence -/

section Existence

variable {S : Set N}

/-- **The time orientations agree along the curve that defines the boundary point**: `γ` is future-directed in `N`, and in the chart it is `s ↦ (s, 0)`. -/
theorem axis_mem_agreeSet {ε κ : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)} {σ : TimeOrientation (gM.restrict (chartDomain φ))} {γ : ℝ → N} (X : τ.IsExtensionOfClass gM l k ι)
    (hφ : gM.IsNearMinkowskiChart ∞ (coneDelta d) ε φ) (hσ : TimeOrientation.IsChartOrientation φ σ) (hκ : 0 < κ) (hγ : τ.IsPiecewiseTimelike ∞ (Ico (-1) 0) γ)
    (hax : ∀ s ∈ Ioo (-ε) 0, κ * s ∈ Ico (-1 : ℝ) 0 ∧ ι (γ (κ * s)) ∈ φ.source ∧ φ (ι (γ (κ * s))) = s • stdVec 0) {s : ℝ} (hs : s ∈ Ioo (-ε) 0) :
    γ (κ * s) ∈ TimeOrientation.agreeSet ι τ σ := by
  have hι := X.isIsometricMap
  refine (TimeOrientation.mem_agreeSet_or (σ := σ) hι (hax s hs).2.1).resolve_right fun h ↦ ?_
  have hs' : s / 2 ∈ Ioo (-ε) 0 := ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩
  have hsub : ∀ x ∈ Icc (κ * s) (κ * (s / 2)), x / κ ∈ Ioo (-ε) 0 ∧ κ * (x / κ) = x := fun x hx ↦ by
    have e : κ * (x / κ) = x := by field_simp
    refine ⟨⟨hs.1.trans_le ?_, lt_of_le_of_lt ?_ hs'.2⟩, e⟩
    · rw [le_div_iff₀ hκ]; linarith [hx.1]
    · rw [div_le_iff₀ hκ]; linarith [hx.2]
  have hIsub : Icc (κ * s) (κ * (s / 2)) ⊆ Ico (-1) 0 := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hsub x hx
    exact h2 ▸ (hax _ h1).1
  have hlt : κ * s < κ * (s / 2) := by nlinarith [hs.2]
  have hS : γ '' Icc (κ * s) (κ * (s / 2)) ⊆ TimeOrientation.agreeSet ι τ σ.reverse :=
    TimeOrientation.subset_agreeSet hι (isPreconnected_Icc.image γ ((hγ.continuousOn inf_ne_zero).mono hIsub))
      (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨h1, h2⟩ := hsub x hx
        exact h2 ▸ (hax _ h1).2.1)
      (mem_image_of_mem γ (left_mem_Icc.2 hlt.le)) h
  have h1 : τ.causality.lt ⟨_, TimeOrientation.isOpen_agreeSet (τ := τ) (σ := σ.reverse) hι⟩ (γ (κ * s)) (γ (κ * (s / 2))) :=
    (hγ.mono hIsub ordConnected_Icc).lt_of_lt inf_ne_zero (fun x hx ↦ hS (mem_image_of_mem γ hx)) (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
  have h2 := TimeOrientation.lt_of_lt_agreeSet hι (σ := σ.reverse) subset_rfl h1 (hax s hs).2.1 (hax _ hs').2.1
  rw [TimeOrientation.reverse_lt_iff] at h2
  have h3 := hσ.coord_lt hφ h2
  simp only [(hax s hs).2.2, (hax _ hs').2.2, PiLp.smul_apply, smul_eq_mul] at h3
  simp at h3
  linarith [hs.2]

/-- Where the time orientations agree, `∂/∂x₀` and the image of the orienting vector of `N` are in the same half of the cone. -/
theorem val_chartVector_neg {φ : OpenPartialHomeomorph M (CoordSpace d)} {σ : TimeOrientation (gM.restrict (chartDomain φ))} (X : τ.IsExtensionOfClass gM l k ι)
    (hσ : TimeOrientation.IsChartOrientation φ σ) {q : N} (hq : q ∈ TimeOrientation.agreeSet ι τ σ) :
    gM.form (ι q) (chartVector (E := E') φ (φ (ι q)) (stdVec 0)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι q (τ.field q) : E') < 0 := by
  obtain ⟨hU, h1⟩ := hq
  have h2 := hσ ⟨ι q, hU⟩
  have h3 := (X.isIsometricMap.isCausalVector_iff.2 (τ.isFutureTimelike_field q).isFutureCausal.1)
  exact (gM.restrict (chartDomain φ)).val_neg_of_val_neg (x := ⟨ι q, hU⟩) (t := σ.field ⟨ι q, hU⟩) (t' := (chartVector (E := E') φ (φ (ι q)) (stdVec 0) : E'))
    (v := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι q (τ.field q) : E')) (σ.timelike _) h2.1 h2.2 h3 h1

/-- **Sbierski 1711.11380, Proposition 2.2, and 2312.07443, Proposition 2.1**, for the future boundary. `ι : N → M` is an extension, `S` a set of points of `N` met exactly once by every inextendible timelike curve,
without isolated point (a Cauchy hypersurface), `p ∈ ∂⁺ι(N)`. For every `δ > 0` and every neighbourhood `O` of `p` there are `ε₀ > 0` and `r > 0` such that for every `ε₁ ≤ r` there is a future boundary chart
around `p` onto `]-ε₀, ε₀[ × ]-ε₁, ε₁[^d`, with domain in `O`. The metrics are only continuous. -/
theorem exists_isFutureBoundaryChart (X : τ.IsExtensionOfClass gM l k ι) (hd : finrank ℝ E' = d + 1) (hS : Preperfect S) (hSm : τ.IsMetOnce ∞ S) {p : M} (hp : p ∈ τ.futureBoundary gM ι)
    {δ : ℝ} (hδ : 0 < δ) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ ε₀ > 0, ∃ r > 0, ∀ ε₁ ∈ Ioc 0 r, ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : OpenPartialHomeomorph M (CoordSpace d)),
      IsFutureBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p ∧ ψ.source ⊆ O := by
  haveI := X.setting.smooth
  haveI := X.setting.t2
  haveI := X.setting.finiteDimensional
  haveI := X.setting_source.smooth
  haveI := X.setting_source.t2
  haveI := X.setting_source.finiteDimensional
  haveI := X.setting_source.secondCountable
  haveI : LocallyCompactSpace N := by
    haveI : ProperSpace E := FiniteDimensional.proper ℝ E
    exact ChartedSpace.locallyCompactSpace E N
  have hιc := X.isEmbedding.continuous
  obtain ⟨hpf, γ', -, hγ't, rfl, γ, hγ, hγe⟩ := hp
  rw [X.isOpenEmbedding.isOpen_range.frontier_eq] at hpf
  have hγ1 := ((TimeOrientation.isFutureDirectedCurve_iff inf_ne_zero).1 hγ).2
  -- the chart along the curve
  obtain ⟨κ, hκ, hch⟩ := Metric.sbierski_lemma_2_4 hd gM (n := ⊤) (by simp) hγ't
  obtain ⟨ε, φ, hφ', hφO, hps, hp0, hax, -, -⟩ := hch (min δ (coneDelta d)) (lt_min hδ (coneDelta_pos d)) O hO
  have hφ : gM.IsNearMinkowskiChart ∞ (coneDelta d) ε φ := hφ'.of_le (min_le_right _ _)
  have hφδ : gM.IsNearMinkowskiChart ∞ δ ε φ := hφ'.of_le (min_le_left _ _)
  have hε : 0 < ε := hφ.pos
  obtain ⟨σ, hσ⟩ := TimeOrientation.exists_isChartOrientation inf_ne_zero hφ
  have hax' : ∀ s ∈ Ioo (-ε) 0, κ * s ∈ Ico (-1 : ℝ) 0 ∧ ι (γ (κ * s)) ∈ φ.source ∧ φ (ι (γ (κ * s))) = s • stdVec 0 := fun s hs ↦ by
    obtain ⟨h1, h2, h3⟩ := hax s ⟨hs.1, hs.2.le⟩
    have h4 : κ * s ∈ Ico (-1 : ℝ) 0 := ⟨h1.1, mul_neg_of_pos_of_neg hκ hs.2⟩
    rw [hγe h4] at h2 h3
    exact ⟨h4, h2, h3⟩
  -- a time at which the curve is in `I⁺(S)`
  obtain ⟨t₀, ht₀, z, hz, hzt⟩ := hSm.exists_mem_future hS hγ1 (fun q hq ↦ hpf.2 ⟨q, by
      have h1 : Tendsto γ' (𝓝[<] 0) (𝓝 (γ' 0)) := by
        have := (hγ't.piecewise.continuousOn inf_ne_zero ordConnected_Icc 0 (by norm_num)).mono (Ico_subset_Icc_self : Ico (-1 : ℝ) 0 ⊆ Icc (-1) 0)
        rwa [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsLT (by norm_num)] at this
      have h2 : Tendsto γ' (𝓝[<] 0) (𝓝 (ι q)) := fun O hO ↦ by
        obtain ⟨t, ht, h5⟩ := hq _ (hιc.continuousAt hO)
        change ∀ᶠ s in 𝓝[<] (0 : ℝ), γ' s ∈ O
        filter_upwards [Ico_mem_nhdsLT ht.2] with s hs
        have hs' : s ∈ Ico (-1 : ℝ) 0 := ⟨ht.1.trans hs.1, hs.2⟩
        rw [hγe hs']; exact h5 s hs' hs.1
      exact tendsto_nhds_unique h2 h1⟩) (fun t ht ↦ ⟨t / 2, ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩, by linarith [ht.2]⟩) ⟨-1, by norm_num⟩
  have hpast : ∀ s ∈ Ioo (-ε) 0, t₀ < κ * s → (s • stdVec 0 : CoordSpace d) ∈ futureTrace ι τ ε φ σ S := fun s hs hts ↦ by
    obtain ⟨h1, h2, h3⟩ := hax' s hs
    refine ⟨h3 ▸ hφ.mem_target.1 (φ.map_source h2), γ (κ * s), axis_mem_agreeSet X hφ hσ hκ hγ1 hax' hs,
      ⟨z, hz, τ.causality.lt_trans hzt (hγ1.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) ht₀ h1 hts)⟩, by rw [← h3, φ.left_inv h2]⟩
  obtain ⟨s₀, hs₀1, hs₀2⟩ := exists_between (max_lt (neg_neg_of_pos hε) (div_neg_of_neg_of_pos ht₀.2 hκ) : max (-ε) (t₀ / κ) < 0)
  have hs₀ε : -ε < s₀ := (le_max_left _ _).trans_lt hs₀1
  have hs₀t : t₀ < κ * s₀ := by have := (le_max_right (-ε) (t₀ / κ)).trans_lt hs₀1; rwa [div_lt_iff₀' hκ] at this
  -- a ball about `(s₀, 0)` in the trace of `ι(I⁺(S))`
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (isOpen_futureTrace X hφ) _ (hpast s₀ ⟨hs₀ε, hs₀2⟩ hs₀t)
  set η' := min η (ε + s₀) with hη'
  have hη'0 : 0 < η' := lt_min hη (by linarith)
  have hη'1 : η' ≤ η := min_le_left _ _
  have hη'2 : η' ≤ ε + s₀ := min_le_right _ _
  set ε₀ := -s₀ + η' / 2 with hε₀
  have hε₀0 : 0 < ε₀ := by linarith
  have hε₀ε : ε₀ < ε := by linarith
  obtain ⟨r, hr, hrr, hcube⟩ := exists_spaceCube_norm_lt d (lt_min (half_pos hη'0) (by positivity : 0 < 33 / 100 * ε₀))
  refine ⟨ε₀, hε₀0, r, hr, fun ε₁ hε₁ ↦ ?_⟩
  have hsubc : spaceCube d ε₁ ⊆ spaceCube d r := fun y hy i ↦ ⟨by linarith [(hy i).1, hε₁.2], by linarith [(hy i).2, hε₁.2]⟩
  set B := spaceCube d ε₁ with hB
  have hBn1 : ∀ y ∈ B, ‖y‖ < η' / 2 := fun y hy ↦ (hcube y (hsubc hy)).trans_le (min_le_left _ _)
  have hBn2 : ∀ y ∈ B, ‖y‖ < 33 / 100 * ε₀ := fun y hy ↦ (hcube y (hsubc hy)).trans_le (min_le_right _ _)
  have h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ B := fun i ↦ by simpa using hε₁.1
  have hbox : ∀ z ∈ Ioo (-ε₀) ε₀ ×ˢ B, fp z ∈ coordBox d ε := fun z hz ↦ by
    refine Fin.cases ⟨by change -ε < z.1; linarith [hz.1.1], by change z.1 < ε; linarith [hz.1.2]⟩ fun i ↦ ?_
    have h1 : |z.2 i| ≤ ‖z.2‖ := by simpa using PiLp.norm_apply_le z.2 i
    have := abs_lt.1 (h1.trans_lt ((hBn2 _ hz.2).trans (by linarith : 33 / 100 * ε₀ < ε)))
    exact this
  have hslab : ∀ s ∈ Ioc (-ε₀) s₀, ∀ y ∈ B, fp (s, y) ∈ futureTrace ι τ ε φ σ S := fun s hs y hy ↦ hball (by
    rw [mem_ball_iff_norm]
    refine (norm_fp_sub_le (s, y) s₀).trans_lt ?_
    have h1 : |s - s₀| < η' / 2 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    linarith [hBn1 y hy])
  have h := isSweep_of_chart X hφ hσ hS hSm (convex_spaceCube d ε₁) ⟨by linarith, by linarith⟩ hbox hslab
  have hc : (0 : ℝ) < 33 / 50 := by norm_num
  have h0 : φ.symm 0 ∉ range ι := by rw [← hp0, φ.left_inv hps]; exact hpf.2
  have h0' := zero_notMem (ε := ε) h0
  set P : Set (ℝ × EuclideanSpace ℝ (Fin d)) := fp ⁻¹' futureTrace ι τ ε φ σ S with hP
  set f := graphFun ε₀ B P with hf
  have hlt : ∀ y ∈ B, f y < ε₀ := fun y hy ↦ (h.graphFun_le hc h0B h0' hy).trans_lt (by rw [div_lt_iff₀ hc]; linarith [hBn2 y hy])
  have hgt : ∀ y ∈ B, -ε₀ < f y := fun y hy ↦ h.bottom.1.trans_le (h.le_graphFun hc h0B h0' hy)
  -- the restricted chart
  set T : Set (CoordSpace d) := {x | x 0 ∈ Ioo (-ε₀) ε₀ ∧ spacePart d x ∈ B} with hT
  have hTo : IsOpen T := (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : CoordSpace d ↦ x 0)).inter ((isOpen_spaceCube d ε₁).preimage (spacePart d).continuous)
  let ψ : OpenPartialHomeomorph M (CoordSpace d) := (φ.symm.restrOpen T hTo).symm
  have ht : ψ.target = φ.target ∩ T := rfl
  have hmt : ∀ x, x ∈ ψ.target ↔ x 0 ∈ Ioo (-ε₀) ε₀ ∧ spacePart d x ∈ B := fun x ↦ by
    rw [ht]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨hφ.mem_target.2 ?_, h⟩⟩
    have := hbox (x 0, spacePart d x) h
    rwa [show fp (x 0, spacePart d x) = x from flowPoint_spacePart x] at this
  have hsource : ∀ q ∈ φ.source, φ q ∈ T → q ∈ ψ.source := fun q hq h ↦ by
    have h1 := ψ.map_target (show φ q ∈ ψ.target from ⟨φ.map_source hq, h⟩)
    rwa [show ψ.symm (φ q) = q from φ.left_inv hq] at h1
  have hsub : ψ.source ⊆ φ.source := fun q hq ↦ by
    have h1 : φ.symm (ψ q) = q := ψ.left_inv hq
    rw [← h1]; exact φ.map_target (ψ.map_source hq).1
  have hsT : ∀ q ∈ ψ.source, φ q ∈ T := fun q hq ↦ (ψ.map_source hq).2
  -- under the graph
  have hbelow : ∀ x ∈ ψ.target, x 0 < f (spacePart d x) → x ∈ futureTrace ι τ ε φ σ S := fun x hx hxf ↦ by
    obtain ⟨h1, h2⟩ := (hmt x).1 hx
    have h3 : fp (x 0, spacePart d x) ∈ futureTrace ι τ ε φ σ S := (h.mem_lowerRegion_of_lt h2 h1.1 hxf).2 _ ⟨h1.1, le_rfl⟩
    rwa [show fp (x 0, spacePart d x) = x from flowPoint_spacePart x] at h3
  let V : Opens (chartDomain φ) := ⟨{q | φ q ∈ T}, by
    have h1 : Continuous fun q : chartDomain φ ↦ φ q := φ.continuousOn.comp_continuous continuous_subtype_val fun q ↦ q.2
    exact hTo.preimage h1⟩
  -- a timelike curve of `Ũ` over `[0, 1]`, by its ends
  have hends : ∀ c : ℝ → M, gM.IsPiecewiseTimelikeCurve ∞ (Icc 0 1) c → MapsTo c (Icc 0 1) ψ.source → ∃ (q q' : chartDomain φ), q.1 = c 0 ∧ q'.1 = c 1 ∧ (σ.causality.lt V q q' ∨ σ.causality.lt V q' q) := by
    intro c hcT hcm
    classical
    have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    let c' : ℝ → chartDomain φ := fun t ↦ if ht : c t ∈ φ.source then ⟨c t, ht⟩ else ⟨c 0, hsub (hcm i0)⟩
    have hc' : ∀ t ∈ Icc (0 : ℝ) 1, (c' t).1 = c t := fun t ht ↦ congrArg Subtype.val (dif_pos (hsub (hcm ht)))
    have hV' : MapsTo c' (Icc 0 1) V := fun t ht ↦ by
      change φ (c' t).1 ∈ T; rw [hc' t ht]; exact hsT _ (hcm ht)
    refine ⟨c' 0, c' 1, hc' 0 i0, hc' 1 i1, ?_⟩
    rcases ((Metric.isPiecewiseTimelikeCurve_iff σ inf_ne_zero).1 (hcT.lift_opens hc')).2 with h1 | h1
    · exact .inl (h1.lt_of_lt inf_ne_zero hV' i0 i1 zero_lt_one)
    · have h2 := h1.lt_of_lt inf_ne_zero hV' i0 i1 zero_lt_one
      rw [TimeOrientation.reverse_causality] at h2
      exact .inr h2
  refine ⟨f, ψ, ⟨hε₀0, hε₁.1, ?_, hp0, hφ.contMDiffOn.mono hsub, hφ.contMDiffOn_symm.mono fun x hx ↦ hx.1, hmt, fun x hx ↦ hφδ.near x (hφ.mem_target.1 hx.1),
    ⟨_, h.lipschitzOnWith_graphFun hc h0B h0'⟩, fun y hy ↦ ⟨hgt y hy, hlt y hy⟩, ?_, fun x hx hxf ↦ ?_, fun q hq hqf ↦ ?_, fun x hx hxf ↦ ?_, fun c hcT hcm h1 h2 ↦ ?_, fun c hcT hcm ↦ ?_⟩, hsub.trans hφO⟩
  · exact hsource _ hps (by rw [hp0]; exact ⟨⟨by simpa using hε₀0, by simpa using hε₀0⟩, by simpa using h0B⟩)
  · -- `f 0 = 0`
    refine le_antisymm (by simpa using h.graphFun_le hc h0B h0' h0B) (le_of_forall_lt_imp_le_of_dense fun s hs ↦ ?_)
    rcases le_or_gt s s₀ with h1 | h1
    · exact h1.trans (h.le_graphFun hc h0B h0' h0B)
    · refine le_csSup (h.bddAbove hc h0B h0') ⟨⟨⟨by change -ε₀ < s; linarith [h.bottom.1], by change s < ε₀; linarith⟩, h0B⟩, fun u hu ↦ ?_⟩
      rcases le_or_gt u s₀ with h2 | h2
      · exact hslab u ⟨hu.1, h2⟩ 0 h0B
      · have hu2 : u ≤ s := hu.2
        have h3 := hpast u ⟨by linarith, by linarith⟩ (hs₀t.trans (mul_lt_mul_of_pos_left h2 hκ))
        have e : (fp (u, (0 : EuclideanSpace ℝ (Fin d))) : CoordSpace d) = u • stdVec 0 := by
          ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [fp, Fin.succ_ne_zero]
        rw [← e] at h3; exact h3
  · obtain ⟨-, q, -, h2, h3⟩ := hbelow x hx hxf
    exact ⟨q, h2, h3⟩
  · obtain ⟨-, q', h1, -, h3⟩ := hbelow _ (ψ.map_source hq) hqf
    have h4 : q' = q := X.isEmbedding.injective (h3.trans (ψ.left_inv hq))
    exact val_chartVector_neg X hσ (h4 ▸ h1)
  · have h1 := graph_mem_futureBoundary X hφ hσ h0B hbox h h0 hlt ((hmt x).1 hx).2
    rw [← hP, ← hf, ← hxf, flowPoint_spacePart] at h1
    exact h1
  · obtain ⟨q, q', e1, e2, h3⟩ := hends c hcT hcm
    have h1 : φ q 0 = f (spacePart d (φ q)) := by rw [e1]; exact h1
    have h2 : φ q' 0 = f (spacePart d (φ q')) := by rw [e2]; exact h2
    rcases h3 with h3 | h3
    · exact not_lt_of_graph X hφ hσ hS hSm h0B h h0 hlt (V := V) (fun _ ↦ Iff.rfl) h1 h2 h3
    · exact not_lt_of_graph X hφ hσ hS hSm h0B h h0 hlt (V := V) (fun _ ↦ Iff.rfl) h2 h1 h3
  · obtain ⟨q, q', e1, e2, h3⟩ := hends c hcT hcm
    have hb := fun {q q' : chartDomain φ} ↦ below_of_lt X hφ hσ hS hSm h0B h h0 hlt (V := V) (fun _ hq ↦ hq) (q := q) (r := q')
    refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
    · have h1 : φ q 0 < φ q' 0 := by rw [e1, e2]; exact h1
      have h2 : φ q' 0 < f (spacePart d (φ q')) := by rw [e2]; exact h2
      have h4 := hb (h3.resolve_right fun h4 ↦ lt_asymm h1 (hσ.coord_lt hφ h4)) h2
      rw [e1] at h4; exact h4
    · have h1 : φ q' 0 < φ q 0 := by rw [e1, e2]; exact h1
      have h2 : φ q 0 < f (spacePart d (φ q)) := by rw [e1]; exact h2
      have h4 := hb (h3.resolve_left fun h4 ↦ lt_asymm h1 (hσ.coord_lt hφ h4)) h2
      rw [e2] at h4; exact h4

end Existence

end Lorentz
