import Lorentz.PastBoundaryChart.Geometry
import Causal.FlrwTwoCausalities

/-!
# Every past boundary point has ETT's past boundary chart

Programme target T-loc-c0-past-boundary-chart (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`.

* `IsPastBoundaryChart.data`: the fields of `Causal.Causality.PastBoundaryChartData` for the chart of Proposition 2.1.
* **`exists_pastBoundaryChartData`**: for an extension `ι : N → M`, `S` a set met exactly once by every inextendible timelike curve, and `p ∈ ∂⁻ι(N)`: a chart `Ũ` in a given neighbourhood of `p`, a causality `C'`, the data, and
  the conditions of `Causal.not_pastBoundaryChartData_of_isOpenEmbedding` and of `Causal.not_pastBoundaryChartData_of_isOpenEmbedding_of_frontier`. The curve of the data is a smooth timelike curve of `N` after its start.
* **`pastBoundary_eq_empty`**: so the past boundary is empty for a spacetime with the hypotheses on `N` of the abstract theorem.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `(M, g)` globally hyperbolic, `g ∈ C²` (`:328–329`) | a set `S` without isolated points, met exactly once by every inextendible timelike curve, piecewise smooth; a Cauchy hypersurface is one. The regularity of `g` is not used |
| `d ≥ 1` | from `dim ≥ 2`, a field of `IsExtensionOfClass` |
| the time orientation of `Ũ` by `∂/∂x₀` (`:348–349`) | `C'` is its causality; none of `M` is asked |
| Theorem 1.5: Proposition 3.1, future one-connected; Proposition 3.6, (A) and (B) | hypotheses of `pastBoundary_eq_empty`, on `N` only; with them, `N` causal |

## SCOPE (disclosed)

* Future one-connectedness is a hypothesis of `pastBoundary_eq_empty`, in ETT's sense, for chronal curves; Sbierski's is for piecewise smooth timelike curves (`Lorentz.ChronalPolygons` compares them). No FLRW spacetime is here.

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
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN} {d : ℕ} {S : Set N} {δ ε₀ ε₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {ψ : OpenPartialHomeomorph M (CoordSpace d)} {p : M} {σ : TimeOrientation (gM.restrict (chartDomain ψ))}

private theorem inf_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-- `ι(N)`, an open set of `M`. -/
def TimeOrientation.IsExtensionOfClass.rangeOpens (X : τ.IsExtensionOfClass gM l k ι) : Opens M := ⟨range ι, X.isOpenEmbedding.isOpen_range⟩

namespace IsPastBoundaryChart

/-- **The past boundary chart as ETT's data** (`Causal.Causality.PastBoundaryChartData`), for the causality of the chart, `∂/∂x₀` future-directed: the inside is `Ũ_>`, the curve is `t ↦ (t ε₀/2, 0)`. -/
def data [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M] (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p) (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ) (hd : 0 < d)
    (X : τ.IsExtensionOfClass gM l k ι) (hr : ∀ y ∈ spaceCube d ε₁, ‖y‖ ≤ 297 / 1000 * ε₀) :
    σ.ambientCausality.PastBoundaryChartData X.rangeOpens (chartDomain ψ) p := by
  have hε₀ := h.pos₀
  have hε₁ := h.pos₁
  have h0c : (0 : EuclideanSpace ℝ (Fin d)) ∈ spaceCube d ε₁ := fun i ↦ by simpa using hε₁
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t * (ε₀ / 2) ∈ Ioo (-ε₀) ε₀ := fun t ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, ψ (ψ.symm (flowPoint (t * (ε₀ / 2)) (0 : EuclideanSpace ℝ (Fin d)))) = flowPoint (t * (ε₀ / 2)) (0 : EuclideanSpace ℝ (Fin d)) := fun t ht ↦ ψ.right_inv (h.flowPoint_mem (hmem t ht) h0c)
  exact
  { mem := h.mem_source
    not_mem := h.p_notMem X
    inside := h.aboveGraph
    inside_le := fun q hq ↦ ⟨h.aboveGraph_subset_range hq, hq.1⟩
    futureClosed := fun x hx y hy ↦ Causal.Precausality.mem_Iplus_singleton.2 (h.lt_aboveGraph hδ hσ hx (Causal.Precausality.mem_Iplus_singleton.1 hy))
    curve := fun t ↦ ψ.symm (flowPoint (t * (ε₀ / 2)) (0 : EuclideanSpace ℝ (Fin d)))
    chronalCurveOn := by
      have h1 := h.exists_vertical hδ hσ (a := 0) (b := ε₀ / 2) ⟨by linarith, hε₀⟩ ⟨by linarith, by linarith⟩ (by linarith) h0c
      obtain ⟨c, hc, hce⟩ := h1
      refine Causal.CurveOn.congr (chronalCurveOn_ambient hc) fun t ht ↦ ?_
      rw [(hce t ht).1, zero_add, sub_zero]
    curve_zero := by
      have e : (flowPoint (0 * (ε₀ / 2)) (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) = ψ p := by
        rw [h.apply_eq_zero, zero_mul]; ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
      rw [e, ψ.left_inv h.mem_source]
    curve_mem := fun t ht ↦ by
      have ht' := Ioc_subset_Icc_self ht
      refine ⟨ψ.map_target (h.flowPoint_mem (hmem t ht') h0c), ?_⟩
      rw [hval t ht', spacePart_flowPoint, h.zero]
      exact mul_pos ht.1 (by linarith)
    s₀ := min (1 / 2) (ε₁ / (2 * ε₀))
    s₀_mem := ⟨by positivity, (min_le_left _ _).trans_lt (by norm_num)⟩
    isCompact_closure := by
      have hs : 0 < min (1 / 2) (ε₁ / (2 * ε₀)) := by positivity
      refine (h.isCompact_closure_diamond hδ hσ (mul_pos hs (by linarith)) ?_ ?_).1
      · nlinarith [min_le_left (1 / 2) (ε₁ / (2 * ε₀))]
      · have h1 : min (1 / 2) (ε₁ / (2 * ε₀)) * ε₀ ≤ ε₁ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hε₀.le).trans (by field_simp; exact le_rfl)
        nlinarith
    closure_subset := by
      have hs : 0 < min (1 / 2) (ε₁ / (2 * ε₀)) := by positivity
      refine (h.isCompact_closure_diamond hδ hσ (mul_pos hs (by linarith)) ?_ ?_).2
      · nlinarith [min_le_left (1 / 2) (ε₁ / (2 * ε₀))]
      · have h1 : min (1 / 2) (ε₁ / (2 * ε₀)) * ε₀ ≤ ε₁ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hε₀.le).trans (by field_simp; exact le_rfl)
        nlinarith
    avoid := fun K hK hKU ↦ by
      obtain ⟨c, hc, h0, h1, h2⟩ := h.exists_avoiding hδ hσ hd X hr hK hKU
      refine ⟨fun t ↦ (c t).1, chronalCurveOn_ambient hc, h0, h1, ?_⟩
      change σ.ambientCausality.lt (chartDomain ψ) (ψ.symm (flowPoint (1 * (ε₀ / 2)) (0 : EuclideanSpace ℝ (Fin d)))) (c 1).1
      rwa [one_mul] }

end IsPastBoundaryChart

/-- **Every past boundary point has ETT's past boundary chart**, for the causality `C'` of a chart `Ũ` of the extension, with no time orientation of the extension, and with what the theorem for two causalities
(`Causal.not_pastBoundaryChartData_of_isOpenEmbedding` and its form with the frontier, `Causal.FlrwTwoCausalities`) asks: the chronologies of `N` and of `C'` agree inside; the frontier of the inside misses `ι(N)`
in `Ũ`; the inside is future closed for `N` in `Ũ`. Moreover the curve of the data, after its start, is a smooth timelike curve of `N`. -/
theorem exists_pastBoundaryChartData (X : τ.IsExtensionOfClass gM l k ι) (hS : Preperfect S) (hSm : τ.IsMetOnce ∞ S) (hp : p ∈ τ.pastBoundary gM ι) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ (Ũ : Opens M) (C' : Causal.Causality M) (D : C'.PastBoundaryChartData ⟨range ι, X.isOpenEmbedding.isOpen_range⟩ Ũ p), (Ũ : Set M) ⊆ O ∧
      (∀ U : Opens M, U ≤ D.inside → ∀ x y : N, τ.causality.lt (Causal.preimageOpens X.isOpenEmbedding.continuous U) x y ↔ C'.lt U (ι x) (ι y)) ∧
      (∀ x : N, ι x ∈ Ũ → ι x ∉ frontier (D.inside : Set M)) ∧
      (∀ x y : N, ι x ∈ D.inside → τ.causality.lt (Causal.preimageOpens X.isOpenEmbedding.continuous Ũ) x y → ι y ∈ D.inside) ∧
      ∃ γ : ℝ → N, τ.IsPiecewiseTimelike ∞ (Ioc 0 1) γ ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ι (γ t) = D.curve t := by
  haveI := X.setting.smooth
  haveI := X.setting.t2
  haveI := X.setting.finiteDimensional
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E' = d + 1 := Nat.exists_eq_succ_of_ne_zero (by have := X.setting.two_le_finrank; omega)
  have hd0 : 0 < d := by have := X.setting.two_le_finrank; omega
  obtain ⟨ε₀, hε₀, r, hr, hch⟩ := exists_isPastBoundaryChart X hd hS hSm hp (coneDelta_pos d) hO
  obtain ⟨r', hr', -, hcube⟩ := exists_spaceCube_norm_lt d (by positivity : 0 < 297 / 1000 * ε₀)
  obtain ⟨f, ψ, h, hψO⟩ := hch (min r r') ⟨lt_min hr hr', min_le_left _ _⟩
  have hrn : ∀ y ∈ spaceCube d (min r r'), ‖y‖ ≤ 297 / 1000 * ε₀ := fun y hy ↦
    (hcube y fun i ↦ ⟨by linarith [(hy i).1, min_le_right r r'], by linarith [(hy i).2, min_le_right r r']⟩).le
  obtain ⟨σ, hσ⟩ := (h.isNearChart le_rfl).exists_isChartOrientation
  let D := h.data le_rfl hσ hd0 X hrn
  have hfr : ∀ x : N, ι x ∈ chartDomain ψ → ι x ∉ frontier (D.inside : Set M) := fun x hx ↦ h.notMem_frontier X x hx
  refine ⟨chartDomain ψ, σ.ambientCausality, D, hψO, fun U hU x y ↦ h.lt_iff hσ X hU x y, hfr, fun x y hx hxy ↦ ?_, ?_⟩
  · -- a connected curve of `ι(N) ∩ Ũ` does not cross the frontier
    obtain ⟨c, hc, hc0, hc1⟩ := ((τ.causality_causallyArcConnected _ le_top x y).2).1 hxy
    have hcc : ContinuousOn (fun t ↦ ι (c t)) (Icc 0 1) := X.isEmbedding.continuous.comp_continuousOn (Causal.CurveOn.continuousOn τ.causality.isRelFamily_lt hc)
    have hconn : IsPreconnected ((fun t ↦ ι (c t)) '' Icc (0 : ℝ) 1) := isPreconnected_Icc.image _ hcc
    by_contra hy
    have hDo := D.inside.isOpen
    obtain ⟨_, -, h1, h2⟩ := hconn (D.inside : Set M) (closure (D.inside : Set M))ᶜ hDo isClosed_closure.isOpen_compl (by
      rintro _ ⟨t, ht, rfl⟩
      by_contra h3
      rw [mem_union, not_or, notMem_compl_iff] at h3
      exact hfr (c t) (hc.mem t ht) (hDo.frontier_eq ▸ ⟨h3.2, h3.1⟩)) ⟨ι (c 0), ⟨0, by simp, rfl⟩, by rw [hc0]; exact hx⟩ ⟨ι (c 1), ⟨1, by simp, rfl⟩, fun h3 ↦ by
        have h4 : ι (c 1) ∈ frontier (D.inside : Set M) := hDo.frontier_eq ▸ ⟨h3, by rw [hc1]; exact hy⟩
        exact hfr (c 1) (hc.mem 1 (by simp)) h4⟩
    exact h2 (subset_closure h1)
  · -- the vertical line in `N`
    have h0c : (0 : EuclideanSpace ℝ (Fin d)) ∈ spaceCube d (min r r') := fun i ↦ by simpa using h.pos₁
    obtain ⟨c, hc, hce⟩ := h.exists_vertical le_rfl hσ (a := 0) (b := ε₀ / 2) ⟨by linarith, hε₀⟩ ⟨by linarith, by linarith⟩ (by linarith) h0c
    have hcD : ∀ t ∈ Icc (0 : ℝ) 1, (c t).1 = D.curve t := fun t ht ↦ by
      rw [(hce t ht).1, zero_add, sub_zero]; rfl
    have hr : ∀ t ∈ Ioc (0 : ℝ) 1, (c t).1 ∈ range ι := fun t ht ↦ by
      rw [hcD t (Ioc_subset_Icc_self ht)]; exact h.aboveGraph_subset_range (D.curve_mem t ht)
    have hT : gM.IsPiecewiseTimelikeCurve ∞ (Ioc 0 1) fun t ↦ (c t).1 :=
      ((Metric.isPiecewiseTimelikeCurve_iff σ inf_ne_zero).2 ⟨⟨1 / 2, by norm_num, 1, by norm_num, by norm_num⟩, .inl (hc.mono Ioc_subset_Icc_self ordConnected_Ioc)⟩).opens_val
    haveI := X.setting_source.smooth
    haveI := X.setting_source.finiteDimensional
    obtain ⟨γ, hγ, hγe⟩ := X.isIsometricMap.exists_lift X.finrank_eq X.isEmbedding.injective inf_ne_zero X.contMDiff hT hr
    have hγe : ∀ t ∈ Ioc (0 : ℝ) 1, ι (γ t) = (c t).1 := fun t ht ↦ (hγe ht).symm
    refine ⟨γ, ((Metric.isPiecewiseTimelikeCurve_iff τ inf_ne_zero).1 hγ).2.resolve_right fun h1 ↦ ?_, fun t ht ↦ (hγe t ht).trans (hcD t (Ioc_subset_Icc_self ht))⟩
    -- the direction
    have i1 : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
    have i2 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
    let A : Opens N := Causal.preimageOpens X.isOpenEmbedding.continuous h.aboveGraph
    have hA : MapsTo γ (Ioc 0 1) A := fun t ht ↦ by
      change ι (γ t) ∈ h.aboveGraph; rw [hγe t ht, hcD t (Ioc_subset_Icc_self ht)]; exact D.curve_mem t ht
    have h2 := h1.lt_of_lt inf_ne_zero (W := A) hA i1 i2 (by norm_num)
    rw [TimeOrientation.reverse_causality] at h2
    have h3 := (h.lt_iff hσ X le_rfl _ _).1 (h2 : τ.causality.lt A (γ 1) (γ (1 / 2)))
    obtain ⟨ha, hb, h4⟩ := (ambient_lt_iff h.aboveGraph_le).1 h3
    have h5 := (h.isNearChart le_rfl).coord_lt hσ h4
    have h6 := (h.isNearChart le_rfl).coord_lt hσ (hc.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1) (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1) (by norm_num))
    simp only [hγe _ i1, hγe _ i2] at h5
    exact lt_asymm h5 h6

/-- **The past boundary is empty** for a spacetime `N` that is future one-connected in ETT's sense, causal, with (A) the futures along a past-inextensible chronal curve cover `N` and (B) the past of every point contains a
Cauchy surface: the abstract form of 2312.07443, Theorem 1.5, applied to every extension with a metric of class C^k. -/
theorem pastBoundary_eq_empty (X : τ.IsExtensionOfClass gM l k ι) (hS : Preperfect S) (hSm : τ.IsMetOnce ∞ S) (hfoc : τ.causality.FutureOneConnected) (hcaus : τ.causality.IsCausal)
    (hA : ∀ (I : Set ℝ) (γ : ℝ → N), τ.causality.PastInextensible ⊤ I γ → (∀ a ∈ I, ∀ b ∈ I, τ.causality.ChronalCurveOn ⊤ γ a b) → ⋃ t ∈ I, τ.causality.Iplus ⊤ {γ t} = univ)
    (hB : ∀ x : N, ∃ S : Set N, τ.causality.IsCauchySurface S ∧ S ⊆ τ.causality.Iminus ⊤ {x}) : τ.pastBoundary gM ι = ∅ := by
  haveI := X.setting.t2
  haveI := X.setting.secondCountable
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨Ũ, C', D, -, h1, h2, -, -⟩ := exists_pastBoundaryChartData X hS hSm hp univ_mem
  exact Causal.not_pastBoundaryChartData_of_isOpenEmbedding_of_frontier X.isOpenEmbedding τ.causality_causallyArcConnected hfoc hcaus hA hB D h1 h2

end Lorentz
