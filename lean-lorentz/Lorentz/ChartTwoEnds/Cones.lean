import Lorentz.PastBoundaryChart
import Lorentz.BoundaryDifferentiable
import Lorentz.AmbientReading

/-!
# The cones of a boundary chart, for `≤` and for the tangents of a space-like graph

Programme target T-loc-c0-chart-two-ends (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`.

* `IsNearChart.eq_or_sub_mem_conePlus_of_le`: the outer cone for `≤` of the chart. `PastBoundaryChart.ConvexChart` has it for `≪`.
* `IsNearChart.isTimelike_of_sq_le`: `39 |x'|² ≤ 25 x₀²` is enough for a vector to be time-like; so a vector that is not has `|x₀| < √2 |x'|`, the slope of (4.14) (`:1343–1347`).
* `IsPastBoundaryChart.ambient_lt_of_cone`: two points of the chart in the inner cone are related. `ambient_le_iff`, `IsPastBoundaryChart.le_iff`: `≤` of `N` and of the chart agree over the graph.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

private theorem inf_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-- A vector of the outer cone `C⁺_{5/8}` has slope less than `5/4`. -/
theorem norm_spacePart_lt_of_mem_conePlus {d : ℕ} {x : CoordSpace d} (h : x ∈ conePlus d (5 / 8)) : 0 < x 0 ∧ ‖spacePart d x‖ < 5 / 4 * x 0 := by
  have h1 := (mem_conePlus (by norm_num)).1 h
  have h0 : 0 < x 0 := (by positivity : (0 : ℝ) ≤ 5 / 8 * ‖x‖).trans_lt h1
  refine ⟨h0, lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_⟩
  have h2 : (5 / 8 * ‖x‖) ^ 2 < x 0 ^ 2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  rw [mul_pow, norm_sq_eq_spacePart] at h2
  nlinarith

namespace IsNearChart

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {d : ℕ} {ψ : OpenPartialHomeomorph M (CoordSpace d)} (h : IsNearChart g ψ)
include h

/-- **The outer cone for `≤`**: `p ≤ q` in the domain gives `p = q` or `ψ(q) - ψ(p) ∈ C⁺_{5/8}`. -/
theorem eq_or_sub_mem_conePlus_of_le {σ : TimeOrientation (g.restrict (chartDomain ψ))} (hσ : TimeOrientation.IsChartOrientation ψ σ) {V : Opens (chartDomain ψ)} {p q : chartDomain ψ}
    (hpq : σ.causality.le V p q) : p = q ∨ ψ q - ψ p ∈ conePlus d (5 / 8) := by
  have key : ∀ {a b : chartDomain ψ}, σ.CausalStep V a b → ψ b - ψ a ∈ conePlus d (5 / 8) := by
    rintro a b ⟨γ, hγ⟩
    have h' := h.chartOn a
    obtain ⟨Y, hY⟩ := TimeOrientation.IsArc.exists_chart (P := fun v ↦ σ.IsFutureCausal v) inf_ne_zero h'.contMDiffOn h'.contMDiffOn_symm
      (fun q _ ↦ by rw [mem_chartDomain, chartOn_source]; trivial) hγ
    have h1 := sub_mem_conePlus_of_hasDerivWithinAt (by norm_num) (fun t ht ↦ (hY t ht).1) fun t ht ↦
      h'.mem_conePlus_of_isFutureCausal (by rw [chartOn_target]; exact ψ.map_source (γ t).2) (h.isFutureChart_chartOn hσ a (ψ.map_source (γ t).2)) (hY t ht).2
    rw [hγ.source, hγ.target] at h1
    exact h1
  rcases hpq with ⟨h1, -⟩ | h1
  · exact .inl h1
  · right
    induction h1 with
    | single h1 => exact key h1
    | tail _ h1 ih =>
      have := conePlus_add (by norm_num) (key h1) ih
      rwa [sub_add_sub_cancel] at this

/-- **A steep vector is time-like**: `39 |x'|² ≤ 25 x₀²`, `X ≠ 0`. The slope `5/√39 ≈ 0.80` is larger than the one of `C⁺_{5/6}`. -/
theorem isTimelike_of_sq_le {x X : CoordSpace d} (hx : x ∈ ψ.target) (hX : X ≠ 0) (hle : 39 * ‖spacePart d X‖ ^ 2 ≤ 25 * X 0 ^ 2) : g.IsTimelike (chartVector (E := E) ψ x X) := by
  obtain ⟨ρ, χ, h1, h2⟩ := h.exists_translate hx
  have h0 := zero_mem_coordBox (d := d) h1.pos
  obtain ⟨-, h3, h4⟩ := h2 0 h0
  have h5 := (abs_lt.1 (h1.abs_sub_lt h0 hX)).2
  rw [coneDelta_mul, norm_sq_eq_spacePart] at h5
  have h5' : g.IsTimelike (chartVector (E := E) χ 0 X) := by unfold Metric.IsTimelike; nlinarith
  have h6 := tangentBundle_mk_eq (E := E) (M := M) h3 (h4 X)
  rw [add_zero] at h6
  exact (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ g.IsTimelike p.2) h6).mp h5'

/-- **The slope of (4.14)**: a vector that is not time-like has `|x₀| < √2 |x'|`. -/
theorem abs_lt_of_not_isTimelike {x X : CoordSpace d} (hx : x ∈ ψ.target) (hX : X ≠ 0) (hle : ¬ g.IsTimelike (chartVector (E := E) ψ x X)) : |X 0| < √2 * ‖spacePart d X‖ := by
  have h1 : 25 * X 0 ^ 2 < 39 * ‖spacePart d X‖ ^ 2 := not_le.1 fun h1 ↦ hle (h.isTimelike_of_sq_le hx hX h1)
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg ‖spacePart d X‖]

end IsNearChart

section Chart

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN} {d : ℕ} {S : Set N} {δ ε₀ ε₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {ψ : OpenPartialHomeomorph M (CoordSpace d)} {p : M} {σ : TimeOrientation (gM.restrict (chartDomain ψ))}

/-- `≤` of the chart on an open set `U` of its domain, for the causality carried to `M`. -/
theorem ambient_le_iff {U : Opens M} (hU : U ≤ chartDomain ψ) {a b : M} : σ.ambientCausality.le U a b ↔
    ∃ (ha : a ∈ chartDomain ψ) (hb : b ∈ chartDomain ψ), σ.causality.le (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ chartDomain ψ))) U) ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · intro h
    have ha := hU (σ.ambientCausality.le_mem_left h)
    have hb := hU (σ.ambientCausality.le_mem_right h)
    exact ⟨ha, hb, (σ.ambientCausality_le_iff hU ⟨a, ha⟩ ⟨b, hb⟩).1 h⟩
  · rintro ⟨ha, hb, h⟩
    exact (σ.ambientCausality_le_iff hU ⟨a, ha⟩ ⟨b, hb⟩).2 h

/-- The outer cone for `≤` of the causality carried to `M`, for points given by their coordinates. -/
theorem IsNearChart.eq_or_cone_of_ambient_le (h : IsNearChart gM ψ) (hσ : TimeOrientation.IsChartOrientation ψ σ) {U : Opens M} (hU : U ≤ chartDomain ψ) {a b : M}
    (hab : σ.ambientCausality.le U a b) : a = b ∨ 0 < ψ b 0 - ψ a 0 ∧ ‖spacePart d (ψ b) - spacePart d (ψ a)‖ < 5 / 4 * (ψ b 0 - ψ a 0) := by
  obtain ⟨ha, hb, h1⟩ := (ambient_le_iff hU).1 hab
  rcases h.eq_or_sub_mem_conePlus_of_le hσ h1 with h2 | h2
  · exact .inl (congrArg Subtype.val h2)
  · right; simpa [map_sub] using norm_spacePart_lt_of_mem_conePlus h2

namespace IsPastBoundaryChart

variable (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p)
include h

/-- The image of the chart is convex. -/
theorem convex_target : Convex ℝ ψ.target := by
  intro x hx y hy a b ha hb hab
  rw [h.mem_target] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · simpa using convex_Ioo (-ε₀) ε₀ hx.1 hy.1 ha hb hab
  · rw [map_add, map_smul, map_smul]; exact convex_spaceCube d ε₁ hx.2 hy.2 ha hb hab

variable (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ)
include hδ hσ

/-- **The segment between two points of the image in the inner cone**, a smooth future time-like curve of the chart. -/
theorem exists_curve_of_cone {x y : CoordSpace d} (hx : x ∈ ψ.target) (hy : y ∈ ψ.target) (h0 : 0 < y 0 - x 0) (hc : ‖spacePart d y - spacePart d x‖ ≤ 33 / 50 * (y 0 - x 0)) :
    ∃ c : ℝ → chartDomain ψ, σ.IsPiecewiseTimelike ∞ (Icc 0 1) c ∧ ∀ t ∈ Icc (0 : ℝ) 1, (c t).1 = ψ.symm (x + t • (y - x)) ∧ ψ (c t) = x + t • (y - x) :=
  (h.isNearChart hδ).exists_segment hσ (mem_conePlus_56_of_le (by simpa using h0) (by simpa [map_sub] using hc)) fun _ ht ↦ h.convex_target.add_smul_sub_mem hx hy ht

/-- **The inner cone**: two points of the image, one in the inner cone of the other, are related in the chart. -/
theorem ambient_lt_of_cone {x y : CoordSpace d} (hx : x ∈ ψ.target) (hy : y ∈ ψ.target) (h0 : 0 < y 0 - x 0) (hc : ‖spacePart d y - spacePart d x‖ ≤ 33 / 50 * (y 0 - x 0)) :
    σ.ambientCausality.lt (chartDomain ψ) (ψ.symm x) (ψ.symm y) := by
  obtain ⟨c, hc, he⟩ := h.exists_curve_of_cone hδ hσ hx hy h0 hc
  have h1 := (chronalCurveOn_ambient hc).lt_of_lt le_rfl zero_lt_one le_rfl
  simpa [(he 0 (by simp)).1, (he 1 (by simp)).1] using h1

omit hδ in
/-- **`≤` of `N` and of the chart agree over the graph**, on every open set (`IsPastBoundaryChart.lt_iff` is for `≪`). -/
theorem le_iff (X : τ.IsExtensionOfClass gM l k ι) {U : Opens M} (hU : U ≤ h.aboveGraph) (x y : N) :
    τ.causality.le (Causal.preimageOpens X.isEmbedding.continuous U) x y ↔ σ.ambientCausality.le U (ι x) (ι y) := by
  haveI := X.setting_source.finiteDimensional
  haveI := X.setting.finiteDimensional
  let A : Opens N := Causal.preimageOpens X.isEmbedding.continuous h.aboveGraph
  have hAU : ∀ n ∈ A, ι n ∈ chartDomain ψ := fun n hn ↦ hn.1
  have hκ := X.isIsometricMap.opensMap hAU
  have ho : (τ.restrict A).PreservesTimeOrientation σ (opensMap ι hAU) := fun n ↦ by
    have hd := (mfderiv_opens_val_comp (hκ.contMDiff.mdifferentiable one_ne_zero n) (τ.field n.1)).symm.trans
      (mfderiv_comp_opens_val (X.isIsometricMap.contMDiff.mdifferentiable one_ne_zero n.1) (τ.field n.1))
    have h1 : (gM.restrict (chartDomain ψ)).form ⟨ι n, hAU n n.2⟩ (σ.field ⟨ι n, hAU n n.2⟩) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι n.1 (τ.field n.1) : E') < 0 := (h.mem_agreeSet hσ X n.2).2
    rw [← hd] at h1
    exact h1
  have hinj : Injective (opensMap ι hAU) := fun a b hab ↦ Subtype.ext (X.isEmbedding.injective (congrArg Subtype.val hab))
  have hUA : Causal.preimageOpens X.isEmbedding.continuous U ≤ A := fun n hn ↦ hU hn
  have himg : ((Causal.preimageOpens (continuous_subtype_val (p := (· ∈ chartDomain ψ))) U : Opens (chartDomain ψ)) : Set (chartDomain ψ)) =
      opensMap ι hAU '' (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ A))) (Causal.preimageOpens X.isEmbedding.continuous U) : Opens A) := by
    ext q
    constructor
    · intro hq
      obtain ⟨n, hn⟩ := h.aboveGraph_subset_range (hU hq)
      have hnU : ι n ∈ U := by rw [hn]; exact hq
      exact ⟨⟨n, hU hnU⟩, hnU, Subtype.ext hn⟩
    · rintro ⟨n, hn, rfl⟩; exact hn
  have key : ∀ (hx : x ∈ A) (hy : y ∈ A), τ.causality.le (Causal.preimageOpens X.isEmbedding.continuous U) x y ↔ σ.ambientCausality.le U (ι x) (ι y) := fun hx hy ↦
    (τ.precausality_le_iff_restrict A hUA ⟨x, hx⟩ ⟨y, hy⟩).trans ((hκ.rel_iff X.finrank_eq ho hinj himg).1.trans
      (σ.ambientCausality_le_iff (hU.trans h.aboveGraph_le) ⟨ι x, hx.1⟩ ⟨ι y, hy.1⟩).symm)
  exact ⟨fun h1 ↦ (key (hUA (τ.causality.le_mem_left h1)) (hUA (τ.causality.le_mem_right h1))).1 h1,
    fun h1 ↦ (key (hU (σ.ambientCausality.le_mem_left h1)) (hU (σ.ambientCausality.le_mem_right h1))).2 h1⟩

end IsPastBoundaryChart

end Chart

end Lorentz
