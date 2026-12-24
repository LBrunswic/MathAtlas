import Lorentz.ChartTwoEnds
import Lorentz.FlrwHyperbolicNull
import Lorentz.FlrwHyperbolicDistance
import Lorentz.FlrwHyperbolicTifs

/-!
# The proof of Theorem 1.6 put together (Sbierski 2312.07443, § 4.2)

Programme target T-loc-flrw-hyperbolic-inextendible (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, `:1152–1384` of
`references/sbierski/text/sbierski2023c.txt`, a text extraction.

* **`pastBoundary_eq_empty_of_long_slices`**: Steps 1, 2 and 3 for any spacetime with a Cauchy time function `T`. If the curves of `{T = t} ∖ J⁻(q)` that join two past-inextendible time-like curves, whose futures are not one in the
  other, become long for `t → 0`, then no extension has a past boundary point.
* **`WarpedProduct.flrwHyp_isPastCkInextendible`**: `K = -1`, `a` continuous, any class of the extension. The long slices are Propositions 3.8 and 3.13.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. The first theorem was written with the audit of T-loc-c0-chart-two-ends.
-/

open Set Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v' w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN} {T : N → ℝ}

/-- **The abstract form of the proof of Theorem 1.6.** `N` has a Cauchy time function `T`, dimension at least three, is future one-connected and globally hyperbolic with push-up, and in it `x ≤_U y` and `x ≪ y` give `x ≪_U y` for every
open `U` (`hnull`, for Proposition 3.11). `H` stands for Propositions 3.8 and 3.13: two future time-like curves over `]0, 1]` without past end point, the unions of whose futures are not one in the other, are joined in
`{T = t} ∖ J⁻(q)` only by smooth curves whose length is as large as one wants for `t` small. Then no extension of `N` has a past boundary point. -/
theorem pastBoundary_eq_empty_of_long_slices (X : τ.IsExtensionOfClass gM l k ι) (hd2 : 3 ≤ finrank ℝ E) (hT : τ.IsCauchyTime T) (hfoc : τ.causality.FutureOneConnected) (hG : τ.causality.GloballyHyperbolic) (hpu : τ.causality.PushUp)
    (hnull : ∀ (U : TopologicalSpace.Opens N) (x y : N), τ.causality.le U x y → τ.causality.lt ⊤ x y → τ.causality.lt U x y)
    (H : ∀ (γ₁ γ₂ : ℝ → N) (q : N), τ.IsPiecewiseTimelike ∞ (Ioc 0 1) γ₁ → τ.IsPiecewiseTimelike ∞ (Ioc 0 1) γ₂ → (∀ x, ¬ IsPastEnd (Ioc 0 1) γ₁ x) → (∀ x, ¬ IsPastEnd (Ioc 0 1) γ₂ x) →
      (¬ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ₁ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ₂ t}) → (¬ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ₂ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ₁ t}) →
      ∀ K : ℝ, ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∀ c : ℝ → N, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c (Icc 0 1) → (∀ v ∈ Icc (0 : ℝ) 1, T (c v) = t ∧ c v ∉ τ.causality.Jminus ⊤ {q}) →
        c 0 ∈ γ₁ '' Ioc 0 1 → c 1 ∈ γ₂ '' Ioc 0 1 → K < ∫ v in (0 : ℝ)..1, √(gN.val (c v) (Metric.velocityOn (E := E) c (Icc 0 1) v) (Metric.velocityOn (E := E) c (Icc 0 1) v))) :
    τ.pastBoundary gM ι = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq ↦ ?_
  haveI := X.setting.smooth
  haveI := X.setting_source.t2
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E' = d + 1 := Nat.exists_eq_succ_of_ne_zero (by have := X.finrank_eq; omega)
  have hd' : 2 ≤ d := by have := X.finrank_eq; omega
  obtain ⟨p, f, ε₀, ε₁, ψ, h, σ, -, hσ, hr, ⟨e⟩⟩ := exists_chartTwoEnds X hd hd' (hT.preperfect 1 one_pos) (hT.isMetOnce 1 one_pos) hq (coneDelta_pos d) le_rfl Filter.univ_mem ⟨0, by omega⟩
  obtain ⟨h1, h2⟩ := e.iUnion_Iplus_not_subset le_rfl hσ hfoc
  obtain ⟨t₁, ht₁, h3⟩ := e.exists_short_curves_off le_rfl hσ hr hT (e.image_Jminus_inter_subset hσ hG hpu fun x ↦ hnull _ x _)
  obtain ⟨t₀, ht₀, h4⟩ := H e.γ₁ e.γ₂ e.r e.timelike₁ e.timelike₂ e.noEnd₁ e.noEnd₂ h1 h2 (lengthBound (coneDelta d) ε₁)
  have h5 : min t₀ t₁ / 2 ∈ Ioo 0 (min t₀ t₁) := ⟨half_pos (lt_min ht₀ ht₁), half_lt_self (lt_min ht₀ ht₁)⟩
  obtain ⟨c, c1, c2, ⟨a, ha, c3⟩, ⟨b, hb, c4⟩, -, c5⟩ := h3 _ ⟨h5.1, h5.2.trans_le (min_le_right _ _)⟩
  exact (h4 _ ⟨h5.1, h5.2.trans_le (min_le_left _ _)⟩ c c1 c2 ⟨a, ⟨ha.1, by linarith [ha.2]⟩, c3.symm⟩ ⟨b, ⟨hb.1, by linarith [hb.2]⟩, c4.symm⟩).not_ge c5

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Theorem 1.6 with fewer hypotheses**: `V` of dimension at least two, `a > 0` continuous on `]0, ∞[`, no particle horizons, `a(t) exp ∫_t^1 dt'/a → ∞`. No extension of `(]0, ∞[ × ℍ, -dt² + a(t)² g_ℍ)`, time-oriented by `∂_t`, has a
past boundary point, whatever the class `C^k` of its metric. The class `C^l` that `IsExtensionOfClass` asks of the metric of the spacetime is any; if `a` is not so regular, there is no such extension and the statement is empty. -/
theorem flrwHyp_isPastCkInextendible (hd : 2 ≤ finrank ℝ V) {a : ℝ → ℝ} (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) (hH : NoParticleHorizons a)
    (hgrow : Tendsto (fun t ↦ a t * Real.exp (flrwConformalTime a t 1)) (𝓝[>] 0) atTop) (l k : ℕ∞) :
    TimeOrientation.IsPastCkInextendible.{_, u', _, v'} (flrwHyp V ha ha0) l k := by
  intro E' _ _ M _ _ _ gM ι X
  refine pastBoundary_eq_empty_of_long_slices X (by rw [finrank_prod, finrank_self]; omega) (flrwHyp_isCauchyTime (by omega) ha ha0) (flrw_hyp_futureOneConnected ordConnected_posLine)
    (flrw_hyp_globallyHyperbolic ordConnected_posLine) (flrw_hyp_pushUp ordConnected_posLine) (flrw_hyp_hasLocalNullCones ordConnected_posLine) fun γ₁ γ₂ q h1 h2 h3 h4 h5 h6 K ↦ ?_
  obtain ⟨ω₁, ω₂, -, -, hω, l1, l2⟩ := flrwHyp_tif_exists_ne hH h1 h3 h2 h4 h5 h6
  exact flrwHyp_length_integral_gt hH hgrow h1 h2 l1 l2 hω q K

end WarpedProduct

end Lorentz
