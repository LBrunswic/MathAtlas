import Lorentz.ChartTwoEnds.Points
import Causal.ChartReentry

/-!
# (4.10), (4.9), and the futures of the two curves (Sbierski 2312.07443, § 4.2)

Programme target T-loc-c0-chart-two-ends (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, `:1262–1301` of
`references/sbierski/text/sbierski2023c.txt`.

(4.10), `ι(J⁻(r, M)) ∩ ([J⁻(s̃, Ũ_>) ∩ J⁺(t̃, Ũ)] ∖ J⁻(r̃, Ũ_>)) = ∅`, is an abstract statement, `Causal.image_Jminus_inter_subset_of_pastBoundaryChartData` of `Causal.ChartReentry`, which needs more on `N` than
global hyperbolicity. Two of its hypotheses are facts of the chart, proved here for `C'` the causality of the chart itself:

* `IsPastBoundaryChart.le_ambient_of_le` (`hnest`): `≤` of `N` in `Ũ_>` is in `≤` of the chart in `Ũ`;
* the field `TwoEnds.closure_subset` (`hcl`): `J⁺(t̃, Ũ) ∩ J⁻(s̃, Ũ)` has its closure in `Ũ`.

The others, `hagree` and `hfr`, are `IsPastBoundaryChart.lt_iff` and `IsPastBoundaryChart.notMem_frontier`; `ι r ∈ Ũ_>` and `ι r ≪ ι s` are `TwoEnds.r_mem`, `TwoEnds.r_lt_s`.

* **`TwoEnds.image_Jminus_inter_subset`**: (4.10) for the set-up. What is asked of `N` is global hyperbolicity, `PushUp`, and that a point `x ≤ s` of `Ũ_>` (`≤` in `Ũ_>`) with `x ≪ s` in `N` has `x ≪ s` in `Ũ_>`; the last holds for `K = -1`,
  `WarpedProduct.flrw_hyp_hasLocalNullCones` (`Lorentz.FlrwHyperbolicNull`).
* **`TwoEnds.iUnion_Iplus_not_subset`**: the beginning of Step 2 (`:1229–1258`): for `N` future one-connected, of the futures of the two curves in `N` neither is contained in the other.
* **`TwoEnds.notMem_Jminus`**: if (4.10) holds, in the form of that theorem, then (4.9) holds: the two curves up to `s`, and the strip, are off `J⁻(r, N)`.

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

namespace IsPastBoundaryChart

/-- **`hnest`**: `≤` of `N` in `Ũ_>` is in `≤` of the chart in `Ũ`. -/
theorem le_ambient_of_le (h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p) (hσ : TimeOrientation.IsChartOrientation ψ σ) (X : τ.IsExtensionOfClass gM l k ι) (x y : N)
    (hxy : τ.causality.le (Causal.preimageOpens X.isOpenEmbedding.continuous h.aboveGraph) x y) : σ.ambientCausality.le (chartDomain ψ) (ι x) (ι y) :=
  σ.ambientCausality.le_mono h.aboveGraph_le ((h.le_iff hσ X le_rfl x y).1 hxy)

namespace TwoEnds

variable {h : IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p} {X : τ.IsExtensionOfClass gM l k ι} {i : Fin d} (e : h.TwoEnds σ X i)

theorem r_mem : ι e.r ∈ h.aboveGraph := σ.ambientCausality.lt_mem_left e.r_lt_s

theorem s_mem : ι e.s ∈ h.aboveGraph := σ.ambientCausality.lt_mem_right e.r_lt_s

theorem top₁ : e.D₁.curve (1 / 2) = ι e.s := by
  rw [e.curve₁, e.ι_s]; congr 2; ring

theorem top₂ : e.D₂.curve (1 / 2) = ι e.s := by
  rw [e.curve₂, e.ι_s]; congr 2
  · ring
  · ext j; simp

/-- The curves of `N` pass through `s`. -/
theorem γ₁_half : e.γ₁ (1 / 2) = e.s := X.isEmbedding.injective ((e.lift₁ _ (by norm_num)).trans e.top₁)

theorem γ₂_half : e.γ₂ (1 / 2) = e.s := X.isEmbedding.injective ((e.lift₂ _ (by norm_num)).trans e.top₂)

/-- A point of the curve of data at `z`, up to the vertex, is between `z` and the vertex. -/
private theorem between {z : M} (hδσ : ∀ x ∈ h.aboveGraph, ∀ y, σ.ambientCausality.lt (chartDomain ψ) x y → σ.ambientCausality.lt h.aboveGraph x y)
    (D : σ.ambientCausality.PastBoundaryChartData X.rangeOpens (chartDomain ψ) z) (hD : D.inside = h.aboveGraph) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    σ.ambientCausality.lt (chartDomain ψ) z (D.curve t) ∧ σ.ambientCausality.le h.aboveGraph (D.curve t) (D.curve (1 / 2)) := by
  have hV : D.curve t ∈ h.aboveGraph := hD ▸ D.curve_mem t ⟨ht.1, by linarith [ht.2]⟩
  refine ⟨?_, ?_⟩
  · have := D.chronalCurveOn.lt_of_lt le_rfl ht.1 (by linarith [ht.2]); rwa [D.curve_zero] at this
  · rcases ht.2.eq_or_lt with h1 | h1
    · rw [← h1]; exact σ.ambientCausality.le_refl hV
    · exact σ.ambientCausality.le_of_lt (hδσ _ hV _ (D.chronalCurveOn.lt_of_lt ht.1.le h1 (by norm_num)))

/-- **(4.10) for the set-up** (`:1283–1289`), from `Causal.image_Jminus_inter_subset_of_pastBoundaryChartData`: `N` is globally hyperbolic, with push-up, and `≪` of `N` and of `Ũ_>` agree on
the pairs of `≤` of `Ũ_>` that end at `s` (`hnull`; the print has Proposition 3.11). `J⁺(t̃, Ũ)` is that of `g̃`, not of the wider `g̃_w`: less than the print, and enough for (4.9). -/
theorem image_Jminus_inter_subset (hσ : TimeOrientation.IsChartOrientation ψ σ) (hG : τ.causality.GloballyHyperbolic) (hpu : τ.causality.PushUp)
    (hnull : ∀ x, τ.causality.le (Causal.preimageOpens X.isOpenEmbedding.continuous h.aboveGraph) x e.s → τ.causality.lt ⊤ x e.s → τ.causality.lt (Causal.preimageOpens X.isOpenEmbedding.continuous h.aboveGraph) x e.s) :
    ι '' τ.causality.Jminus ⊤ {e.r} ∩ ι '' τ.causality.Jminus (Causal.preimageOpens X.isOpenEmbedding.continuous h.aboveGraph) {e.s} ∩
      σ.ambientCausality.Jplus (chartDomain ψ) {ψ.symm (flowPoint (-e.α) (0 : EuclideanSpace ℝ (Fin d)))} ⊆
        ι '' τ.causality.Jminus (Causal.preimageOpens X.isOpenEmbedding.continuous h.aboveGraph) {e.r} := by
  haveI := X.setting_source.t2
  have key : ∀ V : Opens M, V = h.aboveGraph → e.D₁.inside = V → _ := fun V hV hD ↦
    Causal.image_Jminus_inter_subset_of_pastBoundaryChartData (C' := σ.ambientCausality) (r := e.r) (s := e.s) (t := ψ.symm (flowPoint (-e.α) (0 : EuclideanSpace ℝ (Fin d)))) X.isOpenEmbedding hG τ.causality_tarentin τ.causality_causallyArcConnected hpu e.D₁
      (fun U hU x y ↦ h.lt_iff hσ X (hU.trans (hD.trans hV).le) x y) (fun x hx ↦ by rw [hD, hV]; exact h.notMem_frontier X x hx)
      (fun x y hxy ↦ h.le_ambient_of_le hσ X x y (by rwa [hD, hV] at hxy)) (by rw [hD, hV]; exact e.r_mem) (σ.ambientCausality.lt_mono h.aboveGraph_le e.r_lt_s) e.closure_subset
      (by rw [hD, hV]; exact hnull)
  have h1 := key _ rfl e.inside₁
  rwa [e.inside₁] at h1

/-- A point of the chart in the future of `z` and in the past of `s̃` is in `ι(N)`, in the future in `N` of a point of the curve; and conversely, for `N` future one-connected, a point of `N` in the future of the curve and in
the past of `s` is in the future of `z` in the chart. -/
private theorem mem_iUnion_iff [IsManifold 𝓘(ℝ, E') ∞ M] (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ) (hfoc : τ.causality.FutureOneConnected) {z : M}
    (D : σ.ambientCausality.PastBoundaryChartData X.rangeOpens (chartDomain ψ) z) (hD : D.inside = h.aboveGraph) (hs₀ : D.s₀ = 1 / 2) (hDs : D.curve (1 / 2) = ι e.s) {γ : ℝ → N}
    (hγ : ∀ t ∈ Ioc (0 : ℝ) 1, ι (γ t) = D.curve t) :
    (∀ m, σ.ambientCausality.lt (chartDomain ψ) z m → σ.ambientCausality.lt (chartDomain ψ) m (ι e.s) → ∃ n, ι n = m ∧ n ∈ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ t}) ∧
      ∀ n, n ∈ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {γ t} → τ.causality.lt ⊤ n e.s → σ.ambientCausality.lt (chartDomain ψ) z (ι n) := by
  haveI := X.setting.t2
  have hC := τ.causality_causallyArcConnected
  have hcurve : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, a < b → τ.causality.lt ⊤ (γ a) (γ b) := fun a ha b hb hab ↦ by
    have h1 := D.chronalCurveOn.lt_of_lt ha.1.le hab hb.2
    refine τ.causality.lt_mono le_top ((h.lt_iff hσ X le_rfl _ _).2 ?_)
    rw [hγ a ha, hγ b hb]
    exact h.lt_aboveGraph hδ hσ (hD ▸ D.curve_mem a ha) h1
  constructor
  · intro m hzm _
    -- a point of the curve near `z` is in the past of `m`
    have hc := (Causal.CurveOn.continuousOn σ.ambientCausality.isRelFamily_lt D.chronalCurveOn) 0 (by simp)
    have h1 : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), σ.ambientCausality.lt (chartDomain ψ) (D.curve t) m :=
      hc ((σ.ambientCausality.isOpen_lt_left (chartDomain ψ) m).mem_nhds (by rw [D.curve_zero]; exact hzm))
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
    obtain ⟨t, h3, ht⟩ := ((h1.filter_mono (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self))).and h2).exists
    have h4 := h.lt_aboveGraph hδ hσ (hD ▸ D.curve_mem t ht) h3
    obtain ⟨n, rfl⟩ := h.aboveGraph_subset_range (σ.ambientCausality.lt_mem_right h4)
    refine ⟨n, rfl, mem_iUnion₂.2 ⟨t, ht, Causal.Precausality.mem_Iplus_singleton.2 (τ.causality.lt_mono le_top ((h.lt_iff hσ X le_rfl _ _).2 (by rw [hγ t ht]; exact h4)))⟩⟩
  · intro n hn hns
    obtain ⟨t, ht, h1⟩ := mem_iUnion₂.1 hn
    have h1 := Causal.Precausality.mem_Iplus_singleton.1 h1
    -- an earlier point of the curve
    set a := min (t / 2) (1 / 4) with ha
    have ha0 : 0 < a := lt_min (half_pos ht.1) (by norm_num)
    have ha1 : a < t := (min_le_left _ _).trans_lt (half_lt_self ht.1)
    have ha2 : a < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    have haI : a ∈ Ioc (0 : ℝ) 1 := ⟨ha0, by linarith⟩
    have h2 := τ.causality.lt_trans (hcurve a haI t ht ha1) h1
    have hne : range ι ≠ univ := fun h0 ↦ D.not_mem (show z ∈ range ι from h0 ▸ mem_univ z)
    haveI : Nonempty N := ⟨n⟩
    have hext := Causal.isSpacetimeExtension_pushLocal (CN := τ.causality) X.isOpenEmbedding hne
    have hag := Causal.pushLocal_extend_chronologyAgreesOn (CN := τ.causality) X.isOpenEmbedding (D.inside_le.trans inf_le_left) fun U hU x y ↦ h.lt_iff hσ X (hU.trans hD.le) x y
    have hW : ∀ x y : N, τ.causality.lt ⊤ x y → ((τ.causality.pushLocal X.isOpenEmbedding).extend).lt X.rangeOpens (ι x) (ι y) := fun x y hxy ↦ by
      refine (Causal.LocalCausality.extend_lt_iff (L := τ.causality.pushLocal X.isOpenEmbedding) le_rfl).2 ⟨x, y, rfl, rfl, ?_⟩
      convert hxy
      ext x; simp [Causal.preimageOpens]
    have h3 := D.Iplus_inter_Iminus_subset_of_agreesOn (hext.causallyArcConnectedOn hC) (hext.futureOneConnectedOn hfoc) hag
      (hag.Iplus_subset_inside (hext.causallyArcConnectedOn hC) (A := D.inside) (fun w hw ↦ by
        by_contra h0
        obtain ⟨x, rfl⟩ := hw.1.2
        refine h.notMem_frontier X x hw.2 (hD ▸ ?_)
        exact ⟨hw.1.1, by rwa [D.inside.isOpen.interior_eq]⟩) fun x hx ↦ (D.futureClosed x hx).trans Causal.Precausality.Iplus_subset_carrier) (s := a) ⟨ha0, by rw [hs₀]; exact ha2⟩
      (a := ι n) ⟨Causal.Precausality.mem_Iplus_singleton.2 (by rw [← hγ a haI]; exact hW _ _ h2), Causal.Precausality.mem_Iminus_singleton.2 (by rw [hs₀, hDs]; exact hW _ _ hns)⟩
    exact Causal.Precausality.mem_Iplus_singleton.1 h3.1

/-- **The first conclusion of Step 2** (`:1229–1258`): if `N` is future one-connected, of the futures `⋃ I⁺(γᵢ(t), N)` of the two curves neither is contained in the other. -/
theorem iUnion_Iplus_not_subset [IsManifold 𝓘(ℝ, E') ∞ M] (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ) (hfoc : τ.causality.FutureOneConnected) :
    ¬ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {e.γ₁ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {e.γ₂ t} ∧
      ¬ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {e.γ₂ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, τ.causality.Iplus ⊤ {e.γ₁ t} := by
  obtain ⟨a1, a2⟩ := e.mem_iUnion_iff hδ hσ hfoc e.D₁ e.inside₁ e.s₀₁ e.top₁ e.lift₁
  obtain ⟨b1, b2⟩ := e.mem_iUnion_iff hδ hσ hfoc e.D₂ e.inside₂ e.s₀₂ e.top₂ e.lift₂
  have hback : ∀ n, σ.ambientCausality.lt (chartDomain ψ) (ι n) (ι e.s) → ι n ∈ h.aboveGraph → τ.causality.lt ⊤ n e.s := fun n hn hV ↦
    τ.causality.lt_mono le_top ((h.lt_iff hσ X le_rfl _ _).2 (h.lt_aboveGraph hδ hσ hV hn))
  have hV : ∀ {z : M} (D : σ.ambientCausality.PastBoundaryChartData X.rangeOpens (chartDomain ψ) z), D.inside = h.aboveGraph → ∀ m, σ.ambientCausality.lt (chartDomain ψ) z m → m ∈ h.aboveGraph := fun {z} D hD m hm ↦ by
    have hc := (Causal.CurveOn.continuousOn σ.ambientCausality.isRelFamily_lt D.chronalCurveOn) 0 (by simp)
    have h1 : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), σ.ambientCausality.lt (chartDomain ψ) (D.curve t) m :=
      hc ((σ.ambientCausality.isOpen_lt_left (chartDomain ψ) m).mem_nhds (by rw [D.curve_zero]; exact hm))
    obtain ⟨t, h3, ht⟩ := ((h1.filter_mono (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self))).and (Ioc_mem_nhdsGT zero_lt_one)).exists
    exact σ.ambientCausality.lt_mem_right (h.lt_aboveGraph hδ hσ (hD ▸ D.curve_mem t ht) h3)
  constructor
  · intro hsub
    refine e.not_subset₁ fun m hm ↦ ⟨Causal.Precausality.mem_Iplus_singleton.2 ?_, hm.2⟩
    have h1 := Causal.Precausality.mem_Iplus_singleton.1 hm.1
    have h2 := Causal.Precausality.mem_Iminus_singleton.1 hm.2
    obtain ⟨n, rfl, hn⟩ := a1 m h1 h2
    exact b2 n (hsub hn) (hback n h2 (hV _ e.inside₁ _ h1))
  · intro hsub
    refine e.not_subset₂ fun m hm ↦ ⟨Causal.Precausality.mem_Iplus_singleton.2 ?_, hm.2⟩
    have h1 := Causal.Precausality.mem_Iplus_singleton.1 hm.1
    have h2 := Causal.Precausality.mem_Iminus_singleton.1 hm.2
    obtain ⟨n, rfl, hn⟩ := b1 m h1 h2
    exact a2 n (hsub hn) (hback n h2 (hV _ e.inside₂ _ h1))

variable [IsManifold 𝓘(ℝ, E') ∞ M] (hδ : δ ≤ coneDelta d) (hσ : TimeOrientation.IsChartOrientation ψ σ)
include hδ hσ

/-- **The first curve up to `s` is in `J⁻(s̃, Ũ_>) ∩ J⁺(t̃, Ũ)`, off `J⁻(r̃, Ũ_>)`** (`:1287–1289`). -/
theorem curve₁_mem {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) : σ.ambientCausality.le h.aboveGraph (ι (e.γ₁ t)) (ι e.s) ∧
    σ.ambientCausality.le (chartDomain ψ) (ψ.symm (flowPoint (-e.α) (0 : EuclideanSpace ℝ (Fin d)))) (ι (e.γ₁ t)) ∧ ¬ σ.ambientCausality.le h.aboveGraph (ι (e.γ₁ t)) (ι e.r) := by
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨h1, h2⟩ := between (h := h) (fun x hx y ↦ h.lt_aboveGraph hδ hσ hx) e.D₁ e.inside₁ ht
  rw [e.lift₁ t ht1, ← e.top₁]
  refine ⟨h2, σ.ambientCausality.le_of_lt (σ.ambientCausality.lt_trans e.t_lt_p h1), ?_⟩
  have h3 : over f i 0 (2 * e.α * t) = flowPoint (2 * e.α * t) (0 : EuclideanSpace ℝ (Fin d)) := by
    have hs0 : (EuclideanSpace.single i 0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext j; simp
    rw [over, hs0, h.zero, zero_add]
  have := e.α_pos
  rw [e.curve₁, ← h3]
  refine e.not_le_r 0 ⟨le_rfl, e.β_pos.le⟩ _ (by have := ht.1; positivity) ?_
  rw [h3]
  exact h.flowPoint_mem ⟨by nlinarith [h.pos₀, ht.1], by nlinarith [e.α_lt₀, ht.2]⟩ fun j ↦ by simpa using h.pos₁

/-- **The second curve up to `s` is in `J⁻(s̃, Ũ_>) ∩ J⁺(t̃, Ũ)`, off `J⁻(r̃, Ũ_>)`** (`:1287–1289`). -/
theorem curve₂_mem {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) : σ.ambientCausality.le h.aboveGraph (ι (e.γ₂ t)) (ι e.s) ∧
    σ.ambientCausality.le (chartDomain ψ) (ψ.symm (flowPoint (-e.α) (0 : EuclideanSpace ℝ (Fin d)))) (ι (e.γ₂ t)) ∧ ¬ σ.ambientCausality.le h.aboveGraph (ι (e.γ₂ t)) (ι e.r) := by
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨h1, h2⟩ := between (h := h) (fun x hx y ↦ h.lt_aboveGraph hδ hσ hx) e.D₂ e.inside₂ ht
  rw [e.lift₂ t ht1, ← e.top₂]
  refine ⟨h2, σ.ambientCausality.le_of_lt (σ.ambientCausality.lt_trans e.t_lt_q h1), ?_⟩
  have hα := e.α_pos
  have hβ := e.β_pos
  have hb : (1 - 2 * t) * e.β ∈ Icc 0 e.β := ⟨mul_nonneg (by linarith [ht.2]) hβ.le, by nlinarith [ht.1]⟩
  have hfβ : |f (EuclideanSpace.single i e.β)| < e.β / 10 := by simpa [abs_of_pos hβ] using e.abs_lt e.β hβ.ne' (abs_of_pos hβ).le
  obtain ⟨h5, h6⟩ := _root_.abs_lt.1 hfβ
  set u := f (EuclideanSpace.single i e.β) + t * (2 * (e.α - f (EuclideanSpace.single i e.β))) with hu
  have hxt : (flowPoint u (EuclideanSpace.single i ((1 - 2 * t) * e.β)) : CoordSpace d) ∈ ψ.target := by
    have h0 := h.pos₀; have h1 := h.pos₁; have h2 := e.α_lt₀; have h3 := e.α_lt₁; have h4 := e.β_le
    refine h.flowPoint_mem ⟨?_, ?_⟩ fun j ↦ ?_
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]
    · by_cases hj : j = i
      · subst hj; simp only [PiLp.single_apply, if_true]; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      · simp only [PiLp.single_apply, if_neg hj]; exact ⟨by linarith, h1⟩
  have hV : e.D₂.curve t ∈ h.aboveGraph := e.inside₂ ▸ e.D₂.curve_mem t ht1
  rw [e.curve₂] at hV ⊢
  have h7 := hV.2
  rw [ψ.right_inv hxt, spacePart_flowPoint, flowPoint_zero] at h7
  have h8 : over f i ((1 - 2 * t) * e.β) (u - f (EuclideanSpace.single i ((1 - 2 * t) * e.β))) = flowPoint u (EuclideanSpace.single i ((1 - 2 * t) * e.β)) := by
    rw [over, add_sub_cancel]
  rw [← h8]
  exact e.not_le_r _ hb _ (sub_pos.2 h7) (h8 ▸ hxt)

/-- **(4.9) from (4.10)** (`:1262–1296`), with `ε = β/10`. The hypothesis is the conclusion of `Causal.image_Jminus_inter_subset_of_pastBoundaryChartData` for `C' = σ.ambientCausality`. `image_Jminus_inter_subset`
gives it, with the hypotheses of that theorem on `N`. -/
theorem notMem_Jminus (hre : ι '' τ.causality.Jminus ⊤ {e.r} ∩ ι '' τ.causality.Jminus (Causal.preimageOpens X.isOpenEmbedding.continuous h.aboveGraph) {e.s} ∩
      σ.ambientCausality.Jplus (chartDomain ψ) {ψ.symm (flowPoint (-e.α) (0 : EuclideanSpace ℝ (Fin d)))} ⊆
        ι '' τ.causality.Jminus (Causal.preimageOpens X.isOpenEmbedding.continuous h.aboveGraph) {e.r}) :
    (∀ t ∈ Ioc (0 : ℝ) (1 / 2), e.γ₁ t ∉ τ.causality.Jminus ⊤ {e.r} ∧ e.γ₂ t ∉ τ.causality.Jminus ⊤ {e.r}) ∧
      ∀ b ∈ Icc 0 e.β, ∀ u ∈ Ioo 0 (e.β / 10), ∀ n, ι n = ψ.symm (over f i b u) → n ∉ τ.causality.Jminus ⊤ {e.r} := by
  have key : ∀ n, σ.ambientCausality.le h.aboveGraph (ι n) (ι e.s) → σ.ambientCausality.le (chartDomain ψ) (ψ.symm (flowPoint (-e.α) (0 : EuclideanSpace ℝ (Fin d)))) (ι n) →
      ¬ σ.ambientCausality.le h.aboveGraph (ι n) (ι e.r) → n ∉ τ.causality.Jminus ⊤ {e.r} := fun n h1 h2 h3 hn ↦ by
    obtain ⟨n', hn', he⟩ := hre ⟨⟨⟨n, hn, rfl⟩, ⟨n, Causal.Precausality.mem_Jminus_singleton.2 ((h.le_iff hσ X le_rfl _ _).2 h1), rfl⟩⟩, Causal.Precausality.mem_Jplus_singleton.2 h2⟩
    obtain rfl := X.isEmbedding.injective he
    exact h3 ((h.le_iff hσ X le_rfl _ _).1 (Causal.Precausality.mem_Jminus_singleton.1 hn'))
  refine ⟨fun t ht ↦ ⟨?_, ?_⟩, fun b hb u hu n hn ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := e.curve₁_mem hδ hσ ht; exact key _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := e.curve₂_mem hδ hσ ht; exact key _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := e.strip b hb u hu
    refine key n ?_ ?_ ?_ <;> rw [hn]
    · exact σ.ambientCausality.le_of_lt h3
    · exact σ.ambientCausality.le_of_lt h2
    · exact e.not_le_r b hb u hu.1 h1

end TwoEnds

end IsPastBoundaryChart

end Lorentz
