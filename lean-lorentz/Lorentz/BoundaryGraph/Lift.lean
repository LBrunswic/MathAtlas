import Lorentz.BoundaryGraph.Extension
import Lorentz.BoundaryGraph.Sweep
import Lorentz.InteriorCompact
import Lorentz.InteriorChart

/-!
# Curves of the chart read in the spacetime

Programme target T-loc-c0-boundary-graph (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the papers have no ledger. Sources: Sbierski, arXiv 1711.11380, Proposition 2.2, quoted by
the lines of `references/sbierski/text/sbierski2017proof.txt`, and arXiv 2312.07443, Proposition 2.1, `references/sbierski/text/sbierski2023c.txt`.

`φ` is a near-Minkowskian chart of the extension, `σ` its time orientation by `∂/∂x₀`.

* `futureTrace`, `rangeTrace`: the traces of `ι(I⁺(Σ, N))` and of `ι(N)` in the coordinates. `futureTrace` asks also that the time orientations of `N` and of the chart agree (`TimeOrientation.agreeSet`).
* `exists_lift_of_agree`: a future timelike curve of the chart in `ι(N)` is one of `N`.
* **`mem_futureTrace_of_curve`**: a future curve in `ι(N)` that starts in `ι(I⁺(Σ))` stays there. **`mem_range_of_curve`**: if all its points but the first are in `ι(I⁺(Σ))`, the first is in `ι(N)`; this is where
  `Σ` is used.
* `exists_segment_curve`: a segment of the box with direction in `C⁺_{5/6}` is a smooth timelike curve.
* `TimeOrientation.IsMetOnce.exists_mem_future`: a timelike curve without future end point is in `I⁺(Σ)` at some time.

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
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN} {d : ℕ} {ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)}
  {σ : TimeOrientation (gM.restrict (chartDomain φ))} {S : Set N}

private theorem inf_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

variable (ε ι τ φ σ S) in
/-- **The trace of `ι(I⁺(Σ, N))` in the chart** (1711.11380, `:151–154`): the points of the box that are `φ̃(ι(q))` with `q ∈ I⁺(Σ)`; here also with the time orientations of `N` and of the chart in agreement
at `q`. -/
def futureTrace : Set (CoordSpace d) := {x | x ∈ coordBox d ε ∧ ∃ q ∈ TimeOrientation.agreeSet ι τ σ, (∃ z ∈ S, τ.causality.lt ⊤ z q) ∧ ι q = φ.symm x}

variable (ε ι φ) in
/-- The trace of `ι(N)`. -/
def rangeTrace : Set (CoordSpace d) := {x | x ∈ coordBox d ε ∧ φ.symm x ∈ range ι}

theorem futureTrace_subset : futureTrace ι τ ε φ σ S ⊆ rangeTrace ι ε φ := fun _ ⟨h1, q, _, _, h2⟩ ↦ ⟨h1, q, h2⟩

/-- `x₀` increases along `≪` of the chart. -/
theorem _root_.Lorentz.TimeOrientation.IsChartOrientation.coord_lt {g : Metric E' M} {σ : TimeOrientation (g.restrict (chartDomain φ))} (hσ : TimeOrientation.IsChartOrientation φ σ)
    (hφ : g.IsNearMinkowskiChart ∞ (coneDelta d) ε φ) {V : Opens (chartDomain φ)} {p q : chartDomain φ} (h : σ.causality.lt V p q) : φ p 0 < φ q 0 := by
  have h1 := (mem_conePlus (by norm_num)).1 ((hσ.cones inf_ne_zero hφ p q).2.1 (σ.causality.lt_mono le_top h))
  rw [PiLp.sub_apply] at h1
  have := (by positivity : (0 : ℝ) ≤ 5 / 8 * ‖φ q - φ p‖).trans_lt h1
  linarith

section Curves

variable (X : τ.IsExtensionOfClass gM l k ι) (hφ : gM.IsNearMinkowskiChart ∞ (coneDelta d) ε φ) (hσ : TimeOrientation.IsChartOrientation φ σ)
include X hφ hσ

/-- **A future timelike curve of the chart that is in `ι(N)`, read in `N`**: it is timelike, and future-directed if the time orientations agree at one of its points; then they agree along it. -/
theorem exists_lift_of_agree {J : Set ℝ} (hJ : J.OrdConnected) (hJn : J.Nontrivial) {δ : ℝ → chartDomain φ} (hδ : σ.IsPiecewiseTimelike ∞ J δ) (hr : ∀ t ∈ J, (δ t).1 ∈ range ι)
    {q : N} (hq : q ∈ TimeOrientation.agreeSet ι τ σ) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hqt : ι q = δ t₀) :
    ∃ c : ℝ → N, τ.IsPiecewiseTimelike ∞ J c ∧ c t₀ = q ∧ ∀ t ∈ J, ι (c t) = δ t ∧ c t ∈ TimeOrientation.agreeSet ι τ σ := by
  haveI := X.setting_source.smooth
  haveI := X.setting_source.finiteDimensional
  haveI := X.setting.smooth
  haveI := X.setting.t2
  haveI := X.setting.finiteDimensional
  have hι := X.isIsometricMap
  have hinj := X.isEmbedding.injective
  have h1 : gM.IsPiecewiseTimelikeCurve ∞ J fun t ↦ (δ t).1 := ((Metric.isPiecewiseTimelikeCurve_iff σ inf_ne_zero).2 ⟨hJn, .inl hδ⟩).opens_val
  obtain ⟨c, hc, he⟩ := hι.exists_lift X.finrank_eq hinj inf_ne_zero X.contMDiff h1 hr
  have he : ∀ t ∈ J, ι (c t) = δ t := fun t ht ↦ (he ht).symm
  have hct : c t₀ = q := hinj ((he t₀ ht₀).trans hqt.symm)
  have hag : c '' J ⊆ TimeOrientation.agreeSet ι τ σ :=
    TimeOrientation.subset_agreeSet hι (hJ.isPreconnected.image c (hc.piecewise.continuousOn inf_ne_zero hJ)) (by rintro _ ⟨u, hu, rfl⟩; exact he u hu ▸ (δ u).2) ⟨t₀, ht₀, hct⟩ hq
  let W : Opens N := ⟨_, TimeOrientation.isOpen_agreeSet (τ := τ) (σ := σ) hι⟩
  refine ⟨c, ((Metric.isPiecewiseTimelikeCurve_iff τ inf_ne_zero).1 hc).2.resolve_right fun h4 ↦ ?_, hct, fun t ht ↦ ⟨he t ht, hag (mem_image_of_mem c ht)⟩⟩
  obtain ⟨s, hs, t, ht, hst⟩ := hJn.exists_lt
  have h5 := h4.lt_of_lt inf_ne_zero (W := W) (fun u hu ↦ hag (mem_image_of_mem c hu)) hs ht hst
  rw [TimeOrientation.reverse_causality] at h5
  have h5 : τ.causality.lt W (c t) (c s) := h5
  have h6 := hσ.coord_lt hφ (TimeOrientation.lt_of_lt_agreeSet hι (W := W) subset_rfl h5 (he t ht ▸ (δ t).2) (he s hs ▸ (δ s).2))
  have h7 := hσ.coord_lt hφ (hδ.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) hs ht hst)
  simp only [he t ht, he s hs] at h6
  exact lt_asymm h6 h7

/-- **Transport**: along a future curve of the chart in `ι(N)`, `ι(I⁺(Σ))` is not left. -/
theorem mem_futureTrace_of_curve {δ : ℝ → chartDomain φ} (hδ : σ.IsPiecewiseTimelike ∞ (Icc 0 1) δ) (hr : ∀ t ∈ Icc (0 : ℝ) 1, (δ t).1 ∈ range ι)
    (h0 : φ (δ 0) ∈ futureTrace ι τ ε φ σ S) : ∀ t ∈ Icc (0 : ℝ) 1, φ (δ t) ∈ futureTrace ι τ ε φ σ S := by
  obtain ⟨-, q, hq, ⟨z, hz, hzq⟩, hqe⟩ := h0
  rw [φ.left_inv (δ 0).2] at hqe
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨c, hc, hc0, hce⟩ := exists_lift_of_agree X hφ hσ ordConnected_Icc ⟨0, i0, 1, by simp, zero_ne_one⟩ hδ hr hq i0 hqe
  intro t ht
  refine ⟨hφ.mem_target.1 (φ.map_source (δ t).2), c t, (hce t ht).2, ⟨z, hz, ?_⟩, by rw [φ.left_inv (δ t).2]; exact (hce t ht).1⟩
  rcases ht.1.eq_or_lt with h1 | h1
  · rw [← h1, hc0]; exact hzq
  · exact τ.causality.lt_trans hzq (hc0 ▸ hc.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) i0 ht h1)

/-- **A future curve of the chart whose points after the first are in `ι(I⁺(Σ))` starts in `ι(N)`**: otherwise it gives a timelike curve of `N` without past end point that stays in `I⁺(Σ)`. -/
theorem mem_range_of_curve (hS : Preperfect S) (hSm : τ.IsMetOnce ∞ S) {δ : ℝ → chartDomain φ} (hδ : σ.IsPiecewiseTimelike ∞ (Icc 0 1) δ)
    (hr : ∀ t ∈ Ioc (0 : ℝ) 1, φ (δ t) ∈ futureTrace ι τ ε φ σ S) : (δ 0).1 ∈ range ι := by
  haveI := X.setting_source.smooth
  haveI := X.setting_source.t2
  haveI := X.setting_source.finiteDimensional
  haveI := X.setting_source.secondCountable
  haveI := X.setting.t2
  haveI : LocallyCompactSpace N := by
    haveI : ProperSpace E := FiniteDimensional.proper ℝ E
    exact ChartedSpace.locallyCompactSpace E N
  have hinj := X.isEmbedding.injective
  have i1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by simp
  have hrr : ∀ t ∈ Ioc (0 : ℝ) 1, (δ t).1 ∈ range ι := fun t ht ↦ by
    have := (futureTrace_subset (hr t ht)).2
    rwa [φ.left_inv (δ t).2] at this
  obtain ⟨-, q, hq, -, hqe⟩ := hr 1 i1
  rw [φ.left_inv (δ 1).2] at hqe
  obtain ⟨c, hc, -, hce⟩ := exists_lift_of_agree X hφ hσ ordConnected_Ioc ⟨1 / 2, by norm_num, 1, i1, by norm_num⟩ (hδ.mono Ioc_subset_Icc_self ordConnected_Ioc) hrr hq i1 hqe
  by_contra hno
  refine hSm.not_forall_mem_future hS hc ⟨1, i1⟩ (fun p hp ↦ hno ⟨p, ?_⟩) fun t ht ↦ ?_
  · -- a past end point of `c` would be sent to `δ 0`
    have h1 : Tendsto (fun t ↦ (δ t).1) (𝓝[>] 0) (𝓝 (δ 0).1) := by
      have h2 := (continuous_subtype_val.comp_continuousOn (hδ.continuousOn inf_ne_zero)) 0 (by simp)
      have h3 := h2.mono (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1)
      rwa [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at h3
    have h4 : Tendsto (fun t ↦ (δ t).1) (𝓝[>] 0) (𝓝 (ι p)) := by
      intro O hO
      obtain ⟨t, ht, h5⟩ := hp _ (X.isEmbedding.continuous.continuousAt hO)
      change ∀ᶠ s in 𝓝[>] (0 : ℝ), (δ s).1 ∈ O
      filter_upwards [Ioc_mem_nhdsGT ht.1] with s hs
      have h6 := h5 s ⟨hs.1, hs.2.trans ht.2⟩ hs.2
      rw [← (hce s ⟨hs.1, hs.2.trans ht.2⟩).1]; exact h6
    exact tendsto_nhds_unique h4 h1
  · obtain ⟨-, q', -, hz, hq'⟩ := hr t ht
    rw [φ.left_inv (δ t).2] at hq'
    rwa [hinj ((hce t ht).1.trans hq'.symm)]

omit X hσ in
/-- The segment between two points of the box, as a future curve of the chart, of class C^∞. -/
theorem exists_segment_curve (hσ : TimeOrientation.IsChartOrientation φ σ) {x y : CoordSpace d} (hx : x ∈ coordBox d ε) (hy : y ∈ coordBox d ε) (hxy : y - x ∈ conePlus d (5 / 6)) :
    ∃ δ : ℝ → chartDomain φ, σ.IsPiecewiseTimelike ∞ (Icc 0 1) δ ∧ ∀ t ∈ Icc (0 : ℝ) 1, (δ t).1 = φ.symm (x + t • (y - x)) ∧ φ (δ t) = x + t • (y - x) := by
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ φ.target := fun t ht ↦ hφ.mem_target.2 ((convex_coordBox d ε).add_smul_sub_mem hx hy ht)
  let p₀ : chartDomain φ := ⟨φ.symm x, φ.map_target (hφ.mem_target.2 hx)⟩
  have hφ' := hφ.chartOn inf_ne_zero p₀
  have h1 := TimeOrientation.isArc_segment (P := fun v ↦ σ.IsFutureTimelike v) inf_ne_zero hφ' hx hy
    fun z hz ↦ TimeOrientation.isFutureTimelike_of_mem_conePlus hφ' (hσ.isFutureChart inf_ne_zero hφ p₀) hz hxy
  rw [chartDomain_chartOn] at h1
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') ∞ (fun t : ℝ ↦ (chartOn φ p₀).symm (x + t • (y - x))) (Icc 0 1) :=
    hφ'.contMDiffOn_symm.comp (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) fun t ht ↦ by rw [chartOn_target]; exact hz t ht
  refine ⟨_, h1.isPiecewiseTimelike inf_ne_zero hsm, fun t ht ↦ ⟨chartOn_symm p₀ (hz t ht), ?_⟩⟩
  rw [chartOn_symm p₀ (hz t ht), φ.right_inv (hz t ht)]

omit hφ hσ in
/-- The traces are open. -/
theorem isOpen_rangeTrace (hφ : gM.IsNearMinkowskiChart ∞ (coneDelta d) ε φ) : IsOpen (rangeTrace ι ε φ) := by
  have h1 := φ.isOpen_inter_preimage_symm X.isOpenEmbedding.isOpen_range
  convert h1 using 1
  ext x; exact and_congr_left fun _ ↦ hφ.mem_target.symm

omit hφ hσ in
theorem isOpen_futureTrace (hφ : gM.IsNearMinkowskiChart ∞ (coneDelta d) ε φ) : IsOpen (futureTrace ι τ ε φ σ S) := by
  have h0 : IsOpen {q : N | ∃ z ∈ S, τ.causality.lt ⊤ z q} := by
    have : {q : N | ∃ z ∈ S, τ.causality.lt ⊤ z q} = ⋃ z ∈ S, {q | τ.causality.lt ⊤ z q} := by ext; simp
    rw [this]; exact isOpen_biUnion fun z _ ↦ τ.causality.isOpen_lt_right ⊤ z
  have h1 := φ.isOpen_inter_preimage_symm (X.isOpenEmbedding.isOpenMap _ ((TimeOrientation.isOpen_agreeSet (τ := τ) (σ := σ) X.isIsometricMap).inter h0))
  convert h1 using 1
  ext x
  constructor
  · rintro ⟨h1, q, h2, h3, h4⟩; exact ⟨hφ.mem_target.2 h1, q, ⟨h2, h3⟩, h4⟩
  · rintro ⟨h1, q, ⟨h2, h3⟩, h4⟩; exact ⟨hφ.mem_target.1 h1, q, h2, h3, h4⟩

end Curves

/-! ### The curve that defines the boundary point -/

section End

/-- **A timelike curve without future end point is in `I⁺(Σ)` at some time** (1711.11380, `:151`, « for `s₀ < 0` close enough to `0` »). -/
theorem TimeOrientation.IsMetOnce.exists_mem_future [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N] (hS : Preperfect S) (h : τ.IsMetOnce ∞ S) {J : Set ℝ}
    {c : ℝ → N} (hc : τ.IsPiecewiseTimelike ∞ J c) (hend : ∀ p, ¬ IsFutureEnd J c p) (hmax : ∀ t ∈ J, ∃ t' ∈ J, t < t') (hne : J.Nonempty) : ∃ t ∈ J, ∃ z ∈ S, τ.causality.lt ⊤ z (c t) := by
  have next : ∀ t ∈ J, c t ∈ S → ∃ t ∈ J, ∃ z ∈ S, τ.causality.lt ⊤ z (c t) := fun t ht htS ↦ by
    obtain ⟨t', ht', hlt⟩ := hmax t ht
    exact ⟨t', ht', c t, htS, hc.lt_of_lt inf_ne_zero (W := ⊤) (fun _ _ ↦ trivial) ht ht' hlt⟩
  obtain ⟨t₀, ht₀⟩ := hne
  have hC := (TimeOrientation.isMetOnce_iff_isTimelikeCauchyOn (n := ⊤) (by simp) hS).1 h
  obtain ⟨I, f, hf, h0, hf0⟩ := TimeOrientation.exists_isInextendibleTimelike_through_of_continuous τ (c t₀)
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hC I f hf
  rcases lt_trichotomy s 0 with h1 | h1 | h1
  · exact ⟨t₀, ht₀, f s, hsS, hf0 ▸ hf.lt_of_lt inf_ne_zero hf.mapsTo hs h0 h1⟩
  · exact next t₀ ht₀ (by rw [← hf0, ← h1]; exact hsS)
  · obtain ⟨t, ht, htS⟩ := h.exists_mem_of_lt hS hc hend ht₀ hsS (hf0 ▸ hf.lt_of_lt inf_ne_zero hf.mapsTo h0 hs h1)
    exact next t ht htS

end End

end Lorentz
