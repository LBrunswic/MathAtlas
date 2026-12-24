import Causal.Remarks.SingularCauchySurfaces
import Causal.Remarks.SingularCauchyCausal.Radius
import Causal.TimeChart

/-!
# A Cauchy surface excludes closed BTZ lines

Programme target T-loc-singular-cauchy-causal (`programme/roadmap.toml`; layer 3, model `E_{≥0}`).
**No label is marked.** Cited: `lem:past_BTZ`, `defi:causal_E0` — `ETT.tex:1344–1347`.

`M` is an `E_{≥0}`-manifold, Hausdorff, second countable; no causality is asked of it.

* `exists_time_eq`: near a singular point the singular points are on the orbits of the causal flow, in
  the order of the time.
* **`exists_flow_eq_of_le`**: if `p` is a BTZ point, `x ≤ p` holds only for the points `x` before `p` on
  its orbit. `exists_period`: so if `x ≤ p ≤ x` with `x ≠ p`, the orbit of `p` is closed.
* **`eq_of_le_of_le_of_mem_sing_zero`**: if `M` has a Cauchy surface `S` and `s ∈ S` is a BTZ point, then
  `s ≤ q ≤ s` holds only for `q = s`.

## The argument for the last one

Let `L` be the orbit of `s`, a circle. `J⁺(s)` is a neighbourhood of `L`, and `S` meets it at `s` only, `S`
being acausal. Take the radius `R` and the flow of `Radius`, a compact neighbourhood `K` of `L` in
`J⁺(s)`, and a point `x ∈ K` off `L` where `R` is less than on the frontier of `K`. The flow keeps `R`, so
the orbit of `x` never leaves `K`: to leave it, it would cross the frontier, where `R` is larger. It is a
causal curve over `ℝ`, and inextensible although it stays in a compact set, because a limit of an orbit is
a fixed point and the flow has none (`Causality.inextensible_of_flow`). So it meets `S`: at `s`, since it is
in `J⁺(s)`. But `R`
is `0` at `s` and not at `x`.

Avoidance at `s` (`Causality.AvoidsLoopPoints`) cannot be used here, since it fails (by hand): an
inextensible causal curve which meets `L` came along `L`, hence through `s`. The contradiction is with
a curve which does not meet `L`. No curve is followed around `L` from chart to chart, so the holonomy of `L`
does not appear: two charts at a singular point differ by a screw, which keeps `|z|²` (`Radius`).

## SCOPE (disclosed)

* Closed massive lines are not treated here: their points satisfy `s ≪ s`, and the main module meets them by
  a chronal detour.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

namespace SingularCauchyCausal

open SingularSmooth MassAModelsInstance

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {C : Causality M} {φ : Flow ℝ M}

/-- Around a singular point there is a time chart in `ℝ × ℂ` where the singular points are those of
`{z = 0}`. -/
theorem exists_timeChart_sing
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) {z : M}
    (hz : z ∈ Sing (Flat.isom 2) (Minkowski 2) M) :
    ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), z ∈ e.source ∧ C.IsTimeChart e ∧
      ∀ y ∈ e.source, y ∈ Sing (Flat.isom 2) (Minkowski 2) M ↔ (e y).2 = 0 := by
  rcases hC z with ⟨f, hf, hzf, -⟩ | ⟨o, f, hf, hzf, hiso⟩
  · exact absurd (mem_support.2 ⟨f, hf, hzf⟩) hz
  · have ho : o ≠ some twoPi :=
      ((mem_sing_model_iff o (f z)).1 fun h => hz ((hf.mem_reg_iff hzf).2 h)).1
    exact ⟨f.transHomeomorph (modelCoord o), hzf, SingularCauchySurfaces.isTimeChart_trans hiso _
      fun x y h hne => SingularCauchySurfaces.modelCoord_fst_lt o h hne,
      fun y hy => mem_sing_iff_modelChart AxisChange.refl ho hf hy⟩

/-- **Near a singular point the singular points are on one orbit, in the order of the time.** -/
theorem exists_time_eq
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hφ : C.IsCausalFlow φ) (hφS : ∀ x ∈ Sing (Flat.isom 2) (Minkowski 2) M, ∀ t,
      φ t x ∈ Sing (Flat.isom 2) (Minkowski 2) M) {z : M}
    (hz : z ∈ Sing (Flat.isom 2) (Minkowski 2) M) :
    ∃ (e : OpenPartialHomeomorph M (ℝ × ℂ)) (N : Set M), IsOpen N ∧ z ∈ N ∧ N ⊆ e.source ∧
      C.IsTimeChart e ∧ ∀ x ∈ N, ∀ y ∈ N, x ∈ Sing (Flat.isom 2) (Minkowski 2) M →
        y ∈ Sing (Flat.isom 2) (Minkowski 2) M → (e x).1 ≤ (e y).1 → ∃ u, 0 ≤ u ∧ φ u x = y := by
  obtain ⟨e, hze, he, heS⟩ := exists_timeChart_sing hC hz
  have hinc := he.increasesAlong_of_isCausalFlow hφ
  have hflow : Continuous fun q : ℝ × M => φ q.1 q.2 := φ.continuous continuous_fst continuous_snd
  -- a box `[0, ε] × N₀` which the flow maps into the domain
  have h0 : (fun q : ℝ × M => φ q.1 q.2) ⁻¹' e.source ∈ 𝓝 ((0 : ℝ), z) :=
    hflow.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (by simpa [Flow.map_zero_apply] using hze))
  rw [nhds_prod_eq] at h0
  obtain ⟨T, hT, N₁, hN₁, hTN⟩ := mem_prod_iff.1 h0
  obtain ⟨ε', hε', hball⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨N₀, hN₀, hN₀o, hzN₀⟩ := mem_nhds_iff.1 hN₁
  have hε0 : 0 < ε' / 2 := half_pos hε'
  have hsrc : ∀ t ∈ Icc 0 (ε' / 2), ∀ x ∈ N₀, φ t x ∈ e.source := fun t ht x hx =>
    hTN (show (t, x) ∈ T ×ˢ N₁ from ⟨hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [ht.1, ht.2]), hN₀ hx⟩)
  have hsrc0 : N₀ ⊆ e.source := fun x hx => by
    simpa [Flow.map_zero_apply] using hsrc 0 ⟨le_rfl, hε0.le⟩ x hx
  have hlt : (e z).1 < (e (φ (ε' / 2) z)).1 := by
    simpa [Flow.map_zero_apply] using hinc z 0 (ε' / 2) hε0 fun r hr => hsrc r hr z hzN₀
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hf0 : ContinuousOn (fun x => (e x).1) N₀ :=
    continuous_fst.comp_continuousOn (e.continuousOn.mono hsrc0)
  have hf1 : ContinuousOn (fun x => (e (φ (ε' / 2) x)).1) N₀ :=
    continuous_fst.comp_continuousOn (e.continuousOn.comp
      (φ.continuous continuous_const continuous_id).continuousOn fun x hx =>
        hsrc _ ⟨hε0.le, le_rfl⟩ x hx)
  refine ⟨e, (N₀ ∩ (fun x => (e x).1) ⁻¹' Iio c) ∩ (N₀ ∩ (fun x => (e (φ (ε' / 2) x)).1) ⁻¹' Ioi c),
    (hf0.isOpen_inter_preimage hN₀o isOpen_Iio).inter (hf1.isOpen_inter_preimage hN₀o isOpen_Ioi),
    ⟨⟨hzN₀, hc1⟩, ⟨hzN₀, hc2⟩⟩, fun x hx => hsrc0 hx.1.1, he, fun x hx y hy hxS hyS hxy => ?_⟩
  have hcont : ContinuousOn (fun t => (e (φ t x)).1) (Icc 0 (ε' / 2)) :=
    continuous_fst.comp_continuousOn (e.continuousOn.comp
      (φ.continuous continuous_id continuous_const).continuousOn fun t ht => hsrc t ht x hx.1.1)
  have hy1 : (e y).1 < c := hy.1.2
  have hx1 : c < (e (φ (ε' / 2) x)).1 := hx.2.2
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hε0.le hcont
    (show (e y).1 ∈ Icc (e (φ 0 x)).1 (e (φ (ε' / 2) x)).1 from
      ⟨by rw [Flow.map_zero_apply]; exact hxy, (hy1.trans hx1).le⟩)
  refine ⟨u, hu.1, e.injOn (hsrc u hu x hx.1.1) (hsrc0 hy.1.1) (Prod.ext hue ?_)⟩
  rw [(heS _ (hsrc u hu x hx.1.1)).1 (hφS x hxS u), (heS y (hsrc0 hy.1.1)).1 hyS]

/-- **The causal past of a BTZ point is the part of its orbit before it**, for every causal flow which
keeps the singular locus. No causality is asked of `M`. -/
theorem exists_flow_eq_of_le
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hφ : C.IsCausalFlow φ) (hφS : ∀ x ∈ Sing (Flat.isom 2) (Minkowski 2) M, ∀ t,
      φ t x ∈ Sing (Flat.isom 2) (Minkowski 2) M) {x p : M} (hp : p ∈ SFALocal.sing M 0)
    (hxp : C.le ⊤ x p) : ∃ u, 0 ≤ u ∧ φ u x = p := by
  obtain ⟨c, hc, h0, h1⟩ :=
    ((SFALocal.causallyArcConnected C.absolutelyMinimal hC ⊤ le_rfl x p).1).1 hxp
  have hcS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Sing (Flat.isom 2) (Minkowski 2) M := fun t ht =>
    SFALocal.sing_subset 0 (SFABTZ.mem_sing_zero_of_le C.absolutelyMinimal hC hp
      (h1 ▸ hc.le_of_le ht.1 ht.2 le_rfl))
  let r : Opens M → M → M → Prop := fun N x y => x ∈ N ∧ y ∈ N ∧ ∃ u, 0 ≤ u ∧ φ u x = y
  have hr : IsRelFamily r := by
    refine ⟨fun h => h.1, fun h => h.2.1, ?_, fun hN _ _ h => ⟨hN h.1, hN h.2.1, h.2.2⟩⟩
    rintro N x y z ⟨hx, -, u, hu, rfl⟩ ⟨-, hz, v, hv, rfl⟩
    exact ⟨hx, hz, v + u, add_nonneg hv hu, Flow.map_add φ v u x⟩
  have hcr : CurveOn r ⊤ c 0 1 := by
    refine ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩
    obtain ⟨e, N₁, hN₁, htN₁, hN₁e, he, hN₁r⟩ := exists_time_eq hC hφ hφS (hcS t ht)
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht (N ⊓ ⟨N₁, hN₁⟩) le_top ⟨htN, htN₁⟩
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => ?_⟩
    have h4 := hrel s hs s' hs' h1 h2 h3
    have h5 := C.le_mem_left h4
    have h6 := C.le_mem_right h4
    exact ⟨h5.1, h6.1, hN₁r _ h5.2 _ h6.2 (hcS s hs) (hcS s' hs')
      (he.fst_le (C.le_mono (show N ⊓ ⟨N₁, hN₁⟩ ≤ ⟨e.source, e.open_source⟩ from
        fun y hy => hN₁e hy.2) h4))⟩
  have h2 := (CurveOn.rel_of_lt hr hcr le_rfl zero_lt_one le_rfl).2.2
  rwa [h0, h1] at h2

/-- If `s ≤ q ≤ s`, `q ≠ s`, and `s` is a BTZ point, the orbit of `s` is closed. -/
theorem exists_period
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hφ : C.IsCausalFlow φ) (hφS : ∀ x ∈ Sing (Flat.isom 2) (Minkowski 2) M, ∀ t,
      φ t x ∈ Sing (Flat.isom 2) (Minkowski 2) M) {s q : M} (hs : s ∈ SFALocal.sing M 0)
    (hsq : C.le ⊤ s q) (hqs : C.le ⊤ q s) (hne : q ≠ s) : ∃ P, 0 < P ∧ φ P s = s := by
  obtain ⟨u, hu, hu'⟩ := exists_flow_eq_of_le hC hφ hφS hs hqs
  obtain ⟨v, hv, hv'⟩ := exists_flow_eq_of_le hC hφ hφS
    (SFABTZ.mem_sing_zero_of_le C.absolutelyMinimal hC hs hqs) hsq
  refine ⟨u + v, ?_, by rw [Flow.map_add, hv', hu']⟩
  refine (add_nonneg hu hv).lt_of_ne fun h => hne ?_
  have hu0 : u = 0 := by linarith
  rw [← hu', hu0, Flow.map_zero_apply]

variable [T2Space M] [SecondCountableTopology M]

/-- **A BTZ point on a Cauchy surface is on no causal loop.** -/
theorem eq_of_le_of_le_of_mem_sing_zero
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) {S : Set M}
    (hS : C.IsCauchySurface S) {s q : M} (hsS : s ∈ S) (hs : s ∈ SFALocal.sing M 0)
    (hsq : C.le ⊤ s q) (hqs : C.le ⊤ q s) : q = s := by
  by_contra hne
  obtain ⟨φ, R, O, hφ, hφS, hRc, hO, hSO, hOR, hkeep⟩ := exists_flow_radius hC
  obtain ⟨P, hP, hPs⟩ := exists_period hC hφ hφS hs hsq hqs hne
  haveI : LocallyCompactSpace M :=
    @ChartedSpace.locallyCompactSpace (ℝ × ℂ) M _ _
      (smoothStructure (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl) _
  have hsing : s ∈ Sing (Flat.isom 2) (Minkowski 2) M := SFALocal.sing_subset 0 hs
  -- the closed orbit `L`
  set L : Set M := (fun t => φ t s) '' Icc 0 P with hL
  have hLc : IsCompact L :=
    isCompact_Icc.image (φ.continuous continuous_id continuous_const)
  have horb : ∀ t, φ t s ∈ L := by
    intro t
    have hper : Function.Periodic (fun t => φ t s) P := fun t => by
      show φ (t + P) s = φ t s
      rw [Flow.map_add, hPs]
    obtain ⟨t', ht', htt⟩ := hper.exists_mem_Ico₀ hP t
    exact ⟨t', Ico_subset_Icc_self ht', htt.symm⟩
  have hLS : ∀ z ∈ L, z ∈ Sing (Flat.isom 2) (Minkowski 2) M := by
    rintro _ ⟨t, -, rfl⟩; exact hφS s hsing t
  have hsL : ∀ z ∈ L, C.le ⊤ s z ∧ C.le ⊤ z s := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hφ.le s ht.1
    have h2 := hφ.le s ht.2
    rw [Flow.map_zero_apply] at h1
    rw [hPs] at h2
    exact ⟨h1, h2⟩
  -- the neighbourhood of `L`: in `J⁺(s)`, with no other singular point
  have hnhds : ∀ z ∈ L, {y | C.le ⊤ s y ∧
      (y ∈ Sing (Flat.isom 2) (Minkowski 2) M → y ∈ L) ∧ y ∈ O} ∈ 𝓝 z := by
    intro z hz
    have h1 : {y | C.le ⊤ s y} ∈ 𝓝 z := by
      obtain ⟨a, -, b, -, hab⟩ := SFALocal.tarentin hC z univ univ_mem
      have hza : z ∈ interior (C.Jplus ⊤ {a}) := interior_mono Causality.diamond_subset_Jplus hab
      have haz : C.le ⊤ a z := by simpa using interior_subset hza
      obtain ⟨u, -, hu⟩ := exists_flow_eq_of_le hC hφ hφS hs (C.le_trans haz (hsL z hz).2)
      have haL : a ∈ L := by
        have := horb (-u)
        rwa [← hu, flow_neg_apply_apply] at this
      refine mem_of_superset (mem_interior_iff_mem_nhds.1 hza) fun y hy => ?_
      exact C.le_trans (hsL a haL).1 (by simpa using hy)
    have h2 : {y | y ∈ Sing (Flat.isom 2) (Minkowski 2) M → y ∈ L} ∈ 𝓝 z := by
      obtain ⟨e, N, hN, hzN, -, -, hNr⟩ := exists_time_eq hC hφ hφS (hLS z hz)
      filter_upwards [hN.mem_nhds hzN] with y hy hyS
      obtain ⟨t, -, rfl⟩ := hz
      rcases le_total (e (φ t s)).1 (e y).1 with h | h
      · obtain ⟨u, -, rfl⟩ := hNr _ hzN y hy (hφS s hsing t) hyS h
        rw [← Flow.map_add]; exact horb _
      · obtain ⟨u, -, hu⟩ := hNr y hy _ hzN hyS (hφS s hsing t) h
        have h3 : φ (-u) (φ u y) = y := flow_neg_apply_apply φ u y
        rw [hu, ← Flow.map_add] at h3
        rw [← h3]; exact horb _
    filter_upwards [h1, h2, hO.mem_nhds (hSO (hLS z hz))] with y a b c using ⟨a, b, c⟩
  obtain ⟨K, hK, hLK, hKG⟩ := exists_compact_between hLc isOpen_interior fun z hz =>
    mem_interior_iff_mem_nhds.2 (hnhds z hz)
  have hKG' : ∀ y ∈ K, C.le ⊤ s y ∧ (y ∈ Sing (Flat.isom 2) (Minkowski 2) M → y ∈ L) ∧ y ∈ O :=
    fun y hy => (interior_subset (hKG hy) : y ∈ {y | C.le ⊤ s y ∧
      (y ∈ Sing (Flat.isom 2) (Minkowski 2) M → y ∈ L) ∧ y ∈ O})
  have hs0 : R s = 0 := (hOR s (hSO hsing)).2.2 hsing
  have hsLm : s ∈ L := by simpa [Flow.map_zero_apply] using horb 0
  -- `R ≥ m > 0` on the frontier of `K`
  obtain ⟨m, hm, hmE⟩ : ∃ m, 0 < m ∧ ∀ y ∈ K \ interior K, m ≤ R y := by
    have hE : IsCompact (K \ interior K) := hK.diff isOpen_interior
    rcases (K \ interior K).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => absurd (h ▸ hy) (notMem_empty y)⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hE.exists_isMinOn h hRc.continuousOn
      obtain ⟨-, h2, h3⟩ := hKG' y₀ hy₀.1
      refine ⟨R y₀, (hOR y₀ h3).1.lt_of_ne fun h => hy₀.2 (hLK (h2 ((hOR y₀ h3).2.1 h.symm))),
        fun y hy => hmin hy⟩
  -- a regular point near `s`
  obtain ⟨x, ⟨hxK, hxm⟩, hxS⟩ : ∃ x, (x ∈ interior K ∧ R x < m) ∧
      x ∉ Sing (Flat.isom 2) (Minkowski 2) M := by
    by_contra hcon
    push Not at hcon
    have hopen : IsOpen (interior K ∩ R ⁻¹' Iio m) := isOpen_interior.inter (isOpen_Iio.preimage hRc)
    have : s ∈ interior (Sing (Flat.isom 2) (Minkowski 2) M) :=
      mem_interior.2 ⟨_, fun y hy => hcon y hy, hopen, hLK hsLm, by
        show R s < m
        rw [hs0]; exact hm⟩
    rw [(isSkeletal_sing (Flat.isom 2) (Minkowski 2) M).interior_eq_empty] at this
    exact this
  have hxR : R x ≠ 0 := fun h => hxS ((hOR x (hKG' x (interior_subset hxK)).2.2).2.1 h)
  -- its orbit stays in `K`
  have hstay : ∀ t, φ t x ∈ K ∧ R (φ t x) = R x := by
    have hcont : Continuous fun t => φ t x := φ.continuous continuous_id continuous_const
    have hcl : IsClosed {t | φ t x ∈ K ∧ R (φ t x) = R x} :=
      (hK.isClosed.preimage hcont).inter (isClosed_eq (hRc.comp hcont) continuous_const)
    have hop : IsOpen {t | φ t x ∈ K ∧ R (φ t x) = R x} := by
      refine isOpen_iff_mem_nhds.2 fun t ht => ?_
      have hint : φ t x ∈ interior K := by
        by_contra h
        have := hmE _ ⟨ht.1, h⟩
        rw [ht.2] at this
        exact absurd hxm (not_lt.2 this)
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
        (hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint))
      refine mem_of_superset (Metric.ball_mem_nhds t hδ) fun t' ht' => ?_
      have hOt : ∀ r ∈ uIcc t t', φ r x ∈ interior K := fun r hr =>
        hsub ((convex_ball t δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) ht' hr)
      refine ⟨interior_subset (hOt t' right_mem_uIcc), ?_⟩
      rw [← ht.2]
      rcases le_total t t' with h | h
      · exact hkeep x t t' h fun r hr =>
          (hKG' _ (interior_subset (hOt r (Icc_subset_uIcc hr)))).2.2
      · exact (hkeep x t' t h fun r hr =>
          (hKG' _ (interior_subset (hOt r (Icc_subset_uIcc' hr)))).2.2).symm
    have huniv := IsClopen.eq_univ (⟨hcl, hop⟩ : IsClopen {t | φ t x ∈ K ∧ R (φ t x) = R x})
      ⟨0, by rw [mem_setOf_eq, Flow.map_zero_apply]; exact ⟨interior_subset hxK, rfl⟩⟩
    exact fun t => huniv.ge (mem_univ t)
  -- it meets `S`, at `s`
  obtain ⟨t, ht⟩ := hφ.exists_apply_mem hS x
  obtain ⟨h1, h2⟩ := hstay t
  have h3 : s = φ t x := hS.eq_of_le_of_t1_secondCountable
    (SFALocal.causallyArcConnected C.absolutelyMinimal hC) hsS ht (hKG' _ h1).1
  rw [← h3, hs0] at h2
  exact hxR h2.symm

end SingularCauchyCausal

end Causal
