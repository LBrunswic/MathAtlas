import GX.BBS.AdSCover
import GX.BBS.SingularCausality
import GX.BBS.InteractionClause
import GX.BBS.StableCausality

/-!
# `ũAdS₃` as a regular singular κ-structure at `κ = −1`: its curves of record are `AdSCover.IsCausalCurve`, its `Causal.Causality` is `regularCausality`, `θ` is a time coordinate for it, the affine charts `𝒜_n` and their centres are ordered by it

Target `T-bbs-ads-cover-causality` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214;
route `papers/bbs/NOTES-3+1.md` N15 § 3). Source `papers/bbs/legacy/labeled/colI_v1.tex`,
l.446–465 (background prose, no ledger label). No label is marked. 0 `sorry`, standard axioms
only; imports the strict `GX.BBS.AdSCover`, `GX.BBS.SingularCausality`, `GX.BBS.InteractionClause`
(for `IsCurveV`) and `GX.BBS.StableCausality` (for `IsChronological`).

> This sequence is totally ordered, every term lying in the future of the previous one and in the
> past of the next one. (l.450–451)

## Main declarations (`d = 2`: `SingularKStructure` is at `d = 2`)

* **The structure.** `GX.adsCoverStructure : SingularKStructure (−1) (AdSCover 2)`: `sing = ∅`,
  its atlas the maximal atlas of the pulled-back `(G₋₁, X₋₁)`-structure (`maximalAtlas_adsCover`).
* **Its curves of record.** `GX.adsCover_rel_iff_chart`: for every `G₋₁`-invariant `R`, `R` read
  through a chart of the maximal atlas is `R` read through `π`, near every point of its source
  (the `kle_chart_iff` of `AdSCover`, every invariant `R`); hence
  **`GX.adsCoverStructure_isCurve_iff`**: FutPast's `IsCurve R γ` is `AdSCover.IsCausalCurve R γ`
  for every `G₋₁`-invariant `R` (`KLe (−1)`, `KLt (−1)` among them), and so is the curve of record
  through interactions `IsCurveV` (`GX.adsCoverStructure_isCurveV_iff`; no interaction, `sing = ∅`).
* **Its Causality.** **`GX.adsCoverCausality := regularCausality (hasChords_of_nonpos _) rfl`**, with
  `adsCoverCausality_le_iff`, `adsCoverCausality_lt_iff` (chains of `AdSCover.IsCausalCurve`).
* **Windows.** `GX.parWin_subset_of_le`, `GX.exists_parWin_mapsTo` (a curve continuous on `[0, 1]`
  stays in a neighbourhood of `γ s` on a window of `s`).
* **Time order.** `θ` increases strictly along every time-like curve
  (`GX.angle_lt_of_isCausalCurve_klt`, every `d`); `θ` is non-decreasing for `≤_U` and increasing for `≪_U`, on every open `U`
  (**`GX.angle_le_of_adsCoverCausality_le`**, **`GX.angle_lt_of_adsCoverCausality_lt`**), so the
  Causality is chronological (`GX.isChronological_adsCoverCausality`); a causal chain from `𝒜_n`
  to `𝒜_m` has `n ≤ m` (**`GX.le_of_adsCoverCausality_le_adsChart`**), so
  `J⁺_U(𝒜_n) ∩ 𝒜_m = ∅` for `m < n` (`GX.jplus_adsChart_inter_eq_empty`, and `I⁺` likewise).
* **Instance.** Two points of the time axis are chronologically related
  (`GX.adsCoverCausality_lt_axis`); **`adsCentre n ≪ adsCentre (n + 1)`**
  (`GX.adsCoverCausality_lt_adsCentre`) and `¬ adsCentre (n + 1) ≤ adsCentre n`
  (`GX.not_adsCoverCausality_le_adsCentre_succ`).

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| `ũAdS₃` with its AdS structure (l.446) | ✓ `AdSCover 2` with the pull-back structure (DEC-259 (d), DEC-262), as `SingularKStructure (−1)` with `sing = ∅` |
| its causal curves (l.1031–1034, the curves of record) | ✓ `IsCurve`, `IsCurveV` of the structure, equal to `AdSCover.IsCausalCurve` (every invariant `R`) |
| its causality (`I^±`, `J^±`) | ⚠ definitional (DEC-213, SingularCausality SCOPE (a)): chains of curves inside `U`, the Causality `regularCausality` |
| « every term lying in the future of the previous one » (l.450–451) | ⚠ in part (SCOPE (b)): at the centres only, `adsCentre n ≪ adsCentre (n + 1)`; « totally ordered »: a causal chain from `𝒜_n` to `𝒜_m` has `n ≤ m` |

## SCOPE (disclosed)

* **(a) `d = 2` only**: FutPast's `SingularKStructure` is at `d = 2`, the paper's `ũAdS₃`.
* **(b) Not here**: that every point of `𝒜_{n+1}` (not only its centre) is in the future of some
  point of `𝒜_n`; the futures of a lifted geodesic (T-bbs-ads-btz-lines); that `θ` is a time
  function in the sense of `Causal.Causality.IsTimeFunction` (a strong morphism: openness of the
  images is not proved here).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`
through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Real Relation

namespace GX

open AdSCover

/-! ## 1. The structure -/

/-- **`ũAdS₃` as a regular singular κ-structure at `κ = −1`**: no singular point, the atlas the
maximal atlas of the pulled-back `(G₋₁, X₋₁)`-structure. -/
def adsCoverStructure : SingularKStructure (-1) (AdSCover 2) where
  sing := ∅
  atlas := (gxGroupoid (kGroup (-1) 2) (kModel (-1) 2)).maximalAtlas (AdSCover 2)
  compatible := fun _ he _ he' => StructureGroupoid.compatible_of_mem_maximalAtlas he he'
  support_eq := by
    ext x
    simp only [compl_empty, mem_univ, iff_true]
    exact mem_support.2 ⟨chartAt (kModel (-1) 2) x,
      StructureGroupoid.chart_mem_maximalAtlas _ x, mem_chart_source _ x⟩

@[simp] theorem adsCoverStructure_sing : adsCoverStructure.sing = ∅ := rfl

/-! ## 2. Its curves of record -/

/-- **Every `G₋₁`-invariant relation read through a chart of the maximal atlas is the relation read
through `π`**, near every point of the chart's source. -/
theorem adsCover_rel_iff_chart {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant (-1) R)
    {e : OpenPartialHomeomorph (AdSCover 2) (kModel (-1) 2)}
    (he : e ∈ (gxGroupoid (kGroup (-1) 2) (kModel (-1) 2)).maximalAtlas (AdSCover 2))
    {x : AdSCover 2} (hx : x ∈ e.source) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, (R (e a : KAmb 2) (e b : KAmb 2) ↔
      R (adsCover a : KAmb 2) (adsCover b : KAmb 2)) := by
  rw [maximalAtlas_adsCover] at he
  obtain ⟨g, hg⟩ := he x hx
  refine ⟨_, hg, fun a ha b hb => ?_⟩
  have ha' : adsCover a = g • e a := by simpa [chartAt_self_eq] using ha
  have hb' : adsCover b = g • e b := by simpa [chartAt_self_eq] using hb
  rw [ha', hb']
  exact (hR g _ _ (e a).2).symm

/-- A window `parWin s δ` inside a smaller one. -/
theorem parWin_subset_of_le {s δ ε : ℝ} (h : δ ≤ ε) : parWin s δ ⊆ parWin s ε :=
  fun _ ht => ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, ht.2⟩

/-- **A curve continuous on `[0, 1]` stays in a neighbourhood of `γ s` on a window of `s`.** -/
theorem exists_parWin_mapsTo {X : Type*} [TopologicalSpace X] {γ : ℝ → X}
    (hc : ContinuousOn γ (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {U : Set X}
    (hU : U ∈ 𝓝 (γ s)) : ∃ δ > 0, ∀ t ∈ parWin s δ, γ t ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hc s hs hU)
  refine ⟨δ, hδ, fun t ht => hsub ⟨?_, ht.2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1.1, ht.1.2]

/-- **The curves of record of `ũAdS₃` are `AdSCover.IsCausalCurve`**, for every `G₋₁`-invariant
relation `R` (`KLe (−1)`: causal, `KLt (−1)`: time-like). -/
theorem adsCoverStructure_isCurve_iff {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant (-1) R)
    {γ : ℝ → AdSCover 2} : adsCoverStructure.IsCurve R γ ↔ AdSCover.IsCausalCurve R γ := by
  constructor
  · rintro ⟨hc, hreg, -⟩
    refine ⟨hc, fun s hs => ?_⟩
    obtain ⟨e, he, ε, hε, h⟩ := hreg s hs (notMem_empty _)
    have hsw : s ∈ parWin s ε := ⟨⟨by linarith, by linarith⟩, hs⟩
    obtain ⟨U, hU, hUR⟩ := adsCover_rel_iff_chart hR he (h s hsw).1
    obtain ⟨δ, hδ, hδU⟩ := exists_parWin_mapsTo hc hs hU
    refine ⟨min ε δ, lt_min hε hδ, fun s₁ hs₁ s₂ hs₂ h12 => ?_⟩
    have l := parWin_subset_of_le (s := s) (min_le_left ε δ)
    have r := parWin_subset_of_le (s := s) (min_le_right ε δ)
    exact (hUR _ (hδU _ (r hs₁)) _ (hδU _ (r hs₂))).1 ((h s₁ (l hs₁)).2 s₂ (l hs₂) h12)
  · rintro ⟨hc, hloc⟩
    refine ⟨hc, fun s hs _ => ?_, fun s _ hl => absurd hl.1 (notMem_empty _)⟩
    obtain ⟨ε, hε, h⟩ := hloc s hs
    have he : chartAt (kModel (-1) 2) (γ s) ∈
        (gxGroupoid (kGroup (-1) 2) (kModel (-1) 2)).maximalAtlas (AdSCover 2) :=
      StructureGroupoid.chart_mem_maximalAtlas _ _
    obtain ⟨U, hU, hUR⟩ := adsCover_rel_iff_chart hR he (mem_chart_source _ _)
    obtain ⟨δ, hδ, hδU⟩ := exists_parWin_mapsTo hc hs (inter_mem hU
      ((chartAt (kModel (-1) 2) (γ s)).open_source.mem_nhds (mem_chart_source _ _)))
    refine ⟨_, he, min ε δ, lt_min hε hδ, fun s₁ hs₁ => ⟨(hδU s₁ ?_).2, fun s₂ hs₂ h12 => ?_⟩⟩
    · exact parWin_subset_of_le (min_le_right ε δ) hs₁
    have l := parWin_subset_of_le (s := s) (min_le_left ε δ)
    have r := parWin_subset_of_le (s := s) (min_le_right ε δ)
    exact (hUR _ (hδU _ (r hs₁)).1 _ (hδU _ (r hs₂)).1).2 (h s₁ (l hs₁) s₂ (l hs₂) h12)

/-- **The same for the curve of record through interactions** (`IsCurveV`, DEC-269 (c)). -/
theorem adsCoverStructure_isCurveV_iff {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant (-1) R)
    {γ : ℝ → AdSCover 2} : adsCoverStructure.IsCurveV R γ ↔ AdSCover.IsCausalCurve R γ := by
  rw [SingularChartStructure.isCurveV_iff_of_not_interaction
    fun _ _ hi => absurd hi.1 (notMem_empty _)]
  exact adsCoverStructure_isCurve_iff hR

/-! ## 3. Its Causality -/

/-- **The Causality of `ũAdS₃`**: `regularCausality` of the regular structure (`κ = −1 ≤ 0`). -/
def adsCoverCausality : Causal.Causality (AdSCover 2) :=
  adsCoverStructure.regularCausality (hasChords_of_nonpos (by norm_num)) rfl

theorem adsCoverCausality_le_iff {U : TopologicalSpace.Opens (AdSCover 2)} {x y : AdSCover 2} :
    adsCoverCausality.le U x y ↔
      TransGen (CurveJoin (AdSCover.IsCausalCurve (KLe (-1))) U) x y := by
  have hΓ : adsCoverStructure.IsCurve (KLe (-1)) = AdSCover.IsCausalCurve (KLe (-1)) :=
    funext fun _ => propext (adsCoverStructure_isCurve_iff (isKInvariant_kle (-1)))
  show TransGen (CurveJoin (adsCoverStructure.IsCurve (KLe (-1))) U) x y ↔ _
  rw [hΓ]

theorem adsCoverCausality_lt_iff {U : TopologicalSpace.Opens (AdSCover 2)} {x y : AdSCover 2} :
    adsCoverCausality.lt U x y ↔
      TransGen (CurveJoin (AdSCover.IsCausalCurve (KLt (-1))) U) x y := by
  have hΓ : adsCoverStructure.IsCurve (KLt (-1)) = AdSCover.IsCausalCurve (KLt (-1)) :=
    funext fun _ => propext (adsCoverStructure_isCurve_iff (isKInvariant_klt (-1)))
  show TransGen (CurveJoin (adsCoverStructure.IsCurve (KLt (-1))) U) x y ↔ _
  rw [hΓ]

/-! ## 4. Time order -/

/-- **`θ` increases strictly along a future time-like curve of `ũAdS`** (every `d`). -/
theorem angle_lt_of_isCausalCurve_klt {d : ℕ} {γ : ℝ → AdSCover d}
    (hγ : AdSCover.IsCausalCurve (KLt (-1)) γ) : (γ 0).angle < (γ 1).angle := by
  have hle : AdSCover.IsCausalCurve (KLe (-1)) γ := ⟨hγ.1, fun s hs => by
    obtain ⟨ε, hε, h⟩ := hγ.2 s hs
    exact ⟨ε, hε, fun a ha b hb hab => KLt.kle (h a ha b hb hab)⟩⟩
  have hmono := monotoneOn_angle_of_isCausalCurve hle
  obtain ⟨ε, hε, h⟩ := hγ.2 0 ⟨le_rfl, zero_le_one⟩
  set t := min (ε / 2) 1 with ht_def
  have ht : 0 < t := lt_min (by linarith) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htε : t ≤ ε / 2 := min_le_left _ _
  have h0w : (0 : ℝ) ∈ parWin 0 ε := ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩
  have htw : t ∈ parWin 0 ε := ⟨⟨by linarith, by linarith⟩, ht.le, ht1⟩
  have hK := h 0 h0w t htw ht
  rw [klt_neg_one_iff (adsCover _).2 (adsCover _).2, adsTime_adsCover] at hK
  have hpos := mul_pos (adsRad_pos (γ 0).space) (adsRad_pos (γ t).space)
  have hsin : 0 < Real.sin ((γ t).angle - (γ 0).angle) :=
    (mul_pos_iff_of_pos_left hpos).1 hK.2.2
  have h0t := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht.le, ht1⟩ ht.le
  have ht1' := hmono ⟨ht.le, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1
  by_contra hn
  rw [not_lt] at hn
  have he : (γ t).angle - (γ 0).angle = 0 := by linarith
  rw [he, Real.sin_zero] at hsin
  exact lt_irrefl _ hsin

/-- **`θ` is non-decreasing for `≤_U`**, on every open `U`. -/
theorem angle_le_of_adsCoverCausality_le {U : TopologicalSpace.Opens (AdSCover 2)}
    {x y : AdSCover 2} (h : adsCoverCausality.le U x y) : x.angle ≤ y.angle := by
  have key : ∀ a b : AdSCover 2,
      CurveJoin (AdSCover.IsCausalCurve (KLe (-1))) (U : Set (AdSCover 2)) a b → a.angle ≤ b.angle := by
    rintro a b ⟨γ, hγ, -, rfl, rfl⟩
    exact monotoneOn_angle_of_isCausalCurve hγ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_le_one
  rw [adsCoverCausality_le_iff] at h
  induction h with
  | single hab => exact key _ _ hab
  | tail _ hbc ih => exact ih.trans (key _ _ hbc)

/-- **`θ` is increasing for `≪_U`**, on every open `U`. -/
theorem angle_lt_of_adsCoverCausality_lt {U : TopologicalSpace.Opens (AdSCover 2)}
    {x y : AdSCover 2} (h : adsCoverCausality.lt U x y) : x.angle < y.angle := by
  have key : ∀ a b : AdSCover 2,
      CurveJoin (AdSCover.IsCausalCurve (KLt (-1))) (U : Set (AdSCover 2)) a b → a.angle < b.angle := by
    rintro a b ⟨γ, hγ, -, rfl, rfl⟩
    exact angle_lt_of_isCausalCurve_klt hγ
  rw [adsCoverCausality_lt_iff] at h
  induction h with
  | single hab => exact key _ _ hab
  | tail _ hbc ih => exact ih.trans (key _ _ hbc)

/-- **The Causality of `ũAdS₃` is chronological.** -/
theorem isChronological_adsCoverCausality : IsChronological adsCoverCausality :=
  fun _ hx => lt_irrefl _ (angle_lt_of_adsCoverCausality_lt hx)

/-- **The affine charts are ordered by the Causality**: a causal chain from `𝒜_n` to `𝒜_m`, in
any open set, has `n ≤ m`. -/
theorem le_of_adsCoverCausality_le_adsChart {U : TopologicalSpace.Opens (AdSCover 2)}
    {x y : AdSCover 2} (h : adsCoverCausality.le U x y) {n m : ℤ} (hx : x ∈ adsChart n)
    (hy : y ∈ adsChart m) : n ≤ m :=
  le_of_lt_half_pi (hx.1.trans ((angle_le_of_adsCoverCausality_le h).trans_lt hy.2))

/-- **`J⁺_U(𝒜_n)` misses every earlier chart.** -/
theorem jplus_adsChart_inter_eq_empty (U : TopologicalSpace.Opens (AdSCover 2)) {n m : ℤ}
    (hmn : m < n) : adsCoverCausality.Jplus U (adsChart n) ∩ adsChart m = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro y ⟨⟨x, hx, hxy⟩, hy⟩
  exact absurd (le_of_adsCoverCausality_le_adsChart hxy hx hy) (not_le.2 hmn)

/-- **`I⁺_U(𝒜_n)` misses every earlier chart.** -/
theorem iplus_adsChart_inter_eq_empty (U : TopologicalSpace.Opens (AdSCover 2)) {n m : ℤ}
    (hmn : m < n) : adsCoverCausality.Iplus U (adsChart n) ∩ adsChart m = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro y ⟨⟨x, hx, hxy⟩, hy⟩
  exact absurd (le_of_adsCoverCausality_le_adsChart (adsCoverCausality.le_of_lt hxy) hx hy)
    (not_le.2 hmn)

/-! ## 5. Instance: the time axis and the centres -/

/-- **Two points of the time axis are chronologically related** in `ũAdS₃`. -/
theorem adsCoverCausality_lt_axis {θ θ' : ℝ} (h : θ < θ') :
    adsCoverCausality.lt ⊤ (mk θ 0) (mk θ' 0) := by
  rw [adsCoverCausality_lt_iff]
  exact TransGen.single ⟨_, isCausalCurve_axis h, fun _ _ => trivial, by simp, by simp⟩

/-- **Every centre is in the chronological past of the next** (l.450–451, at the centres). -/
theorem adsCoverCausality_lt_adsCentre (n : ℤ) :
    adsCoverCausality.lt ⊤ (adsCentre n) (adsCentre (n + 1)) := by
  have hpi := pi_pos
  exact adsCoverCausality_lt_axis (by push_cast; linarith)

/-- **No centre is in the causal past of the previous one**, on any open set. -/
theorem not_adsCoverCausality_le_adsCentre_succ (U : TopologicalSpace.Opens (AdSCover 2)) (n : ℤ) :
    ¬ adsCoverCausality.le U (adsCentre (n + 1)) (adsCentre n) := by
  intro h
  have h' := angle_le_of_adsCoverCausality_le h
  simp only [adsCentre, angle_mk] at h'
  have hpi := pi_pos
  push_cast at h'
  linarith

end GX
