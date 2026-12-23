import Causal.Model.EAlphaGX

/-!
# The relations of `E_κ`, `κ > 0`, are those of its future causal and chronological curves

No label of `ETT.tex` is marked here. Cited: `defi:causal_Ealpha` — `ETT.tex:1335`.

> for $\U\subset \mass{\alpha}$ open and $x,y\in \U$, one sets $x\leq_\U y$ (resp. $x\ll_\U y$) if
> and only if there is a future causal (resp. chronological) curve from $x$ to $y$ in $\U$.
> (`ETT.tex:1337–1339`)

`Causal.massive` defines `≤_U` and `≪_U` by graphs over the time axis of `1`-Lipschitz, resp.
uniformly contracting, maps into the cone. The paper takes the definition of its curves from
brunswic2021cauchy, where a curve of a flat spacetime is future causal (resp. timelike) if it is
« locally increasing for the order ≤ (resp. ≪) of 𝔼 in charts » (`papers/btz`, `BTZ_1.tex:218`).
`IsFutureCausalCurve` and `IsFutureChronalCurve` say this of a continuous curve of `E_κ`, in the
charts of the maximal a.e. atlas (DEC-25), at the points off the singular line; on the line, which
no chart reaches when `κ ≠ 2π`, they ask only that the time coordinate do not decrease along the
curve (resp. increase strictly).

* `massive_le_iff_exists_futureCausalCurve`, `massive_lt_iff_exists_futureChronalCurve`: for every
  open `U`, `x ≤_U y` (resp. `x ≪_U y`) if and only if such a curve of `U` runs from `x` to `y`.

The condition on the line is the weakest that is future-directed, and the curves of the library
satisfy it. So any notion of future causal curve between the two, whatever it asks where a curve
meets the line, defines the same relations.

## Hypothesis checklist

| paper | here |
|---|---|
| `α > 0` | ✓ carried, every `α`, `2π` included |
| future causal, chronological curve | ⚠ read: as in the source cited, off the line; time non-decreasing, increasing, on it |
| `U` open, `x, y ∈ U` | ✓ every open `U`; membership follows from either side |

## SCOPE (disclosed)

* `α = 0` is not treated: DEC-150 and DEC-151 rule its reading.
* The curves are parametrised by `[0, 1]` and may pause in the causal case (DEC-6).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Metric

attribute [local instance] EAlphaGX.singularGX

variable {α : ℝ} [Fact (0 < α)]

/-- Near the parameter `s`, the curve `γ` over `I`, read in a chart of the flat structure of `E_α`
around `γ s`, goes up for the relation `r` of Minkowski space. -/
def IncreasesInChartAt (r : Minkowski 2 → Minkowski 2 → Prop) (γ : ℝ → Massive α) (I : Set ℝ)
    (s : ℝ) : Prop :=
  ∃ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (Massive α), γ s ∈ e.source ∧
    ∃ ε > 0, ∀ a ∈ I, ∀ b ∈ I, |a - s| < ε → |b - s| < ε → a < b → r (e (γ a)) (e (γ b))

/-- **A future causal curve of `U`** in `E_α`, over `[0, 1]`: continuous, its time coordinate does
not decrease, and off the singular line it goes up for `≤` of Minkowski space in the charts. -/
structure IsFutureCausalCurve (U : Opens (Massive α)) (γ : ℝ → Massive α) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U
  time : MonotoneOn (fun s => (γ s).1) (Icc 0 1)
  chart : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ singLine α →
    IncreasesInChartAt (fun p q => (minkowski 2).le ⊤ p q) γ (Icc 0 1) s

/-- **A future chronological curve of `U`** in `E_α`, over `[0, 1]`: continuous, its time coordinate
increases strictly, and off the singular line it goes up for `≪` of Minkowski space in the charts. -/
structure IsFutureChronalCurve (U : Opens (Massive α)) (γ : ℝ → Massive α) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U
  time : StrictMonoOn (fun s => (γ s).1) (Icc 0 1)
  chart : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ singLine α →
    IncreasesInChartAt (fun p q => (minkowski 2).lt ⊤ p q) γ (Icc 0 1) s

namespace EAlphaCurves

/-- A chart read backwards: near a point of its source, `≤` of Minkowski space between the images
gives the cone inequality, and `≪` the strict one. -/
theorem dist_of_chart {e : OpenPartialHomeomorph (Massive α) (Minkowski 2)}
    (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (Massive α)) {x : Massive α} (hx : x ∈ e.source) :
    ∃ V ∈ 𝓝 x, ∀ p ∈ V, ∀ q ∈ V,
      ((minkowski 2).le ⊤ (e p) (e q) → dist p.2 q.2 ≤ q.1 - p.1) ∧
      ((minkowski 2).lt ⊤ (e p) (e q) → dist p.2 q.2 < q.1 - p.1) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hx)
  let U : Opens (Massive α) := chartSource e
  have hiso := EAlphaGX.chartIso_of_mem_aeAtlas e he U le_rfl
  have himg : ∀ z, dist z (e x) < ρ → z ∈ (chartImage e U : Set (Minkowski 2)) := fun z hz =>
    ⟨e.symm z, ⟨e.map_target (hball hz), e.map_target (hball hz)⟩, e.right_inv (hball hz)⟩
  refine ⟨e.source ∩ e ⁻¹' ball (e x) (ρ / 3),
    (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hx, mem_ball_self (by positivity)⟩, ?_⟩
  rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩
  have h1 : dist (e p) (e x) < ρ / 3 := hp'
  have h2 : dist (e q) (e x) < ρ / 3 := hq'
  have hb : ∀ z, dist z (e p) < 2 * ρ / 3 → z ∈ (chartImage e U : Set (Minkowski 2)) :=
    fun z hz => himg z (by linarith [dist_triangle z (e p) (e x)])
  have ht : (e q).1 - (e p).1 < 2 * ρ / 3 := by
    have h3 : dist (e q).1 (e p).1 ≤ dist (e q) (e p) := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at h3
    linarith [le_abs_self ((e q).1 - (e p).1), dist_triangle_right (e q) (e p) (e x)]
  constructor
  · intro h
    have h' := staticCausality.le_top_iff.1 h
    exact ((hiso p hp q hq).1.2
      (staticLe_of_ball hb (by linarith [dist_nonneg (x := (e p).2) (y := (e q).2)]) h' ht)).dist_le
  · intro h
    exact ((hiso p hp q hq).2.2
      (staticLt_of_ball hb (staticCausality.lt_top_iff.1 h) ht)).dist_lt

/-- Every point off the singular line lies in a chart. -/
theorem exists_chart {x : Massive α} (hx : x ∉ singLine α) :
    ∃ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (Massive α), x ∈ e.source :=
  mem_support.1 (EAlphaGX.regPart_subset_reg hx)

/-- A chart condition at `s` gives the cone inequality near `s`. -/
theorem local_of_chart {R : Minkowski 2 → Minkowski 2 → Prop} {Q : Massive α → Massive α → Prop}
    (hR : ∀ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (Massive α), ∀ x ∈ e.source, ∃ V ∈ 𝓝 x,
      ∀ p ∈ V, ∀ q ∈ V, R (e p) (e q) → Q p q)
    {γ : ℝ → Massive α} (hγ : ContinuousOn γ (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : IncreasesInChartAt R γ (Icc 0 1) s) :
    ∃ ε > 0, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |a - s| < ε → |b - s| < ε → a < b →
      Q (γ a) (γ b) := by
  obtain ⟨e, he, hse, ε, hε, h⟩ := h
  obtain ⟨V, hV, hVQ⟩ := hR e he _ hse
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhdsWithin_iff.1 (hγ s hs hV)
  refine ⟨min ε δ, lt_min hε hδ, fun a ha b hb has hbs hab => ?_⟩
  have hin : ∀ c ∈ Icc (0 : ℝ) 1, |c - s| < min ε δ → γ c ∈ V := fun c hc hcs =>
    hδV ⟨by rw [mem_ball, Real.dist_eq]; exact hcs.trans_le (min_le_right _ _), hc⟩
  exact hVQ _ (hin a ha has) _ (hin b hb hbs)
    (h a ha b hb (has.trans_le (min_le_left _ _)) (hbs.trans_le (min_le_left _ _)) hab)

/-- Local cone inequalities make a curve of the library, for `≤` and for `≪`. -/
theorem curveOn_of_local {W : Opens (Massive α)} {γ : ℝ → Massive α} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hW : ∀ s ∈ Icc a b, γ s ∈ W) :
    ((∀ t ∈ Icc a b, ∃ ε > 0, ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, |s - t| < ε → |s' - t| < ε → s < s' →
        dist (γ s).2 (γ s').2 ≤ (γ s').1 - (γ s).1) → (massive α).CausalCurveOn W γ a b) ∧
    ((∀ t ∈ Icc a b, ∃ ε > 0, ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, |s - t| < ε → |s' - t| < ε → s < s' →
        dist (γ s).2 (γ s').2 < (γ s').1 - (γ s).1) → (massive α).ChronalCurveOn W γ a b) := by
  have key : ∀ t ∈ Icc a b, ∀ N : Opens (Massive α), γ t ∈ N → ∃ δ > 0, ∀ s ∈ Icc a b,
      ∀ s' ∈ Icc a b, |s - t| < δ → |s' - t| < δ → ∃ ρ, (∀ z, dist z (γ s) < ρ → z ∈ N) ∧
        (γ s').1 - (γ s).1 < ρ := by
    intro t ht N hN
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 N.isOpen _ hN
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hγ t ht) (ρ / 3) (by positivity)
    refine ⟨δ, hδ, fun s hs s' hs' h1 h2 => ⟨2 * ρ / 3, fun z hz => hball ?_, ?_⟩⟩
    · have := hδ' hs (by rwa [Real.dist_eq])
      rw [mem_ball]
      linarith [dist_triangle z (γ s) (γ t)]
    · have e1 := hδ' hs (by rwa [Real.dist_eq])
      have e2 := hδ' hs' (by rwa [Real.dist_eq])
      have h3 : dist (γ s').1 (γ s).1 ≤ dist (γ s') (γ s) := by
        rw [Prod.dist_eq]; exact le_max_left _ _
      rw [Real.dist_eq] at h3
      linarith [le_abs_self ((γ s').1 - (γ s).1), dist_triangle_right (γ s') (γ s) (γ t)]
  constructor
  · refine fun h => ⟨hW, fun t ht N _ hN => ?_⟩
    obtain ⟨ε, hε, h⟩ := h t ht
    obtain ⟨δ, hδ, hk⟩ := key t ht N hN
    refine ⟨t - min ε δ, t + min ε δ, by linarith [lt_min hε hδ], by linarith [lt_min hε hδ],
      fun s hs s' hs' h1 h2 h3 => ?_⟩
    have a1 : |s - t| < min ε δ := abs_lt.2 ⟨by linarith, by linarith⟩
    have a2 : |s' - t| < min ε δ := abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨ρ, hb, hr⟩ := hk s hs s' hs' (a1.trans_le (min_le_right _ _))
      (a2.trans_le (min_le_right _ _))
    have hd := h s hs s' hs' (a1.trans_le (min_le_left _ _)) (a2.trans_le (min_le_left _ _)) h2
    exact staticLe_of_ball hb (by linarith [dist_nonneg (x := (γ s).2) (y := (γ s').2)]) hd hr
  · refine fun h => ⟨hW, fun t ht N _ hN => ?_⟩
    obtain ⟨ε, hε, h⟩ := h t ht
    obtain ⟨δ, hδ, hk⟩ := key t ht N hN
    refine ⟨t - min ε δ, t + min ε δ, by linarith [lt_min hε hδ], by linarith [lt_min hε hδ],
      fun s hs s' hs' h1 h2 h3 => ?_⟩
    have a1 : |s - t| < min ε δ := abs_lt.2 ⟨by linarith, by linarith⟩
    have a2 : |s' - t| < min ε δ := abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨ρ, hb, hr⟩ := hk s hs s' hs' (a1.trans_le (min_le_right _ _))
      (a2.trans_le (min_le_right _ _))
    exact staticLt_of_ball hb
      (h s hs s' hs' (a1.trans_le (min_le_left _ _)) (a2.trans_le (min_le_left _ _)) h2) hr

/-- On a stretch of the curve off the singular line, the cone inequality holds between the ends. -/
theorem dist_le_of_regular {γ : ℝ → Massive α} (hγ : ContinuousOn γ (Icc 0 1))
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ singLine α →
      IncreasesInChartAt (fun p q => (minkowski 2).le ⊤ p q) γ (Icc 0 1) s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hreg : ∀ s ∈ Icc a b, γ s ∉ singLine α) :
    dist (γ a).2 (γ b).2 ≤ (γ b).1 - (γ a).1 := by
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  refine staticCausality.le_top_iff.1 (Causality.CausalCurveOn.le_of_le
    ((curveOn_of_local (W := ⊤) (hγ.mono hsub) fun _ _ => trivial).1 fun t ht => ?_)
    le_rfl hab le_rfl)
  obtain ⟨ε, hε, h⟩ := local_of_chart (Q := fun p q => dist p.2 q.2 ≤ q.1 - p.1)
    (fun e he x hx => let ⟨V, hV, h⟩ := dist_of_chart he hx
      ⟨V, hV, fun p hp q hq => (h p hp q hq).1⟩) hγ (hsub ht) (hc t (hsub ht) (hreg t ht))
  exact ⟨ε, hε, fun s hs s' hs' => h s (hsub hs) s' (hsub hs')⟩

/-- **The cone inequality along a future causal curve**, whether it meets the singular line or not:
between the first and the last meeting point the distance is `0`. -/
theorem dist_le_of_curve {γ : ℝ → Massive α} (hγ : ContinuousOn γ (Icc 0 1))
    (hm : MonotoneOn (fun s => (γ s).1) (Icc 0 1))
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ singLine α →
      IncreasesInChartAt (fun p q => (minkowski 2).le ⊤ p q) γ (Icc 0 1) s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    dist (γ a).2 (γ b).2 ≤ (γ b).1 - (γ a).1 := by
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  let Z : Set ℝ := {s ∈ Icc a b | γ s ∈ singLine α}
  have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
    ((hγ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc EAlphaGX.isClosed_singLine)
    fun _ h => h.1
  rcases Z.eq_empty_or_nonempty with h0 | hne
  · exact dist_le_of_regular hγ hc ha hab hb fun s hs h => h0.subset ⟨hs, h⟩
  have hz1 := hZ.sInf_mem hne
  have hz2 := hZ.sSup_mem hne
  set z₁ := sInf Z
  set z₂ := sSup Z
  have h12 : z₁ ≤ z₂ := csInf_le hZ.bddBelow hz2
  have hc2 : ContinuousOn (fun s => (γ s).2) (Icc 0 1) := continuous_snd.comp_continuousOn hγ
  have hc1 : ContinuousOn (fun s => (γ s).1) (Icc 0 1) := continuous_fst.comp_continuousOn hγ
  have e1 : dist (γ a).2 (γ z₁).2 ≤ (γ z₁).1 - (γ a).1 := by
    rcases hz1.1.1.eq_or_lt with h | h
    · rw [← h]; simp
    · have hcl : z₁ ∈ closure (Ico a z₁) := by
        rw [closure_Ico h.ne]; exact right_mem_Icc.2 h.le
      have hin : Ico a z₁ ⊆ Icc 0 1 := fun s hs => hsub ⟨hs.1, hs.2.le.trans hz1.1.2⟩
      refine ContinuousWithinAt.closure_le (s := Ico a z₁) (f := fun s => dist (γ a).2 (γ s).2)
        (g := fun s => (γ s).1 - (γ a).1) hcl ?_ ?_ fun s hs => ?_
      · exact continuousWithinAt_const.dist ((hc2 _ (hsub hz1.1)).mono hin)
      · exact ((hc1 _ (hsub hz1.1)).mono hin).sub continuousWithinAt_const
      · exact dist_le_of_regular hγ hc ha hs.1 (hin hs).2 fun r hr hrs =>
          (hr.2.trans_lt hs.2).not_ge (csInf_le hZ.bddBelow
            ⟨⟨hr.1, (hr.2.trans_lt hs.2).le.trans hz1.1.2⟩, hrs⟩)
  have e2 : dist (γ z₂).2 (γ b).2 ≤ (γ b).1 - (γ z₂).1 := by
    rcases hz2.1.2.eq_or_lt with h | h
    · rw [h]; simp
    · have hcl : z₂ ∈ closure (Ioc z₂ b) := by
        rw [closure_Ioc h.ne]; exact left_mem_Icc.2 h.le
      have hin : Ioc z₂ b ⊆ Icc 0 1 := fun s hs => hsub ⟨hz2.1.1.trans hs.1.le, hs.2⟩
      refine ContinuousWithinAt.closure_le (s := Ioc z₂ b) (f := fun s => dist (γ s).2 (γ b).2)
        (g := fun s => (γ b).1 - (γ s).1) hcl ?_ ?_ fun s hs => ?_
      · exact ((hc2 _ (hsub hz2.1)).mono hin).dist continuousWithinAt_const
      · exact continuousWithinAt_const.sub ((hc1 _ (hsub hz2.1)).mono hin)
      · exact dist_le_of_regular hγ hc (hin hs).1 hs.2 hb fun r hr hrs =>
          (hs.1.trans_le hr.1).not_ge (le_csSup hZ.bddAbove
            ⟨⟨hz2.1.1.trans (hs.1.trans_le hr.1).le, hr.2⟩, hrs⟩)
  have e3 : (γ z₁).2 = (γ z₂).2 :=
    (show (γ z₁).2 = Cone.apex from hz1.2).trans (show (γ z₂).2 = Cone.apex from hz2.2).symm
  have e4 : (γ z₁).1 ≤ (γ z₂).1 := hm (hsub hz1.1) (hsub hz2.1) h12
  have := dist_triangle (γ a).2 (γ z₁).2 (γ b).2
  rw [e3] at this
  rw [e3] at e1
  linarith

/-- **The strict cone inequality along a future chronological curve.** -/
theorem dist_lt_of_curve {γ : ℝ → Massive α} (hγ : ContinuousOn γ (Icc 0 1))
    (hm : StrictMonoOn (fun s => (γ s).1) (Icc 0 1))
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ singLine α →
      IncreasesInChartAt (fun p q => (minkowski 2).lt ⊤ p q) γ (Icc 0 1) s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    dist (γ a).2 (γ b).2 < (γ b).1 - (γ a).1 := by
  have hle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 →
      dist (γ x).2 (γ y).2 ≤ (γ y).1 - (γ x).1 := dist_le_of_curve hγ hm.monotoneOn
    fun s hs hs' => let ⟨e, he, h1, ε, hε, h⟩ := hc s hs hs'
      ⟨e, he, h1, ε, hε, fun x hx y hy h2 h3 h4 =>
        (minkowski 2).le_of_lt (h x hx y hy h2 h3 h4)⟩
  have hloc : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ singLine α → ∃ ε > 0, ∀ x ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) 1, |x - s| < ε → |y - s| < ε → x < y →
        dist (γ x).2 (γ y).2 < (γ y).1 - (γ x).1 := fun s hs hs' =>
    local_of_chart (Q := fun p q => dist p.2 q.2 < q.1 - p.1)
      (fun e he x hx => let ⟨V, hV, h⟩ := dist_of_chart he hx
        ⟨V, hV, fun p hp q hq => (h p hp q hq).2⟩) hγ hs (hc s hs hs')
  have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab.le, hb⟩
  by_cases hsa : γ a ∈ singLine α
  · by_cases hsb : γ b ∈ singLine α
    · have h1 : (γ a).2 = Cone.apex := hsa
      have h2 : (γ b).2 = Cone.apex := hsb
      rw [h1, h2, dist_self]
      exact sub_pos.2 (hm ha1 hb1 hab)
    · obtain ⟨ε, hε, h⟩ := hloc b hb1 hsb
      let m := max ((a + b) / 2) (b - ε / 2)
      have h1 : a < m := lt_max_of_lt_left (by linarith)
      have h2 : m < b := max_lt (by linarith) (by linarith)
      have h3 : b - ε / 2 ≤ m := le_max_right _ _
      have hmm : m ∈ Icc (0 : ℝ) 1 := ⟨ha.trans h1.le, h2.le.trans hb⟩
      have := h m hmm b hb1 (abs_lt.2 ⟨by linarith, by linarith⟩) (by simpa using hε) h2
      linarith [hle ha h1.le hmm.2, dist_triangle (γ a).2 (γ m).2 (γ b).2]
  · obtain ⟨ε, hε, h⟩ := hloc a ha1 hsa
    let m := min ((a + b) / 2) (a + ε / 2)
    have h1 : a < m := lt_min (by linarith) (by linarith)
    have h2 : m < b := min_lt_of_left_lt (by linarith)
    have h3 : m ≤ a + ε / 2 := min_le_right _ _
    have hmm : m ∈ Icc (0 : ℝ) 1 := ⟨ha.trans h1.le, h2.le.trans hb⟩
    have := h a ha1 m hmm (by simpa using hε) (abs_lt.2 ⟨by linarith, by linarith⟩) h1
    linarith [hle hmm.1 h2.le hb, dist_triangle (γ a).2 (γ m).2 (γ b).2]

/-- A curve of the library goes up in the charts. -/
theorem chart_of_curveOn {W : Opens (Massive α)} {γ : ℝ → Massive α} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hsing : γ s ∉ singLine α) :
    ((massive α).CausalCurveOn W γ 0 1 →
      IncreasesInChartAt (fun p q => (minkowski 2).le ⊤ p q) γ (Icc 0 1) s) ∧
    ((massive α).ChronalCurveOn W γ 0 1 →
      IncreasesInChartAt (fun p q => (minkowski 2).lt ⊤ p q) γ (Icc 0 1) s) := by
  obtain ⟨e, he, hse⟩ := exists_chart hsing
  have hiso := EAlphaGX.chartIso_of_mem_aeAtlas e he (chartSource e ⊓ W) inf_le_left
  constructor
  · intro h
    obtain ⟨l, u, hl, hu, hrel⟩ := h.rel s hs (chartSource e ⊓ W) inf_le_right ⟨hse, h.mem s hs⟩
    refine ⟨e, he, hse, min (s - l) (u - s), lt_min (by linarith) (by linarith),
      fun a ha b hb h1 h2 hab => ?_⟩
    have a1 := (abs_lt.1 (h1.trans_le (min_le_left _ _))).1
    have a2 := (abs_lt.1 (h2.trans_le (min_le_right _ _))).2
    have hr := hrel a ha b hb (by linarith) hab (by linarith)
    exact (minkowski 2).le_mono le_top
      ((hiso _ ((massive α).le_mem_left hr) _ ((massive α).le_mem_right hr)).1.1 hr)
  · intro h
    obtain ⟨l, u, hl, hu, hrel⟩ := h.rel s hs (chartSource e ⊓ W) inf_le_right ⟨hse, h.mem s hs⟩
    refine ⟨e, he, hse, min (s - l) (u - s), lt_min (by linarith) (by linarith),
      fun a ha b hb h1 h2 hab => ?_⟩
    have a1 := (abs_lt.1 (h1.trans_le (min_le_left _ _))).1
    have a2 := (abs_lt.1 (h2.trans_le (min_le_right _ _))).2
    have hr := hrel a ha b hb (by linarith) hab (by linarith)
    exact (minkowski 2).lt_mono le_top
      ((hiso _ ((massive α).lt_mem_left hr) _ ((massive α).lt_mem_right hr)).2.1 hr)

end EAlphaCurves

open EAlphaCurves

/-- **`defi:causal_Ealpha`, `≤`, at every `α > 0`** (`ETT.tex:1337`): `x ≤_U y` if and only if a
future causal curve of `U` runs from `x` to `y`. -/
theorem massive_le_iff_exists_futureCausalCurve {U : Opens (Massive α)} {x y : Massive α} :
    (massive α).le U x y ↔ ∃ γ, IsFutureCausalCurve U γ ∧ γ 0 = x ∧ γ 1 = y := by
  constructor
  · intro h
    obtain ⟨γ, hγ, h0, h1⟩ := (staticCausality.causallyArcConnected U le_top x y).1.1 h
    refine ⟨γ, ⟨CurveOn.continuousOn (massive α).isRelFamily_le hγ, hγ.mem, fun s hs s' hs' hss => ?_,
      fun s hs hsing => (chart_of_curveOn hs hsing).1 hγ⟩, h0, h1⟩
    exact (staticCausality.le_iff.1 (hγ.le_of_le hs.1 hss hs'.2)).1
  · rintro ⟨γ, hγ, rfl, rfl⟩
    exact Causality.CausalCurveOn.le_of_le ((curveOn_of_local hγ.continuousOn hγ.mem).1
      fun t _ => ⟨1, one_pos, fun s hs s' hs' _ _ hss =>
        dist_le_of_curve hγ.continuousOn hγ.time hγ.chart hs.1 hss.le hs'.2⟩)
      le_rfl zero_le_one le_rfl

/-- **`defi:causal_Ealpha`, `≪`, at every `α > 0`** (`ETT.tex:1337`): `x ≪_U y` if and only if a
future chronological curve of `U` runs from `x` to `y`. -/
theorem massive_lt_iff_exists_futureChronalCurve {U : Opens (Massive α)} {x y : Massive α} :
    (massive α).lt U x y ↔ ∃ γ, IsFutureChronalCurve U γ ∧ γ 0 = x ∧ γ 1 = y := by
  constructor
  · intro h
    obtain ⟨γ, hγ, h0, h1⟩ := (staticCausality.causallyArcConnected U le_top x y).2.1 h
    refine ⟨γ, ⟨CurveOn.continuousOn (massive α).isRelFamily_lt hγ, hγ.mem, fun s hs s' hs' hss => ?_,
      fun s hs hsing => (chart_of_curveOn hs hsing).2 hγ⟩, h0, h1⟩
    exact (staticCausality.lt_iff.1 (hγ.lt_of_lt hs.1 hss hs'.2)).1
  · rintro ⟨γ, hγ, rfl, rfl⟩
    exact Causality.ChronalCurveOn.lt_of_lt ((curveOn_of_local hγ.continuousOn hγ.mem).2
      fun t _ => ⟨1, one_pos, fun s hs s' hs' _ _ hss =>
        dist_lt_of_curve hγ.continuousOn hγ.time hγ.chart hs.1 hss hs'.2⟩)
      le_rfl zero_lt_one le_rfl

end Causal
