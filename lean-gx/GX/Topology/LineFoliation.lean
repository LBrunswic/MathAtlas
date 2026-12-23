import Mathlib

/-!
# An oriented foliation by lines with a metrizable leaf space is a product

Target `T-bbs-line-foliation` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N64 § 3):
point-set topology only, no import from `GX`. **No label is marked.** A tool for
`bbscor:de_sitter_region_homeomorphic`, `papers/bbs/legacy/labeled/colI_v1.tex`, whose text has:

> Future oriented isotropic directions defines two oriented line fields on the regular part of $T$,
> defining two oriented foliations. (l.2026–2027)
>
> Every de Sitter region is homeomorphic to the annulus, the disk or the sphere. (l.2036)

## Main declarations (all proved, 0 `sorry`)

Names in `GX.LineFoliation`. `q : E → B` is the map to the leaf space, `R` the order of the leaves.
* **Vocabulary.** `IsFibreOrder q R`: `R` is a strict total order on each fibre of `q`, and relates only
  points of one fibre. `IsOpenOrder q R`: `{(x, y) | R x y}` is open in `{(x, y) | q x = q y}`.
  `LineBox q R`: an open partial homeomorphism `E ⇀ B × ℝ` onto `base × ℝ`, with first component `q` and
  second component increasing for `R` on the fibres.
* **The product theorem** `exists_homeomorph`: `B` pseudo-metrizable, `q` continuous and onto,
  `IsFibreOrder`, `IsOpenOrder`, **connected fibres**, a countable family of boxes that covers `E`;
  then there is `Ψ : E ≃ₜ B × ℝ` with `(Ψ x).1 = q x` and `R x y ↔ q x = q y ∧ (Ψ x).2 < (Ψ y).2`.
  `exists_homeomorph_of_homeomorph`: the same with the roadmap's data `W j ≃ₜ U j × ℝ`.
  `exists_homeomorph_of_cozero`: `B` any space, each base the non-vanishing set of a continuous function.
  `exists_homeomorph_of_local`: `E` Lindelöf, a box around each point.
* **The roadmap's statement, without connected fibres, is false**: `TwoLines.not_product`, over every
  non-empty `B`; `TwoLines.isEmpty_homeomorph`: over a connected `B`, for instance the circle, that `E`
  is not homeomorphic to `B × ℝ`.
* **The openness of `R` is needed in general, and automatic for `E` Hausdorff with connected fibres.**
  `TwoOrigins.not_product`: the line with two origins over a point has every other property.
  `isOpenOrder_of_t2`: connected Hausdorff fibres and boxes around every point imply `IsOpenOrder`.
  `exists_homeomorph_of_t2`: the product theorem for `E` Hausdorff, without `IsOpenOrder`.
* **Characterisation** `exists_homeomorph_iff`: for `B` pseudo-metrizable the hypotheses of
  `exists_homeomorph`, with boxes indexed by `ℕ`, are equivalent to its conclusion.
* **Annuli** `isOpen_and_nonempty_annulus`: `E = U` open in `M`, `B ≃ₜ Circle`; then `U` is open and
  homeomorphic to `Circle × ℝ`. `isOpen_and_nonempty_annulus_of_t2`: `M` Hausdorff and second
  countable, a box around each point, no openness of `R`.
* **Tools.** `LineBox.ofHomeomorph`; `exists_lineBox_of_chart`: an open partial homeomorphism `E ⇀ B × ℝ`
  of any shape, with first component `q` and second component increasing on the fibres, gives a box around
  each point of its domain. `exists_homeomorph_of_coord`: a continuous `G : E → ℝ`, increasing for `R`
  and onto on each fibre, gives the homeomorphism `(q, G)`.
* **Instances.** `plane_instance` (`ℝ²`, one box); `Slit.hypotheses`, `Slit.homeomorph`: for a metric
  space `X` and `b₀ ∈ X`, `X × ℝ` minus `{b₀} × [0, ∞[`, with two boxes, `{b ≠ b₀}` and
  `{t < d(b, b₀)}`; `Slit.annulus_instance`, `Slit.annulus_instance_of_t2`: `X` the circle.
  `plane_instance_of_homeomorph`: the form with `W j ≃ₜ U j × ℝ`.

## Hypothesis checklist

| roadmap | here |
|---|---|
| « `E` a topological space » | ✓ no separation or countability axiom in `exists_homeomorph` |
| « leaf space … a metrizable space `B` » | ⚠ weakened to pseudo-metrizable; used only by `exists_cozero` (weights positive exactly on the bases) |
| « `q` continuous and onto » | ✓ carried; both necessary (`exists_homeomorph_iff`) |
| « `R` a strict total order on each fibre » | ✓ `IsFibreOrder` |
| « `{R x y}` open in the fibre product » | ✓ `IsOpenOrder`; used in `LineBox.after_or_before` (a plaque is order-convex) and `LineBox.continuousAt_height` (continuity off the box); dropped for `E` Hausdorff |
| « countably many boxes » | ✓ `[Countable ι]`; used for the convergent sum with positive coefficients |
| not in the roadmap | ⚠ added: the fibres are connected; necessary (`TwoLines.not_product`), used for the fibres to be mapped onto intervals |
| « `B ≃ₜ Circle` give `GX.IsOpenAnnulus U` » | ✓ the conclusion is the definition of `GX.IsOpenAnnulus U` (`GX.BBS.HSThierryCases`), unfolded; `B` is not assumed metrizable |

Instances of all the hypotheses together: `plane_instance`, `Slit.hypotheses`, `Slit.annulus_instance`.

## SCOPE (disclosed)

* **(a)** The roadmap's instance `dS²` (`q` the end of the future `ε`-leaf) is not here: it needs the HS
  library, and is `GX.LineFoliation.DS.hypotheses` (`GX.BBS.HSLineFoliation`).
* **(b)** That « countably many » or « pseudo-metrizable » cannot be dropped is not claimed.
* **(c)** `Ψ` is not unique, and no regularity beyond continuity is claimed.
* **(d)** Nothing is said here of the foliations of a de Sitter region. That their leaf space is a component of
  the non-isolated photons, for a region whose closure meets one, is
  `GX.RegionAnnulus.regionOver_of_adjacent` (`GX.BBS.HSRegionAnnulus`), under its hypotheses.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `Real.sigmoid`,
`tendsto_tsum_of_dominated_convergence`, `continuous_tsum`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

namespace LineFoliation

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-! ## 1. Fibrewise orders and boxes -/

/-- **A strict total order on each fibre of `q`.** -/
structure IsFibreOrder (q : E → B) (R : E → E → Prop) : Prop where
  /-- Only points of one fibre are related. -/
  fibre : ∀ {x y}, R x y → q x = q y
  /-- `R` is irreflexive. -/
  irrefl : ∀ x, ¬ R x x
  /-- `R` is transitive. -/
  trans : ∀ {x y z}, R x y → R y z → R x z
  /-- Two distinct points of a fibre are comparable. -/
  total : ∀ {x y}, q x = q y → x ≠ y → R x y ∨ R y x

/-- **`{(x, y) | R x y}` is open in the fibre product** `{(x, y) | q x = q y}`. -/
def IsOpenOrder (q : E → B) (R : E → E → Prop) : Prop :=
  IsOpen {p : {p : E × E // q p.1 = q p.2} | R p.1.1 p.1.2}

/-- **A box** of `(q, R)`: a homeomorphism of an open subset of `E` onto `base × ℝ`, whose first
component is `q` and whose second component is increasing for `R` on each fibre. -/
structure LineBox (q : E → B) (R : E → E → Prop) where
  /-- The homeomorphism. -/
  chart : OpenPartialHomeomorph E (B × ℝ)
  /-- The base of the box. -/
  base : Set B
  /-- The box is the whole of `base × ℝ`. -/
  target_eq : chart.target = base ×ˢ univ
  /-- The first component is `q`. -/
  fst_eq : ∀ x ∈ chart.source, (chart x).1 = q x
  /-- `R` is the order of the second component. -/
  lt_iff : ∀ x ∈ chart.source, ∀ y ∈ chart.source, q x = q y →
    (R x y ↔ (chart x).2 < (chart y).2)

variable {q : E → B} {R : E → E → Prop}

omit [TopologicalSpace B] in
theorem isOpenOrder_iff : IsOpenOrder q R ↔
    ∀ x y, R x y → q x = q y → ∀ᶠ p in 𝓝 (x, y), q p.1 = q p.2 → R p.1 p.2 := by
  unfold IsOpenOrder
  rw [isOpen_iff_mem_nhds]
  constructor
  · intro h x y hxy hq
    have := h ⟨(x, y), hq⟩ hxy
    rw [nhds_subtype_eq_comap, mem_comap] at this
    obtain ⟨t, ht, hts⟩ := this
    filter_upwards [ht] with p hp hpq
    exact hts (show ((⟨p, hpq⟩ : {p : E × E // q p.1 = q p.2}) : E × E) ∈ t from hp)
  · rintro h ⟨⟨x, y⟩, hq⟩ hxy
    rw [nhds_subtype_eq_comap, mem_comap]
    exact ⟨_, h x y hxy hq, fun p hp => hp p.2⟩

namespace LineBox

variable (β : LineBox q R)

/-- The point of the box over `b` at height `t`. -/
def pt (b : B) (t : ℝ) : E := β.chart.symm (b, t)

variable {β}

theorem mem_target {b : B} (hb : b ∈ β.base) (t : ℝ) : (b, t) ∈ β.chart.target := by
  rw [β.target_eq]; exact ⟨hb, mem_univ _⟩

theorem pt_mem {b : B} (hb : b ∈ β.base) (t : ℝ) : β.pt b t ∈ β.chart.source :=
  β.chart.map_target (mem_target hb t)

theorem chart_pt {b : B} (hb : b ∈ β.base) (t : ℝ) : β.chart (β.pt b t) = (b, t) :=
  β.chart.right_inv (mem_target hb t)

theorem q_pt {b : B} (hb : b ∈ β.base) (t : ℝ) : q (β.pt b t) = b := by
  rw [← β.fst_eq _ (pt_mem hb t), chart_pt hb]

theorem q_mem {x : E} (hx : x ∈ β.chart.source) : q x ∈ β.base := by
  have := β.chart.map_source hx
  rw [β.target_eq] at this
  rw [← β.fst_eq x hx]; exact this.1

theorem pt_eq {x : E} (hx : x ∈ β.chart.source) : β.pt (q x) (β.chart x).2 = x := by
  rw [← β.fst_eq x hx]; exact β.chart.left_inv hx

theorem isOpen_base : IsOpen β.base := by
  have h : β.base = (fun b : B => (b, (0 : ℝ))) ⁻¹' β.chart.target := by
    ext b; simp [β.target_eq]
  rw [h]
  exact β.chart.open_target.preimage (by fun_prop)

theorem continuousAt_pt {b : B} (hb : b ∈ β.base) (t : ℝ) :
    ContinuousAt (fun p : B × ℝ => β.pt p.1 p.2) (b, t) :=
  β.chart.continuousAt_symm (mem_target hb t)

theorem continuousAt_pt_left {b : B} (hb : b ∈ β.base) (t : ℝ) :
    ContinuousAt (fun b => β.pt b t) b :=
  ContinuousAt.comp (f := fun b : B => (b, t)) (continuousAt_pt hb t) (by fun_prop)

theorem continuous_pt_right {b : B} (hb : b ∈ β.base) : Continuous (β.pt b) :=
  continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun t : ℝ => (b, t)) (continuousAt_pt hb t) (by fun_prop)

theorem R_pt {b : B} (hb : b ∈ β.base) {s t : ℝ} : R (β.pt b s) (β.pt b t) ↔ s < t := by
  rw [β.lt_iff _ (pt_mem hb s) _ (pt_mem hb t) (by rw [q_pt hb, q_pt hb]), chart_pt hb,
    chart_pt hb]

/-- **Order-convexity of the plaques**: a point `z` of a fibre over the base which is not in the box is
after the whole plaque or before it. The openness of `R` is used here. -/
theorem after_or_before (hR : IsFibreOrder q R) (ho : IsOpenOrder q R) {z : E}
    (hz : q z ∈ β.base) (hzW : z ∉ β.chart.source) :
    (∀ t, R (β.pt (q z) t) z) ∨ ∀ t, R z (β.pt (q z) t) := by
  rw [isOpenOrder_iff] at ho
  have hc := continuous_pt_right hz
  have hq' : ∀ t, q (β.pt (q z) t) = q z := q_pt hz
  have h1 : IsOpen {t | R (β.pt (q z) t) z} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have := (hc.prodMk continuous_const).continuousAt.eventually (ho _ z ht (hq' t))
    filter_upwards [this] with s hs using hs (hq' s)
  have h2 : IsOpen {t | R z (β.pt (q z) t)} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have := ((continuous_const (y := z)).prodMk hc).continuousAt.eventually
      (ho z _ ht (hq' t).symm)
    filter_upwards [this] with s hs using hs (hq' s).symm
  have hcov : ∀ t, R (β.pt (q z) t) z ∨ R z (β.pt (q z) t) := fun t =>
    hR.total (hq' t) fun h => hzW (h ▸ pt_mem hz t)
  by_contra hne
  push Not at hne
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hne
  obtain ⟨u, -, hu1, hu2⟩ := isPreconnected_univ _ _ h1 h2 (fun t _ => hcov t)
    ⟨t, mem_univ _, (hcov t).resolve_right ht⟩ ⟨s, mem_univ _, (hcov s).resolve_left hs⟩
  exact hR.irrefl _ (hR.trans hu1 hu2)

open Classical in
/-- **The height function of a box**: the sigmoid of the second coordinate in the box, `1` after the
box on its fibre, `0` elsewhere. -/
def height (β : LineBox q R) (x : E) : ℝ :=
  if x ∈ β.chart.source then Real.sigmoid (β.chart x).2
  else if ∃ w ∈ β.chart.source, R w x then 1 else 0

theorem height_of_mem {x : E} (hx : x ∈ β.chart.source) :
    β.height x = Real.sigmoid (β.chart x).2 := if_pos hx

theorem height_pt {b : B} (hb : b ∈ β.base) (t : ℝ) : β.height (β.pt b t) = Real.sigmoid t := by
  rw [height_of_mem (pt_mem hb t), chart_pt hb]

theorem height_nonneg (x : E) : 0 ≤ β.height x := by
  unfold height; split_ifs
  exacts [Real.sigmoid_nonneg _, zero_le_one, le_rfl]

theorem height_le_one (x : E) : β.height x ≤ 1 := by
  unfold height; split_ifs
  exacts [Real.sigmoid_le_one _, le_rfl, zero_le_one]

theorem height_lt_of_mem (hR : IsFibreOrder q R) {x y : E} (h : R x y)
    (hx : x ∈ β.chart.source) : β.height x < β.height y := by
  rw [height_of_mem hx]
  by_cases hy : y ∈ β.chart.source
  · rw [height_of_mem hy]
    exact Real.sigmoid_lt ((β.lt_iff x hx y hy (hR.fibre h)).1 h)
  · have : β.height y = 1 := by
      unfold height; rw [if_neg hy, if_pos ⟨x, hx, h⟩]
    rw [this]; exact Real.sigmoid_lt_one _

theorem height_mono (hR : IsFibreOrder q R) (ho : IsOpenOrder q R) {x y : E} (h : R x y) :
    β.height x ≤ β.height y := by
  by_cases hx : x ∈ β.chart.source
  · exact (height_lt_of_mem hR h hx).le
  by_cases hw : ∃ w ∈ β.chart.source, R w x
  · obtain ⟨w, hwW, hwx⟩ := hw
    have hy : y ∉ β.chart.source := fun hy => by
      have hb : q x ∈ β.base := hR.fibre hwx ▸ q_mem hwW
      have e : β.pt (q x) (β.chart y).2 = y := by rw [hR.fibre h]; exact pt_eq hy
      rcases after_or_before hR ho hb hx with h' | h'
      · have := h' (β.chart y).2
        rw [e] at this
        exact hR.irrefl _ (hR.trans h this)
      · have := h' (β.chart w).2
        rw [← hR.fibre hwx, pt_eq hwW] at this
        exact hR.irrefl _ (hR.trans hwx this)
    have : β.height y = 1 := by
      unfold height; rw [if_neg hy, if_pos ⟨w, hwW, hR.trans hwx h⟩]
    rw [this]; exact height_le_one x
  · have : β.height x = 0 := by
      unfold height; rw [if_neg hx, if_neg hw]
    rw [this]; exact height_nonneg y

/-- **The height function is continuous over the base of the box.** Off the box, this uses that `R` is
open in the fibre product: a point after the plaque has neighbours after the nearby plaques. -/
theorem continuousAt_height (hR : IsFibreOrder q R) (ho : IsOpenOrder q R) (hq : Continuous q)
    {x : E} (hx : q x ∈ β.base) : ContinuousAt β.height x := by
  have ho' := isOpenOrder_iff.1 ho
  by_cases hxW : x ∈ β.chart.source
  · have h1 : ContinuousAt (fun y => Real.sigmoid (β.chart y).2) x :=
      differentiable_sigmoid.continuous.continuousAt.comp
        (continuousAt_snd.comp (β.chart.continuousAt hxW))
    refine h1.congr ?_
    filter_upwards [β.chart.open_source.mem_nhds hxW] with y hy using (height_of_mem hy).symm
  have hb : ∀ᶠ y in 𝓝 x, q y ∈ β.base :=
    hq.continuousAt.eventually (isOpen_base.mem_nhds hx)
  have hpt : ∀ t, Tendsto (fun y => β.pt (q y) t) (𝓝 x) (𝓝 (β.pt (q x) t)) := fun t =>
    (ContinuousAt.comp (f := q) (continuousAt_pt_left hx t) hq.continuousAt)
  rcases after_or_before hR ho hx hxW with h | h
  · have hv : β.height x = 1 := by
      unfold height
      rw [if_neg hxW, if_pos ⟨_, pt_mem hx 0, h 0⟩]
    rw [ContinuousAt, hv]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha =>
      Eventually.of_forall fun y => (height_le_one y).trans_lt ha⟩
    obtain ⟨t, ht⟩ := ((tendsto_order.1 Real.tendsto_sigmoid_atTop).1 a ha).exists
    have := ((hpt t).prodMk_nhds tendsto_id).eventually (ho' _ x (h t) (q_pt hx t))
    filter_upwards [this, hb] with y hy hyb
    have h2 := height_mono hR ho (β := β) (hy (q_pt hyb t))
    rw [height_pt hyb] at h2
    exact ht.trans_le h2
  · have hv : β.height x = 0 := by
      unfold height
      rw [if_neg hxW, if_neg]
      rintro ⟨w, hwW, hwx⟩
      have := h (β.chart w).2
      rw [← hR.fibre hwx, pt_eq hwW] at this
      exact hR.irrefl _ (hR.trans hwx this)
    rw [ContinuousAt, hv]
    refine tendsto_order.2 ⟨fun a ha =>
      Eventually.of_forall fun y => ha.trans_le (height_nonneg y), fun a ha => ?_⟩
    obtain ⟨t, ht⟩ := ((tendsto_order.1 Real.tendsto_sigmoid_atBot).2 a ha).exists
    have := (tendsto_id.prodMk_nhds (hpt t)).eventually (ho' x _ (h t) (q_pt hx t).symm)
    filter_upwards [this, hb] with y hy hyb
    have h2 := height_mono hR ho (β := β) (hy (q_pt hyb t).symm)
    rw [height_pt hyb] at h2
    exact h2.trans_lt ht

end LineBox

/-! ## 2. A fibre coordinate gives a homeomorphism -/

/-- **From a coordinate to a product.** If the boxes cover `E` and `G : E → ℝ` is continuous, increasing
for `R` and maps each fibre onto `ℝ`, then `(q, G)` is a homeomorphism `E ≃ₜ B × ℝ`. Neither the
openness of `R`, nor a countable family, nor a condition on `B` is used. -/
theorem exists_homeomorph_of_coord (hR : IsFibreOrder q R) (hq : Continuous q)
    (hbox : ∀ x, ∃ β : LineBox q R, x ∈ β.chart.source) {G : E → ℝ} (hG : Continuous G)
    (hmono : ∀ {x y}, R x y → G x < G y) (honto : ∀ b t, ∃ x, q x = b ∧ G x = t) :
    ∃ Ψ : E ≃ₜ B × ℝ, ∀ x, Ψ x = (q x, G x) := by
  have hinj : Function.Injective fun x => (q x, G x) := by
    intro x y hxy
    by_contra hne
    rcases hR.total (congrArg Prod.fst hxy) hne with h | h
    · exact (hmono h).ne (congrArg Prod.snd hxy)
    · exact (hmono h).ne' (congrArg Prod.snd hxy)
  have hsurj : Function.Surjective fun x => (q x, G x) := by
    rintro ⟨b, t⟩
    obtain ⟨x, rfl, rfl⟩ := honto b t
    exact ⟨x, rfl⟩
  have hopen : IsOpenMap fun x => (q x, G x) := by
    rw [isOpenMap_iff_nhds_le]
    intro x N hN
    obtain ⟨β, hx⟩ := hbox x
    have hb := LineBox.q_mem hx
    set c := (β.chart x).2 with hc
    have hxc : β.pt (q x) c = x := LineBox.pt_eq hx
    have hV : ∀ᶠ p : B × ℝ in 𝓝 (q x, c), (q (β.pt p.1 p.2), G (β.pt p.1 p.2)) ∈ N := by
      have := LineBox.continuousAt_pt hb c
      rw [ContinuousAt] at this
      simp only at this
      rw [hxc] at this
      exact this.eventually hN
    rw [nhds_prod_eq, eventually_prod_iff] at hV
    obtain ⟨pa, hpa, pb, hpb, hV⟩ := hV
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpb
    have hcont : ∀ t, ContinuousAt (fun b => G (β.pt b t)) (q x) := fun t =>
      hG.continuousAt.comp (LineBox.continuousAt_pt_left hb t)
    have hlo : G (β.pt (q x) (c - δ / 2)) < G x := by
      rw [← hxc, LineBox.q_pt hb]
      exact hmono ((LineBox.R_pt hb).2 (by linarith))
    have hhi : G x < G (β.pt (q x) (c + δ / 2)) := by
      conv_lhs => rw [← hxc]
      exact hmono ((LineBox.R_pt hb).2 (by linarith))
    have e1 : ∀ᶠ p : B × ℝ in 𝓝 (q x, G x), G (β.pt p.1 (c - δ / 2)) < p.2 :=
      ((hcont _).comp_of_eq continuousAt_fst rfl).eventually_lt continuousAt_snd hlo
    have e2 : ∀ᶠ p : B × ℝ in 𝓝 (q x, G x), p.2 < G (β.pt p.1 (c + δ / 2)) :=
      continuousAt_snd.eventually_lt ((hcont _).comp_of_eq continuousAt_fst rfl) hhi
    have e3 : ∀ᶠ p : B × ℝ in 𝓝 (q x, G x), pa p.1 ∧ p.1 ∈ β.base :=
      (continuousAt_fst (p := (q x, G x))).eventually
        (hpa.and (LineBox.isOpen_base.eventually_mem hb))
    filter_upwards [e1, e2, e3] with ⟨b, t⟩ h1 h2 ⟨h3, h4⟩
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (by linarith : c - δ / 2 ≤ c + δ / 2)
      (hG.comp (LineBox.continuous_pt_right h4)).continuousOn ⟨h1.le, h2.le⟩
    have := hV h3 (hball (y := s) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]))
    simp only [LineBox.q_pt h4] at this
    rwa [show G (β.pt b s) = t from hst] at this
  exact ⟨(Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen (hq.prodMk hG) hopen,
    fun x => rfl⟩

/-! ## 3. The sum of the heights -/

section Sum

variable {ι : Type*}

theorem exists_low (hR : IsFibreOrder q R) (ho : IsOpenOrder q R) (β : ι → LineBox q R) {b : B}
    (hb : ∃ x, q x = b) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) :
    ∃ x, q x = b ∧ ∀ j ∈ s, b ∈ (β j).base → (β j).height x ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hb; exact ⟨x, hx, by simp⟩
  | insert i s _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    by_cases hi : b ∈ (β i).base
    · obtain ⟨t, ht⟩ := ((tendsto_order.1 Real.tendsto_sigmoid_atBot).2 δ hδ).exists
      have hy := LineBox.q_pt hi t
      have hy' : (β i).height ((β i).pt b t) ≤ δ := by rw [LineBox.height_pt hi]; exact ht.le
      by_cases hxy : R x ((β i).pt b t)
      · refine ⟨x, hx, fun j hj hjb => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact (LineBox.height_mono hR ho hxy).trans hy'
        · exact h j hj hjb
      · refine ⟨_, hy, fun j hj hjb => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hy'
        · by_cases e : x = (β i).pt b t
          · rw [← e]; exact h j hj hjb
          · exact (LineBox.height_mono hR ho
              ((hR.total (hx.trans hy.symm) e).resolve_left hxy)).trans (h j hj hjb)
    · refine ⟨x, hx, fun j hj hjb => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact absurd hjb hi
      · exact h j hj hjb

theorem exists_high (hR : IsFibreOrder q R) (ho : IsOpenOrder q R) (β : ι → LineBox q R) {b : B}
    (hb : ∃ x, q x = b) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) :
    ∃ x, q x = b ∧ ∀ j ∈ s, b ∈ (β j).base → 1 - δ ≤ (β j).height x := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hb; exact ⟨x, hx, by simp⟩
  | insert i s _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    by_cases hi : b ∈ (β i).base
    · obtain ⟨t, ht⟩ :=
        ((tendsto_order.1 Real.tendsto_sigmoid_atTop).1 (1 - δ) (by linarith)).exists
      have hy := LineBox.q_pt hi t
      have hy' : 1 - δ ≤ (β i).height ((β i).pt b t) := by rw [LineBox.height_pt hi]; exact ht.le
      by_cases hxy : R ((β i).pt b t) x
      · refine ⟨x, hx, fun j hj hjb => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hy'.trans (LineBox.height_mono hR ho hxy)
        · exact h j hj hjb
      · refine ⟨_, hy, fun j hj hjb => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hy'
        · by_cases e : x = (β i).pt b t
          · rw [← e]; exact h j hj hjb
          · exact (h j hj hjb).trans (LineBox.height_mono hR ho
              ((hR.total (hx.trans hy.symm) e).resolve_right hxy))
    · refine ⟨x, hx, fun j hj hjb => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact absurd hjb hi
      · exact h j hj hjb

/-- **The product theorem, general form**: a countable family of boxes that covers `E`, each base being
the set where a continuous function `χ j` does not vanish. -/
theorem exists_homeomorph_of_cozero [Countable ι] (hR : IsFibreOrder q R) (ho : IsOpenOrder q R)
    (hq : Continuous q) (hsurj : Function.Surjective q)
    (hconn : ∀ b, IsPreconnected (q ⁻¹' {b})) (β : ι → LineBox q R)
    (hcov : ∀ x, ∃ j, x ∈ (β j).chart.source)
    (hχ : ∀ j, ∃ χ : B → ℝ, Continuous χ ∧ ∀ b, χ b ≠ 0 ↔ b ∈ (β j).base) :
    ∃ Ψ : E ≃ₜ B × ℝ, (∀ x, (Ψ x).1 = q x) ∧
      ∀ x y, R x y ↔ q x = q y ∧ (Ψ x).2 < (Ψ y).2 := by
  classical
  have hχ' : ∀ j, ∃ χ : B → ℝ, Continuous χ ∧ (∀ b, 0 ≤ χ b) ∧ (∀ b, χ b ≤ 1) ∧
      (∀ b ∈ (β j).base, 0 < χ b) ∧ ∀ b ∉ (β j).base, χ b = 0 := by
    intro j
    obtain ⟨χ, hc, h⟩ := hχ j
    refine ⟨fun b => min |χ b| 1, by fun_prop, fun b => by positivity, fun b => min_le_right _ _,
      fun b hb => lt_min (abs_pos.2 ((h b).2 hb)) one_pos, fun b hb => ?_⟩
    have : χ b = 0 := by by_contra h'; exact hb ((h b).1 h')
    simp [this]
  choose χ hχc hχ0 hχ1 hχp hχz using hχ'
  haveI := Encodable.ofCountable ι
  set a : ι → ℝ := fun j => (1 / 2 : ℝ) ^ Encodable.encode j with ha
  have ha0 : ∀ j, 0 < a j := fun j => by positivity
  have hasum : Summable a := summable_geometric_two_encode
  set f : ι → E → ℝ := fun j x => a j * χ j (q x) * (β j).height x with hf
  set g : ι → B → ℝ := fun j b => a j * χ j b with hg
  have hg0 : ∀ j b, 0 ≤ g j b := fun j b => mul_nonneg (ha0 j).le (hχ0 j b)
  have hga : ∀ j b, g j b ≤ a j := fun j b => mul_le_of_le_one_right (ha0 j).le (hχ1 j b)
  have hf0 : ∀ j x, 0 ≤ f j x := fun j x => mul_nonneg (hg0 j _) (LineBox.height_nonneg x)
  have hfg : ∀ j x, f j x ≤ g j (q x) := fun j x =>
    mul_le_of_le_one_right (hg0 j _) (LineBox.height_le_one x)
  have hgs : ∀ b, Summable fun j => g j b := fun b =>
    Summable.of_nonneg_of_le (fun j => hg0 j b) (fun j => hga j b) hasum
  have hfs : ∀ x, Summable fun j => f j x := fun x =>
    Summable.of_nonneg_of_le (fun j => hf0 j x) (fun j => hfg j x) (hgs _)
  set F : E → ℝ := fun x => ∑' j, f j x with hF
  set S : B → ℝ := fun b => ∑' j, g j b with hS
  have hSc : Continuous S := by
    refine continuous_tsum (fun j => continuous_const.mul (hχc j)) hasum fun j b => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 j b)]; exact hga j b
  have hfc : ∀ j, Continuous (f j) := by
    intro j
    rw [continuous_iff_continuousAt]
    intro x
    have h1 : ContinuousAt (fun x => a j * χ j (q x)) x :=
      (continuous_const.mul ((hχc j).comp hq)).continuousAt
    by_cases hx : q x ∈ (β j).base
    · exact h1.mul (LineBox.continuousAt_height hR ho hq hx)
    · have h0 : a j * χ j (q x) = 0 := by rw [hχz j _ hx, mul_zero]
      have hx0 : f j x = 0 := by simp only [hf]; rw [h0, zero_mul]
      rw [ContinuousAt, hx0]
      refine squeeze_zero (fun y => hf0 j y) (fun y => hfg j y) ?_
      rw [ContinuousAt, h0] at h1
      exact h1
  have hFc : Continuous F := by
    refine continuous_tsum hfc hasum fun j x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 j x)]; exact (hfg j x).trans (hga j _)
  have hFpos : ∀ x, 0 < F x := by
    intro x
    obtain ⟨j, hj⟩ := hcov x
    refine (hfs x).tsum_pos (hf0 · x) j ?_
    rw [hf]; dsimp only
    rw [LineBox.height_of_mem hj]
    exact mul_pos (mul_pos (ha0 j) (hχp j _ (LineBox.q_mem hj))) (Real.sigmoid_pos _)
  have hFS : ∀ x, F x < S (q x) := by
    intro x
    obtain ⟨j, hj⟩ := hcov x
    refine Summable.tsum_lt_tsum (i := j) (hfg · x) ?_ (hfs x) (hgs _)
    rw [hf]; dsimp only
    rw [LineBox.height_of_mem hj]
    exact mul_lt_of_lt_one_right (mul_pos (ha0 j) (hχp j _ (LineBox.q_mem hj)))
      (Real.sigmoid_lt_one _)
  have hFmono : ∀ {x y}, R x y → F x < F y := by
    intro x y hxy
    obtain ⟨j, hj⟩ := hcov x
    refine Summable.tsum_lt_tsum (i := j) (fun i => ?_) ?_ (hfs x) (hfs y)
    · rw [hf]; dsimp only
      rw [hR.fibre hxy]
      exact mul_le_mul_of_nonneg_left (LineBox.height_mono hR ho hxy) (hg0 i _)
    · rw [hf]; dsimp only
      rw [← hR.fibre hxy]
      exact mul_lt_mul_of_pos_left (LineBox.height_lt_of_mem hR hxy hj)
        (mul_pos (ha0 j) (hχp j _ (LineBox.q_mem hj)))
  -- the ends of a fibre
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hδlim : Tendsto (fun p : Finset ι × ℕ => 1 / ((p.2 : ℝ) + 1)) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd
  have hmem : ∀ j, ∀ᶠ p : Finset ι × ℕ in atTop, j ∈ p.1 := fun j => by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst.eventually ((eventually_ge_atTop ({j} : Finset ι)).mono fun s hs => by simpa using hs)
  have hlow : ∀ b, ∀ v > 0, ∃ x, q x = b ∧ F x < v := by
    intro b v hv
    choose x hx hxs using fun p : Finset ι × ℕ =>
      exists_low hR ho β (hsurj b) (hδ p.2) p.1
    have hlim : Tendsto (fun p => F (x p)) atTop (𝓝 (∑' _ : ι, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (bound := a) hasum (fun j => ?_)
        (Eventually.of_forall fun p j => ?_)
      · refine squeeze_zero' (Eventually.of_forall fun p => hf0 j _) ?_ hδlim
        filter_upwards [hmem j] with p hp
        by_cases hb : b ∈ (β j).base
        · have h1 := hxs p j hp hb
          have h2 : g j (q (x p)) ≤ 1 :=
            (hga j _).trans (pow_le_one₀ (by norm_num) (by norm_num))
          calc f j (x p) ≤ 1 * (β j).height (x p) :=
                mul_le_mul_of_nonneg_right h2 (LineBox.height_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact h1
        · have : f j (x p) = 0 := by
            rw [hf]; dsimp only; rw [hx p, hχz j b hb, mul_zero, zero_mul]
          rw [this]; exact (hδ _).le
      · rw [Real.norm_eq_abs, abs_of_nonneg (hf0 j _)]; exact (hfg j _).trans (hga j _)
    rw [tsum_zero] at hlim
    obtain ⟨p, hp⟩ := (hlim.eventually (gt_mem_nhds hv)).exists
    exact ⟨x p, hx p, hp⟩
  have hhigh : ∀ b, ∀ v < S b, ∃ x, q x = b ∧ v < F x := by
    intro b v hv
    choose x hx hxs using fun p : Finset ι × ℕ =>
      exists_high hR ho β (hsurj b) (hδ p.2) p.1
    have hlim : Tendsto (fun p => F (x p)) atTop (𝓝 (S b)) := by
      refine tendsto_tsum_of_dominated_convergence (bound := a) hasum (fun j => ?_)
        (Eventually.of_forall fun p j => ?_)
      · have hup : ∀ p, f j (x p) ≤ g j b := fun p => by
          have := hfg j (x p); rwa [hx p] at this
        have hl : Tendsto (fun p : Finset ι × ℕ => g j b - 1 / ((p.2 : ℝ) + 1)) atTop
            (𝓝 (g j b)) := by simpa using hδlim.const_sub (g j b)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
          (Eventually.of_forall hup)
        filter_upwards [hmem j] with p hp
        by_cases hb : b ∈ (β j).base
        · have h1 := hxs p j hp hb
          have h2 : g j b ≤ 1 := (hga j _).trans (pow_le_one₀ (by norm_num) (by norm_num))
          have h3 : f j (x p) = g j b * (β j).height (x p) := by
            rw [hf]; dsimp only; rw [hx p]
          rw [h3]
          nlinarith [hg0 j b, hδ p.2]
        · have h0 : g j b = 0 := by rw [hg]; dsimp only; rw [hχz j b hb, mul_zero]
          rw [h0]; linarith [hδ p.2, hf0 j (x p)]
      · rw [Real.norm_eq_abs, abs_of_nonneg (hf0 j _)]; exact (hfg j _).trans (hga j _)
    obtain ⟨p, hp⟩ := (hlim.eventually (lt_mem_nhds hv)).exists
    exact ⟨x p, hx p, hp⟩
  have hSF : ∀ x, 0 < S (q x) - F x := fun x => sub_pos.2 (hFS x)
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_of_coord hR hq
    (fun x => (hcov x).elim fun j hj => ⟨β j, hj⟩)
    (G := fun x => Real.log (F x / (S (q x) - F x)))
    (Continuous.log (hFc.div ((hSc.comp hq).sub hFc) fun x => (hSF x).ne')
      fun x => (div_pos (hFpos x) (hSF x)).ne')
    (by
      intro x y hxy
      refine Real.log_lt_log (div_pos (hFpos x) (hSF x)) ?_
      have h1 := hFmono hxy
      have h2 := hSF x
      have h3 := hSF y
      rw [← hR.fibre hxy] at h3 ⊢
      exact div_lt_div₀ h1 (by linarith) (hFpos y).le h3)
    (by
      intro b t
      obtain ⟨x₀, hx₀⟩ := hsurj b
      have hSb : 0 < S b := hx₀ ▸ (hFpos x₀).trans (hFS x₀)
      set v := S b * (Real.exp t / (1 + Real.exp t)) with hv
      have he := Real.exp_pos t
      have hv0 : 0 < v := by positivity
      have hvS : v < S b := by
        refine mul_lt_of_lt_one_right hSb ?_
        rw [div_lt_one (by positivity)]; linarith
      obtain ⟨x₁, h1, h1'⟩ := hlow b v hv0
      obtain ⟨x₂, h2, h2'⟩ := hhigh b v hvS
      obtain ⟨x, hx, hxv⟩ := (hconn b).intermediate_value (a := x₁) (b := x₂) h1 h2
        hFc.continuousOn ⟨h1'.le, h2'.le⟩
      refine ⟨x, hx, ?_⟩
      have hx' : q x = b := hx
      rw [hx', hxv, hv]
      have : S b * (Real.exp t / (1 + Real.exp t)) /
          (S b - S b * (Real.exp t / (1 + Real.exp t))) = Real.exp t := by
        have h5 : S b - S b * (Real.exp t / (1 + Real.exp t)) = S b / (1 + Real.exp t) := by
          field_simp; ring
        rw [h5]; field_simp
      rw [this, Real.log_exp])
  exact ⟨Ψ, fun x => by rw [hΨ], fun x y => by
    have hm : ∀ {x y}, R x y → (Ψ x).2 < (Ψ y).2 := by
      intro x y hxy
      rw [hΨ, hΨ]
      refine Real.log_lt_log (div_pos (hFpos x) (hSF x)) ?_
      have h1 := hFmono hxy
      have h2 := hSF x
      have h3 := hSF y
      rw [← hR.fibre hxy] at h3 ⊢
      exact div_lt_div₀ h1 (by linarith) (hFpos y).le h3
    refine ⟨fun h => ⟨hR.fibre h, hm h⟩, fun ⟨h, h'⟩ => ?_⟩
    rcases hR.total h (fun e => h'.ne (by rw [e])) with h2 | h2
    · exact h2
    · exact absurd (hm h2) h'.asymm⟩

/-- In a pseudo-metrizable space every open set is the set where a continuous function does not
vanish. -/
theorem exists_cozero [PseudoMetrizableSpace B] {U : Set B} (hU : IsOpen U) :
    ∃ χ : B → ℝ, Continuous χ ∧ ∀ b, χ b ≠ 0 ↔ b ∈ U := by
  letI := pseudoMetrizableSpacePseudoMetric B
  rcases Uᶜ.eq_empty_or_nonempty with h | h
  · exact ⟨fun _ => 1, continuous_const, fun b => by
      simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
      by_contra hb; exact (h ▸ hb : b ∈ (∅ : Set B))⟩
  · refine ⟨fun b => Metric.infDist b Uᶜ, Metric.continuous_infDist_pt _, fun b => ?_⟩
    rw [ne_eq, ← hU.isClosed_compl.mem_iff_infDist_zero h, mem_compl_iff, not_not]

/-- **A foliation by oriented lines with a pseudo-metrizable leaf space is a product.** -/
theorem exists_homeomorph [PseudoMetrizableSpace B] [Countable ι] (hR : IsFibreOrder q R)
    (ho : IsOpenOrder q R) (hq : Continuous q) (hsurj : Function.Surjective q)
    (hconn : ∀ b, IsPreconnected (q ⁻¹' {b})) (β : ι → LineBox q R)
    (hcov : ∀ x, ∃ j, x ∈ (β j).chart.source) :
    ∃ Ψ : E ≃ₜ B × ℝ, (∀ x, (Ψ x).1 = q x) ∧
      ∀ x y, R x y ↔ q x = q y ∧ (Ψ x).2 < (Ψ y).2 :=
  exists_homeomorph_of_cozero hR ho hq hsurj hconn β hcov fun _ =>
    exists_cozero LineBox.isOpen_base

end Sum

/-! ## 4. Boxes from homeomorphisms and from local charts -/

section Boxes

open Classical in
/-- **A box from a homeomorphism** `h : W ≃ₜ U × ℝ` of an open `W ⊆ E`, `U ⊆ B` open. -/
def LineBox.ofHomeomorph [Nonempty E] {W : Set E} {U : Set B} (hW : IsOpen W) (hU : IsOpen U)
    (h : W ≃ₜ U × ℝ) (hfst : ∀ x : W, ((h x).1 : B) = q x)
    (hlt : ∀ x y : W, q x = q y → (R x y ↔ (h x).2 < (h y).2)) : LineBox q R where
  chart :=
    { toFun := fun x => if hx : x ∈ W then (((h ⟨x, hx⟩).1 : B), (h ⟨x, hx⟩).2) else (q x, 0)
      invFun := fun p => if hp : p.1 ∈ U then (h.symm (⟨p.1, hp⟩, p.2) : E)
        else Classical.arbitrary E
      source := W
      target := U ×ˢ univ
      map_source' := fun x hx => by
        rw [dif_pos hx]; exact ⟨(h ⟨x, hx⟩).1.2, mem_univ _⟩
      map_target' := fun p hp => by
        rw [dif_pos hp.1]; exact Subtype.prop _
      left_inv' := fun x hx => by
        rw [dif_pos hx, dif_pos (h ⟨x, hx⟩).1.2]
        exact congrArg Subtype.val (h.symm_apply_apply ⟨x, hx⟩)
      right_inv' := fun p hp => by
        rw [dif_pos hp.1, dif_pos (Subtype.prop _)]
        simp
      open_source := hW
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_restrict]
        have : Continuous fun x : W => (((h x).1 : B), (h x).2) := by fun_prop
        refine this.congr fun x => ?_
        rw [restrict_apply, dif_pos x.2]
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_restrict]
        have : Continuous fun p : (U ×ˢ univ : Set (B × ℝ)) =>
            (h.symm (⟨p.1.1, p.2.1⟩, p.1.2) : E) := by fun_prop
        refine this.congr fun p => ?_
        rw [restrict_apply, dif_pos p.2.1] }
  base := U
  target_eq := rfl
  fst_eq := fun x hx => by
    show (if hx : x ∈ W then (((h ⟨x, hx⟩).1 : B), (h ⟨x, hx⟩).2) else (q x, 0)).1 = q x
    rw [dif_pos hx]; exact hfst ⟨x, hx⟩
  lt_iff := fun x hx y hy hxy => by
    show _ ↔ (if hx : x ∈ W then (((h ⟨x, hx⟩).1 : B), (h ⟨x, hx⟩).2) else (q x, 0)).2 <
      (if hx : y ∈ W then (((h ⟨y, hx⟩).1 : B), (h ⟨y, hx⟩).2) else (q y, 0)).2
    rw [dif_pos hx, dif_pos hy]; exact hlt ⟨x, hx⟩ ⟨y, hy⟩ hxy

/-- **The roadmap's statement with connected fibres**: `W j ⊆ E` open, covering `E`, `U j ⊆ B` open,
`h j : W j ≃ₜ U j × ℝ` with first component `q` and `R` the order of the second one. -/
theorem exists_homeomorph_of_homeomorph {ι : Type*} [PseudoMetrizableSpace B] [Countable ι]
    (hR : IsFibreOrder q R) (ho : IsOpen {p : {p : E × E // q p.1 = q p.2} | R p.1.1 p.1.2})
    (hq : Continuous q) (hsurj : Function.Surjective q)
    (hconn : ∀ b, IsPreconnected (q ⁻¹' {b})) {W : ι → Set E} {U : ι → Set B}
    (hW : ∀ j, IsOpen (W j)) (hcov : ⋃ j, W j = univ) (hU : ∀ j, IsOpen (U j))
    (h : ∀ j, W j ≃ₜ U j × ℝ) (hfst : ∀ j (x : W j), ((h j x).1 : B) = q x)
    (hlt : ∀ j (x y : W j), q x = q y → (R x y ↔ (h j x).2 < (h j y).2)) :
    ∃ Ψ : E ≃ₜ B × ℝ, (∀ x, (Ψ x).1 = q x) ∧
      ∀ x y, R x y ↔ q x = q y ∧ (Ψ x).2 < (Ψ y).2 := by
  rcases isEmpty_or_nonempty E with hE | hE
  · haveI : IsEmpty B := ⟨fun b => (hsurj b).elim fun x _ => hE.false x⟩
    exact ⟨Homeomorph.empty, fun x => hE.elim x,
      fun x => hE.elim x⟩
  · exact exists_homeomorph hR ho hq hsurj hconn
      (fun j => LineBox.ofHomeomorph (hW j) (hU j) (h j) (hfst j) (hlt j))
      fun x => mem_iUnion.1 (hcov ▸ mem_univ x)

/-- The sigmoid scaled to an interval: a homeomorphism of `]c − δ, c + δ[` onto `ℝ`, increasing. -/
theorem exists_intervalChart (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : OpenPartialHomeomorph ℝ ℝ, s.source = Ioo (c - δ) (c + δ) ∧ s.target = univ ∧
      StrictMonoOn s (Ioo (c - δ) (c + δ)) := by
  have hm : StrictMono fun t : ℝ => c - δ + 2 * δ * Real.sigmoid t := fun a b h => by
    have := Real.sigmoid_lt h
    have : 2 * δ * Real.sigmoid a < 2 * δ * Real.sigmoid b := by gcongr
    simpa using this
  have hcont : Continuous fun t : ℝ => c - δ + 2 * δ * Real.sigmoid t :=
    continuous_const.add (continuous_const.mul differentiable_sigmoid.continuous)
  have hr : range (fun t : ℝ => c - δ + 2 * δ * Real.sigmoid t) = Ioo (c - δ) (c + δ) := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      have h1 := Real.sigmoid_pos t
      have h2 := Real.sigmoid_lt_one t
      constructor <;> dsimp only <;> nlinarith
    · rintro ⟨h1, h2⟩
      have : (y - (c - δ)) / (2 * δ) ∈ range Real.sigmoid := by
        rw [Real.range_sigmoid]
        exact ⟨div_pos (by linarith) (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩
      obtain ⟨t, ht⟩ := this
      refine ⟨t, ?_⟩
      dsimp only
      rw [ht]; field_simp; ring
  have hemb : IsOpenEmbedding fun t : ℝ => c - δ + 2 * δ * Real.sigmoid t :=
    ⟨hm.isEmbedding_of_ordConnected (by rw [hr]; exact ordConnected_Ioo), by
      rw [hr]; exact isOpen_Ioo⟩
  refine ⟨(hemb.toOpenPartialHomeomorph _).symm, ?_, ?_, ?_⟩
  · simpa using hr
  · simp
  · intro a ha b hb hab
    rw [← hr] at ha hb
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    have hl := fun t => (hemb.toOpenPartialHomeomorph _).left_inv (x := t) (by simp)
    simp only [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hl
    rw [hl a, hl b]
    exact hm.lt_iff_lt.1 hab

/-- **A local chart is enough**: if `e : E ⇀ B × ℝ` has first component `q` and second component
increasing for `R` on the fibres, every point of its domain is in a box. -/
theorem exists_lineBox_of_chart (e : OpenPartialHomeomorph E (B × ℝ))
    (hfst : ∀ x ∈ e.source, (e x).1 = q x)
    (hlt : ∀ x ∈ e.source, ∀ y ∈ e.source, q x = q y → (R x y ↔ (e x).2 < (e y).2)) {x : E}
    (hx : x ∈ e.source) : ∃ β : LineBox q R, x ∈ β.chart.source := by
  have hn := e.open_target.mem_nhds (e.map_source hx)
  rw [show e x = ((e x).1, (e x).2) from rfl, mem_nhds_prod_iff'] at hn
  obtain ⟨V, I, hV, hxV, hI, hxI, hVI⟩ := hn
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hI _ hxI
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨s, hs, hst, hsm⟩ := exists_intervalChart (e x).2 hδ
  set T : OpenPartialHomeomorph (B × ℝ) (B × ℝ) := (OpenPartialHomeomorph.ofSet V hV).prod s
    with hT
  have hTs : T.source = V ×ˢ Ioo ((e x).2 - δ) ((e x).2 + δ) := by
    rw [hT, OpenPartialHomeomorph.prod_source, hs]; rfl
  have hTt : T.target = V ×ˢ univ := by
    rw [hT, OpenPartialHomeomorph.prod_target, hst]; rfl
  have hTa : ∀ p, T p = (p.1, s p.2) := fun p => rfl
  have hsrc : ∀ y ∈ (e.trans T).source, y ∈ e.source ∧ (e y).2 ∈ Ioo ((e x).2 - δ) ((e x).2 + δ) := by
    intro y hy
    rw [OpenPartialHomeomorph.trans_source, hTs] at hy
    exact ⟨hy.1, hy.2.2⟩
  refine ⟨⟨e.trans T, V, ?_, fun y hy => ?_, fun y hy z hz hyz => ?_⟩, ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, hTt]
    refine inter_eq_left.2 fun p hp => ?_
    have := T.map_target (hTt ▸ hp)
    rw [hTs] at this
    exact hVI ⟨this.1, hball this.2⟩
  · exact hfst y (hsrc y hy).1
  · rw [hlt y (hsrc y hy).1 z (hsrc z hz).1 hyz]
    exact (hsm.lt_iff_lt (hsrc y hy).2 (hsrc z hz).2).symm
  · rw [OpenPartialHomeomorph.trans_source, hTs]
    exact ⟨hx, hxV, by constructor <;> linarith⟩

/-- **Local form**: `E` Lindelöf (in particular second countable), a box around each point. -/
theorem exists_homeomorph_of_local [PseudoMetrizableSpace B] [LindelofSpace E]
    (hR : IsFibreOrder q R) (ho : IsOpenOrder q R) (hq : Continuous q)
    (hsurj : Function.Surjective q) (hconn : ∀ b, IsPreconnected (q ⁻¹' {b}))
    (hbox : ∀ x, ∃ β : LineBox q R, x ∈ β.chart.source) :
    ∃ Ψ : E ≃ₜ B × ℝ, (∀ x, (Ψ x).1 = q x) ∧
      ∀ x y, R x y ↔ q x = q y ∧ (Ψ x).2 < (Ψ y).2 := by
  choose β hβ using hbox
  obtain ⟨t, ht, hcov⟩ := LindelofSpace.elim_nhds_subcover (fun x => (β x).chart.source)
    fun x => (β x).chart.open_source.mem_nhds (hβ x)
  haveI := ht.to_subtype
  refine exists_homeomorph hR ho hq hsurj hconn (fun j : t => β j) fun x => ?_
  have hx : x ∈ ⋃ x ∈ t, (β x).chart.source := hcov ▸ mem_univ x
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
  exact ⟨⟨j, hj⟩, hxj⟩

end Boxes

/-! ## 5. The hypotheses are necessary -/

/-- **Characterisation**, `B` pseudo-metrizable: the product structure exists if and only if `R` is a
strict total order on the fibres, open in the fibre product, `q` is continuous and onto, the fibres
are connected and countably many boxes cover `E`. -/
theorem exists_homeomorph_iff [PseudoMetrizableSpace B] :
    (∃ Ψ : E ≃ₜ B × ℝ, (∀ x, (Ψ x).1 = q x) ∧
      ∀ x y, R x y ↔ q x = q y ∧ (Ψ x).2 < (Ψ y).2) ↔
    IsFibreOrder q R ∧ IsOpenOrder q R ∧ Continuous q ∧ Function.Surjective q ∧
      (∀ b, IsPreconnected (q ⁻¹' {b})) ∧
      ∃ β : ℕ → LineBox q R, ∀ x, ∃ j, x ∈ (β j).chart.source := by
  constructor
  · rintro ⟨Ψ, h1, h2⟩
    have hq : Continuous q := (continuous_fst.comp Ψ.continuous).congr h1
    refine ⟨⟨fun h => ((h2 _ _).1 h).1, fun x h => ((h2 _ _).1 h).2.false, fun h h' =>
      (h2 _ _).2 ⟨((h2 _ _).1 h).1.trans ((h2 _ _).1 h').1,
        ((h2 _ _).1 h).2.trans ((h2 _ _).1 h').2⟩, fun {x y} h hne => ?_⟩, ?_, hq, fun b => ?_,
      fun b => ?_, fun _ => ⟨Ψ.toOpenPartialHomeomorph, univ, ?_, fun x _ => h1 x,
        fun x _ y _ h => ?_⟩, fun x => ⟨0, mem_univ x⟩⟩
    · have : (Ψ x).2 ≠ (Ψ y).2 := fun h' =>
        hne (Ψ.injective (Prod.ext (by rw [h1, h1, h]) h'))
      rcases this.lt_or_gt with h' | h'
      · exact .inl ((h2 _ _).2 ⟨h, h'⟩)
      · exact .inr ((h2 _ _).2 ⟨h.symm, h'⟩)
    · have : {p : {p : E × E // q p.1 = q p.2} | R p.1.1 p.1.2} =
          {p | (Ψ p.1.1).2 < (Ψ p.1.2).2} := by
        ext p; exact ⟨fun h => ((h2 _ _).1 h).2, fun h => (h2 _ _).2 ⟨p.2, h⟩⟩
      unfold IsOpenOrder
      rw [this]
      exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact ⟨Ψ.symm (b, 0), by rw [← h1, Ψ.apply_symm_apply]⟩
    · have : q ⁻¹' {b} = range fun t : ℝ => Ψ.symm (b, t) := by
        ext x
        constructor
        · rintro rfl
          exact ⟨(Ψ x).2, by dsimp only; rw [← h1 x]; exact Ψ.symm_apply_apply x⟩
        · rintro ⟨t, rfl⟩
          show q _ = b
          rw [← h1, Ψ.apply_symm_apply]
      rw [this]
      exact isPreconnected_range (by fun_prop)
    · simp
    · show _ ↔ (Ψ x).2 < (Ψ y).2
      rw [h2]; exact and_iff_right h
  · rintro ⟨hR, ho, hq, hsurj, hconn, β, hcov⟩
    exact exists_homeomorph hR ho hq hsurj hconn β hcov

/-! ## 6. Hausdorff fibres: the openness of `R` is automatic -/

section Hausdorff

/-- The box of the reversed order. -/
def LineBox.flip (β : LineBox q R) : LineBox q (fun x y => R y x) where
  chart := β.chart.trans (((Homeomorph.refl B).prodCongr (Homeomorph.neg ℝ)).toOpenPartialHomeomorph)
  base := β.base
  target_eq := by
    ext p
    simp [β.target_eq]
  fst_eq := fun x hx => by
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ] at hx
    exact β.fst_eq x hx
  lt_iff := fun x hx y hy h => by
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ] at hx hy
    rw [β.lt_iff y hy x hx h.symm]
    show _ ↔ -(β.chart x).2 < -(β.chart y).2
    exact neg_lt_neg_iff.symm

theorem LineBox.mem_flip {β : LineBox q R} {x : E} :
    x ∈ β.flip.chart.source ↔ x ∈ β.chart.source := by
  simp [LineBox.flip]

omit [TopologicalSpace E] [TopologicalSpace B] in
theorem IsFibreOrder.flip (hR : IsFibreOrder q R) : IsFibreOrder q (fun x y => R y x) :=
  ⟨fun h => (hR.fibre h).symm, hR.irrefl, fun h h' => hR.trans h' h, fun h hne =>
    (hR.total h hne).symm⟩

/-- **A step**: two points of one box, in the order `R`. -/
def Step (q : E → B) (R : E → E → Prop) (x y : E) : Prop :=
  R x y ∧ ∃ β : LineBox q R, x ∈ β.chart.source ∧ y ∈ β.chart.source

theorem transGen_step_flip {x y : E} (h : Relation.TransGen (Step q fun x y => R y x) x y) :
    Relation.TransGen (Step q R) y x := by
  induction h with
  | single h => exact .single ⟨h.1, h.2.choose.flip, LineBox.mem_flip.2 h.2.choose_spec.2,
      LineBox.mem_flip.2 h.2.choose_spec.1⟩
  | tail _ h ih => exact .head ⟨h.1, h.2.choose.flip, LineBox.mem_flip.2 h.2.choose_spec.2,
      LineBox.mem_flip.2 h.2.choose_spec.1⟩ ih

theorem transGen_step_flip' {x y : E} (h : Relation.TransGen (Step q R) x y) :
    Relation.TransGen (Step q fun x y => R y x) y x :=
  transGen_step_flip (R := fun x y => R y x) h

theorem IsFibreOrder.of_step (hR : IsFibreOrder q R) {x y : E}
    (h : Relation.TransGen (Step q R) x y) : R x y := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact hR.trans ih h.1

/-- The points reached from `z` by steps form an open set of the fibre. -/
theorem eventually_step (hR : IsFibreOrder q R) {z w : E} (h : Relation.TransGen (Step q R) z w) :
    ∀ᶠ w' in 𝓝 w, q w' = q w → Relation.TransGen (Step q R) z w' := by
  obtain ⟨u, hzu, huw, β, hu, hw⟩ := Relation.TransGen.tail'_iff.1 h
  have h1 := (β.lt_iff u hu w hw (hR.fibre huw)).1 huw
  have h2 : ∀ᶠ w' in 𝓝 w, (β.chart u).2 < (β.chart w').2 :=
    (continuousAt_snd.comp (β.chart.continuousAt hw)).eventually (lt_mem_nhds h1)
  filter_upwards [h2, β.chart.open_source.mem_nhds hw] with w' h3 h4 h5
  exact Relation.TransGen.tail'_iff.2
    ⟨u, hzu, (β.lt_iff u hu w' h4 ((hR.fibre huw).trans h5.symm)).2 h3, β, hu, h4⟩

/-- A chain of steps from `z` to `p` is carried by a compact set `K` of the fibre: the points of `K`
are `z` or are reached from `z`, and `K` contains, with a point `v ≠ z`, the points just before `v`. -/
theorem exists_compact_chain (hR : IsFibreOrder q R) {z p : E}
    (h : Relation.TransGen (Step q R) z p) :
    ∃ K : Set E, IsCompact K ∧ p ∈ K ∧ (∀ v ∈ K, q v = q z) ∧
      (∀ v ∈ K, v = z ∨ Relation.TransGen (Step q R) z v) ∧
      ∀ v ∈ K, v ≠ z → ∀ᶠ v' in 𝓝 v, R v' v → v' ∈ K := by
  -- one step: the segment of the box
  have seg : ∀ {u w : E}, Step q R u w → ∃ K : Set E, IsCompact K ∧ w ∈ K ∧ (∀ v ∈ K, q v = q u) ∧
      (∀ v ∈ K, v = u ∨ Step q R u v) ∧ ∀ v ∈ K, v ≠ u → ∀ᶠ v' in 𝓝 v, R v' v → v' ∈ K := by
    rintro u w ⟨huw, β, hu, hw⟩
    have hb := LineBox.q_mem hu
    have hqw : q w = q u := (hR.fibre huw).symm
    have hlt := (β.lt_iff u hu w hw hqw.symm).1 huw
    have eu := LineBox.pt_eq hu
    have ew : β.pt (q u) (β.chart w).2 = w := by rw [← hqw]; exact LineBox.pt_eq hw
    refine ⟨β.pt (q u) '' Icc (β.chart u).2 (β.chart w).2,
      isCompact_Icc.image (LineBox.continuous_pt_right hb), ⟨_, ⟨hlt.le, le_rfl⟩, ew⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨t, -, rfl⟩; exact LineBox.q_pt hb t
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with e | h
      · left; rw [← e, eu]
      · right
        refine ⟨?_, β, hu, LineBox.pt_mem hb t⟩
        conv_lhs => rw [← eu]
        exact (LineBox.R_pt hb).2 h
    · rintro _ ⟨t, ht, rfl⟩ hne
      have h1 : (β.chart u).2 < t := ht.1.lt_of_ne fun e => hne (by rw [← e, eu])
      have hm := LineBox.pt_mem hb t
      have h2 : ∀ᶠ v in 𝓝 (β.pt (q u) t), (β.chart u).2 < (β.chart v).2 := by
        refine (continuousAt_snd.comp (β.chart.continuousAt hm)).eventually (lt_mem_nhds ?_)
        show _ < (β.chart _).2
        rw [LineBox.chart_pt hb]; exact h1
      filter_upwards [h2, β.chart.open_source.mem_nhds hm] with v h3 h4 h5
      have hqv : q v = q u := (hR.fibre h5).trans (LineBox.q_pt hb t)
      have h6 := (β.lt_iff v h4 _ hm (hR.fibre h5)).1 h5
      rw [LineBox.chart_pt hb] at h6
      exact ⟨(β.chart v).2, ⟨h3.le, h6.le.trans ht.2⟩, by rw [← hqv]; exact LineBox.pt_eq h4⟩
  induction h with
  | single h =>
    obtain ⟨K, h1, h2, h3, h4, h5⟩ := seg h
    exact ⟨K, h1, h2, h3, fun v hv => (h4 v hv).imp_right .single, h5⟩
  | @tail u w hzu huw ih =>
    obtain ⟨K, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨L, k1, k2, k3, k4, k5⟩ := seg huw
    refine ⟨K ∪ L, h1.union k1, .inr k2, ?_, ?_, ?_⟩
    · rintro v (hv | hv)
      exacts [h3 v hv, (k3 v hv).trans (h3 u h2)]
    · rintro v (hv | hv)
      · exact h4 v hv
      · rcases k4 v hv with rfl | h
        exacts [.inr hzu, .inr (hzu.tail h)]
    · intro v hv hne
      by_cases hvK : v ∈ K
      · filter_upwards [h5 v hvK hne] with v' h h' using .inl (h h')
      · have hvu : v ≠ u := fun e => hvK (e ▸ h2)
        filter_upwards [k5 v (hv.resolve_left hvK) hvu] with v' h h' using .inr (h h')

/-- If `p` is reached from `z` and `w` is before `p` in a box, then `w` is comparable to `z` by steps.
The fibre is Hausdorff here. -/
theorem comparable_of_step (hR : IsFibreOrder q R) {z p w : E} [T2Space (q ⁻¹' {q z})]
    (h : Relation.TransGen (Step q R) z p) {β : LineBox q R} (hw : w ∈ β.chart.source)
    (hp : p ∈ β.chart.source) (hwp : R w p) :
    w = z ∨ Relation.TransGen (Step q R) z w ∨ Relation.TransGen (Step q R) w z := by
  obtain ⟨K, hK, hpK, hKq, hKz, hKn⟩ := exists_compact_chain hR h
  have hqp : q p = q z := hKq p hpK
  have hqw : q w = q z := (hR.fibre hwp).trans hqp
  have hb : q z ∈ β.base := hqp ▸ LineBox.q_mem hp
  have ew : β.pt (q z) (β.chart w).2 = w := by rw [← hqw]; exact LineBox.pt_eq hw
  have ep : β.pt (q z) (β.chart p).2 = p := by rw [← hqp]; exact LineBox.pt_eq hp
  have hlt := (β.lt_iff w hw p hp (hR.fibre hwp)).1 hwp
  by_cases hz : z ∈ β.chart.source
  · by_cases e : w = z
    · exact .inl e
    · rcases hR.total hqw e with h | h
      · exact .inr (.inr (.single ⟨h, β, hw, hz⟩))
      · exact .inr (.inl (.single ⟨h, β, hz, hw⟩))
  -- the part of `K` on the plaque is closed
  have hcl : IsClosed {t | β.pt (q z) t ∈ K} := by
    have h1 : IsClosed ((↑) ⁻¹' K : Set (q ⁻¹' {q z})) := by
      refine IsCompact.isClosed ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 hK)
      rw [Subtype.range_coe]; exact hKq
    exact h1.preimage (f := fun t => (⟨β.pt (q z) t, LineBox.q_pt hb t⟩ : q ⁻¹' {q z}))
      ((LineBox.continuous_pt_right hb).subtype_mk _)
  set S := {t | β.pt (q z) t ∈ K} ∩ Icc (β.chart w).2 (β.chart p).2 with hS
  have hSc : IsCompact S := isCompact_Icc.inter_left hcl
  have hSn : S.Nonempty := ⟨_, by show β.pt _ _ ∈ K; rw [ep]; exact hpK, hlt.le, le_rfl⟩
  obtain ⟨h1, h2, h3⟩ := hSc.sInf_mem hSn
  set t := sInf S with ht
  have htz : β.pt (q z) t ≠ z := fun e => hz (e ▸ LineBox.pt_mem hb t)
  rcases h2.eq_or_lt with e | hlt'
  · have hwK : w ∈ K := by
      have : β.pt (q z) t ∈ K := h1
      rwa [← e, ew] at this
    exact (hKz w hwK).imp_right .inl
  · exfalso
    have hev : ∀ᶠ s in 𝓝 t, R (β.pt (q z) s) (β.pt (q z) t) → β.pt (q z) s ∈ K :=
      (LineBox.continuous_pt_right hb).continuousAt.eventually (hKn _ h1 htz)
    obtain ⟨s, hs1, hs2, hs3⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and
        ((Ioo_mem_nhdsLT hlt') : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo (β.chart w).2 t)).exists
    have : s ∈ S := ⟨hs1 ((LineBox.R_pt hb).2 hs3), hs2.le, hs3.le.trans h3⟩
    exact absurd (csInf_le hSc.bddBelow this) (not_le.2 hs3)

/-- **On a connected Hausdorff fibre covered by boxes, two related points are joined by steps.** -/
theorem transGen_step (hR : IsFibreOrder q R) (hbox : ∀ x, ∃ β : LineBox q R, x ∈ β.chart.source)
    {x y : E} [T2Space (q ⁻¹' {q x})] (hconn : IsPreconnected (q ⁻¹' {q x})) (h : R x y) :
    Relation.TransGen (Step q R) x y := by
  set C : Set E := {w | w = x ∨ Relation.TransGen (Step q R) x w ∨
    Relation.TransGen (Step q R) w x} with hC
  -- `C` and its complement are open in the fibre
  have hop : ∀ w ∈ C, ∀ᶠ w' in 𝓝 w, q w' = q w → w' ∈ C := by
    rintro w (rfl | hw | hw)
    · obtain ⟨β, hβ⟩ := hbox w
      filter_upwards [β.chart.open_source.mem_nhds hβ] with w' hw' hq'
      by_cases e : w' = w
      · exact .inl e
      · rcases hR.total hq' e with h | h
        · exact .inr (.inr (.single ⟨h, β, hw', hβ⟩))
        · exact .inr (.inl (.single ⟨h, β, hβ, hw'⟩))
    · filter_upwards [eventually_step hR hw] with w' h1 h2 using .inr (.inl (h1 h2))
    · filter_upwards [eventually_step hR.flip (transGen_step_flip' hw)] with w' h1 h2
      exact .inr (.inr (transGen_step_flip (h1 h2)))
  have hcl : ∀ w, q w = q x → w ∉ C → ∀ᶠ w' in 𝓝 w, q w' = q w → w' ∉ C := by
    intro w hqw hw
    obtain ⟨β, hβ⟩ := hbox w
    filter_upwards [β.chart.open_source.mem_nhds hβ] with p hp hq' hpC
    have key : p = w ∨ p = x → False := by
      rintro (e | e)
      · exact hw (e ▸ hpC)
      · subst e
        rcases hR.total hq' (fun e => hw (.inl e.symm)) with h | h
        · exact hw (.inr (.inl (.single ⟨h, β, hp, hβ⟩)))
        · exact hw (.inr (.inr (.single ⟨h, β, hβ, hp⟩)))
    have hpx : p ≠ x := fun e => key (.inr e)
    rcases hR.total hq' (fun e => key (.inl e)) with h | h
    · -- `p` before `w`
      rcases hpC with e | h' | h'
      · exact hpx e
      · exact hw (.inr (.inl (h'.tail ⟨h, β, hp, hβ⟩)))
      · rcases comparable_of_step hR.flip (transGen_step_flip' h') (β := β.flip)
          (LineBox.mem_flip.2 hβ) (LineBox.mem_flip.2 hp) h with h1 | h1 | h1
        · exact hw (.inl h1)
        · exact hw (.inr (.inr (transGen_step_flip h1)))
        · exact hw (.inr (.inl (transGen_step_flip h1)))
    · rcases hpC with e | h' | h'
      · exact hpx e
      · exact hw (comparable_of_step hR h' hβ hp h)
      · exact hw (.inr (.inr (.head ⟨h, β, hβ, hp⟩ h')))
  have hyC : y ∈ C := by
    by_contra hy
    have hU : IsOpen (⋃ w ∈ C, interior {w' | q w' = q w → w' ∈ C}) :=
      isOpen_biUnion fun _ _ => isOpen_interior
    have hV : IsOpen (⋃ w ∈ {w | q w = q x ∧ w ∉ C}, interior {w' | q w' = q w → w' ∉ C}) :=
      isOpen_biUnion fun _ _ => isOpen_interior
    have hqC : ∀ w ∈ C, q w = q x := by
      rintro w (rfl | h | h)
      exacts [rfl, (hR.fibre (hR.of_step h)).symm, hR.fibre (hR.of_step h)]
    obtain ⟨u, hu, h1, h2⟩ := hconn _ _ hU hV
      (fun w hw => by
        by_cases hwC : w ∈ C
        · exact .inl (mem_biUnion hwC (mem_interior_iff_mem_nhds.2 (hop w hwC)))
        · exact .inr (mem_biUnion (show w ∈ {w | q w = q x ∧ w ∉ C} from ⟨hw, hwC⟩)
            (mem_interior_iff_mem_nhds.2 (hcl w hw hwC))))
      ⟨x, rfl, mem_biUnion (show x ∈ C from .inl rfl)
        (mem_interior_iff_mem_nhds.2 (hop x (.inl rfl)))⟩
      ⟨y, (hR.fibre h).symm, mem_biUnion (show y ∈ {w | q w = q x ∧ w ∉ C} from
        ⟨(hR.fibre h).symm, hy⟩) (mem_interior_iff_mem_nhds.2 (hcl y (hR.fibre h).symm hy))⟩
    obtain ⟨w, hw, hw'⟩ := mem_iUnion₂.1 h1
    obtain ⟨v, hv, hv'⟩ := mem_iUnion₂.1 h2
    have hu' : q u = q x := hu
    exact interior_subset hv' (hu'.trans hv.1.symm)
      (interior_subset hw' (hu'.trans (hqC w hw).symm))
  rcases hyC with e | h' | h'
  · exact absurd (e ▸ h) (hR.irrefl _)
  · exact h'
  · exact absurd (hR.trans h (hR.of_step h')) (hR.irrefl _)

/-- **With connected Hausdorff fibres and boxes around every point, `R` is open in the fibre product.** -/
theorem isOpenOrder_of_t2 (hR : IsFibreOrder q R) (hq : Continuous q)
    (hbox : ∀ x, ∃ β : LineBox q R, x ∈ β.chart.source)
    (hconn : ∀ b, IsPreconnected (q ⁻¹' {b})) (hT : ∀ b, T2Space (q ⁻¹' {b})) :
    IsOpenOrder q R := by
  have base : ∀ {x y}, Step q R x y → ∀ᶠ p in 𝓝 (x, y), q p.1 = q p.2 → R p.1 p.2 := by
    rintro x y ⟨h, β, hx, hy⟩
    have h1 := (β.lt_iff x hx y hy (hR.fibre h)).1 h
    have h2 : ∀ᶠ p : E × E in 𝓝 (x, y), (β.chart p.1).2 < (β.chart p.2).2 :=
      ContinuousAt.eventually_lt
        (continuousAt_snd.comp ((β.chart.continuousAt hx).comp_of_eq continuousAt_fst rfl))
        (continuousAt_snd.comp ((β.chart.continuousAt hy).comp_of_eq continuousAt_snd rfl)) h1
    filter_upwards [h2, prod_mem_nhds (β.chart.open_source.mem_nhds hx)
      (β.chart.open_source.mem_nhds hy)] with p h3 h4 h5
    exact (β.lt_iff _ h4.1 _ h4.2 h5).2 h3
  rw [isOpenOrder_iff]
  intro x y hxy hq0
  clear hq0
  haveI := hT (q x)
  have h := transGen_step hR hbox (hconn _) hxy
  clear hxy
  induction h with
  | single h => exact base h
  | @tail u w hzu huw ih =>
    obtain ⟨huw', β, hu, hw⟩ := id huw
    have hqw := hR.fibre huw'
    have hb : q w ∈ β.base := LineBox.q_mem hw
    set c := (β.chart u).2
    have hs : Tendsto (fun p : E × E => β.pt (q p.2) c) (𝓝 (x, w)) (𝓝 u) := by
      have h1 : ContinuousAt (fun p : E × E => β.pt (q p.2) c) (x, w) :=
        (LineBox.continuousAt_pt_left hb c).comp_of_eq (f := fun p : E × E => q p.2)
          (hq.comp continuous_snd).continuousAt rfl
      have h2 : β.pt (q w) c = u := by rw [← hqw]; exact LineBox.pt_eq hu
      rw [ContinuousAt] at h1
      dsimp only at h1
      rwa [h2] at h1
    have h1 := (continuousAt_fst.tendsto.prodMk_nhds hs).eventually ih
    have h2 := (hs.prodMk_nhds continuousAt_snd.tendsto).eventually (base huw)
    have h3 : ∀ᶠ p : E × E in 𝓝 (x, w), q p.2 ∈ β.base :=
      (hq.comp continuous_snd).continuousAt.eventually (LineBox.isOpen_base.mem_nhds hb)
    filter_upwards [h1, h2, h3] with p h1 h2 h3 h4
    exact hR.trans (h1 (h4.trans (LineBox.q_pt h3 c).symm)) (h2 (LineBox.q_pt h3 c))

/-- **The product theorem for Hausdorff `E`**: the openness of `R` is not a hypothesis. -/
theorem exists_homeomorph_of_t2 {ι : Type*} [T2Space E] [PseudoMetrizableSpace B] [Countable ι]
    (hR : IsFibreOrder q R) (hq : Continuous q) (hsurj : Function.Surjective q)
    (hconn : ∀ b, IsPreconnected (q ⁻¹' {b})) (β : ι → LineBox q R)
    (hcov : ∀ x, ∃ j, x ∈ (β j).chart.source) :
    ∃ Ψ : E ≃ₜ B × ℝ, (∀ x, (Ψ x).1 = q x) ∧
      ∀ x y, R x y ↔ q x = q y ∧ (Ψ x).2 < (Ψ y).2 :=
  exists_homeomorph hR (isOpenOrder_of_t2 hR hq (fun x => (hcov x).imp' _ fun _ h => h) hconn
    fun _ => inferInstance) hq hsurj hconn β hcov

end Hausdorff

/-! ## 7. Annuli -/

/-- **Leaf space a circle**: an open `U ⊆ M` with such a foliation, `B ≃ₜ Circle`, is homeomorphic to
`Circle × ℝ`. The conclusion is the definition of `GX.IsOpenAnnulus U` (`GX.BBS.HSThierryCases`),
unfolded. -/
theorem isOpen_and_nonempty_annulus {M : Type*} [TopologicalSpace M] {U : Set M} (hU : IsOpen U)
    (e : B ≃ₜ Circle) {q : U → B} {R : U → U → Prop} {ι : Type*} [Countable ι]
    (hR : IsFibreOrder q R) (ho : IsOpenOrder q R) (hq : Continuous q)
    (hsurj : Function.Surjective q) (hconn : ∀ b, IsPreconnected (q ⁻¹' {b}))
    (β : ι → LineBox q R) (hcov : ∀ x, ∃ j, x ∈ (β j).chart.source) :
    IsOpen U ∧ Nonempty (U ≃ₜ Circle × ℝ) := by
  haveI : PseudoMetrizableSpace B := e.isInducing.pseudoMetrizableSpace
  obtain ⟨Ψ, -⟩ := exists_homeomorph hR ho hq hsurj hconn β hcov
  exact ⟨hU, ⟨Ψ.trans (e.prodCongr (Homeomorph.refl ℝ))⟩⟩

/-- **The form for surfaces**: `U` open in a Hausdorff second countable `M`, `B ≃ₜ Circle`, a box around
each point. Neither the openness of `R` nor a countable family of boxes is asked. -/
theorem isOpen_and_nonempty_annulus_of_t2 {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] {U : Set M} (hU : IsOpen U) (e : B ≃ₜ Circle) {q : U → B}
    {R : U → U → Prop} (hR : IsFibreOrder q R) (hq : Continuous q)
    (hsurj : Function.Surjective q) (hconn : ∀ b, IsPreconnected (q ⁻¹' {b}))
    (hbox : ∀ x, ∃ β : LineBox q R, x ∈ β.chart.source) :
    IsOpen U ∧ Nonempty (U ≃ₜ Circle × ℝ) := by
  haveI : PseudoMetrizableSpace B := e.isInducing.pseudoMetrizableSpace
  obtain ⟨Ψ, -⟩ := exists_homeomorph_of_local hR
    (isOpenOrder_of_t2 hR hq hbox hconn fun _ => inferInstance) hq hsurj hconn hbox
  exact ⟨hU, ⟨Ψ.trans (e.prodCongr (Homeomorph.refl ℝ))⟩⟩

/-! ## 8. Connected fibres are needed: two lines, one after the other -/

namespace TwoLines

variable (B)

/-- Over each point of `B`, two copies of `ℝ`, the second after the first. -/
def ord (x y : B × (Bool × ℝ)) : Prop :=
  x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ x.2.1 = y.2.1 ∧ x.2.2 < y.2.2)

/-- The box of the copy `i`. -/
def box (i : Bool) : LineBox (Prod.fst : B × (Bool × ℝ) → B) (ord B) where
  chart :=
    { toFun := fun x => (x.1, x.2.2)
      invFun := fun p => (p.1, (i, p.2))
      source := {x | x.2.1 = i}
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun _ _ => rfl
      left_inv' := by rintro ⟨b, j, t⟩ rfl; rfl
      right_inv' := fun _ _ => rfl
      open_source := (isOpen_discrete {i}).preimage (by fun_prop : Continuous
        fun x : B × (Bool × ℝ) => x.2.1)
      open_target := isOpen_univ
      continuousOn_toFun := by fun_prop
      continuousOn_invFun := by fun_prop }
  base := univ
  target_eq := univ_prod_univ.symm
  fst_eq := fun _ _ => rfl
  lt_iff := by
    rintro ⟨b, j, t⟩ rfl ⟨b', k, t'⟩ hk rfl
    obtain rfl : k = j := hk
    simp [ord]

/-- **The roadmap's statement without connected fibres is false**: every other hypothesis holds for
`B × ({0, 1} × ℝ)`, whose fibres are two lines one after the other, with two boxes, and no
homeomorphism onto `B × ℝ` is above the identity of `B`, `B` non-empty. -/
theorem not_product [Nonempty B] :
    IsFibreOrder (Prod.fst : B × (Bool × ℝ) → B) (ord B) ∧
    IsOpenOrder (Prod.fst : B × (Bool × ℝ) → B) (ord B) ∧
    Continuous (Prod.fst : B × (Bool × ℝ) → B) ∧
    Function.Surjective (Prod.fst : B × (Bool × ℝ) → B) ∧
    (∀ x, ∃ i, x ∈ (box B i).chart.source) ∧
    ¬ ∃ Ψ : B × (Bool × ℝ) ≃ₜ B × ℝ, ∀ x, (Ψ x).1 = x.1 := by
  refine ⟨⟨fun h => h.1, ?_, ?_, ?_⟩, ?_, continuous_fst, Prod.fst_surjective,
    fun x => ⟨x.2.1, rfl⟩, ?_⟩
  · rintro x ⟨-, h | h⟩ <;> exact lt_irrefl _ (by first | exact h | exact h.2)
  · rintro ⟨b, i, s⟩ ⟨b', j, t⟩ ⟨b'', k, u⟩ ⟨h, h'⟩ ⟨k1, k2⟩
    refine ⟨h.trans k1, ?_⟩
    rcases h' with h' | ⟨h1, h2⟩ <;> rcases k2 with k2 | ⟨k2, k3⟩
    · exact .inl (h'.trans k2)
    · exact .inl (h'.trans_eq k2)
    · exact .inl (h1.trans_lt k2)
    · exact .inr ⟨h1.trans k2, h2.trans k3⟩
  · rintro ⟨b, i, s⟩ ⟨b', j, t⟩ h hne
    obtain rfl : b = b' := h
    rcases lt_trichotomy i j with hi | rfl | hi
    · exact .inl ⟨rfl, .inl hi⟩
    · rcases lt_trichotomy s t with hs | rfl | hs
      · exact .inl ⟨rfl, .inr ⟨rfl, hs⟩⟩
      · exact absurd rfl hne
      · exact .inr ⟨rfl, .inr ⟨rfl, hs⟩⟩
    · exact .inr ⟨rfl, .inl hi⟩
  · have h1 : IsOpen {p : (B × (Bool × ℝ)) × (B × (Bool × ℝ)) |
        p.1.2.1 < p.2.2.1 ∨ p.1.2.1 = p.2.2.1 ∧ p.1.2.2 < p.2.2.2} := by
      refine IsOpen.union ?_ (IsOpen.inter ?_ (isOpen_lt (f := fun p : (B × (Bool × ℝ)) × (B × (Bool × ℝ)) =>
        p.1.2.2) (g := fun p => p.2.2.2) (by fun_prop) (by fun_prop)))
      · exact (isOpen_discrete {c : Bool × Bool | c.1 < c.2}).preimage
          (by fun_prop : Continuous fun p : (B × (Bool × ℝ)) × (B × (Bool × ℝ)) =>
            (p.1.2.1, p.2.2.1))
      · exact (isOpen_discrete {c : Bool × Bool | c.1 = c.2}).preimage
          (by fun_prop : Continuous fun p : (B × (Bool × ℝ)) × (B × (Bool × ℝ)) =>
            (p.1.2.1, p.2.2.1))
    have h2 := h1.preimage (continuous_subtype_val (p := fun p : (B × (Bool × ℝ)) ×
      (B × (Bool × ℝ)) => p.1.1 = p.2.1))
    unfold IsOpenOrder
    convert h2 using 1
    ext p
    exact and_iff_right p.2
  · rintro ⟨Ψ, hΨ⟩
    obtain ⟨b⟩ := ‹Nonempty B›
    have hc : Continuous fun t : ℝ => (Ψ.symm (b, t)).2.1 := by fun_prop
    have hs : ∀ i, ∃ t : ℝ, (Ψ.symm (b, t)).2.1 = i := fun i => by
      refine ⟨(Ψ (b, (i, 0))).2, ?_⟩
      have : (b, (Ψ (b, (i, 0))).2) = Ψ (b, (i, 0)) := Prod.ext (hΨ (b, (i, 0))).symm rfl
      rw [this, Ψ.symm_apply_apply]
    obtain ⟨s, hs'⟩ := hs true
    obtain ⟨t, ht⟩ := hs false
    have := PreconnectedSpace.constant inferInstance hc (x := s) (y := t)
    rw [hs', ht] at this
    exact Bool.noConfusion this

/-- Over a connected `B`, in particular over the circle, `B × ({0, 1} × ℝ)` is not homeomorphic to
`B × ℝ` at all. -/
theorem isEmpty_homeomorph [ConnectedSpace B] : IsEmpty (B × (Bool × ℝ) ≃ₜ B × ℝ) := by
  refine ⟨fun Ψ => ?_⟩
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  have hc : Continuous fun p : B × ℝ => (Ψ.symm p).2.1 := by fun_prop
  have := PreconnectedSpace.constant inferInstance hc (x := Ψ (b, (true, 0)))
    (y := Ψ (b, (false, 0)))
  simp at this

end TwoLines

/-! ## 9. The openness of `R` is needed: the line with two origins -/

/-- **The line with two origins**: `some t`, and a second origin `none`. -/
def TwoOrigins : Type := Option ℝ

namespace TwoOrigins

/-- The two charts: `t ↦ t`, except that `0` goes to the origin `none` when `i = true`. -/
def inc (i : Bool) (t : ℝ) : TwoOrigins := if i = true ∧ t = 0 then none else some t

/-- The underlying real number. -/
def val : TwoOrigins → ℝ
  | some t => t
  | none => 0

/-- The final topology of the two charts. -/
instance : TopologicalSpace TwoOrigins :=
  ⨆ i, coinduced (inc i) inferInstance

theorem isOpen_iff {U : Set TwoOrigins} : IsOpen U ↔ ∀ i, IsOpen (inc i ⁻¹' U) := by
  rw [isOpen_iSup_iff]; rfl

theorem continuous_inc (i : Bool) : Continuous (inc i) :=
  continuous_def.2 fun _ hU => isOpen_iff.1 hU i

theorem val_inc (i : Bool) (t : ℝ) : val (inc i t) = t := by
  unfold inc; split_ifs with h
  exacts [h.2.symm, rfl]

theorem continuous_val : Continuous val :=
  continuous_def.2 fun U hU => isOpen_iff.2 fun i => by
    have : inc i ⁻¹' (val ⁻¹' U) = U := by ext t; simp [val_inc]
    rwa [this]

theorem inc_of_ne {t : ℝ} (ht : t ≠ 0) (i : Bool) : inc i t = some t := if_neg fun h => ht h.2

theorem inc_true : inc true 0 = none := if_pos ⟨rfl, rfl⟩

theorem inc_false (t : ℝ) : inc false t = some t := if_neg fun h => Bool.noConfusion h.1

/-- The order: that of `ℝ`, with the origin `some 0` before the origin `none`. -/
def ord (x y : TwoOrigins) : Prop := val x < val y ∨ x = some 0 ∧ y = none

theorem cases_mem (x : TwoOrigins) : ∃ i t, inc i t = x := by
  rcases x with _ | t
  exacts [⟨true, 0, inc_true⟩, ⟨false, t, inc_false t⟩]

theorem isOpen_range_inc (i : Bool) : IsOpen (range (inc i)) := by
  refine isOpen_iff.2 fun j => ?_
  by_cases h : i = j
  · subst h
    have : inc i ⁻¹' range (inc i) = univ := by ext t; simp
    rw [this]; exact isOpen_univ
  · have : inc j ⁻¹' range (inc i) = {0}ᶜ := by
      ext t
      constructor
      · rintro ⟨s, hs⟩ (rfl : t = 0)
        have hv := congrArg val hs
        rw [val_inc, val_inc] at hv
        subst hv
        cases i <;> cases j
        · exact h rfl
        · rw [inc_true, inc_false] at hs; exact Option.some_ne_none _ hs
        · rw [inc_true, inc_false] at hs; exact Option.some_ne_none _ hs.symm
        · exact h rfl
      · intro ht
        exact ⟨t, by rw [inc_of_ne ht, inc_of_ne ht]⟩
    rw [this]; exact isOpen_compl_singleton

/-- The box of the chart `i`, over a point. -/
def box (i : Bool) : LineBox (fun _ : TwoOrigins => ()) ord where
  chart :=
    { toFun := fun x => ((), val x)
      invFun := fun p => inc i p.2
      source := range (inc i)
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun _ _ => mem_range_self _
      left_inv' := by rintro _ ⟨t, rfl⟩; dsimp only; rw [val_inc]
      right_inv' := fun p _ => Prod.ext rfl (val_inc i p.2)
      open_source := isOpen_range_inc i
      open_target := isOpen_univ
      continuousOn_toFun := (continuous_const.prodMk continuous_val).continuousOn
      continuousOn_invFun := ((continuous_inc i).comp continuous_snd).continuousOn }
  base := univ
  target_eq := univ_prod_univ.symm
  fst_eq := fun _ _ => rfl
  lt_iff := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
    refine or_iff_left ?_
    rintro ⟨h1, h2⟩
    have hs : s = 0 := by rw [← val_inc i s, h1]; rfl
    have ht : t = 0 := by rw [← val_inc i t, h2]; rfl
    subst hs ht
    exact Option.some_ne_none _ (h1.symm.trans h2)

/-- **The openness of `R` cannot be dropped for a non-Hausdorff `E`**: the line with two origins, over
one point, satisfies every other hypothesis, with two boxes and a connected fibre; it is not
homeomorphic to `ℝ`, and `ord` is not open. -/
theorem not_product :
    IsFibreOrder (fun _ : TwoOrigins => ()) ord ∧
    Continuous (fun _ : TwoOrigins => ()) ∧ Function.Surjective (fun _ : TwoOrigins => ()) ∧
    (∀ b, IsPreconnected ((fun _ : TwoOrigins => ()) ⁻¹' {b})) ∧
    (∀ x, ∃ i, x ∈ (box i).chart.source) ∧
    IsEmpty (TwoOrigins ≃ₜ Unit × ℝ) ∧ ¬ IsOpenOrder (fun _ : TwoOrigins => ()) ord := by
  have h1 : IsFibreOrder (fun _ : TwoOrigins => ()) ord := by
    refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
    · rintro x (h | ⟨h, h'⟩)
      · exact lt_irrefl _ h
      · exact Option.some_ne_none _ (h.symm.trans h')
    · rintro x y z (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
      · exact .inl (h.trans k)
      · subst k k'; exact .inl h
      · subst h h'; exact .inl k
      · exact absurd (k.symm.trans h') (Option.some_ne_none _)
    · rintro x y - hne
      rcases lt_trichotomy (val x) (val y) with h | h | h
      · exact .inl (.inl h)
      · rcases x with _ | s <;> rcases y with _ | t
        · exact absurd rfl hne
        · obtain rfl : 0 = t := h
          exact .inr (.inr ⟨rfl, rfl⟩)
        · obtain rfl : s = 0 := h
          exact .inl (.inr ⟨rfl, rfl⟩)
        · exact absurd (congrArg some (show s = t from h)) hne
      · exact .inr (.inl h)
  have h3 : ∀ b, IsPreconnected ((fun _ : TwoOrigins => ()) ⁻¹' {b}) := by
    intro b
    have : (fun _ : TwoOrigins => ()) ⁻¹' {b} = range (inc false) ∪ range (inc true) := by
      ext x
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      obtain ⟨i, t, rfl⟩ := cases_mem x
      cases i
      exacts [.inl ⟨t, rfl⟩, .inr ⟨t, rfl⟩]
    rw [this]
    exact IsPreconnected.union (inc false 1) ⟨1, rfl⟩
      ⟨1, by rw [inc_of_ne one_ne_zero, inc_of_ne one_ne_zero]⟩
      (isPreconnected_range (continuous_inc _)) (isPreconnected_range (continuous_inc _))
  have h2 : ∀ x, ∃ i, x ∈ (box i).chart.source := fun x => by
    obtain ⟨i, t, h⟩ := cases_mem x
    exact ⟨i, t, h⟩
  have h4 : IsEmpty (TwoOrigins ≃ₜ Unit × ℝ) := by
    refine ⟨fun Ψ => ?_⟩
    haveI : T2Space TwoOrigins := Ψ.symm.t2Space
    have hl : ∀ i, Tendsto (fun t : ℝ => (show TwoOrigins from some t)) (𝓝[≠] 0) (𝓝 (inc i 0)) :=
      fun i => (((continuous_inc i).tendsto 0).mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht using inc_of_ne ht i)
    have := tendsto_nhds_unique (hl false) (hl true)
    rw [inc_true, inc_false] at this
    exact Option.some_ne_none _ this
  refine ⟨h1, continuous_const, fun _ => ⟨none, rfl⟩, h3, h2, h4, fun ho => ?_⟩
  obtain ⟨Ψ, -⟩ := exists_homeomorph h1 ho continuous_const (fun _ => ⟨none, rfl⟩) h3 box h2
  exact h4.false Ψ

end TwoOrigins

/-! ## 10. Instances -/

/-- The global box of a product. -/
def prodBox (B : Type*) [TopologicalSpace B] :
    LineBox (Prod.fst : B × ℝ → B) (fun x y => x.1 = y.1 ∧ x.2 < y.2) where
  chart := OpenPartialHomeomorph.refl _
  base := univ
  target_eq := univ_prod_univ.symm
  fst_eq := fun _ _ => rfl
  lt_iff := fun _ _ _ _ h => and_iff_right h

/-- **Instance, `ℝ²` with one box**: all the hypotheses of `exists_homeomorph` hold for the first
projection `ℝ × ℝ → ℝ` and the order of the vertical lines. -/
theorem plane_instance :
    IsFibreOrder (Prod.fst : ℝ × ℝ → ℝ) (fun x y => x.1 = y.1 ∧ x.2 < y.2) ∧
    IsOpenOrder (Prod.fst : ℝ × ℝ → ℝ) (fun x y => x.1 = y.1 ∧ x.2 < y.2) ∧
    Continuous (Prod.fst : ℝ × ℝ → ℝ) ∧ Function.Surjective (Prod.fst : ℝ × ℝ → ℝ) ∧
    (∀ b, IsPreconnected ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {b})) ∧
    ∀ x, x ∈ (prodBox ℝ).chart.source := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := (exists_homeomorph_iff (q := (Prod.fst : ℝ × ℝ → ℝ))
    (R := fun x y => x.1 = y.1 ∧ x.2 < y.2)).1
    ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => Iff.rfl⟩
  exact ⟨h1, h2, h3, h4, h5, fun x => mem_univ x⟩

/-- **Instance of `exists_homeomorph_of_homeomorph`**: `ℝ²`, one box `univ ≃ₜ univ × ℝ`. -/
theorem plane_instance_of_homeomorph : ∃ Ψ : ℝ × ℝ ≃ₜ ℝ × ℝ, (∀ x, (Ψ x).1 = x.1) ∧
    ∀ x y : ℝ × ℝ, x.1 = y.1 ∧ x.2 < y.2 ↔ x.1 = y.1 ∧ (Ψ x).2 < (Ψ y).2 := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := plane_instance
  exact exists_homeomorph_of_homeomorph (ι := Unit) (W := fun _ => univ) (U := fun _ => univ)
    h1 h2 h3 h4 h5 (fun _ => isOpen_univ) (iUnion_const _) (fun _ => isOpen_univ)
    (fun _ => (Homeomorph.Set.univ _).trans
      ((Homeomorph.Set.univ ℝ).symm.prodCongr (Homeomorph.refl ℝ)))
    (fun _ _ => rfl) fun _ _ _ h => and_iff_right h

/-- **The slit product** `{(b, t) | b = b₀ → t < 0}`: the closed half-line `[0, ∞[` is removed over
`b₀`. -/
def slit (b₀ : B) : Set (B × ℝ) := {x | x.1 = b₀ → x.2 < 0}

namespace Slit

variable {X : Type*} [MetricSpace X] (b₀ : X)

theorem isOpen : IsOpen (slit b₀) := by
  have : slit b₀ = {x : X × ℝ | x.1 = b₀}ᶜ ∪ {x | x.2 < 0} := by
    ext x; exact imp_iff_not_or
  rw [this]
  exact ((isClosed_singleton (x := b₀)).preimage continuous_fst).isOpen_compl.union
    (isOpen_lt continuous_snd continuous_const)

/-- The first projection of the slit product. -/
def proj (x : slit b₀) : X := x.1.1

/-- The order of the vertical lines. -/
def ord (x y : slit b₀) : Prop := x.1.1 = y.1.1 ∧ x.1.2 < y.1.2

omit [MetricSpace X] in
theorem mem : ((b₀, -1) : X × ℝ) ∈ slit b₀ := fun _ => by norm_num

variable {b₀} in
/-- A box of the slit product from an open partial homeomorphism of `X × ℝ`. -/
def ofChart (T : OpenPartialHomeomorph (X × ℝ) (X × ℝ)) (U : Set X)
    (ht : T.target = U ×ˢ univ) (hs : T.source ⊆ slit b₀) (hfst : ∀ x ∈ T.source, (T x).1 = x.1)
    (hlt : ∀ x ∈ T.source, ∀ y ∈ T.source, x.1 = y.1 → (x.2 < y.2 ↔ (T x).2 < (T y).2)) :
    LineBox (proj b₀) (ord b₀) where
  chart := (TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe ⟨slit b₀, isOpen b₀⟩
    ⟨⟨_, mem b₀⟩⟩).trans T
  base := U
  target_eq := by
    rw [OpenPartialHomeomorph.trans_target, ← ht]
    refine inter_eq_left.2 fun p hp => ?_
    simpa using hs (T.map_target hp)
  fst_eq := fun x hx => hfst x hx.2
  lt_iff := fun x hx y hy h => (and_iff_right h).trans (hlt x hx.2 y hy.2 h)

/-- The box over the complement of `b₀`: the whole vertical lines. -/
def boxAway : LineBox (proj b₀) (ord b₀) :=
  ofChart (OpenPartialHomeomorph.ofSet ({b₀}ᶜ ×ˢ univ) (isOpen_compl_singleton.prod isOpen_univ))
    {b₀}ᶜ rfl (fun _ hx h => absurd h hx.1) (fun _ _ => rfl) fun _ _ _ _ _ => Iff.rfl

/-- The chart `(b, t) ↦ (b, −log (d(b, b₀) − t))` of `{t < d(b, b₀)}` onto `X × ℝ`. -/
def lowChart : OpenPartialHomeomorph (X × ℝ) (X × ℝ) where
  toFun x := (x.1, -Real.log (dist x.1 b₀ - x.2))
  invFun p := (p.1, dist p.1 b₀ - Real.exp (-p.2))
  source := {x | x.2 < dist x.1 b₀}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' p _ := by
    show dist p.1 b₀ - Real.exp (-p.2) < dist p.1 b₀
    linarith [Real.exp_pos (-p.2)]
  left_inv' x hx := by
    have : 0 < dist x.1 b₀ - x.2 := sub_pos.2 hx
    refine Prod.ext rfl ?_
    simp [Real.exp_log this]
  right_inv' p _ := by simp
  open_source := isOpen_lt (by fun_prop) (by fun_prop)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine continuousOn_fst.prodMk (ContinuousOn.neg (ContinuousOn.log (by fun_prop) ?_))
    intro x hx
    exact (sub_pos.2 hx).ne'
  continuousOn_invFun := by fun_prop

/-- The box `{t < d(b, b₀)}`, over the whole of `X`. -/
def boxLow : LineBox (proj b₀) (ord b₀) :=
  ofChart (lowChart b₀) univ univ_prod_univ.symm
    (fun x (hx : x.2 < dist x.1 b₀) h => by rwa [h, dist_self] at hx) (fun _ _ => rfl) <| by
      rintro ⟨b, s⟩ (hs : s < dist b b₀) ⟨b', t⟩ (ht : t < dist b' b₀) h
      obtain rfl : b = b' := h
      show s < t ↔ -Real.log (dist b b₀ - s) < -Real.log (dist b b₀ - t)
      rw [neg_lt_neg_iff, Real.log_lt_log_iff (sub_pos.2 ht) (sub_pos.2 hs),
        sub_lt_sub_iff_left]

theorem mem_boxAway {x : slit b₀} : x ∈ (boxAway b₀).chart.source ↔ x.1.1 ≠ b₀ := by
  simp [boxAway, ofChart]; rfl

theorem mem_boxLow {x : slit b₀} : x ∈ (boxLow b₀).chart.source ↔ x.1.2 < dist x.1.1 b₀ := by
  simp [boxLow, ofChart, lowChart]; rfl

/-- **Instance with two boxes**: over any metric space `X` and `b₀ ∈ X`, the slit product satisfies all
the hypotheses of `exists_homeomorph` with the boxes `boxAway` and `boxLow`; if `X` has another
point than `b₀`, none of the two contains the slit product. -/
theorem hypotheses :
    IsFibreOrder (proj b₀) (ord b₀) ∧ IsOpenOrder (proj b₀) (ord b₀) ∧ Continuous (proj b₀) ∧
    Function.Surjective (proj b₀) ∧ (∀ b, IsPreconnected (proj b₀ ⁻¹' {b})) ∧
    (∀ x, ∃ i : Bool, x ∈ (bif i then boxAway b₀ else boxLow b₀).chart.source) ∧
    ((∃ b, b ≠ b₀) → (∃ x, x ∉ (boxAway b₀).chart.source) ∧
      ∃ x, x ∉ (boxLow b₀).chart.source) := by
  refine ⟨⟨fun h => h.1, fun _ h => lt_irrefl _ h.2, fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩,
    fun {x y} h hne => ?_⟩, ?_, continuous_fst.comp continuous_subtype_val,
    fun b => ⟨⟨(b, -1), fun _ => by norm_num⟩, rfl⟩, fun b => ?_, fun x => ?_, ?_⟩
  · rcases lt_trichotomy x.1.2 y.1.2 with h' | h' | h'
    · exact .inl ⟨h, h'⟩
    · exact absurd (Subtype.ext (Prod.ext h h')) hne
    · exact .inr ⟨Eq.symm h, h'⟩
  · have : {p : {p : slit b₀ × slit b₀ // proj b₀ p.1 = proj b₀ p.2} | ord b₀ p.1.1 p.1.2} =
        {p | p.1.1.1.2 < p.1.2.1.2} := by
      ext p; exact and_iff_right p.2
    unfold IsOpenOrder
    rw [this]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have : ((↑) '' (proj b₀ ⁻¹' {b}) : Set (X × ℝ)) = {b} ×ˢ {t : ℝ | b = b₀ → t < 0} := by
      ext ⟨c, t⟩
      constructor
      · rintro ⟨x, hx, h⟩
        obtain rfl : c = b := by rw [← hx, proj, h]
        exact ⟨rfl, by have := x.2; rw [h] at this; exact this⟩
      · rintro ⟨(rfl : c = b), h⟩
        exact ⟨⟨(c, t), h⟩, rfl, rfl⟩
    rw [this]
    refine isPreconnected_singleton.prod ?_
    by_cases h : b = b₀
    · have : {t : ℝ | b = b₀ → t < 0} = Iio 0 := by ext t; simp [h]
      rw [this]; exact isPreconnected_Iio
    · simpa [h] using isPreconnected_univ
  · by_cases h : x.1.1 = b₀
    · refine ⟨false, (mem_boxLow b₀).2 ?_⟩
      rw [h, dist_self]; exact x.2 h
    · exact ⟨true, (mem_boxAway b₀).2 h⟩
  · rintro ⟨b, hb⟩
    exact ⟨⟨⟨_, mem b₀⟩, fun h => (mem_boxAway b₀).1 h rfl⟩,
      ⟨⟨(b, dist b b₀), fun h => absurd h hb⟩, fun h => lt_irrefl _ ((mem_boxLow b₀).1 h)⟩⟩

/-- **The slit product is a product**, above the identity of `X`. -/
theorem homeomorph : ∃ Ψ : slit b₀ ≃ₜ X × ℝ, (∀ x, (Ψ x).1 = x.1.1) ∧
    ∀ x y, ord b₀ x y ↔ x.1.1 = y.1.1 ∧ (Ψ x).2 < (Ψ y).2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hypotheses b₀
  exact exists_homeomorph h1 h2 h3 h4 h5 _ h6

/-- **Instance of `isOpen_and_nonempty_annulus`**, `X` the circle: the annulus `Circle × ℝ` minus the closed
half-line `{z₀} × [0, ∞[` is an open annulus, with two boxes. -/
theorem annulus_instance (z₀ : Circle) :
    IsOpen (slit z₀) ∧ Nonempty (slit z₀ ≃ₜ Circle × ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hypotheses z₀
  exact isOpen_and_nonempty_annulus (isOpen z₀) (Homeomorph.refl _) h1 h2 h3 h4 h5 _ h6

/-- **Instance of `isOpen_and_nonempty_annulus_of_t2`**: the same set, without the openness of the
order. -/
theorem annulus_instance_of_t2 (z₀ : Circle) :
    IsOpen (slit z₀) ∧ Nonempty (slit z₀ ≃ₜ Circle × ℝ) := by
  obtain ⟨h1, -, h3, h4, h5, h6, -⟩ := hypotheses z₀
  exact isOpen_and_nonempty_annulus_of_t2 (isOpen z₀) (Homeomorph.refl _) h1 h3 h4 h5
    fun x => (h6 x).elim fun _ h => ⟨_, h⟩

end Slit

end LineFoliation

end GX
