import Causal.CauchySurfacesHomeo
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# A section of a flow is locally flat where a chart has a coordinate increasing along the orbits

Programme target T-loc-singular-cauchy-surfaces (`programme/roadmap.toml`), its model-free part (ETT
layer: no model is imported). **No label is marked.** Cited, `ETT.tex:1310–1312`:

> Two elements are missing: on the one hand the fact that the topology of a globally hyperbolic
> spacetime $M$ splits, $M\simeq \Sigma\times \RR$; on the other hand that every Cauchy surface is a
> $\CC^0$-surface.

Let `φ` be a continuous flow on `M` and `S` a section of it (`IsFlowSection`: each orbit meets `S` at
exactly one time) with a continuous hitting time. Let `e` be a chart of `M` in `ℝ × F`, `F` any
topological space, whose first coordinate `u` increases strictly along the orbits. Near a point `p`
of its domain each orbit crosses the level `u = u(p)` once, at a time which depends continuously on
the point. So following the orbits from `S` to that level, which is an open set of `F` in the chart, is
a homeomorphism near `p`: `S` is locally homeomorphic to `F`. With `M ≃ₜ S × ℝ` this gives charts of
`M` in which `S` is `{0} × F` and the orbits are vertical lines. No field and no derivative enters.

## What is proved (no `sorry` in this file)

* `IncreasesAlong φ e`: the first coordinate of the chart `e` increases strictly along each piece of
  orbit in its domain. `Causality.IsTimeChart C e`: it increases strictly along `≤` in the domain of
  `e` (the localisation hypothesis); `Causality.IsTimeChart.increasesAlong`: this gives the former for a
  flow by causal curves in a causal spacetime.
* `exists_crossing`: the time at which the orbits cross the level of `p`, continuous near `p`.
* **`IsFlowSection.exists_chart_section`**: a homeomorphism from an open set of `S` containing `p ∈ S`
  onto an open set of `F`.
* **`IsFlowSection.exists_adapted_chart`**: at every `p ∈ M`, a homeomorphism `E` from an open set of
  `M` containing `p` onto an open set of `ℝ × F`, its domain a union of whole orbits, with
  `E (φ t x) = E x + (t, 0)` and `S = {E₁ = 0}` in its domain.
* `Causality.IsCauchySurface.exists_adapted_chart`: for an acausal Cauchy surface with `J^±(S)` closed.

## Hypothesis checklist

| paper | here |
|---|---|
| `M` a globally hyperbolic Lorentzian manifold | ⚠ abstracted: a causal causality on a topological space |
| (implicit) a complete timelike field | ⚠ named: a flow by inextensible causal curves, none constant |
| a manifold | ⚠ named: a chart in `ℝ × F` whose first coordinate is a time function on its domain |
| `Σ` a Cauchy surface | ✓ carried; ⚠ named: acausal, `J^±(Σ)` closed |

## SCOPE (disclosed)

* The charts are homeomorphisms; no smoothness, and no Lipschitz bound.
* `IsFlowSection.splitting` is the map of `IsCausalFlow.splitting` (`Causal.CausalFlow`), for a section of
  any flow, with no causality.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u v

variable {M : Type u} [TopologicalSpace M] {F : Type v} [TopologicalSpace F] {φ : Flow ℝ M}
  {S : Set M} {p : M}

/-- The first coordinate of the chart `e` increases strictly along each piece of orbit of `φ` which
stays in the domain of `e`. -/
def IncreasesAlong (φ : Flow ℝ M) (e : OpenPartialHomeomorph M (ℝ × F)) : Prop :=
  ∀ (x : M) (s t : ℝ), s < t → (∀ r ∈ Icc s t, φ r x ∈ e.source) → (e (φ s x)).1 < (e (φ t x)).1

/-- **The crossing time.** Near `p` each orbit crosses the level `u = u(p)` of the first coordinate at
exactly one time of `]-ε, ε[`, and this time `τ` is continuous. -/
theorem exists_crossing {e : OpenPartialHomeomorph M (ℝ × F)} (he : IncreasesAlong φ e)
    (hp : p ∈ e.source) : ∃ (N : Set M) (ε : ℝ) (τ : M → ℝ), IsOpen N ∧ p ∈ N ∧ 0 < ε ∧
      ContinuousOn τ N ∧ ∀ x ∈ N, τ x ∈ Ioo (-ε) ε ∧ φ (τ x) x ∈ e.source ∧
        (e (φ (τ x) x)).1 = (e p).1 ∧
        ∀ t ∈ Ioo (-ε) ε, (e (φ t x)).1 = (e p).1 → t = τ x := by
  set a := (e p).1 with ha
  have hflow : Continuous fun z : ℝ × M => φ z.1 z.2 := φ.continuous continuous_fst continuous_snd
  -- a box `[-ε, ε] × N₀` which the flow maps into the domain
  have h0 : (fun z : ℝ × M => φ z.1 z.2) ⁻¹' e.source ∈ 𝓝 ((0 : ℝ), p) :=
    hflow.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (by simpa [Flow.map_zero_apply] using hp))
  rw [nhds_prod_eq] at h0
  obtain ⟨T, hT, N₁, hN₁, hTN⟩ := mem_prod_iff.1 h0
  obtain ⟨ε', hε', hball⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨N₀, hN₀, hN₀o, hpN₀⟩ := mem_nhds_iff.1 hN₁
  set ε := ε' / 2 with hε
  have hε0 : 0 < ε := half_pos hε'
  have hsrc : ∀ t ∈ Icc (-ε) ε, ∀ x ∈ N₀, φ t x ∈ e.source := fun t ht x hx =>
    hTN (show (t, x) ∈ T ×ˢ N₁ from ⟨hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [ht.1, ht.2]), hN₀ hx⟩)
  set f : ℝ → M → ℝ := fun t x => (e (φ t x)).1 with hf
  have hmono : ∀ x ∈ N₀, ∀ s ∈ Icc (-ε) ε, ∀ t ∈ Icc (-ε) ε, s < t → f s x < f t x :=
    fun x hx s hs t ht hst =>
      he x s t hst fun r hr => hsrc r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩ x hx
  have hfx : ∀ t ∈ Icc (-ε) ε, ContinuousOn (f t) N₀ := fun t ht =>
    continuous_fst.comp_continuousOn (e.continuousOn.comp
      (φ.continuous continuous_const continuous_id).continuousOn fun x hx => hsrc t ht x hx)
  have hft : ∀ x ∈ N₀, ContinuousOn (fun t => f t x) (Icc (-ε) ε) := fun x hx =>
    continuous_fst.comp_continuousOn (e.continuousOn.comp
      (φ.continuous continuous_id continuous_const).continuousOn fun t ht => hsrc t ht x hx)
  have hm : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith⟩
  have hM : ε ∈ Icc (-ε) ε := ⟨by linarith, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε0.le⟩
  have hf0 : f 0 p = a := by simp [hf, Flow.map_zero_apply, ha]
  -- the neighbourhood on which the level is between the two ends
  have hlow : IsOpen (N₀ ∩ f (-ε) ⁻¹' Iio a) := (hfx _ hm).isOpen_inter_preimage hN₀o isOpen_Iio
  have hupp : IsOpen (N₀ ∩ f ε ⁻¹' Ioi a) := (hfx _ hM).isOpen_inter_preimage hN₀o isOpen_Ioi
  have hex : ∀ x ∈ (N₀ ∩ f (-ε) ⁻¹' Iio a) ∩ (N₀ ∩ f ε ⁻¹' Ioi a),
      ∃ t ∈ Ioo (-ε) ε, f t x = a := fun x hx =>
    intermediate_value_Ioo (by linarith) (hft x hx.1.1) ⟨hx.1.2, hx.2.2⟩
  choose! τ hτ hτa using hex
  have huniq : ∀ x ∈ (N₀ ∩ f (-ε) ⁻¹' Iio a) ∩ (N₀ ∩ f ε ⁻¹' Ioi a), ∀ t ∈ Ioo (-ε) ε,
      f t x = a → t = τ x := by
    intro x hx t ht hta
    have hτx := hτ x hx
    rcases lt_trichotomy t (τ x) with h | h | h
    · have := hmono x hx.1.1 t (Ioo_subset_Icc_self ht) _ (Ioo_subset_Icc_self hτx) h
      rw [hta, hτa x hx] at this
      exact absurd this (lt_irrefl a)
    · exact h
    · have := hmono x hx.1.1 _ (Ioo_subset_Icc_self hτx) t (Ioo_subset_Icc_self ht) h
      rw [hta, hτa x hx] at this
      exact absurd this (lt_irrefl a)
  refine ⟨(N₀ ∩ f (-ε) ⁻¹' Iio a) ∩ (N₀ ∩ f ε ⁻¹' Ioi a), ε, τ, hlow.inter hupp, ⟨⟨hpN₀, ?_⟩,
    ⟨hpN₀, ?_⟩⟩, hε0, ?_, fun x hx => ⟨hτ x hx, hsrc _ (Ioo_subset_Icc_self (hτ x hx)) x hx.1.1,
      hτa x hx, huniq x hx⟩⟩
  · show f (-ε) p < a
    rw [← hf0]; exact hmono p hpN₀ _ hm _ hz (by linarith)
  · show a < f ε p
    rw [← hf0]; exact hmono p hpN₀ _ hz _ hM hε0
  · -- continuity: `b < τ x` iff the level is not reached at the time `b`
    intro x hx
    have hopen := (hlow.inter hupp).mem_nhds hx
    refine ContinuousAt.continuousWithinAt (tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩)
    · rcases le_or_gt b (-ε) with hbε | hbε
      · filter_upwards [hopen] with y hy
        exact hbε.trans_lt (hτ y hy).1
      · have hbI : b ∈ Icc (-ε) ε := ⟨hbε.le, (hb.trans (hτ x hx).2).le⟩
        have h1 : f b x < a := by
          rw [← hτa x hx]
          exact hmono x hx.1.1 b hbI _ (Ioo_subset_Icc_self (hτ x hx)) hb
        filter_upwards [hopen, ((hfx b hbI).continuousAt (hN₀o.mem_nhds hx.1.1)).eventually_lt
          continuousAt_const h1] with y hy hyb
        by_contra hle
        push Not at hle
        rcases hle.lt_or_eq with h | h
        · have := hmono y hy.1.1 _ (Ioo_subset_Icc_self (hτ y hy)) b hbI h
          rw [hτa y hy] at this
          exact lt_asymm this hyb
        · rw [← h, hτa y hy] at hyb
          exact lt_irrefl a hyb
    · rcases le_or_gt ε b with hbε | hbε
      · filter_upwards [hopen] with y hy
        exact (hτ y hy).2.trans_le hbε
      · have hbI : b ∈ Icc (-ε) ε := ⟨((hτ x hx).1.trans hb).le, hbε.le⟩
        have h1 : a < f b x := by
          rw [← hτa x hx]
          exact hmono x hx.1.1 _ (Ioo_subset_Icc_self (hτ x hx)) b hbI hb
        filter_upwards [hopen, continuousAt_const.eventually_lt
          ((hfx b hbI).continuousAt (hN₀o.mem_nhds hx.1.1)) h1] with y hy hyb
        by_contra hle
        push Not at hle
        rcases hle.lt_or_eq with h | h
        · have := hmono y hy.1.1 b hbI _ (Ioo_subset_Icc_self (hτ y hy)) h
          rw [hτa y hy] at this
          exact lt_asymm this hyb
        · rw [h, hτa y hy] at hyb
          exact lt_irrefl a hyb

namespace IsFlowSection

/-- **A section with a continuous hitting time is locally homeomorphic to `F`**, at each of its points
where a chart in `ℝ × F` has its first coordinate increasing along the orbits. -/
theorem exists_chart_section (h : IsFlowSection φ S) (hc : Continuous h.hitTime)
    {e : OpenPartialHomeomorph M (ℝ × F)} (he : IncreasesAlong φ e) (x₀ : S)
    (hx₀ : (x₀ : M) ∈ e.source) : ∃ κ : OpenPartialHomeomorph S F, x₀ ∈ κ.source := by
  obtain ⟨N, ε, τ, hN, hxN, hε, hτc, hτ⟩ := exists_crossing he hx₀
  set a := (e x₀).1 with ha
  -- the point of the level over `y`, and the point of `S` on its orbit
  let σ : F → M := fun y => e.symm (a, y)
  let ρ : F → M := fun y => φ (h.hitTime (σ y)) (σ y)
  let V : Set F := {y | (a, y) ∈ e.target}
  have hV : IsOpen V := e.open_target.preimage (Continuous.prodMk_right a)
  have hσ : ContinuousOn σ V :=
    e.continuousOn_symm.comp (Continuous.prodMk_right a).continuousOn fun y hy => hy
  have hhσ : ContinuousOn (fun y => h.hitTime (σ y)) V := hc.comp_continuousOn hσ
  have hflow : Continuous fun z : ℝ × M => φ z.1 z.2 := φ.continuous continuous_fst continuous_snd
  have hρ : ContinuousOn ρ V := hflow.comp_continuousOn (hhσ.prodMk hσ)
  -- from `S` to the level
  have hπ : ContinuousOn (fun x => φ (τ x) x) N :=
    hflow.comp_continuousOn (hτc.prodMk continuousOn_id)
  have hσπ : ∀ x ∈ N, σ (e (φ (τ x) x)).2 = φ (τ x) x := fun x hx => by
    obtain ⟨-, h1, h2, -⟩ := hτ x hx
    show e.symm (a, (e (φ (τ x) x)).2) = _
    rw [← h2, Prod.mk.eta, e.left_inv h1]
  have hhit : ∀ x : S, (x : M) ∈ N → h.hitTime (φ (τ x) x) = -τ x := fun x _ => by
    rw [h.hitTime_apply, h.hitTime_eq_zero_iff.2 x.2, zero_sub]
  have hσs : ∀ y ∈ V, σ y ∈ e.source ∧ e (σ y) = (a, y) := fun y hy =>
    ⟨e.map_target hy, e.right_inv hy⟩
  have hback : ∀ y, φ (-h.hitTime (σ y)) (ρ y) = σ y := fun y => flow_neg_apply_apply _ _ _
  refine ⟨{
    toFun := fun x => (e (φ (τ x) x)).2
    invFun := fun y => ⟨ρ y, h.apply_hitTime_mem _⟩
    source := {x : S | (x : M) ∈ N}
    target := V ∩ (V ∩ (fun y => h.hitTime (σ y)) ⁻¹' Ioo (-ε) ε) ∩ (V ∩ ρ ⁻¹' N)
    map_source' := ?_
    map_target' := fun y hy => hy.2.2
    left_inv' := ?_
    right_inv' := ?_
    open_source := hN.preimage continuous_subtype_val
    open_target := (hV.inter (hhσ.isOpen_inter_preimage hV isOpen_Ioo)).inter
      (hρ.isOpen_inter_preimage hV hN)
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }, hxN⟩
  · intro x hx
    obtain ⟨h0, h1, h2, -⟩ := hτ x hx
    have hyV : (e (φ (τ x) x)).2 ∈ V := by
      show (a, (e (φ (τ x) x)).2) ∈ e.target
      rw [← h2, Prod.mk.eta]; exact e.map_source h1
    refine ⟨⟨hyV, hyV, ?_⟩, hyV, ?_⟩
    · show h.hitTime (σ (e (φ (τ x) x)).2) ∈ Ioo (-ε) ε
      rw [hσπ x hx, hhit x hx]
      exact ⟨by linarith [h0.2], by linarith [h0.1]⟩
    · show φ (h.hitTime (σ (e (φ (τ x) x)).2)) (σ (e (φ (τ x) x)).2) ∈ N
      rw [hσπ x hx, hhit x hx, flow_neg_apply_apply]
      exact hx
  · intro x hx
    refine Subtype.ext ?_
    show φ (h.hitTime (σ (e (φ (τ x) x)).2)) (σ (e (φ (τ x) x)).2) = x
    rw [hσπ x hx, hhit x hx, flow_neg_apply_apply]
  · intro y hy
    have h1 := hy.1.2.2
    have h2 : -h.hitTime (σ y) = τ (ρ y) := (hτ (ρ y) hy.2.2).2.2.2 _
      ⟨by linarith [h1.2], by linarith [h1.1]⟩ (by rw [hback, (hσs y hy.1.1).2])
    show (e (φ (τ (ρ y)) (ρ y))).2 = y
    rw [← h2, hback, (hσs y hy.1.1).2]
  · exact continuous_snd.comp_continuousOn (e.continuousOn.comp
      (hπ.comp continuous_subtype_val.continuousOn fun x hx => hx) fun x hx => (hτ x hx).2.1)
  · exact continuousOn_iff_continuous_restrict.2 ((continuousOn_iff_continuous_restrict.1
      (hρ.mono fun y hy => hy.1.1)).subtype_mk _)

/-- **The splitting along a section** with a continuous hitting time: `(x, t) ↦ φ t x`. -/
noncomputable def splitting (h : IsFlowSection φ S) (hc : Continuous h.hitTime) : S × ℝ ≃ₜ M where
  toFun q := φ q.2 q.1
  invFun p := (⟨φ (h.hitTime p) p, h.apply_hitTime_mem p⟩, -h.hitTime p)
  left_inv q := by
    refine Prod.ext (Subtype.ext ?_) ?_ <;>
      simp [h.hitTime_apply, h.hitTime_eq_zero_iff.2 q.1.2, flow_neg_apply_apply]
  right_inv p := flow_neg_apply_apply _ _ _
  continuous_toFun := φ.continuous continuous_snd (continuous_subtype_val.comp continuous_fst)
  continuous_invFun :=
    (Continuous.subtype_mk (φ.continuous hc continuous_id) _).prodMk hc.neg

/-- **Charts of `M` adapted to a section and to the flow**, from the charts of the section: near every
point of `M`, a homeomorphism `E` onto an open set of `ℝ × F` whose domain is a union of orbits, which
are vertical lines, and where `S` is `{E₁ = 0}`. -/
theorem exists_adapted_chart_of_section (h : IsFlowSection φ S) (hc : Continuous h.hitTime) (p : M)
    {κ : OpenPartialHomeomorph S F} (hκ : ⟨φ (h.hitTime p) p, h.apply_hitTime_mem p⟩ ∈ κ.source) :
    ∃ E : OpenPartialHomeomorph M (ℝ × F), p ∈ E.source ∧
      (∀ x : S, (x : M) ∈ E.source ↔ x ∈ κ.source) ∧
      (∀ x : S, E x = (0, κ x)) ∧
      (∀ x ∈ E.source, x ∈ S ↔ (E x).1 = 0) ∧
      ∀ x ∈ E.source, ∀ t, φ t x ∈ E.source ∧ E (φ t x) = ((E x).1 + t, (E x).2) := by
  have hS : ∀ x : S, (⟨φ (h.hitTime x) x, h.apply_hitTime_mem x⟩ : S) = x := fun x =>
    Subtype.ext (by simp only [h.hitTime_eq_zero_iff.2 x.2, Flow.map_zero_apply])
  have hflow : ∀ x t, (⟨φ (h.hitTime (φ t x)) (φ t x), h.apply_hitTime_mem _⟩ : S) =
      ⟨φ (h.hitTime x) x, h.apply_hitTime_mem x⟩ := fun x t =>
    Subtype.ext (by simp only [h.hitTime_apply]; rw [← Flow.map_add, sub_add_cancel])
  let E : OpenPartialHomeomorph M (ℝ × F) :=
    ((h.splitting hc).symm.toOpenPartialHomeomorph.trans
      (κ.prod (OpenPartialHomeomorph.refl ℝ))).trans (Homeomorph.prodComm F ℝ).toOpenPartialHomeomorph
  have hE : ∀ x, E x = (-h.hitTime x, κ ⟨φ (h.hitTime x) x, h.apply_hitTime_mem x⟩) := fun _ => rfl
  have hEs : ∀ x, x ∈ E.source ↔ (⟨φ (h.hitTime x) x, h.apply_hitTime_mem x⟩ : S) ∈ κ.source := by
    intro x
    simp only [E, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
      Homeomorph.toOpenPartialHomeomorph_source, OpenPartialHomeomorph.refl_source, mem_inter_iff,
      mem_preimage, mem_univ, true_and, and_true, mem_prod]
    rfl
  refine ⟨E, (hEs p).2 hκ, fun x => by rw [hEs, hS], fun x => ?_, fun x _ => ?_, fun x hx t => ?_⟩
  · rw [hE, hS, h.hitTime_eq_zero_iff.2 x.2, neg_zero]
  · rw [hE]
    simp only [neg_eq_zero]
    exact h.hitTime_eq_zero_iff.symm
  · rw [hEs, hE, hE, hflow, h.hitTime_apply]
    exact ⟨(hEs x).1 hx, Prod.ext (by simp only; ring) rfl⟩

/-- **A section with a continuous hitting time is locally flat**, on a space covered by charts in
`ℝ × F` whose first coordinate increases along the orbits: near every point of `M`, a homeomorphism `E`
onto an open set of `ℝ × F`, its domain a union of orbits, with `E (φ t x) = E x + (t, 0)` and
`S = {E₁ = 0}`. -/
theorem exists_adapted_chart (h : IsFlowSection φ S) (hc : Continuous h.hitTime)
    (hcov : ∀ x ∈ S, ∃ e : OpenPartialHomeomorph M (ℝ × F), x ∈ e.source ∧ IncreasesAlong φ e)
    (p : M) : ∃ E : OpenPartialHomeomorph M (ℝ × F), p ∈ E.source ∧
      (∀ x ∈ E.source, x ∈ S ↔ (E x).1 = 0) ∧
      ∀ x ∈ E.source, ∀ t, φ t x ∈ E.source ∧ E (φ t x) = ((E x).1 + t, (E x).2) := by
  obtain ⟨e, hpe, he⟩ := hcov _ (h.apply_hitTime_mem p)
  obtain ⟨κ, hκ⟩ := h.exists_chart_section hc he ⟨_, h.apply_hitTime_mem p⟩ hpe
  obtain ⟨E, h1, -, -, h4, h5⟩ := h.exists_adapted_chart_of_section hc p hκ
  exact ⟨E, h1, h4, h5⟩

end IsFlowSection

/-! ### Time charts of a causality -/

namespace Causality

variable {C : Causality M}

/-- **A time chart**: a chart in `ℝ × F` whose first coordinate increases strictly along the causal
relation of its domain. -/
def IsTimeChart (C : Causality M) (e : OpenPartialHomeomorph M (ℝ × F)) : Prop :=
  ∀ x y, C.le ⟨e.source, e.open_source⟩ x y → x ≠ y → (e x).1 < (e y).1

/-- In a causal spacetime the time of a time chart increases along the orbits of a flow by
inextensible causal curves, none constant. -/
theorem IsTimeChart.increasesAlong {e : OpenPartialHomeomorph M (ℝ × F)} (he : C.IsTimeChart e)
    (hcaus : C.IsCausal) (hin : ∀ x, C.Inextensible ⊤ univ fun t => φ t x)
    (hns : ∀ x, ∃ t, φ t x ≠ x) : IncreasesAlong φ e := by
  intro x s t hst hsrc
  have h1 := (hin x).1.curve s trivial t trivial
  have h2 : C.CausalCurveOn ⟨e.source, e.open_source⟩ (fun t => φ t x) s t :=
    ⟨fun r hr => hsrc r hr, fun r hr N _ hrN => h1.rel r hr N le_top hrN⟩
  exact he _ _ (h2.le_of_le le_rfl hst.le le_rfl) fun heq =>
    hst.ne (injective_of_flow hcaus hin hns x heq)

/-- **An acausal Cauchy surface `S` with `J^±(S)` closed is locally flat**, in a causal spacetime with a
flow by inextensible causal curves, none constant, and a time chart in `ℝ × F` at each point of
`S`. -/
theorem IsCauchySurface.exists_adapted_chart (hS : C.IsCauchySurface S) (hcaus : C.IsCausal)
    (hin : ∀ x, C.Inextensible ⊤ univ fun t => φ t x) (hns : ∀ x, ∃ t, φ t x ≠ x)
    (hac : C.IsAcausal S) (hJp : IsClosed (C.Jplus ⊤ S)) (hJm : IsClosed (C.Jminus ⊤ S))
    (hcov : ∀ x ∈ S, ∃ e : OpenPartialHomeomorph M (ℝ × F), x ∈ e.source ∧ C.IsTimeChart e) (p : M) :
    ∃ E : OpenPartialHomeomorph M (ℝ × F), p ∈ E.source ∧
      (∀ x ∈ E.source, x ∈ S ↔ (E x).1 = 0) ∧
      ∀ x ∈ E.source, ∀ t, φ t x ∈ E.source ∧ E (φ t x) = ((E x).1 + t, (E x).2) :=
  have h := hS.isFlowSection hcaus hin hns
  h.exists_adapted_chart ((IsCauchySurface.continuous_hitTime_iff hcaus hin h hac).2 ⟨hJp, hJm⟩)
    (fun x hx => (hcov x hx).imp fun _ he => ⟨he.1, he.2.increasesAlong hcaus hin hns⟩) p

end Causality

end Causal
