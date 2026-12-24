import Causal.CauchyCausal
import Causal.OrbitChart

/-!
# Time charts without causality: the flow increases, and points can be avoided

Programme target T-loc-singular-cauchy-causal (`programme/roadmap.toml`), its model-free part (ETT
layer: no model is imported). **No label is marked.**

`e` is a time chart (`Causality.IsTimeChart`): a chart in `ℝ × F` whose first coordinate increases
strictly along the causal relation of its domain. Nothing is asked of the causality of `M`.

* **`Causality.IsTimeChart.increasesAlong_of_isCausalFlow`**: along a causal flow the time of `e`
  increases. `Causality.IsTimeChart.increasesAlong` asks `M` causal; this does not: an orbit which came
  back to its point inside the domain would be constant.
* **`Causality.IsTimeChart.hasChronalDetourAt`**: at each point `s` of the domain there is a chronal
  detour (`Causality.HasChronalDetourAt`), if no point of `F` is isolated: from `a ≪ s ≪ b` go to a
  point `m ≠ s` at the time of `s`, then to `b`. Neither curve can pass through `s`. This is the argument of
  kb/0390, with no straight segment.

## SCOPE (disclosed)

* The time chart is a hypothesis; the models give it. A point is by-passed inside one chart: nothing is said
  of the loops of `M`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u v

variable {M : Type u} [TopologicalSpace M] {F : Type v} [TopologicalSpace F] {φ : Flow ℝ M}

namespace Causality

variable {C : Causality M} {e : OpenPartialHomeomorph M (ℝ × F)}

/-- The time of a time chart is non-decreasing along the causal relation of its domain. -/
theorem IsTimeChart.fst_le (he : C.IsTimeChart e) {x y : M}
    (h : C.le ⟨e.source, e.open_source⟩ x y) : (e x).1 ≤ (e y).1 := by
  by_cases hxy : x = y
  · rw [hxy]
  · exact (he x y h hxy).le

/-- **The time of a time chart increases along a causal flow**, in any spacetime. -/
theorem IsTimeChart.increasesAlong_of_isCausalFlow (he : C.IsTimeChart e) (hφ : C.IsCausalFlow φ) :
    IncreasesAlong φ e := by
  intro x s t hst hsrc
  have hc : C.CausalCurveOn ⟨e.source, e.open_source⟩ (fun r => φ r x) s t :=
    ⟨fun r hr => hsrc r hr, fun r hr N _ hrN =>
      ((hφ.inextensible x).1.curve s trivial t trivial).rel r hr N le_top hrN⟩
  refine he _ _ (hc.le_of_le le_rfl hst.le le_rfl) fun heq => ?_
  -- the orbit is constant on `[s, t]`, hence everywhere
  have hconst : ∀ r ∈ Icc s t, φ r x = φ s x := by
    intro r hr
    by_contra hne
    have h1 := he _ _ (hc.le_of_le le_rfl hr.1 hr.2) (Ne.symm hne)
    have h2 := he.fst_le (hc.le_of_le hr.1 hr.2 le_rfl)
    rw [← heq] at h2
    exact absurd (h1.trans_le h2) (lt_irrefl _)
  obtain ⟨r, hr⟩ := hφ.nonstationary (φ s x)
  have hper : Function.Periodic (fun r => φ r (φ s x)) (t - s) := fun r => by
    show φ (r + (t - s)) (φ s x) = φ r (φ s x)
    rw [Flow.map_add, ← Flow.map_add φ (t - s) s x, sub_add_cancel, ← heq]
  obtain ⟨r', hr', hrr⟩ := hper.exists_mem_Ico₀ (sub_pos.2 hst) r
  refine hr (hrr.trans ?_)
  show φ r' (φ s x) = φ s x
  rw [← Flow.map_add]
  exact hconst _ ⟨by linarith [hr'.1], by linarith [hr'.2]⟩

/-- **A chronal detour at every point of a time chart** in `ℝ × F`, `F` without isolated points (T1). -/
theorem IsTimeChart.hasChronalDetourAt [T1Space M] [∀ y : F, (𝓝[≠] y).NeBot] (he : C.IsTimeChart e)
    (hC : C.CausallyArcConnected) {s : M} (hs : s ∈ e.source) : C.HasChronalDetourAt ⊤ s := by
  have hT : IsOpen ({s}ᶜ : Set M) := isOpen_compl_singleton
  set N : Opens M := ⟨e.source, e.open_source⟩ with hN
  refine ⟨N, hs, le_top, fun a b ha hb has hsb => ?_⟩
  -- a point `m ≠ s` at the time of `s`, between `a` and `b`
  let μ : F → M := fun y => e.symm ((e s).1, y)
  have hpt : ((e s).1, (e s).2) ∈ e.target := e.map_source hs
  have hμ0 : μ (e s).2 = s := e.left_inv hs
  have hμc : ContinuousAt μ (e s).2 :=
    ContinuousAt.comp (f := fun y => ((e s).1, y)) (e.continuousAt_symm hpt)
      (Continuous.prodMk_right (e s).1).continuousAt
  have hO : {z | C.lt N a z} ∩ {z | C.lt N z b} ∈ 𝓝 (μ (e s).2) := by
    rw [hμ0]
    exact ((C.isOpen_lt_right N a).inter (C.isOpen_lt_left N b)).mem_nhds ⟨has, hsb⟩
  have htar : ∀ᶠ y in 𝓝 (e s).2, ((e s).1, y) ∈ e.target :=
    (Continuous.prodMk_right (e s).1).continuousAt.eventually_mem (e.open_target.mem_nhds hpt)
  obtain ⟨y, ⟨⟨ham, hmb⟩, hyt⟩, hy⟩ :=
    ((((hμc.eventually_mem hO).and htar).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {(e s).2}ᶜ))).exists
  have hem : e (μ y) = ((e s).1, y) := e.right_inv hyt
  have hms : μ y ≠ s := fun h => hy (by
    have := congrArg Prod.snd hem
    rw [h] at this; exact this.symm)
  set V : Opens M := N ⊓ ⟨{s}ᶜ, hT⟩ with hV
  -- a curve of `N` which passes through `s` at most at the time of `s` avoids `s`
  have key : ∀ p q : M, C.le N p q → (∀ z, C.le N p z → C.le N z q → z ≠ s) → C.le V p q := by
    intro p q hpq havoid
    obtain ⟨c, hc, h0, h1⟩ := ((hC N le_top p q).1).1 hpq
    refine ((hC V le_top p q).1).2 ⟨c, ⟨fun t ht => ⟨hc.mem t ht, ?_⟩, fun t ht N' hN' htN' =>
      hc.rel t ht N' (hN'.trans inf_le_left) htN'⟩, h0, h1⟩
    exact havoid _ (h0 ▸ hc.le_of_le le_rfl ht.1 ht.2) (h1 ▸ hc.le_of_le ht.1 ht.2 le_rfl)
  refine ⟨V, le_top, fun h => h.2 rfl, C.le_trans (key a _ (C.le_of_lt ham) ?_)
    (key _ b (C.le_of_lt hmb) ?_)⟩
  · rintro z - hzm rfl
    have := he _ _ hzm hms.symm
    rw [hem] at this
    exact lt_irrefl _ this
  · rintro z hmz - rfl
    have := he _ _ hmz hms
    rw [hem] at this
    exact lt_irrefl _ this

end Causality

end Causal
