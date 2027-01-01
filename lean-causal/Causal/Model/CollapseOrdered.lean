import Causal.GluingCurves
import Causal.Model.CollapseTools
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.UnitInterval

/-!
# The positive cone of a function space: `K⁻` is smaller than the opening to the future, with `≤` closed and curves

An example, with no geometric structure. No paper label is certified. `E` is a normed lattice, and the space is its positive cone. `f ≤_U g` if a continuous
curve of `U`, which does not decrease, goes from `f` to `g`. `≪` is empty.

## What is proved

* `PositiveCone.causality`: this is a causality. `PositiveCone.le_top_iff`: on the whole cone, `≤` is the order of `E`.
* **`PositiveCone.causallyOpen`**: it is causally open, on every open set. By hand: to move the end of a curve to `w`, replace `c(t)` by `inf (c(t), w)`.
  `PositiveCone.causallyArcConnected`, `PositiveCone.isCausal`, `PositiveCone.isClosed_le`.
* For `E = C([0, 1])` with the uniform convergence: `PositiveCone.tarentin`, and **`PositiveCone.collapses`**: (A) holds and (D) fails. The function `0` opens on
  each function, since it is before all of them. But `0 ∉ K⁻(g)` for `g(t) = t`: the functions `t/k` tend to `0` and are before `g`; the functions
  `max(t - 1/n, 0)` tend to `g`; and no `t/k` is before one of these.

## Hypothesis checklist

| the question | here |
|---|---|
| (D) fails, tarentin, causally open | ✓ |
| `≤` closed | ✓ |
| causally arc-connected | ✓ |
| no time loop | ✓ |

## SCOPE (disclosed)

* This space is metrizable and it is not locally compact (said here, not formalized). Whether (D) may fail on a locally compact, tarentin, causally open and
  causally arc-connected spacetime with `≤` closed is not known here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace

universe u

namespace PositiveCone

variable {E : Type u} [NormedAddCommGroup E] [Lattice E]

variable (E) in
/-- The positive functions. -/
abbrev Pos : Type u := {f : E // 0 ≤ f}

/-- `x ≤ y`, for two points of `N`. -/
def rel (N : Opens (Pos E)) (x y : Pos E) : Prop := x ≤ y ∧ x ∈ N ∧ y ∈ N

theorem isRelFamily_rel : IsRelFamily (rel (E := E)) :=
  ⟨fun h => h.2.1, fun h => h.2.2, fun h h' => ⟨h.1.trans h'.1, h.2.1, h'.2.2⟩, fun hV _ _ h => ⟨h.1, hV h.2.1, hV h.2.2⟩⟩

/-- A continuous non-decreasing map is a curve. -/
theorem curveOn_of_monotone {U : Opens (Pos E)} {c : ℝ → Pos E} {a b : ℝ} (hc : ContinuousOn c (Icc a b)) (hm : MonotoneOn c (Icc a b))
    (hU : ∀ t ∈ Icc a b, c t ∈ U) : CurveOn rel U c a b := by
  refine ⟨hU, fun t ht N _ htN => ?_⟩
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 (hc t ht (N.isOpen.mem_nhds htN))
  rw [Real.ball_eq_Ioo] at h
  exact ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 =>
    ⟨hm hs hs' h2.le, h ⟨⟨h1, h2.trans h3⟩, hs⟩, h ⟨⟨h1.trans h2, h3⟩, hs'⟩⟩⟩

/-- The precausality: `p ≤_U q` if a continuous non-decreasing curve of `U` goes from `p` to `q`. `≪` is empty. -/
def pre (E : Type u) [NormedAddCommGroup E] [Lattice E] : Precausality (Pos E) where
  le U p q := ∃ c : ℝ → Pos E, CurveOn rel U c 0 1 ∧ c 0 = p ∧ c 1 = q
  lt _ _ _ := False
  le_mem_left := fun ⟨_, hc, h0, _⟩ => h0 ▸ hc.mem 0 ⟨le_rfl, zero_le_one⟩
  le_mem_right := fun ⟨_, hc, _, h1⟩ => h1 ▸ hc.mem 1 ⟨zero_le_one, le_rfl⟩
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl h := CurveOn.exists_const (fun _ h => ⟨le_rfl, h, h⟩) h
  le_trans := fun ⟨c, hc, h0, h1⟩ ⟨c', hc', h0', h1'⟩ => by
    obtain ⟨d, hd, hd0, hd1⟩ := CurveOn.exists_concat isRelFamily_rel hc hc' (h1.trans h0'.symm)
    exact ⟨d, hd, hd0.trans h0, hd1.trans h1'⟩
  lt_trans h _ := h
  le_mono := fun hV _ _ ⟨c, hc, h⟩ => ⟨c, hc.mono_opens isRelFamily_rel hV, h⟩
  lt_mono _ _ _ h := h

/-- These curves are the causal curves. -/
theorem curveOn_le {U : Opens (Pos E)} {c : ℝ → Pos E} {a b : ℝ} (hc : CurveOn rel U c a b) : CurveOn (pre E).le U c a b := by
  refine ⟨hc.mem, fun t ht N hN htN => ?_⟩
  obtain ⟨l, u, hl, hu, h⟩ := hc.rel t ht N hN htN
  refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => ?_⟩
  have hr : CurveOn rel N c s s' := hc.restrict hs.1 hs'.2 hN fun τ hτ => by
    rcases hτ.1.eq_or_lt with e | h4
    · rw [← e]; exact (h s hs s' hs' h1 h2 h3).2.1
    · exact (h s hs τ ⟨hs.1.trans hτ.1, hτ.2.trans hs'.2⟩ h1 h4 (hτ.2.trans_lt h3)).2.2
  exact hr.exists_unit h2

/-- **The positive cone of a normed lattice**, with the curves which do not decrease. -/
def causality (E : Type u) [NormedAddCommGroup E] [Lattice E] : Causality (Pos E) where
  toPrecausality := pre E
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues := (pre E).glues_of_curves (fun _ _ _ ⟨c, hc, h⟩ => ⟨c, curveOn_le hc, h⟩) fun _ _ _ h => h.elim

variable {U V : Opens (Pos E)} {p q : Pos E}

theorem le_of_le (h : (causality E).le U p q) : p ≤ q := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  exact (hc.rel_of_lt isRelFamily_rel le_rfl zero_lt_one le_rfl).1

theorem causallyArcConnected : (causality E).CausallyArcConnected := by
  intro U _ p q
  refine ⟨⟨fun ⟨c, hc, h⟩ => ⟨c, curveOn_le hc, h⟩, ?_⟩, ⟨fun h => h.elim, ?_⟩⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.le_of_le le_rfl zero_le_one le_rfl
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.lt_of_lt le_rfl zero_lt_one le_rfl

theorem isCausal : (causality E).IsCausal := fun _ _ h h' => le_antisymm (le_of_le h) (le_of_le h')

section Solid

variable [IsOrderedAddMonoid E] [HasSolidNorm E]

private theorem continuous_inf : Continuous fun z : Pos E × Pos E => z.1 ⊓ z.2 :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).inf (continuous_subtype_val.comp continuous_snd)) _

private theorem continuous_sup : Continuous fun z : Pos E × Pos E => z.1 ⊔ z.2 :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).sup (continuous_subtype_val.comp continuous_snd)) _

end Solid

variable [IsOrderedAddMonoid E] [NormedSpace ℝ E] [PosSMulMono ℝ E]

/-- The segment from `a` to `b`, for `a ≤ b`. -/
private theorem le_of_segment {a b : Pos E} (hab : a ≤ b) (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : Pos E, (z : E) = a + t • ((b : E) - a) → z ∈ U) :
    (causality E).le U a b := by
  have hd : 0 ≤ (b : E) - a := sub_nonneg.2 hab
  have h0 : ∀ t : ℝ, 0 ≤ (a : E) + max t 0 • ((b : E) - a) := fun t => add_nonneg a.2 (smul_nonneg (le_max_right _ _) hd)
  refine ⟨fun t => ⟨(a : E) + max t 0 • ((b : E) - a), h0 t⟩, curveOn_of_monotone ?_ ?_ fun t ht => hU t ht _ (by simp [ht.1]), ?_, ?_⟩
  · exact (Continuous.subtype_mk (by fun_prop) _).continuousOn
  · intro s hs t ht hst
    change (a : E) + max s 0 • ((b : E) - a) ≤ a + max t 0 • ((b : E) - a)
    gcongr
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)

/-- On the whole cone, `≤` is the order. -/
theorem le_top_iff : (causality E).le ⊤ p q ↔ p ≤ q := ⟨le_of_le, fun h => le_of_segment h fun _ _ _ _ => trivial⟩

/-- Near a point of `U`, `≤_U` is the order. -/
private theorem eventually_le {w : Pos E} (hw : w ∈ U) : ∃ N ∈ 𝓝 w, ∀ a ∈ N, ∀ b ∈ N, a ≤ b → (causality E).le U a b := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 U.isOpen w hw
  refine ⟨Metric.ball w ε, Metric.ball_mem_nhds _ hε, fun a ha b hb' hab => le_of_segment hab fun t ht z hz => hb ?_⟩
  change dist (z : E) w < ε
  rw [hz]
  exact (convex_ball (w : E) ε).add_smul_sub_mem ha hb' ht

variable [HasSolidNorm E]

/-- **The positive cone is causally open.** A curve is cut by `inf`, or pushed by `sup`. -/
theorem causallyOpen : (causality E).CausallyOpen := by
  refine ⟨fun U V hVU => isOpen_iff_mem_nhds.2 ?_, fun U V hVU => isOpen_iff_mem_nhds.2 ?_⟩
  · rintro w ⟨v, hv, c, hc, rfl, rfl⟩
    have hcc := CurveOn.continuousOn isRelFamily_rel hc
    have hcm : ∀ t ∈ Icc (0 : ℝ) 1, c t ≤ c 1 := fun t ht => by
      rcases ht.2.eq_or_lt with e | h
      · rw [e]
      · exact (hc.rel_of_lt isRelFamily_rel ht.1 h le_rfl).1
    have hinf : ∀ (x : Pos E) (O : Opens (Pos E)), x ≤ c 1 → x ∈ O → ∀ᶠ z : Pos E × Pos E in 𝓝 (x, c 1), z.1 ⊓ z.2 ∈ O := fun x O hx hO =>
      continuous_inf.continuousAt.eventually (O.isOpen.mem_nhds (by simpa [inf_eq_left.2 hx] using hO))
    have h1 : ∀ᶠ w in 𝓝 (c 1), ∀ x ∈ c '' Icc 0 1, x ⊓ w ∈ U := by
      refine (isCompact_Icc.image_of_continuousOn hcc).eventually_forall_of_forall_eventually ?_
      rintro _ ⟨t, ht, rfl⟩
      have := hinf _ U (hcm t ht) (hc.mem t ht)
      exact (continuous_swap.tendsto (c 1, c t)).eventually this
    have h2 : ∀ᶠ w in 𝓝 (c 1), c 0 ⊓ w ∈ V :=
      ((by fun_prop : Continuous fun w : Pos E => (c 0, w)).tendsto (c 1)).eventually (hinf _ V (hcm 0 ⟨le_rfl, zero_le_one⟩) hv)
    obtain ⟨N, hN, hNle⟩ := eventually_le (hc.mem 1 ⟨zero_le_one, le_rfl⟩)
    have h3 : ∀ᶠ w in 𝓝 (c 1), c 1 ⊓ w ∈ N :=
      ((continuous_inf.comp (by fun_prop : Continuous fun w : Pos E => (c 1, w))).tendsto (c 1)).eventually
        (by simpa using hN)
    filter_upwards [h1, h2, h3, hN] with w k1 k2 k3 k4
    refine ⟨c 0 ⊓ w, k2, (causality E).le_trans (y := c 1 ⊓ w) ⟨fun t => c t ⊓ w, curveOn_of_monotone ?_ ?_ fun t ht => k1 _ ⟨t, ht, rfl⟩, rfl, rfl⟩
      (hNle _ k3 _ k4 inf_le_right)⟩
    · exact continuous_inf.comp_continuousOn (hcc.prodMk continuousOn_const)
    · intro s hs t ht hst
      rcases hst.eq_or_lt with rfl | h
      · exact le_rfl
      · exact inf_le_inf_right _ (hc.rel_of_lt isRelFamily_rel hs.1 h ht.2).1
  · rintro w ⟨v, hv, c, hc, rfl, rfl⟩
    have hcc := CurveOn.continuousOn isRelFamily_rel hc
    have hcm : ∀ t ∈ Icc (0 : ℝ) 1, c 0 ≤ c t := fun t ht => by
      rcases ht.1.eq_or_lt with e | h
      · rw [← e]
      · exact (hc.rel_of_lt isRelFamily_rel le_rfl h ht.2).1
    have hsup : ∀ (x : Pos E) (O : Opens (Pos E)), c 0 ≤ x → x ∈ O → ∀ᶠ z : Pos E × Pos E in 𝓝 (x, c 0), z.1 ⊔ z.2 ∈ O := fun x O hx hO =>
      continuous_sup.continuousAt.eventually (O.isOpen.mem_nhds (by simpa [sup_eq_left.2 hx] using hO))
    have h1 : ∀ᶠ w in 𝓝 (c 0), ∀ x ∈ c '' Icc 0 1, x ⊔ w ∈ U := by
      refine (isCompact_Icc.image_of_continuousOn hcc).eventually_forall_of_forall_eventually ?_
      rintro _ ⟨t, ht, rfl⟩
      have := hsup _ U (hcm t ht) (hc.mem t ht)
      exact (continuous_swap.tendsto (c 0, c t)).eventually this
    have h2 : ∀ᶠ w in 𝓝 (c 0), c 1 ⊔ w ∈ V :=
      ((by fun_prop : Continuous fun w : Pos E => (c 1, w)).tendsto (c 0)).eventually (hsup _ V (hcm 1 ⟨zero_le_one, le_rfl⟩) hv)
    obtain ⟨N, hN, hNle⟩ := eventually_le (hc.mem 0 ⟨le_rfl, zero_le_one⟩)
    have h3 : ∀ᶠ w in 𝓝 (c 0), c 0 ⊔ w ∈ N :=
      ((continuous_sup.comp (by fun_prop : Continuous fun w : Pos E => (c 0, w))).tendsto (c 0)).eventually
        (by simpa using hN)
    filter_upwards [h1, h2, h3, hN] with w k1 k2 k3 k4
    refine ⟨c 1 ⊔ w, k2, (causality E).le_trans (y := c 0 ⊔ w) (hNle _ k4 _ k3 le_sup_right)
      ⟨fun t => c t ⊔ w, curveOn_of_monotone ?_ ?_ fun t ht => k1 _ ⟨t, ht, rfl⟩, rfl, rfl⟩⟩
    · exact continuous_sup.comp_continuousOn (hcc.prodMk continuousOn_const)
    · intro s hs t ht hst
      rcases hst.eq_or_lt with rfl | h
      · exact le_rfl
      · exact sup_le_sup_right (hc.rel_of_lt isRelFamily_rel hs.1 h ht.2).1 _

theorem isClosed_le : IsClosed {z : Pos E × Pos E | (causality E).le ⊤ z.1 z.2} := by
  simp only [le_top_iff]
  exact OrderClosedTopology.isClosed_le'

/-! ## The positive continuous functions on `[0, 1]` -/

section Interval

/-- The continuous functions on `[0, 1]`. -/
abbrev F := C(unitInterval, ℝ)

/-- If `|f| ≤ |g|`, then `‖f‖ ≤ ‖g‖`, for the norm of the uniform convergence. -/
instance : HasSolidNorm F where
  solid f g h := (ContinuousMap.norm_le f (norm_nonneg g)).2 fun t => by
    have h1 : |f| t ≤ |g| t := h t
    rw [ContinuousMap.abs_apply, ContinuousMap.abs_apply] at h1
    exact h1.trans (g.norm_coe_le_norm t)

/-- **The positive functions are tarentin**: `f` is in the interior of what is between `max(f - ε, 0)` and `f + ε`. -/
theorem tarentin : (causality F).Tarentin := by
  intro f N hN
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN
  let p : Pos F := ⟨((f : F) - ContinuousMap.const _ (ε / 2)) ⊔ 0, le_sup_right⟩
  let q : Pos F := ⟨(f : F) + ContinuousMap.const _ (ε / 2), add_nonneg f.2 fun _ => (half_pos hε).le⟩
  have hf : ∀ t, 0 ≤ (f : F) t := fun t => f.2 t
  have hp : p ∈ Metric.ball f ε := by
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun t => ?_) (half_lt_self hε)
    change |max ((f : F) t - ε / 2) 0 - (f : F) t| ≤ ε / 2
    have := hf t
    rcases max_cases ((f : F) t - ε / 2) 0 with h | h <;> rw [h.1, abs_le] <;> constructor <;> linarith [h.2]
  have hq : q ∈ Metric.ball f ε := by
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun t => ?_) (half_lt_self hε)
    change |(f : F) t + ε / 2 - (f : F) t| ≤ ε / 2
    rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]
  refine ⟨p, hb hp, q, hb hq, mem_interior_iff_mem_nhds.2 (mem_of_superset (Metric.ball_mem_nhds f (half_pos hε)) fun g hg => ?_)⟩
  have hg1 : ∀ t, |(g : F) t - (f : F) t| ≤ ε / 2 := fun t => (ContinuousMap.dist_apply_le_dist t).trans (le_of_lt hg)
  rw [Causality.mem_diamond, le_top_iff, le_top_iff]
  constructor
  · intro t
    change max ((f : F) t - ε / 2) 0 ≤ (g : F) t
    have := abs_le.1 (hg1 t)
    exact max_le (by linarith) (g.2 t)
  · intro t
    change (g : F) t ≤ (f : F) t + ε / 2
    linarith [(abs_le.1 (hg1 t)).2]

/-- The function `t ↦ t`. -/
def idFun : Pos F := ⟨⟨fun t => (t : ℝ), continuous_subtype_val⟩, fun t => t.2.1⟩

/-- The function `0` opens on every function. -/
theorem zero_margin (f : Pos F) : (causality F).Margin ⊤ ⟨0, le_rfl⟩ f :=
  interior_maximal (t := univ) (fun g _ => by rw [Precausality.mem_Jplus_singleton, le_top_iff]; exact g.2) isOpen_univ trivial

/-- **The function `0` is not in `K⁻` of the function `t ↦ t`**: `t ↦ t / k` is before it, and not before `t ↦ max(t - 1/n, 0)`. -/
theorem zero_notMem_Kminus : (⟨0, le_rfl⟩ : Pos F) ∉ (causality F).Kminus ⊤ {idFun} := fun hK => by
  -- the sequence
  let u : ℕ → Pos F := fun n => ⟨((idFun : F) - ContinuousMap.const _ (1 / ((n : ℝ) + 1))) ⊔ 0, le_sup_right⟩
  have hu : Tendsto u atTop (𝓝 idFun) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine (ContinuousMap.dist_le hn.le).2 fun t => ?_
    change |max ((t : ℝ) - 1 / ((n : ℝ) + 1)) 0 - (t : ℝ)| ≤ 1 / ((n : ℝ) + 1)
    have := t.2.1
    rcases max_cases ((t : ℝ) - 1 / ((n : ℝ) + 1)) 0 with h | h <;> rw [h.1, abs_le] <;> constructor <;> linarith [h.2]
  obtain ⟨N, -, hN⟩ := Causality.mem_Kminus_singleton.1 hK u hu
  -- the small multiples of `t ↦ t`
  let c : ℝ → Pos F := fun s => ⟨max s 0 • (idFun : F), smul_nonneg (le_max_right _ _) idFun.2⟩
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have hc0 : c 0 = ⟨0, le_rfl⟩ := Subtype.ext (by simp [c])
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ (causality F).Jminus ⊤ {idFun} := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
    rw [Precausality.mem_Jminus_singleton, le_top_iff]
    intro t
    change max s 0 * (t : ℝ) ≤ t
    rw [max_eq_left hs.1.le]
    nlinarith [t.2.1, hs.2]
  have hcw : Tendsto c (𝓝[>] 0) (𝓝 ⟨0, le_rfl⟩) := by rw [← hc0]; exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := (((tendsto_nhdsWithin_iff.2 ⟨hcw, hev⟩).eventually hN).and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs0
  have h1 := hs.2
  simp only [mem_iInter] at h1
  have h2 := h1 N le_rfl
  rw [Precausality.mem_Jminus_singleton, le_top_iff] at h2
  have hN0 : 0 < 1 / ((N : ℝ) + 1) := by positivity
  have h3 := h2 ⟨1 / ((N : ℝ) + 1), hN0.le, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) N])⟩
  change max s 0 * (1 / ((N : ℝ) + 1)) ≤ max (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1)) 0 at h3
  rw [max_eq_left hs0.le, sub_self, max_self] at h3
  exact absurd h3 (not_le.2 (mul_pos hs0 hN0))

/-- **(D) may fail on a tarentin, causally open, causally arc-connected spacetime, without time loops, with a closed relation `≤`**: the positive
continuous functions on `[0, 1]`, with the uniform convergence and the order `f ≤ g`. (A) holds, and `K⁻` is not the opening to the future. -/
theorem collapses : (causality F).Tarentin ∧ (causality F).CausallyOpen ∧ (causality F).CausallyArcConnected ∧ (causality F).IsCausal ∧
    IsClosed {z : Pos F × Pos F | (causality F).le ⊤ z.1 z.2} ∧ (causality F).CoreCollapse ∧ ¬ (causality F).ReachCollapse ⊤ ∧
    ∃ x y, (causality F).Margin ⊤ x y ∧ x ∉ (causality F).Kminus ⊤ {y} := by
  have hA := Causality.coreCollapse_iff.2 (causallyOpen (E := F))
  have h1 := zero_margin idFun
  have h2 := zero_notMem_Kminus
  exact ⟨tarentin, causallyOpen, causallyArcConnected, isCausal, isClosed_le, hA, fun hD => h2 ((Causality.K_core_iff hA).1.1
    ((hD _ _).1.2 ((Causality.margin_core_iff hA).1.2 h1))), _, _, h1, h2⟩

end Interval

end PositiveCone

end Causal
