import Causal.StablyCausalDual
import Causal.ChainsCurves
import Causal.GalileoCurveForm
import Causal.GHWithoutTarentin
import Causal.DiamondConfinement
import Causal.LinesReachable
import Causal.NestedTransfer
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Which spacetimes are stably causal: the witnesses

No label of `ETT.tex` is marked. Models for the ladder's node `stably_causal` (`Causal.Causality.StablyCausal`: the smallest closed
preorder which contains `≤` is antisymmetric).

Not stably causal:

* `galileoCurve_hull_iff`: in Galileo's spacetime (curve form) the closed hull is `t ≤ t'`, in every dimension. So
  **`galileoCurve_not_stablyCausal`** (`n ≥ 1`), although `t` is a strict clock.
* **`fork_not_stablyCausal`**: `a ≤ w`, `w` is before `b` and `b` before `a` in the hull. The fork is globally hyperbolic and strongly causal.

Stably causal:

* `staticCausality.stablyCausal` (every static spacetime), hence **`halfPlane_stablyCausal`**; **`spacelikeLine_stablyCausal`**.
* **`loopFan_stablyCausal`**, through `loopFan_isClosed_le`; it is not strongly causal.

Two new models, for the two pairs which were not known:

* **`stableFan_separates`**: stably causal, globally hyperbolic, with a strict clock, and **not locally strongly causal**. Loops of
  every size `σ` begin and end near one point `a`. The third coordinate `e` numbers the loops, so « the same `e`, and `x` not
  smaller » is a closed order.
* **`clockless_separates`**: stably causal, on a metrizable space with a countable basis, and **without strict clock**: so local
  compactness cannot be dropped in `Causality.StablyCausal.hasTimeFunction`. For `t` irrational and `s` rational there are arcs
  `b_t → m → a_s`, and arcs `x(s, k) → y(t, k)` when `|s − t| ≤ 1 / (k + 1)`, with `x(s, k) → a_s` and `y(t, k) → b_t`. A strict clock
  `T` has `T b_t < T m < T a_s`, so `T y(t, k) < T m` for `k` large, uniformly on a set of irrationals dense in an interval (Baire); take
  a rational `s` in it: `T m < T x(s, k) ≤ T y(t, k) < T m`.

Both halves of each separation in one statement: `galileoCurve_separates_stablyCausal`, `fork_separates_stablyCausal`,
`loopFan_separates_stablyCausal`, `halfPlane_separates_stablyCausal`, `spacelikeLine_separates_stablyCausal`.

## SCOPE (disclosed)

* The two new spaces are not locally compact: `stableFan_not_locallyCompactSpace` (its `≤` is closed, `stableFan_isClosed_le`, so
  `HasTimeFunction.stronglyCausal` would apply) and `clockless_not_locallyCompactSpace` (`StablyCausal.hasTimeFunction` would apply).
* No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation Filter

/-! ## Galileo's spacetime and the fork are not stably causal -/

/-- **The closed hull of Galileo's order is `t ≤ t'`**: simultaneous events are limits of related ones. -/
theorem galileoCurve_hull_iff {n : ℕ} {p q : ℝ × (Fin n → ℝ)} : (galileoCurve n).hull p q ↔ p.1 ≤ q.1 := by
  refine ⟨Causality.hull_minimal (r := fun p q ↦ p.1 ≤ q.1) (isClosed_le (by fun_prop) (by fun_prop)) (fun _ ↦ le_rfl)
    (fun _ _ _ ↦ le_trans) (fun _ _ h ↦ galileoCurve_le_fst h), fun h ↦ ?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ (p, ((q.1 + combEps k, q.2) : ℝ × (Fin n → ℝ)))) atTop (𝓝 (p, q)) := by
    refine tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
    simpa using tendsto_const_nhds.add tendsto_combEps
  refine Causality.isClosed_hull.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ Causality.hull_of_le ?_)
  exact (galileoCurve n).le_of_lt (galileoCurve_lt_top.2 (by have := combEps_pos k; simp only; linarith))

/-- **Galileo's spacetime is not stably causal** (`n ≥ 1`), although it has a strict clock (`galileoCurve_hasTimeFunction`). -/
theorem galileoCurve_not_stablyCausal {n : ℕ} (hn : 1 ≤ n) : ¬ (galileoCurve n).StablyCausal := fun h ↦ by
  have e := h ((0 : ℝ), fun _ ↦ (0 : ℝ)) (0, fun _ ↦ 1) (galileoCurve_hull_iff.2 le_rfl) (galileoCurve_hull_iff.2 le_rfl)
  exact zero_ne_one (congrFun (Prod.ext_iff.1 e).2 ⟨0, hn⟩)

/-- **The fork is not stably causal**, although it is globally hyperbolic and strongly causal (`fork_separates`). -/
theorem fork_not_stablyCausal : ¬ forkCausality.StablyCausal := fun h ↦ by
  have hAW : forkCausality.hull forkA forkW :=
    Causality.hull_of_le (arcCausality_le_arc continuous_forkγ (Sum.inl 0) le_rfl (by norm_num) (by norm_num))
  have hWB : forkCausality.hull forkW forkB := by
    refine Causality.isClosed_hull.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_forkX)
      (Eventually.of_forall fun n ↦ Causality.hull_of_le ?_)
    show forkCausality.le ⊤ forkW _
    rw [← forkγ_inl_half n]
    exact arcCausality_le_arc continuous_forkγ (Sum.inl n) (by norm_num) (by norm_num) le_rfl
  have hBA : forkCausality.hull forkB forkA := by
    refine Causality.isClosed_hull.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_forkY)
      (Eventually.of_forall fun n ↦ Causality.hull_of_le ?_)
    show forkCausality.le ⊤ forkB _
    rw [← forkγ_inr_zero n]
    exact arcCausality_le_arc continuous_forkγ (Sum.inr n) le_rfl zero_le_one le_rfl
  have e := congrArg (fun z : forkSet ↦ z.val.1) (h _ _ (Causality.hull_trans _ _ _ hAW hWB) hBA)
  simp only [forkA_val, forkB_val] at e
  exact zero_ne_one e

/-! ## Static spacetimes, the space-like line and the loop fan are stably causal -/

/-- **Every static spacetime `ℝ × X` is stably causal.** -/
theorem staticCausality.stablyCausal {X : Type*} [MetricSpace X] [GeodesicSpace X] : (staticCausality X).StablyCausal := by
  refine Causality.stablyCausal_of_isClosed_le ?_ staticCausality.isCausal
  simp only [staticCausality.le_top_iff]
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- **The half-plane `x > 0` is stably causal**; it is not causally compact (`halfPlane_hypotheses`). -/
theorem halfPlane_stablyCausal : (staticCausality (Ioi (0 : ℝ))).StablyCausal := staticCausality.stablyCausal

/-- **The space-like line is stably causal**; it is not tarentin (`spacelikeLine_not_tarentin`). -/
theorem spacelikeLine_stablyCausal : spacelikeLine.StablyCausal := by
  refine Causality.stablyCausal_of_isClosed_le ?_ spacelikeLine_isCausal
  have : {z : ℝ × ℝ | spacelikeLine.le ⊤ z.1 z.2} = {z | z.1 = z.2} := by
    ext z; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩
  rw [this]
  exact isClosed_eq continuous_fst continuous_snd

/-- **The order of coherent arcs is closed**, if near a pair of distinct points only finitely many arcs pass at both. -/
theorem ArcCoherent.isClosed_le {M : Type*} [TopologicalSpace M] [T2Space M] {ι : Type*} {γ : ι → ℝ → M} (hc : ArcCoherent γ)
    (hγ : ∀ i, Continuous (γ i))
    (hf : ∀ z : M × M, z.1 ≠ z.2 → ∃ N ∈ 𝓝 z, {i | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, (γ i s, γ i t) ∈ N}.Finite) :
    IsClosed {z : M × M | (arcCausality γ hγ).le ⊤ z.1 z.2} := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  by_cases hd : z.1 = z.2
  · exact (hc.le_top_iff hγ).2 (Or.inl hd)
  obtain ⟨N, hN, hfin⟩ := hf z hd
  set I := {i | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, (γ i s, γ i t) ∈ N}
  set D : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ∩ {p | p.1 ≤ p.2}
  have hD : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right (_root_.isClosed_le continuous_fst continuous_snd)
  have hcl : IsClosed (diagonal M ∪ ⋃ i ∈ I, (fun p : ℝ × ℝ ↦ (γ i p.1, γ i p.2)) '' D) :=
    isClosed_diagonal.union (hfin.isClosed_biUnion fun i _ ↦
      (hD.image (((hγ i).comp continuous_fst).prodMk ((hγ i).comp continuous_snd))).isClosed)
  have hz' : z ∈ closure ({z : M × M | (arcCausality γ hγ).le ⊤ z.1 z.2} ∩ N) := by
    rw [mem_closure_iff_nhds] at hz ⊢
    intro O hO
    obtain ⟨w, hw, hw'⟩ := hz _ (inter_mem hO hN)
    exact ⟨w, hw.1, hw', hw.2⟩
  have hsub : {z : M × M | (arcCausality γ hγ).le ⊤ z.1 z.2} ∩ N ⊆
      diagonal M ∪ ⋃ i ∈ I, (fun p : ℝ × ℝ ↦ (γ i p.1, γ i p.2)) '' D := by
    rintro ⟨x, y⟩ ⟨hxy, hn⟩
    rcases (hc.le_top_iff hγ).1 hxy with h | ⟨i, s, t, hs, hst, ht, rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr (mem_biUnion (show i ∈ I from ⟨s, ⟨hs, hst.trans ht⟩, t, ⟨hs.trans hst, ht⟩, hn⟩)
        ⟨(s, t), ⟨⟨⟨hs, hst.trans ht⟩, ⟨hs.trans hst, ht⟩⟩, hst⟩, rfl⟩)
  rcases hcl.closure_subset_iff.2 hsub hz' with h | h
  · exact absurd h hd
  · obtain ⟨i, -, ⟨s, t⟩, ⟨⟨hs, ht⟩, hst⟩, rfl⟩ := mem_iUnion₂.1 h
    exact arcCausality_le_arc hγ i hs.1 hst ht.2

/-- `max(|x|, y − 1)`: at most `ε_n` on the tent `n`, positive outside `a`. -/
private noncomputable def loopSize (z : loopSet) : ℝ := max |z.val.1| (z.val.2 - 1)

private theorem continuous_loopSize : Continuous loopSize := by unfold loopSize; fun_prop

private theorem loopSize_le {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : loopSize (loopγ n t) ≤ combEps n := by
  have h : (loopγ n t).val = _ := loopArc_of_mem ht
  have hε := combEps_pos n
  have h1 : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  unfold loopSize
  rw [h]
  refine max_le ?_ ?_
  · rw [abs_mul, abs_of_pos hε]; nlinarith
  · have := mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2) (abs_nonneg (combEps n * (1 - 2 * t)))
    simp only; linarith

private theorem loopSize_pos {z : loopSet} (hz : z ≠ loopA) : 0 < loopSize z := by
  obtain ⟨z, h | h⟩ := z
  · exact absurd (Subtype.ext h) hz
  obtain ⟨n, t, rfl⟩ := mem_iUnion.1 h
  by_cases hx : (loopArc n t).1 = 0
  · refine lt_max_of_lt_right ?_
    have hy : (loopArc n t).2 = 1 + combEps n - ((n : ℝ) + 2) * |(loopArc n t).1| := rfl
    rw [hx] at hy
    have := combEps_pos n
    simp only [abs_zero, mul_zero, sub_zero] at hy
    simp only; linarith
  · exact lt_max_of_lt_left (abs_pos.2 hx)

/-- Away from `a` only finitely many tents pass. -/
private theorem loop_finite {x : loopSet} (hx : x ≠ loopA) :
    ∃ N ∈ 𝓝 x, {n | ∃ s ∈ Icc (0 : ℝ) 1, loopγ n s ∈ N}.Finite := by
  refine ⟨{z | loopSize x / 2 < loopSize z}, (isOpen_lt continuous_const continuous_loopSize).mem_nhds
    (half_lt_self (loopSize_pos hx)), ?_⟩
  obtain ⟨K, hK⟩ := (tendsto_combEps.eventually (gt_mem_nhds (half_pos (loopSize_pos hx)))).exists_forall_of_atTop
  refine (finite_lt_nat K).subset ?_
  rintro n ⟨s, hs, hn⟩
  by_contra hle
  exact absurd (lt_of_lt_of_le hn (loopSize_le hs)) (not_lt.2 (hK n (not_lt.1 hle)).le)

/-- **The loop fan's `≤` is closed**: tents whose index goes to infinity accumulate in the space at `a` only. -/
theorem loopFan_isClosed_le : IsClosed {z : loopSet × loopSet | loopFan.le ⊤ z.1 z.2} := by
  refine loopγ_coherent.isClosed_le continuous_loopγ fun z hz ↦ ?_
  by_cases h : z.1 = loopA
  · obtain ⟨N, hN, hf⟩ := loop_finite (x := z.2) (fun e ↦ hz (h.trans e.symm))
    exact ⟨Prod.snd ⁻¹' N, continuous_snd.continuousAt hN, hf.subset fun n ⟨_, _, t, ht, hn⟩ ↦ ⟨t, ht, hn⟩⟩
  · obtain ⟨N, hN, hf⟩ := loop_finite h
    exact ⟨Prod.fst ⁻¹' N, continuous_fst.continuousAt hN, hf.subset fun n ⟨s, hs, _, _, hn⟩ ↦ ⟨s, hs, hn⟩⟩

/-- **The loop fan is stably causal**; it is not strongly causal (`loopFan_not_stronglyCausal`). -/
theorem loopFan_stablyCausal : loopFan.StablyCausal :=
  Causality.stablyCausal_of_isClosed_le loopFan_isClosed_le loopFan_globallyHyperbolic.1

/-- A causality carried by arcs is stably causal if some closed order increases along each arc. -/
theorem arcCausality_stablyCausal {M : Type*} [TopologicalSpace M] {ι : Type*} {γ : ι → ℝ → M} (hγ : ∀ i, Continuous (γ i))
    {r : M → M → Prop} (hc : IsClosed {z : M × M | r z.1 z.2}) (hr : ∀ x, r x x) (ht : ∀ x y z, r x y → r y z → r x z)
    (ha : ∀ x y, r x y → r y x → x = y) (hγr : ∀ i s t, 0 ≤ s → s ≤ t → t ≤ 1 → r (γ i s) (γ i t)) :
    (arcCausality γ hγ).StablyCausal := by
  have hstep : ∀ x y, arcStep γ ⊤ x y → r x y := by
    rintro x y ⟨i, s, t, hs, hst, ht1, rfl, rfl, -⟩
    exact hγr i s t hs hst ht1
  refine Causality.StablyCausal.of_closed_order hc hr ht ha fun x y h ↦ ?_
  rcases h with ⟨-, rfl⟩ | h
  · exact hr x
  · induction h with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact ht _ _ _ ih (hstep _ _ h)

/-! ## The stable fan: stably causal, not locally strongly causal -/

/-- The size `σ` of the loop `i`: every value `1 / (k + 1)` is taken by infinitely many loops. -/
noncomputable def stableSize (i : ℕ) : ℝ := combEps (Nat.unpair i).1

/-- The loop `i`, with `u = 2t − 1` from `−1` to `1` and `ε = 1 / (i + 1)`: the point `(ε u, σ (1 − |u|), ε)`. -/
noncomputable def stableFanArc (i : ℕ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (combEps i * (2 * clampUnit t - 1), stableSize i * (1 - |2 * clampUnit t - 1|), combEps i)

/-- **The stable fan**, a subspace of `ℝ³`: `a = (0, 0, 0)` and the loops. -/
def stableFanSet : Set (ℝ × ℝ × ℝ) := insert (0, 0, 0) (⋃ i, range (stableFanArc i))

/-- The loops, as maps into the space. -/
noncomputable def stableFanγ (i : ℕ) (t : ℝ) : stableFanSet :=
  ⟨stableFanArc i t, mem_insert_of_mem _ (mem_iUnion.2 ⟨i, mem_range_self t⟩)⟩

/-- The point `a`. -/
def stableFanA : stableFanSet := ⟨(0, 0, 0), mem_insert _ _⟩

theorem continuous_stableFanγ (i : ℕ) : Continuous (stableFanγ i) := by
  have := continuous_clampUnit
  refine Continuous.subtype_mk ?_ _
  unfold stableFanArc
  fun_prop

/-- **The stable fan's causality**: `≤_U` along the loops inside `U`; `≪` empty. -/
noncomputable def stableFan : Causality stableFanSet := arcCausality stableFanγ continuous_stableFanγ

theorem stableFanγ_val {i : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (stableFanγ i t).val = (combEps i * (2 * t - 1), stableSize i * (1 - |2 * t - 1|), combEps i) := by
  show stableFanArc i t = _
  simp only [stableFanArc, clampUnit_of_mem ht]

theorem stableFanγ_coherent : ArcCoherent stableFanγ := by
  intro i j s s' hs hs' h
  have h' := congrArg Subtype.val h
  rw [stableFanγ_val hs, stableFanγ_val hs'] at h'
  simp only [Prod.mk.injEq] at h'
  obtain ⟨h1, -, h3⟩ := h'
  obtain rfl := combEps_strictAnti.injective h3
  have := mul_left_cancel₀ (combEps_pos i).ne' h1
  obtain rfl : s = s' := by linarith
  exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- **The stable fan is stably causal**: « the same third coordinate, and `x` not smaller » is a closed order. -/
theorem stableFan_stablyCausal : stableFan.StablyCausal := by
  refine arcCausality_stablyCausal continuous_stableFanγ (r := fun p q ↦ p.val.2.2 = q.val.2.2 ∧ p.val.1 ≤ q.val.1)
    (by simp only [setOf_and]; exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
    (fun _ ↦ ⟨rfl, le_rfl⟩)
    (fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, h.2.trans h'.2⟩) ?_ ?_
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ ⟨h1, h2⟩ ⟨-, h3⟩
    have hx := le_antisymm h2 h3
    refine Subtype.ext ?_
    simp only at h1 hx ⊢
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      exact absurd h1 (combEps_pos i).ne
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      exact absurd h1 (combEps_pos i).ne'
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨j, t', rfl⟩ := mem_iUnion.1 hq
      obtain rfl := combEps_strictAnti.injective h1
      have := mul_left_cancel₀ (combEps_pos i).ne' hx
      simp only [stableFanArc, this]
  · intro i s t hs hst ht
    rw [stableFanγ_val ⟨hs, hst.trans ht⟩, stableFanγ_val ⟨hs.trans hst, ht⟩]
    have := combEps_pos i
    exact ⟨rfl, by simp only; nlinarith⟩

/-- **No open set holding `a` is strongly causal as a spacetime**: it contains all the small loops of some size `σ`, whose ends tend to
`a` and whose tops have height `σ`. -/
theorem stableFan_not_stronglyCausalOn {W : Opens stableFanSet} (ha : stableFanA ∈ W) : ¬ stableFan.StronglyCausalOn W := by
  intro hW
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (W.isOpen.mem_nhds ha)
  obtain ⟨k, hk⟩ := (tendsto_combEps.eventually (gt_mem_nhds hr)).exists
  obtain ⟨V, hV, hVU, hconv⟩ := hW stableFanA ha {z | z.val.2.1 < combEps k}
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (combEps_pos k))
  have hlim : Tendsto (fun n ↦ combEps (Nat.pair k n)) atTop (𝓝 0) :=
    tendsto_combEps.comp (tendsto_atTop_mono (Nat.right_le_pair k) tendsto_id)
  have hσ : ∀ n, stableSize (Nat.pair k n) = combEps k := fun n ↦ by simp [stableSize]
  have h0 : Tendsto (fun n ↦ stableFanγ (Nat.pair k n) 0) atTop (𝓝 stableFanA) := by
    rw [tendsto_subtype_rng]
    simp only [stableFanγ_val (left_mem_Icc.2 zero_le_one)]
    norm_num
    have hneg : Tendsto (fun n ↦ -combEps (Nat.pair k n)) atTop (𝓝 0) := by simpa using hlim.neg
    exact hneg.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim)
  have h1 : Tendsto (fun n ↦ stableFanγ (Nat.pair k n) 1) atTop (𝓝 stableFanA) := by
    rw [tendsto_subtype_rng]
    simp only [stableFanγ_val (right_mem_Icc.2 zero_le_one)]
    norm_num
    exact hlim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim)
  obtain ⟨n, hn0, hn1, hnr⟩ :=
    ((h0.eventually hV).and ((h1.eventually hV).and (hlim.eventually (gt_mem_nhds hr)))).exists
  set i := Nat.pair k n
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, stableFanγ i t ∈ W := fun t ht ↦ by
    refine hball (Metric.mem_ball.2 ?_)
    have hu : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hi := combEps_pos i
    have hk0 := combEps_pos k
    rw [Subtype.dist_eq, stableFanγ_val ht, hσ, show stableFanA.val = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) from rfl]
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    refine max_lt ?_ (max_lt ?_ (by rwa [abs_of_pos hi]))
    · rw [abs_mul, abs_of_pos hi]; nlinarith
    · rw [abs_mul, abs_of_pos hk0, abs_of_nonneg (by linarith)]; nlinarith [abs_nonneg (2 * t - 1)]
  have hpeak : stableFanγ i (1 / 2) ∈ stableFan.diamond W (stableFanγ i 0) (stableFanγ i 1) :=
    Causality.mem_diamond.2
      ⟨arcStep.le ⟨i, 0, 1 / 2, le_rfl, by norm_num, by norm_num, rfl, rfl, fun t ht ↦ hin t ⟨ht.1, ht.2.trans (by norm_num)⟩⟩,
      arcStep.le ⟨i, 1 / 2, 1, by norm_num, by norm_num, le_rfl, rfl, rfl, fun t ht ↦ hin t ⟨by linarith [ht.1], ht.2⟩⟩⟩
  have h2 : (stableFanγ i (1 / 2)).val.2.1 < combEps k := hVU (hconv.2 _ hn0 _ hn1 hpeak)
  rw [stableFanγ_val ⟨by norm_num, by norm_num⟩, hσ] at h2
  norm_num at h2

/-- **Stably causal does not give locally strongly causal**, even on a globally hyperbolic, causally arc-connected spacetime with a
strict clock. -/
theorem stableFan_separates :
    T2Space stableFanSet ∧ SecondCountableTopology stableFanSet ∧ stableFan.StablyCausal ∧ stableFan.CausallyArcConnected ∧
      stableFan.AbsolutelyMinimal ∧ stableFan.PushUp ∧ stableFan.GloballyHyperbolic ∧ stableFan.HasTimeFunction ∧
      ¬ stableFan.LocallyStronglyCausal := by
  refine ⟨inferInstance, inferInstance, stableFan_stablyCausal, arcCausality_causallyArcConnected _,
    arcCausality_absolutelyMinimal _, arcCausality_pushUp _, stableFanγ_coherent.globallyHyperbolic _,
    stableFanγ_coherent.hasTimeFunction _ (T := fun z ↦ z.val.1) (by fun_prop) fun i s hs t ht hst ↦ ?_,
    fun h ↦ let ⟨_, haW, hW⟩ := h stableFanA; stableFan_not_stronglyCausalOn haW hW⟩
  have := combEps_pos i
  simp only [stableFanγ_val hs, stableFanγ_val ht]
  nlinarith

/-! ## The clockless space: stably causal, without strict clock -/

/-- **The clockless space**, in `ℝ⁵` with coordinates `(u, v, α, β, z)`: `u = s α` and `v = t β`, `s` rational and `t` irrational. For
`z = 1 / (k + 1)` the segments `α + β = 1`, `|s − t| ≤ z`, from `x(s, k)` (`β = 0`) to `y(t, k)` (`α = 0`). For `z = 0` the rays
`α β = 0` between `m` (`α = β = 0`) and `a_s` (`α = 1`), and between `b_t` (`β = 1`) and `m`. -/
def clocklessSet : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | ∃ (s : ℚ) (t : ℝ), Irrational t ∧ p.1 = s * p.2.2.1 ∧ p.2.1 = t * p.2.2.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2.1 ∧
    p.2.2.1 + p.2.2.2.1 ≤ 1 ∧
    ((p.2.2.1 + p.2.2.2.1 = 1 ∧ ∃ k, p.2.2.2.2 = combEps k ∧ |(s : ℝ) - t| ≤ combEps k) ∨
      (p.2.2.2.2 = 0 ∧ p.2.2.1 * p.2.2.2.1 = 0))}

theorem mem_clockless_level (s : ℚ) {t : ℝ} (ht : Irrational t) {k : ℕ} (h : |(s : ℝ) - t| ≤ combEps k) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : ((s * (1 - c), t * c, 1 - c, c, combEps k) : ℝ × ℝ × ℝ × ℝ × ℝ) ∈ clocklessSet :=
  ⟨s, t, ht, rfl, rfl, by linarith [hc.2], hc.1, by simp, Or.inl ⟨by simp, k, rfl, h⟩⟩

theorem mem_clockless_future (s : ℚ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ((s * c, 0, c, 0, 0) : ℝ × ℝ × ℝ × ℝ × ℝ) ∈ clocklessSet :=
  ⟨s, √2, irrational_sqrt_two, rfl, by simp, hc.1, le_rfl, by simpa using hc.2, Or.inr ⟨rfl, by simp⟩⟩

theorem mem_clockless_past {t : ℝ} (ht : Irrational t) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ((0, t * (1 - c), 0, 1 - c, 0) : ℝ × ℝ × ℝ × ℝ × ℝ) ∈ clocklessSet :=
  ⟨0, t, ht, by simp, rfl, le_rfl, by linarith [hc.2], by linarith [hc.1], Or.inr ⟨rfl, by simp⟩⟩

theorem clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The arcs: `x(s, k) → y(t, k)` for `|s − t| ≤ 1 / (k + 1)`, then `m → a_s`, then `b_t → m`. -/
abbrev ClocklessIndex : Type :=
  {i : ℚ × ℝ × ℕ // Irrational i.2.1 ∧ |(i.1 : ℝ) - i.2.1| ≤ combEps i.2.2} ⊕ ℚ ⊕ {t : ℝ // Irrational t}

/-- The arcs of the clockless space. -/
noncomputable def clocklessγ : ClocklessIndex → ℝ → clocklessSet
  | Sum.inl i, t => ⟨_, mem_clockless_level i.1.1 i.2.1 i.2.2 (clampUnit_mem_Icc t)⟩
  | Sum.inr (Sum.inl s), t => ⟨_, mem_clockless_future s (clampUnit_mem_Icc t)⟩
  | Sum.inr (Sum.inr b), t => ⟨_, mem_clockless_past b.2 (clampUnit_mem_Icc t)⟩

theorem continuous_clocklessγ (i : ClocklessIndex) : Continuous (clocklessγ i) := by
  have := continuous_clampUnit
  rcases i with i | s | b <;> exact Continuous.subtype_mk (by fun_prop) _

/-- **The causality of the clockless space**: `≤_U` along the arcs inside `U`; `≪` empty. -/
noncomputable def clockless : Causality clocklessSet := arcCausality clocklessγ continuous_clocklessγ

/-- The closed order: the same `z`, the same `s` and `t` where they are defined; then either `β` increases on a segment and
`|s − t| ≤ z`, or `z = 0` and `α − β` increases. -/
private def clRel (p q : ℝ × ℝ × ℝ × ℝ × ℝ) : Prop :=
  (p.2.2.2.2 = q.2.2.2.2 ∧ p.1 * q.2.2.1 = q.1 * p.2.2.1 ∧ p.2.1 * q.2.2.2.1 = q.2.1 * p.2.2.2.1) ∧
    ((p.2.2.1 + p.2.2.2.1 = 1 ∧ q.2.2.1 + q.2.2.2.1 = 1 ∧ p.2.2.2.1 ≤ q.2.2.2.1 ∧
        |p.1 * q.2.2.2.1 - q.2.1 * p.2.2.1| ≤ p.2.2.2.2 * (p.2.2.1 * q.2.2.2.1)) ∨
      (p.2.2.2.2 = 0 ∧ p.2.2.1 - p.2.2.2.1 ≤ q.2.2.1 - q.2.2.2.1))

private theorem isClosed_clRel : IsClosed {z : clocklessSet × clocklessSet | clRel z.1.val z.2.val} := by
  simp only [clRel, setOf_and, setOf_or]
  refine ((isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop)))).inter (IsClosed.union ?_ ?_)
  · exact (isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))
  · exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

private theorem clRel_refl {p : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : p ∈ clocklessSet) : clRel p p := by
  obtain ⟨u, v, α, β, z⟩ := p
  obtain ⟨s, t, -, hu, hv, hα, hβ, -, ⟨h1, k, hz, hst⟩ | ⟨hz, -⟩⟩ := hp
  · simp only at hu hv hα hβ h1 hz
    refine ⟨⟨rfl, rfl, rfl⟩, Or.inl ⟨h1, h1, le_rfl, ?_⟩⟩
    simp only
    rw [hu, hv, hz, show (s : ℝ) * α * β - t * β * α = (s - t) * (α * β) by ring, abs_mul, abs_of_nonneg (mul_nonneg hα hβ)]
    exact mul_le_mul_of_nonneg_right hst (mul_nonneg hα hβ)
  · exact ⟨⟨rfl, rfl, rfl⟩, Or.inr ⟨hz, le_rfl⟩⟩

/-- At `z = 0` two points of segments which are related are equal: `|s − t| ≤ 0` is impossible. -/
private theorem clRel_eq_of_zero {p q : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : p ∈ clocklessSet) (hq : q ∈ clocklessSet) (h : clRel p q)
    (hz : p.2.2.2.2 = 0) (h1 : p.2.2.1 + p.2.2.2.1 = 1) (h2 : q.2.2.1 + q.2.2.2.1 = 1) (hle : p.2.2.2.1 ≤ q.2.2.2.1)
    (hd : |p.1 * q.2.2.2.1 - q.2.1 * p.2.2.1| ≤ p.2.2.2.2 * (p.2.2.1 * q.2.2.2.1)) : p = q := by
  obtain ⟨⟨hzz, hu, hv⟩, -⟩ := h
  obtain ⟨u, v, α, β, z⟩ := p
  obtain ⟨u', v', α', β', z'⟩ := q
  simp only at hzz hu hv hz h1 h2 hle hd
  subst hzz hz
  obtain ⟨s, t, ht, hu1, hv1, -, -, -, ⟨-, k, hk, -⟩ | ⟨-, h0⟩⟩ := hp
  · exact absurd hk (combEps_pos k).ne
  obtain ⟨s', t', ht', hu2, hv2, -, -, -, ⟨-, k, hk, -⟩ | ⟨-, h0'⟩⟩ := hq
  · exact absurd hk (combEps_pos k).ne
  simp only at hu1 hv1 h0 hu2 hv2 h0'
  rcases mul_eq_zero.1 h0 with rfl | rfl
  · obtain rfl : β = 1 := by linarith
    rcases mul_eq_zero.1 h0' with rfl | rfl
    · obtain rfl : β' = 1 := by linarith
      simp_all
    · linarith
  · obtain rfl : α = 1 := by linarith
    rcases mul_eq_zero.1 h0' with rfl | rfl
    · obtain rfl : β' = 1 := by linarith
      rw [zero_mul, abs_nonpos_iff] at hd
      refine absurd ?_ (ht'.ne_rat s)
      simp only [mul_one] at hd hu1 hv2
      linarith
    · obtain rfl : α' = 1 := by linarith
      simp_all

private theorem clRel_trans {p q w : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : p ∈ clocklessSet) (hq : q ∈ clocklessSet)
    (hw : w ∈ clocklessSet) (h : clRel p q) (h' : clRel q w) : clRel p w := by
  have h0 := h
  have h0' := h'
  obtain ⟨⟨hz, hu, hv⟩, ⟨h1, h2, hle, hd⟩ | ⟨h1, hle⟩⟩ := h <;>
    obtain ⟨⟨hz', hu', hv'⟩, ⟨h1', h2', hle', hd'⟩ | ⟨h1', hle'⟩⟩ := h'
  · obtain ⟨_, _, -, hup, hvp, hαp, hβp, -, -⟩ := hp
    obtain ⟨_, _, -, huq, hvq, hαq, hβq, -, -⟩ := hq
    obtain ⟨_, _, -, huw, hvw, hαw, hβw, -, -⟩ := hw
    obtain ⟨u₁, v₁, α₁, β₁, z₁⟩ := p
    obtain ⟨u₂, v₂, α₂, β₂, z₂⟩ := q
    obtain ⟨u₃, v₃, α₃, β₃, z₃⟩ := w
    dsimp only at *
    subst hz hz'
    have hU : u₁ * α₃ = u₃ * α₁ := by
      rcases hαq.lt_or_eq with hpos | h0
      · refine mul_right_cancel₀ hpos.ne' ?_
        linear_combination α₃ * hu + α₁ * hu'
      · have : α₃ = 0 := by linarith
        rw [huw, this]; ring
    have hV : v₁ * β₃ = v₃ * β₁ := by
      rcases hβq.lt_or_eq with hpos | h0
      · refine mul_right_cancel₀ hpos.ne' ?_
        linear_combination β₃ * hv + β₁ * hv'
      · have : β₁ = 0 := by linarith
        rw [hvp, this]; ring
    refine ⟨⟨rfl, hU, hV⟩, Or.inl ⟨h1, h2', hle.trans hle', ?_⟩⟩
    simp only
    rcases hαq.lt_or_eq with hpos | h0
    · -- `s` is that of the middle point
      have e : (u₁ * β₃ - v₃ * α₁) * α₂ = (u₂ * β₃ - v₃ * α₂) * α₁ := by linear_combination β₃ * hu
      have := mul_le_mul_of_nonneg_right hd' hαp
      rw [← abs_of_nonneg hαp, ← abs_mul, abs_of_nonneg hαp, ← e, abs_mul, abs_of_pos hpos] at this
      refine le_of_mul_le_mul_right (this.trans_eq ?_) hpos
      ring
    · have hb2 : β₂ = 1 := by linarith
      have hb3 : β₃ = 1 := by linarith
      rw [hb2, hb3] at hv'
      rw [hb2] at hd
      rw [hb3, show v₃ = v₂ by linarith]
      exact hd
  · rw [clRel_eq_of_zero hp hq h0 (hz.trans h1') h1 h2 hle hd]; exact h0'
  · rw [← clRel_eq_of_zero hq hw h0' (hz ▸ h1) h1' h2' hle' hd']; exact h0
  · obtain ⟨_, _, -, hup, hvp, hαp, hβp, -, ⟨-, k, hk, -⟩ | ⟨-, hp0⟩⟩ := hp
    · exact absurd (hk.symm.trans h1) (combEps_pos k).ne'
    obtain ⟨_, _, -, huq, hvq, hαq, hβq, -, ⟨-, k, hk, -⟩ | ⟨-, hq0⟩⟩ := hq
    · exact absurd (hk.symm.trans h1') (combEps_pos k).ne'
    obtain ⟨_, _, -, huw, hvw, hαw, hβw, -, ⟨-, k, hk, -⟩ | ⟨-, hw0⟩⟩ := hw
    · exact absurd (hk.symm.trans (hz'.symm.trans h1')) (combEps_pos k).ne'
    obtain ⟨u₁, v₁, α₁, β₁, z₁⟩ := p
    obtain ⟨u₂, v₂, α₂, β₂, z₂⟩ := q
    obtain ⟨u₃, v₃, α₃, β₃, z₃⟩ := w
    dsimp only at *
    refine ⟨⟨hz.trans hz', ?_, ?_⟩, Or.inr ⟨h1, hle.trans hle'⟩⟩
    · simp only
      rcases hαq.lt_or_eq with hpos | h0
      · refine mul_right_cancel₀ hpos.ne' ?_
        linear_combination α₃ * hu + α₁ * hu'
      · have : α₁ = 0 := by rcases mul_eq_zero.1 hp0 with h | h <;> linarith
        rw [hup, this]; ring
    · simp only
      rcases hβq.lt_or_eq with hpos | h0
      · refine mul_right_cancel₀ hpos.ne' ?_
        linear_combination β₃ * hv + β₁ * hv'
      · have : β₃ = 0 := by rcases mul_eq_zero.1 hw0 with h | h <;> linarith
        rw [hvw, this]; ring

private theorem clRel_antisymm {p q : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : p ∈ clocklessSet) (hq : q ∈ clocklessSet)
    (h : clRel p q) (h' : clRel q p) : p = q := by
  have h0 := h
  have h0' := h'
  -- `(α, β)` determines the point
  have key : p.2.2.1 = q.2.2.1 → p.2.2.2.1 = q.2.2.2.1 → p = q := by
    obtain ⟨⟨hz, hu, hv⟩, -⟩ := h
    obtain ⟨_, _, -, hup, hvp, -⟩ := hp
    obtain ⟨_, _, -, huq, hvq, -⟩ := hq
    obtain ⟨u₁, v₁, α₁, β₁, z₁⟩ := p
    obtain ⟨u₂, v₂, α₂, β₂, z₂⟩ := q
    dsimp only at *
    rintro rfl rfl
    subst hz
    have hU : u₁ = u₂ := by
      by_cases h : α₁ = 0
      · rw [hup, huq, h]; ring
      · exact mul_right_cancel₀ h hu
    have hV : v₁ = v₂ := by
      by_cases h : β₁ = 0
      · rw [hvp, hvq, h]; ring
      · exact mul_right_cancel₀ h hv
    rw [hU, hV]
  obtain ⟨⟨hz, -, -⟩, ⟨h1, h2, hle, hd⟩ | ⟨h1, hle⟩⟩ := h <;>
    obtain ⟨⟨hz', -, -⟩, ⟨h1', h2', hle', hd'⟩ | ⟨h1', hle'⟩⟩ := h'
  · have := le_antisymm hle hle'
    exact key (by linarith) this
  · exact clRel_eq_of_zero hp hq h0 (hz.trans h1') h1 h2 hle hd
  · exact (clRel_eq_of_zero hq hp h0' (hz ▸ h1) h1' h2' hle' hd').symm
  · obtain ⟨-, -, -, -, -, hαp, hβp, -, ⟨-, k, hk, -⟩ | ⟨-, hp0⟩⟩ := hp
    · exact absurd (hk.symm.trans h1) (combEps_pos k).ne'
    obtain ⟨-, -, -, -, -, hαq, hβq, -, ⟨-, k, hk, -⟩ | ⟨-, hq0⟩⟩ := hq
    · exact absurd (hk.symm.trans h1') (combEps_pos k).ne'
    rcases mul_eq_zero.1 hp0 with h | h <;> rcases mul_eq_zero.1 hq0 with h' | h' <;>
      exact key (by linarith) (by linarith)

/-- **The clockless space is stably causal.** -/
theorem clockless_stablyCausal : clockless.StablyCausal := by
  refine arcCausality_stablyCausal continuous_clocklessγ (r := fun p q ↦ clRel p.val q.val) isClosed_clRel
    (fun p ↦ clRel_refl p.2) (fun p q w ↦ clRel_trans p.2 q.2 w.2)
    (fun p q h h' ↦ Subtype.ext (clRel_antisymm p.2 q.2 h h')) fun i a b ha hab hb ↦ ?_
  have ha' := clampUnit_of_mem ⟨ha, hab.trans hb⟩
  have hb' := clampUnit_of_mem ⟨ha.trans hab, hb⟩
  rcases i with i | s | t
  · simp only [clocklessγ, ha', hb', clRel]
    refine ⟨⟨trivial, by ring, by ring⟩, Or.inl ⟨by ring, by ring, hab, ?_⟩⟩
    have hn : 0 ≤ (1 - a) * b := mul_nonneg (by linarith) (by linarith)
    rw [show (i.1.1 : ℝ) * (1 - a) * b - i.1.2.1 * b * (1 - a) = (i.1.1 - i.1.2.1) * ((1 - a) * b) by ring, abs_mul,
      abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right i.2.2 hn
  · simp only [clocklessγ, ha', hb', clRel]
    exact ⟨⟨trivial, by ring, trivial⟩, Or.inr ⟨trivial, by linarith⟩⟩
  · simp only [clocklessγ, ha', hb', clRel]
    exact ⟨⟨trivial, trivial, by ring⟩, Or.inr ⟨trivial, by linarith⟩⟩

/-- **The clockless space has no strict clock** (Baire). -/
theorem clockless_not_hasTimeFunction : ¬ clockless.HasTimeFunction := by
  rintro ⟨T, hT, hlt⟩
  -- the clock as a function on `ℝ⁵`, any value outside the space
  classical
  let F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ if h : p ∈ clocklessSet then T ⟨p, h⟩ else 0
  have hF : ∀ p : clocklessSet, F p.val = T p := fun p ↦ dif_pos p.2
  have hle : ∀ i {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → (clocklessγ i a).val ≠ (clocklessγ i b).val →
      F (clocklessγ i a).val < F (clocklessγ i b).val := fun i a b ha hab hb hne ↦ by
    rw [hF, hF]
    exact hlt _ _ (arcCausality_le_arc continuous_clocklessγ i ha hab hb) fun e ↦ hne (congrArg _ e)
  have c0 : clampUnit 0 = 0 := clampUnit_of_mem (left_mem_Icc.2 zero_le_one)
  have c1 : clampUnit 1 = 1 := clampUnit_of_mem (right_mem_Icc.2 zero_le_one)
  set c := F (0, 0, 0, 0, 0)
  have hA : ∀ s : ℚ, c < F (s, 0, 1, 0, 0) := fun s ↦ by
    have := hle (Sum.inr (Sum.inl s)) le_rfl zero_le_one le_rfl (by simp [clocklessγ, c0, c1])
    simpa [clocklessγ, c0, c1] using this
  have hB : ∀ t : ℝ, Irrational t → F (0, t, 0, 1, 0) < c := fun t ht ↦ by
    have := hle (Sum.inr (Sum.inr ⟨t, ht⟩)) le_rfl zero_le_one le_rfl (by simp [clocklessγ, c0, c1])
    simpa [clocklessγ, c0, c1] using this
  have hXY : ∀ (s : ℚ) (t : ℝ) (k : ℕ), Irrational t → |(s : ℝ) - t| ≤ combEps k →
      F (s, 0, 1, 0, combEps k) < F (0, t, 0, 1, combEps k) := fun s t k ht hst ↦ by
    have := hle (Sum.inl ⟨(s, t, k), ht, hst⟩) le_rfl zero_le_one le_rfl (by simp [clocklessγ, c0, c1])
    simpa [clocklessγ, c0, c1] using this
  -- continuity along sequences of the space
  have hlim : ∀ (p : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ) (q : ℝ × ℝ × ℝ × ℝ × ℝ), (∀ k, p k ∈ clocklessSet) → q ∈ clocklessSet →
      Tendsto p atTop (𝓝 q) → Tendsto (fun k ↦ F (p k)) atTop (𝓝 (F q)) := fun p q hp hq h ↦ by
    have h1 : Tendsto (fun k ↦ (⟨p k, hp k⟩ : clocklessSet)) atTop (𝓝 ⟨q, hq⟩) := tendsto_subtype_rng.2 h
    have h2 := (hT.tendsto _).comp h1
    rw [← hF] at h2
    exact h2.congr fun k ↦ (hF ⟨p k, hp k⟩).symm
  have hAk : ∀ s : ℚ, ∀ᶠ k in atTop, c < F (s, 0, 1, 0, combEps k) := fun s ↦ by
    refine (hlim (fun k ↦ (s, 0, 1, 0, combEps k)) (s, 0, 1, 0, 0) (fun k ↦ ?_) ?_ ?_).eventually (lt_mem_nhds (hA s))
    · obtain ⟨t, ht, h1, h2⟩ := exists_irrational_btwn (show (s : ℝ) < s + combEps k by linarith [combEps_pos k])
      have := mem_clockless_level s ht (k := k) (abs_le.2 ⟨by linarith, by linarith [combEps_pos k]⟩) (left_mem_Icc.2 zero_le_one)
      simpa using this
    · simpa using mem_clockless_future s (right_mem_Icc.2 zero_le_one)
    · exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds tendsto_combEps)))
  have hBk : ∀ t : ℝ, Irrational t → ∀ᶠ k in atTop, F (0, t, 0, 1, combEps k) < c := fun t ht ↦ by
    refine (hlim (fun k ↦ (0, t, 0, 1, combEps k)) (0, t, 0, 1, 0) (fun k ↦ ?_) ?_ ?_).eventually (gt_mem_nhds (hB t ht))
    · obtain ⟨s, h1, h2⟩ := exists_rat_btwn (show t < t + combEps k by linarith [combEps_pos k])
      have := mem_clockless_level s ht (k := k) (abs_le.2 ⟨by linarith [combEps_pos k], by linarith⟩) (right_mem_Icc.2 zero_le_one)
      simpa using this
    · simpa using mem_clockless_past ht (left_mem_Icc.2 zero_le_one)
    · exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds tendsto_combEps)))
  -- Baire: one bound `L` serves a set of irrationals dense in an interval
  let E : ℕ → Set ℝ := fun L ↦ {t | Irrational t ∧ ∀ k ≥ L, F (0, t, 0, 1, combEps k) < c}
  let G : ℚ ⊕ ℕ → Set ℝ := Sum.elim (fun q ↦ {(q : ℝ)}) fun L ↦ closure (E L)
  have hG : ⋃ i, G i = univ := by
    refine eq_univ_of_forall fun t ↦ ?_
    by_cases ht : Irrational t
    · obtain ⟨L, hL⟩ := eventually_atTop.1 (hBk t ht)
      exact mem_iUnion.2 ⟨Sum.inr L, subset_closure ⟨ht, hL⟩⟩
    · obtain ⟨q, hq⟩ := not_not.1 ht
      exact mem_iUnion.2 ⟨Sum.inl q, hq.symm⟩
  obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i ↦ by rcases i with q | L; exacts [isClosed_singleton, isClosed_closure]) hG
  rcases i with q | L
  · simp [G] at hi
  obtain ⟨s, hs⟩ := Rat.denseRange_cast.exists_mem_open isOpen_interior hi
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hAk s)
  set k := max K L
  obtain ⟨t, ht, hst⟩ := Metric.mem_closure_iff.1 (interior_subset hs) _ (combEps_pos k)
  rw [Real.dist_eq] at hst
  have h1 := hK k (le_max_left _ _)
  have h2 := ht.2 k (le_max_right _ _)
  have h3 := hXY s t k ht.1 hst.le
  linarith

/-- **Without local compactness, stably causal does not give a strict clock**, even on a metrizable space with a countable basis. -/
theorem clockless_separates :
    T2Space clocklessSet ∧ SecondCountableTopology clocklessSet ∧ MetrizableSpace clocklessSet ∧ clockless.StablyCausal ∧
      clockless.CausallyArcConnected ∧ clockless.AbsolutelyMinimal ∧ clockless.PushUp ∧ ¬ clockless.HasTimeFunction :=
  ⟨inferInstance, inferInstance, inferInstance, clockless_stablyCausal, arcCausality_causallyArcConnected _,
    arcCausality_absolutelyMinimal _, arcCausality_pushUp _, clockless_not_hasTimeFunction⟩

/-! ## The two halves of each separation, in one statement -/

/-- **A strict clock does not give stably causal**: Galileo's spacetime. -/
theorem galileoCurve_separates_stablyCausal :
    (galileoCurve 1).IsCausal ∧ (galileoCurve 1).HasTimeFunction ∧ (galileoCurve 1).CausallyArcConnected ∧
      (galileoCurve 1).Tarentin ∧ ¬ (galileoCurve 1).StablyCausal :=
  ⟨galileoCurve_hasTimeFunction.isCausal, galileoCurve_hasTimeFunction, galileoCurve_causallyArcConnected,
    (galileoCurve_separates le_rfl).2.2.2.2.2.2.2.2.2.1, galileoCurve_not_stablyCausal le_rfl⟩

/-- **Globally hyperbolic and strongly causal do not give stably causal**: the fork. -/
theorem fork_separates_stablyCausal :
    T2Space forkSet ∧ SecondCountableTopology forkSet ∧ forkCausality.CausallyArcConnected ∧ forkCausality.GloballyHyperbolic ∧
      forkCausality.StronglyCausalOpen ∧ forkCausality.StronglyCausal ∧ ¬ forkCausality.StablyCausal :=
  ⟨inferInstance, inferInstance, fork_causallyArcConnected, fork_globallyHyperbolic, fork_stronglyCausalOpen,
    fork_stronglyCausalOpen.stronglyCausal, fork_not_stablyCausal⟩

/-- **Stably causal does not give strongly causal**: the loop fan. -/
theorem loopFan_separates_stablyCausal :
    T2Space loopSet ∧ SecondCountableTopology loopSet ∧ loopFan.StablyCausal ∧ loopFan.CausallyArcConnected ∧
      loopFan.GloballyHyperbolic ∧ loopFan.HasTimeFunction ∧ ¬ loopFan.StronglyCausal ∧ ¬ loopFan.StronglyCausalOpen :=
  ⟨inferInstance, inferInstance, loopFan_stablyCausal, loopFan_causallyArcConnected, loopFan_globallyHyperbolic,
    loopFan_hasTimeFunction, loopFan_not_stronglyCausal, fun h ↦ loopFan_not_stronglyCausal h.stronglyCausal⟩

/-- **Stably causal and tarentin do not give causally compact**: the half-plane. -/
theorem halfPlane_separates_stablyCausal :
    (staticCausality (Ioi (0 : ℝ))).StablyCausal ∧ (staticCausality (Ioi (0 : ℝ))).Tarentin ∧
      ¬ (staticCausality (Ioi (0 : ℝ))).CausallyCompact ∧ ¬ (staticCausality (Ioi (0 : ℝ))).GloballyHyperbolic :=
  ⟨halfPlane_stablyCausal, halfPlane_hypotheses.1, halfPlane_hypotheses.2.2.2.2.2, fun h ↦ halfPlane_hypotheses.2.2.2.2.2 h.2⟩

/-- **Stably causal does not give tarentin**: the space-like line. -/
theorem spacelikeLine_separates_stablyCausal :
    spacelikeLine.StablyCausal ∧ spacelikeLine.GloballyHyperbolic ∧ spacelikeLine.StronglyCausalOpen ∧ ¬ spacelikeLine.Tarentin :=
  ⟨spacelikeLine_stablyCausal, spacelikeLine_globallyHyperbolic, spacelikeLine_stronglyCausalOpen, spacelikeLine_not_tarentin⟩

/-! ## The two new spaces are not locally compact -/

/-- The clockless space is not locally compact: it would have a strict clock (`Causality.StablyCausal.hasTimeFunction`). -/
theorem clockless_not_locallyCompactSpace : ¬ LocallyCompactSpace clocklessSet := fun _ ↦
  clockless_not_hasTimeFunction clockless_stablyCausal.hasTimeFunction

/-- Away from `a` only finitely many loops pass. -/
private theorem stable_finite {x : stableFanSet} (hx : x ≠ stableFanA) :
    ∃ N ∈ 𝓝 x, {i | ∃ s ∈ Icc (0 : ℝ) 1, stableFanγ i s ∈ N}.Finite := by
  have hpos : 0 < x.val.2.2 := by
    obtain ⟨x, h | h⟩ := x
    · exact absurd (Subtype.ext h) hx
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      exact combEps_pos i
  refine ⟨{z | x.val.2.2 / 2 < z.val.2.2}, (isOpen_lt continuous_const (by fun_prop)).mem_nhds (half_lt_self hpos), ?_⟩
  obtain ⟨K, hK⟩ := (tendsto_combEps.eventually (gt_mem_nhds (half_pos hpos))).exists_forall_of_atTop
  refine (finite_lt_nat K).subset ?_
  rintro i ⟨s, -, hi⟩
  by_contra hle
  exact absurd (show x.val.2.2 / 2 < combEps i from hi) (not_lt.2 (hK i (not_lt.1 hle)).le)

/-- **The stable fan's `≤` is closed.** -/
theorem stableFan_isClosed_le : IsClosed {z : stableFanSet × stableFanSet | stableFan.le ⊤ z.1 z.2} := by
  refine stableFanγ_coherent.isClosed_le continuous_stableFanγ fun z hz ↦ ?_
  by_cases h : z.1 = stableFanA
  · obtain ⟨N, hN, hf⟩ := stable_finite (x := z.2) (fun e ↦ hz (h.trans e.symm))
    exact ⟨Prod.snd ⁻¹' N, continuous_snd.continuousAt hN, hf.subset fun n ⟨_, _, t, ht, hn⟩ ↦ ⟨t, ht, hn⟩⟩
  · obtain ⟨N, hN, hf⟩ := stable_finite h
    exact ⟨Prod.fst ⁻¹' N, continuous_fst.continuousAt hN, hf.subset fun n ⟨s, hs, _, _, hn⟩ ↦ ⟨s, hs, hn⟩⟩

/-- The stable fan is not locally compact: it would be strongly causal (`Causality.HasTimeFunction.stronglyCausal`). -/
theorem stableFan_not_locallyCompactSpace : ¬ LocallyCompactSpace stableFanSet := fun _ ↦ by
  have hL : stableFan.LocalLimitsLe := fun p ↦ ⟨⊤, trivial, inter_subset_left.trans stableFan_isClosed_le.closure_eq.subset⟩
  obtain ⟨-, -, -, hA, -, -, -, hT, hn⟩ := stableFan_separates
  refine hn fun p ↦ ⟨⊤, trivial, Causality.stronglyCausalOn_top.2 (hT.stronglyCausal hA hL)⟩

end Causal
