import Causal.ChartReentry
import Causal.Static
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The abstract form of Sbierski 2312.07443, Prop 2.6, is false without the null hypothesis: the closed cylinder

Programme target `T-abs-chart-reentry`, the first counterexample. No label is marked. A model file.

The cylinder is `ℝ × ℝ/4ℤ` with the static causality, `V` the strip of angles `(-1/2, 3)`, of length `7/2 < 4`.
`ChartReentryCylinder.reentry`: with `s = (0, 0)`, `r = (1/2, 0)`, `z = (11/4, 5/2)`, every hypothesis but the null
one holds, and `z ∈ J⁺(r) ∩ J⁺_V(s)` is not in `J⁺_V(r)`. A curve of `r` goes round the circle the other way.

## SCOPE (disclosed)

* The strip is an open set of a globally hyperbolic spacetime, not a boundary chart of an extension.
* That the circle is geodesic is proved here for the length `4` only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

namespace ChartReentryCylinder

private instance : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩

/-- The circle of length `4`. -/
abbrev Circ : Type := AddCircle (4 : ℝ)

/-- A circle is a geodesic space: the shortest arcs. -/
instance : GeodesicSpace Circ where
  exists_geodesic x y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    set δ : ℝ := b - a - round ((4 : ℝ)⁻¹ * (b - a)) * 4
    have hδ : |δ| ≤ 2 := by
      have h := abs_sub_round ((4 : ℝ)⁻¹ * (b - a))
      rw [abs_le] at h ⊢
      constructor <;> simp only [δ] <;> linarith [h.1, h.2]
    have hb : ((a + δ : ℝ) : Circ) = b := by
      have h4 : ((round ((4 : ℝ)⁻¹ * (b - a)) * 4 : ℝ) : Circ) = 0 := by
        rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
      rw [show a + δ = b - round ((4 : ℝ)⁻¹ * (b - a)) * 4 by simp only [δ]; ring, AddCircle.coe_sub, h4, sub_zero]
    have hn : ∀ x : ℝ, |x| ≤ 2 → ‖(x : Circ)‖ = |x| := fun x hx =>
      (AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (by norm_num)).2 (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)
    refine ⟨fun s => ((a + s * δ : ℝ) : Circ), by simp, by simpa using hb, fun s hs s' hs' => ?_⟩
    have h1 : dist ((a : ℝ) : Circ) (b : Circ) = |δ| := by
      rw [← hb, dist_comm, dist_eq_norm, ← AddCircle.coe_sub, add_sub_cancel_left, hn _ hδ]
    have h2 : |s - s'| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
    change dist _ _ = |s - s'| * dist ((a : ℝ) : Circ) (b : Circ)
    rw [h1, dist_eq_norm, ← AddCircle.coe_sub, show a + s * δ - (a + s' * δ) = (s - s') * δ by ring,
      hn _ (by rw [abs_mul]; nlinarith [abs_nonneg δ, abs_nonneg (s - s')]), abs_mul]

/-- The static closed cylinder `ℝ × Circ`. -/
noncomputable abbrev cyl : Causality (ℝ × Circ) := staticCausality Circ

/-- A strip of angles `(-1/2, 3)`, of length `7/2 < 4`. -/
def strip : Opens (ℝ × Circ) :=
  ⟨{p | p.2 ∈ ((↑) : ℝ → Circ) '' Ioo (-1 / 2 : ℝ) 3},
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage continuous_snd⟩

theorem mem_strip {p : ℝ × Circ} : p ∈ strip ↔ ∃ x ∈ Ioo (-1 / 2 : ℝ) 3, (x : Circ) = p.2 := Iff.rfl

/-- Two points of the strip at distance `< 1/2` have angles at that distance. -/
theorem abs_sub_eq {x y : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) 3) (hy : y ∈ Ioo (-1 / 2 : ℝ) 3)
    (h : dist (x : Circ) y < 1 / 2) : |x - y| = dist (x : Circ) y := by
  rw [dist_eq_norm, ← AddCircle.coe_sub] at h ⊢
  have hn : ∀ x : ℝ, |x| ≤ 2 → ‖(x : Circ)‖ = |x| := fun x hx =>
    (AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (by norm_num)).2 (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)
  by_cases h2 : |x - y| ≤ 2
  · exact (hn _ h2).symm
  exfalso
  rcases lt_abs.1 (not_le.1 h2) with h3 | h3
  · have h4 : ((x - y : ℝ) : Circ) = ((x - y - 4 : ℝ) : Circ) := by
      rw [AddCircle.coe_sub (4 : ℝ) (x - y) 4, AddCircle.coe_period, sub_zero]
    rw [h4, hn _ (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]), abs_lt] at h
    linarith [hx.1, hx.2, hy.1, hy.2, h.1]
  · have h4 : ((x - y : ℝ) : Circ) = ((x - y + 4 : ℝ) : Circ) := by
      rw [AddCircle.coe_add (4 : ℝ) (x - y) 4, AddCircle.coe_period, add_zero]
    rw [h4, hn _ (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]), abs_lt] at h
    linarith [hx.1, hx.2, hy.1, hy.2, h.2]

/-- **In the strip the angle is a function**: a causal curve of the strip moves the angle, in `(-1/2, 3)`,
by at most the time. -/
theorem abs_sub_le_of_le {p q : ℝ × Circ} (h : cyl.le strip p q) {x y : ℝ}
    (hx : x ∈ Ioo (-1 / 2 : ℝ) 3) (hy : y ∈ Ioo (-1 / 2 : ℝ) 3) (hxp : (x : Circ) = p.2)
    (hyq : (y : Circ) = q.2) : |x - y| ≤ q.1 - p.1 := by
  obtain ⟨hpq, γ, h0, h1, hγ⟩ := h
  have key : ∀ n : ℕ, ∀ t ∈ Icc p.1 q.1, ∀ t' ∈ Icc p.1 q.1, t ≤ t' → t' - t ≤ n * (1 / 4) →
      ∀ x ∈ Ioo (-1 / 2 : ℝ) 3, ∀ y ∈ Ioo (-1 / 2 : ℝ) 3, (x : Circ) = γ t → (y : Circ) = γ t' →
      |x - y| ≤ t' - t := by
    have hstep : ∀ t ∈ Icc p.1 q.1, ∀ t' ∈ Icc p.1 q.1, t ≤ t' → t' - t ≤ 1 / 4 →
        ∀ x ∈ Ioo (-1 / 2 : ℝ) 3, ∀ y ∈ Ioo (-1 / 2 : ℝ) 3, (x : Circ) = γ t → (y : Circ) = γ t' →
        |x - y| ≤ t' - t := by
      intro t ht t' ht' htt' hle x hx y hy hxt hyt
      have hd : dist (x : Circ) y ≤ t' - t := by
        rw [hxt, hyt]
        have := hγ.lip t ht t' ht'
        rwa [one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 htt')] at this
      rw [abs_sub_eq hx hy (by linarith)]
      exact hd
    intro n
    induction n with
    | zero =>
      intro t ht t' ht' htt' hle x hx y hy hxt hyt
      exact hstep t ht t' ht' htt' (by norm_num at hle; linarith) x hx y hy hxt hyt
    | succ n ih =>
      intro t ht t' ht' htt' hle x hx y hy hxt hyt
      push_cast at hle
      have hm : max t (t' - 1 / 4) ∈ Icc p.1 q.1 :=
        ⟨ht.1.trans (le_max_left _ _), max_le ht.2 (by linarith [ht'.2])⟩
      have hm' : max t (t' - 1 / 4) ≤ t' := max_le htt' (by linarith)
      obtain ⟨w, hw, hwm⟩ := mem_strip.1 (hγ.mem _ hm)
      have e1 := ih t ht _ hm (le_max_left _ _)
        (by rw [sub_le_iff_le_add]; exact max_le (by have := n.cast_nonneg (α := ℝ); linarith) (by linarith)) x hx w hw hxt hwm
      have e2 := hstep _ hm t' ht' hm' (by linarith [le_max_right t (t' - 1 / 4)]) w hw y hy hwm hyt
      have := abs_sub_le x w y
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((q.1 - p.1) * 4)
  exact key n p.1 ⟨le_rfl, hpq⟩ q.1 ⟨hpq, le_rfl⟩ hpq (by linarith) x hx y hy (hxp.trans h0.symm)
    (hyq.trans h1.symm)

/-- The origin `s`, the point `r` just above it, and the point `z` at angle `5/2`, just above the null line
of the strip from `s`. The other way round the circle, `z` is at distance `3/2` from the angle `0`. -/
def pS : ℝ × Circ := (0, ((0 : ℝ) : Circ))
/-- See `pS`. -/
noncomputable def pR : ℝ × Circ := (1 / 2, ((0 : ℝ) : Circ))
/-- See `pS`. -/
noncomputable def pZ : ℝ × Circ := (11 / 4, ((5 / 2 : ℝ) : Circ))

/-- A segment of slope `< 1` in the strip. -/
theorem lt_strip {a b x y : ℝ} (hab : a < b) (hx : x ∈ Ioo (-1 / 2 : ℝ) 3) (hy : y ∈ Ioo (-1 / 2 : ℝ) 3)
    (h : |y - x| < b - a) : cyl.lt strip (a, (x : Circ)) (b, (y : Circ)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨hab, |y - x| / (b - a), (div_lt_one hba).2 h,
    fun t => ((x + (t - a) / (b - a) * (y - x) : ℝ) : Circ), by simp, ?_, ⟨fun t ht t' ht' => ?_, fun t ht => ?_⟩⟩
  · simp [div_self hba.ne']
  · rw [dist_eq_norm, ← AddCircle.coe_sub]
    refine (QuotientAddGroup.norm_mk_le_norm).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, show x + (t - a) / (b - a) * (y - x) - (x + (t' - a) / (b - a) * (y - x)) =
      (y - x) / (b - a) * (t - t') by field_simp; ring, abs_mul, abs_div, abs_of_pos hba]
  · refine ⟨x + (t - a) / (b - a) * (y - x), ?_, rfl⟩
    have h1 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) hba.le
    have h2 : (t - a) / (b - a) ≤ 1 := (div_le_one hba).2 (by linarith [ht.2])
    have := (convex_Ioo (-1 / 2 : ℝ) 3) hx hy (sub_nonneg.2 h2) h1 (by ring)
    simp only [smul_eq_mul] at this
    convert this using 1
    ring

theorem closure_diamond_subset : closure (cyl.diamond strip pS pZ) ⊆ strip := by
  have hK : IsClosed ((univ : Set ℝ) ×ˢ (((↑) : ℝ → Circ) '' Icc (-1 / 8 : ℝ) (21 / 8))) :=
    isClosed_univ.prod (isCompact_Icc.image (AddCircle.continuous_mk' (4 : ℝ))).isClosed
  refine (closure_minimal (fun p hp => ?_) hK).trans ?_
  · obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hp
    obtain ⟨x, hx, hxp⟩ := mem_strip.1 (cyl.le_mem_right h1)
    have e1 := abs_le.1 (abs_sub_le_of_le h1 ⟨by norm_num, by norm_num⟩ hx rfl hxp)
    have e2 := abs_le.1 (abs_sub_le_of_le h2 hx ⟨by norm_num, by norm_num⟩ hxp rfl)
    simp only [pS, pZ] at e1 e2
    exact ⟨mem_univ _, x, ⟨by linarith [e1.1, e1.2, e2.1, e2.2], by linarith [e1.1, e1.2, e2.1, e2.2]⟩, hxp⟩
  · rintro p ⟨-, x, hx, hxp⟩
    exact ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hxp⟩

/-- **Without the null hypothesis the statement for an open `V` is false.** On the static closed cylinder, with the strip
for `V`, all the other hypotheses of `GloballyHyperbolicOn.Jplus_inter_subset_of_disjoint_null` hold (even
`s ≪_V r`, `r ≪ z` and `s ≪_V z`), and `z ∈ J⁺(r) ∩ J⁺_V(s)` is not in `J⁺_V(r)`: the future of `r` leaves the
strip, goes round the circle, and comes back in the future of `s`. So both null hypotheses fail. -/
theorem reentry :
    cyl.GloballyHyperbolicOn ⊤ ∧ cyl.TarentinOn ⊤ ∧ cyl.CausallyArcConnectedOn ⊤ ∧ cyl.PushUpOn ⊤ ∧
      cyl.lt strip pS pR ∧ closure (cyl.diamond strip pS pZ) ⊆ strip ∧
      cyl.lt ⊤ pR pZ ∧ cyl.lt strip pS pZ ∧ ¬ cyl.le strip pR pZ ∧
      ¬ Disjoint (cyl.Jplus strip {pS} \ cyl.Iplus strip {pS}) (cyl.Jplus ⊤ {pR} \ cyl.Iplus ⊤ {pR}) ∧
      ¬ ∀ x, cyl.le strip pS x → cyl.lt ⊤ pS x → cyl.lt strip pS x := by
  have hG : cyl.GloballyHyperbolicOn ⊤ := Causality.globallyHyperbolicOn_top.2 staticCausality.globallyHyperbolic
  have hT : cyl.TarentinOn ⊤ := Causality.tarentinOn_top.2 staticCausality.tarentin
  have hC : cyl.CausallyArcConnectedOn ⊤ := staticCausality.causallyArcConnected
  have hP : cyl.PushUpOn ⊤ := staticCausality.pushUpOn ⊤
  have h0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have h5 : (5 / 2 : ℝ) ∈ Ioo (-1 / 2 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have hsr : cyl.lt strip pS pR := lt_strip (by norm_num) h0 h0 (by norm_num)
  have hsz : cyl.lt strip pS pZ := lt_strip (by norm_num) h0 h5 (by rw [abs_of_pos] <;> norm_num)
  have hrz : cyl.lt ⊤ pR pZ := by
    rw [staticCausality.lt_top_iff]
    have h4 : ((5 / 2 : ℝ) : Circ) = ((-(3 / 2) : ℝ) : Circ) := by
      rw [show (5 / 2 : ℝ) = -(3 / 2) + 4 by norm_num, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    change dist ((0 : ℝ) : Circ) ((5 / 2 : ℝ) : Circ) < 11 / 4 - 1 / 2
    rw [h4, dist_eq_norm, ← AddCircle.coe_sub]
    refine (QuotientAddGroup.norm_mk_le_norm).trans_lt ?_
    rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num
  have hn : ¬ cyl.le strip pR pZ := fun h => by
    have := (abs_le.1 (abs_sub_le_of_le h h0 h5 rfl rfl)).1
    simp only [pR, pZ] at this
    norm_num at this
  have hdis : ¬ Disjoint (cyl.Jplus strip {pS} \ cyl.Iplus strip {pS}) (cyl.Jplus ⊤ {pR} \ cyl.Iplus ⊤ {pR}) :=
    fun h => hn (Precausality.mem_Jplus_singleton.1 (hG.Jplus_inter_subset_of_disjoint_null hT hC hP le_top
      (cyl.le_mono le_top (cyl.le_of_lt hsr)) (A := {pZ})
      (by rintro _ rfl; exact closure_diamond_subset) h
      ⟨⟨Precausality.mem_Jplus_singleton.2 (cyl.le_of_lt hrz),
        Precausality.mem_Jplus_singleton.2 (cyl.le_of_lt hsz)⟩, rfl⟩))
  exact ⟨hG, hT, hC, hP, hsr, closure_diamond_subset, hrz, hsz, hn, hdis, fun h =>
    hdis (Causality.disjoint_null_of_lt_imp hP (cyl.lt_mono le_top hsr) h)⟩

end ChartReentryCylinder

end Causal
