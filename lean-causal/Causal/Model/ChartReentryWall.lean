import Causal.ChartReentry
import Causal.Static

/-!
# The abstract form of Sbierski 2312.07443, Prop 2.6, is false without the compactness: the plane off a wall

Programme target `T-abs-chart-reentry`, the second counterexample. No label is marked. A model file.

`V` is the plane `ℝ^{1,1}` without the closed half-line `{t = 1, x ≤ 3/4}`. `ChartReentryWall.reentry`: with
`s = (0, 0)`, `r = (1/2, 0)`, `z = (2, 0)`, every hypothesis but the relative compactness of `J_V(s, z)` in `V`
holds, the chronological one included, and `z ∈ J⁺(r) ∩ J⁺_V(s)` is not in `J⁺_V(r)`.

## SCOPE (disclosed)

* `V` is an open set of the plane, not a boundary chart of an extension.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

namespace ChartReentryWall

/-- The plane `ℝ^{1,1}`. -/
noncomputable abbrev plane : Causality (ℝ × ℝ) := staticCausality ℝ

/-- The plane without the wall `{t = 1, x ≤ 3/4}`. -/
def offWall : Opens (ℝ × ℝ) := ⟨{p | p.1 ≠ 1 ∨ 3 / 4 < p.2},
  (isOpen_ne_fun continuous_fst continuous_const).union (isOpen_lt continuous_const continuous_snd)⟩

theorem mem_offWall {p : ℝ × ℝ} : p ∈ offWall ↔ p.1 ≠ 1 ∨ 3 / 4 < p.2 := Iff.rfl

/-- The segment from `(a, x)` to `(b, y)` is a static curve of slope `|y - x| / (b - a)`. -/
theorem staticCurve_segment {a b x y : ℝ} (hab : a < b)
    (hV : ∀ τ ∈ Icc a b, (τ, x + (τ - a) / (b - a) * (y - x)) ∈ offWall) :
    StaticCurve (|y - x| / (b - a)) (offWall : Set (ℝ × ℝ))
      (fun τ => x + (τ - a) / (b - a) * (y - x)) a b := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨fun t _ t' _ => le_of_eq ?_, hV⟩
  rw [Real.dist_eq, show x + (t - a) / (b - a) * (y - x) - (x + (t' - a) / (b - a) * (y - x)) =
    (y - x) / (b - a) * (t - t') by field_simp; ring, abs_mul, abs_div, abs_of_pos hba]

theorem le_segment {a b x y : ℝ} (hab : a < b) (h : |y - x| ≤ b - a)
    (hV : ∀ τ ∈ Icc a b, (τ, x + (τ - a) / (b - a) * (y - x)) ∈ offWall) :
    plane.le offWall (a, x) (b, y) :=
  ⟨hab.le, _, by simp, by simp [div_self (sub_pos.2 hab).ne'],
    (staticCurve_segment hab hV).mono ((div_le_one (sub_pos.2 hab)).2 h)⟩

theorem lt_segment {a b x y : ℝ} (hab : a < b) (h : |y - x| < b - a)
    (hV : ∀ τ ∈ Icc a b, (τ, x + (τ - a) / (b - a) * (y - x)) ∈ offWall) :
    plane.lt offWall (a, x) (b, y) :=
  ⟨hab, _, (div_lt_one (sub_pos.2 hab)).2 h, _, by simp, by simp [div_self (sub_pos.2 hab).ne'],
    staticCurve_segment hab hV⟩

/-- From below the wall to a point of its level, through the gap. -/
theorem lt_gap {a x y : ℝ} (ha : a < 1) (h : |y - x| < 1 - a) (hy : 3 / 4 < y) :
    plane.lt offWall (a, x) (1, y) :=
  lt_segment ha h fun τ hτ => by
    rcases hτ.2.eq_or_lt with h1 | h1
    · exact Or.inr (by rw [h1, div_self (sub_pos.2 ha).ne']; simpa using hy)
    · exact Or.inl h1.ne

/-- From the level of the wall, in the gap, upwards. -/
theorem le_above {b x y : ℝ} (hb : 1 < b) (h : |y - x| ≤ b - 1) (hx : 3 / 4 < x) :
    plane.le offWall (1, x) (b, y) :=
  le_segment hb h fun τ hτ => by
    rcases hτ.1.eq_or_lt with h1 | h1
    · exact Or.inr (by simpa [← h1] using hx)
    · exact Or.inl h1.ne'

/-- Off the wall, `≤` and `≪` of the plane from `s = (0, 0)` give `≪` off the wall. -/
theorem lt_of_le_of_lt_top {q : ℝ × ℝ} (h : plane.le offWall (0, 0) q) (h' : plane.lt ⊤ (0, 0) q) :
    plane.lt offWall (0, 0) q := by
  obtain ⟨t, x⟩ := q
  rw [staticCausality.lt_top_iff] at h'
  simp only [Real.dist_eq, zero_sub, abs_neg, sub_zero] at h'
  have ht : 0 < t := (abs_nonneg x).trans_lt h'
  rcases lt_or_ge t 1 with h1 | h1
  · exact lt_segment ht (by simpa using h') fun τ hτ => Or.inl (hτ.2.trans_lt h1).ne
  rcases h1.eq_or_lt with rfl | h1
  · have hx : 3 / 4 < x := (mem_offWall.1 (plane.le_mem_right h)).resolve_left fun h => h rfl
    exact lt_gap zero_lt_one (by simpa using h') hx
  -- the curve crosses the level of the wall in the gap
  obtain ⟨-, γ, h0, hγ1, hγ⟩ := h
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) t := ⟨zero_le_one, h1.le⟩
  have hgap : 3 / 4 < γ 1 := (mem_offWall.1 (hγ.mem 1 m1)).resolve_left fun h => h rfl
  have e1 := hγ.lip 0 ⟨le_rfl, ht.le⟩ 1 m1
  have e2 := hγ.lip 1 m1 t ⟨ht.le, le_rfl⟩
  simp only at h0 hγ1
  rw [h0, Real.dist_eq, one_mul] at e1
  rw [hγ1, Real.dist_eq, one_mul, abs_sub_comm 1 t, abs_of_pos (sub_pos.2 h1)] at e2
  norm_num at e1
  obtain ⟨e1, e1'⟩ := abs_le.1 e1
  obtain ⟨e2, e2'⟩ := abs_le.1 e2
  obtain ⟨-, h'⟩ := abs_lt.1 h'
  -- a point of the gap strictly nearer to the axis
  set y := min (γ 1) (max (7 / 8) (1 - (t - x) / 2))
  have hy1 : y < 1 := (min_le_right _ _).trans_lt (max_lt (by norm_num) (by linarith))
  have hy2 : 3 / 4 < y := lt_min hgap ((by norm_num : (3 / 4 : ℝ) < 7 / 8).trans_le (le_max_left _ _))
  have hy3 : x - y ≤ t - 1 := by
    rcases min_choice (γ 1) (max (7 / 8) (1 - (t - x) / 2)) with h | h
    · simp only [y, h]; linarith
    · have := le_max_right (7 / 8) (1 - (t - x) / 2)
      simp only [y, h]; linarith
  have hy4 : y - x ≤ t - 1 := by linarith [min_le_left (γ 1) (max (7 / 8) (1 - (t - x) / 2))]
  exact ((staticCausality.pushUpOn offWall) offWall le_rfl).1
    (lt_gap zero_lt_one (by rw [sub_zero, sub_zero, abs_of_pos (by linarith)]; exact hy1) hy2)
    (le_above h1 (abs_le.2 ⟨by linarith, hy3⟩) hy2)

/-- **Without the relative compactness the statement for an open `V` is false.** In the plane, off the wall
`{t = 1, x ≤ 3/4}`, with `s = (0, 0)`, `r = (1/2, 0)`, `z = (2, 0)`: every point of `J⁺_V(s)` in `I⁺(s)` is in
`I⁺_V(s)`, `s ≪_V r`, `r ≪ z` and `s ≤_V z`, but not `r ≤_V z`. The closure of `J_V(s, z)` meets the wall. -/
theorem reentry :
    plane.GloballyHyperbolicOn ⊤ ∧ plane.TarentinOn ⊤ ∧ plane.CausallyArcConnectedOn ⊤ ∧ plane.PushUpOn ⊤ ∧
      plane.lt offWall (0, 0) (1 / 2, 0) ∧
      (∀ x, plane.le offWall (0, 0) x → plane.lt ⊤ (0, 0) x → plane.lt offWall (0, 0) x) ∧
      plane.lt ⊤ (1 / 2, 0) (2, 0) ∧ plane.le offWall (0, 0) (2, 0) ∧ ¬ plane.le offWall (1 / 2, 0) (2, 0) ∧
      ¬ closure (plane.diamond offWall (0, 0) (2, 0)) ⊆ offWall := by
  have hG : plane.GloballyHyperbolicOn ⊤ :=
    Causality.globallyHyperbolicOn_top.2 staticCausality.globallyHyperbolic
  have hT : plane.TarentinOn ⊤ := Causality.tarentinOn_top.2 staticCausality.tarentin
  have hC : plane.CausallyArcConnectedOn ⊤ := staticCausality.causallyArcConnected
  have hP : plane.PushUpOn ⊤ := staticCausality.pushUpOn ⊤
  have hsr : plane.lt offWall (0, 0) (1 / 2, 0) := lt_segment (by norm_num) (by norm_num) fun τ hτ =>
    Or.inl (by have := hτ.2; intro h; simp only at h; linarith)
  have hnull : ∀ x, plane.le offWall (0, 0) x → plane.lt ⊤ (0, 0) x → plane.lt offWall (0, 0) x :=
    fun _ => lt_of_le_of_lt_top
  have hrz : plane.lt ⊤ (1 / 2, 0) (2, 0) := by
    rw [staticCausality.lt_top_iff]; norm_num
  have hsz : plane.le offWall (0, 0) (2, 0) := plane.le_trans
    (plane.le_of_lt (lt_gap (y := 7 / 8) zero_lt_one (by rw [abs_of_pos] <;> norm_num) (by norm_num)))
    (le_above (by norm_num) (by rw [abs_of_neg] <;> norm_num) (by norm_num))
  have hn : ¬ plane.le offWall (1 / 2, 0) (2, 0) := by
    rintro ⟨-, γ, h0, -, hγ⟩
    have m1 : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hgap : 3 / 4 < γ 1 := (mem_offWall.1 (hγ.mem 1 m1)).resolve_left fun h => h rfl
    have e1 := hγ.lip (1 / 2) ⟨le_rfl, by norm_num⟩ 1 m1
    simp only at h0
    rw [h0, Real.dist_eq] at e1
    have := (abs_le.1 e1).1
    norm_num at this
    linarith
  refine ⟨hG, hT, hC, hP, hsr, hnull, hrz, hsz, hn, fun hcl => hn (Precausality.mem_Jplus_singleton.1
    (hG.Jplus_inter_subset_of_lt_imp hT hC hP le_top (plane.lt_mono le_top hsr) (A := {(2, 0)})
      (by rintro _ rfl; exact hcl) hnull ⟨⟨Precausality.mem_Jplus_singleton.2 (plane.le_of_lt hrz),
        Precausality.mem_Jplus_singleton.2 hsz⟩, rfl⟩))⟩

end ChartReentryWall

end Causal
