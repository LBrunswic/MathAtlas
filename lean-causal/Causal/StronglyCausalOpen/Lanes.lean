import Causal.StronglyCausalOpen
import Causal.GHWithoutTarentin
import Causal.FutureOneConnectedVacuous
import Causal.Ladder.Rules

/-!
# Strongly causal without an open causally convex basis: the lanes

Programme target `T-abs-strongly-causal-open-separation` (`programme/roadmap.toml`; layer 1: ETT-layer
imports, no model, no metric notion in a statement). **No label is marked.** It settles the pair
`strongly_causal → strongly_causal_open` of the causality ladder, by a counterexample.

> Strongly causal without an open causally convex basis: a causality of arcs on a second countable
> metrizable space which is strongly causal (DEC-7) and not strongly causal in the open form.
> (`programme/roadmap.toml`, title)

## The space

`laneCausality` is a causality of arcs (`Causal.arcCausality`: `≪` empty, it glues) on the whole plane
`ℝ²`. With `ρ_n = 2⁻ⁿ`, `ε_i = 1/(i+1)`, the arc `(n, j, i)` runs along the lane `y = ρ_n` from
`(0, ρ_n)` to `((j+1)ρ_n, ρ_n)`, up to the landing `((j+1)ρ_n, 5ρ_n/4)`, and back to
`(jρ_n, (5+ε_i)ρ_n/4)`, which tends to the previous landing `(jρ_n, 5ρ_n/4)` as `i → ∞`.

* **Coherent** (`laneArc_coherent`): the strips `[ρ_n, 3ρ_n/2]` are disjoint, and in a strip the arcs form
  a tree. So `≤` is an order with compact diamonds: globally hyperbolic.
* **Strongly causal** (`laneCausality_stronglyCausal`): between two of its points an arc exceeds both
  their abscissas by at most `ρ_n`, and only if it rises by at least `ρ_n/4` from one to the other.
* **Not in the open form** (`laneCausality_not_stronglyCausalOpen`): an open causally convex set with
  `(jρ_n, ρ_n)` and the landing over it contains an end `(jρ_n, (5+ε_i)ρ_n/4)`, hence the next point of
  the lane and its landing (`laneCausality_step`). Starting near the origin it reaches `x = 1`.
* **A time function** (`laneCausality_hasTimeFunction`): `Φ(y)/(1 + |x|)`, with `Φ` negative on the lanes
  and positive at the landings.
* **`laneCausality_separates`**: one conjoined theorem, with all the nodes of the causality sort.

## Hypothesis checklist

| target | here |
|---|---|
| second countable, metrizable | ✓ the plane `ℝ²`: also locally compact and connected |
| a causality of arcs, `≪` empty | ✓ `arcCausality` |
| two parallel lines `w`, `w′`, arcs `a_i → w(n, j+1) → b_i` and `a_i → w′(n, j+1) → b_i` | ⚠ changed: the lane is itself an arc, the points `a_i` are replaced by `w(n, j)`, and `w′(n, j+1)` follows `w(n, j+1)` on one arc; so the arcs are coherent |
| polygonal lines up to distance `1` | ⚠ changed: the lanes are infinite |

## SCOPE (disclosed)

* `≪` is empty, so every statement on `≪` holds or fails for that reason.
* The lanes are not causally open in the future. Whether `strongly_causal ∧ causally_open_future` gives
  `strongly_causal_open` is not settled here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

/-! ## 1. The profile of an arc -/

/-- The parameter at which the arc `j` leaves the lane, `(j + 1) / (j + 2)`. -/
noncomputable def laneTau (j : ℕ) : ℝ := ((j : ℝ) + 1) / ((j : ℝ) + 2)

/-- The abscissa along the lane: `s / (1 - s)` until it is `j + 1`. -/
noncomputable def laneA (j : ℕ) (s : ℝ) : ℝ :=
  min (clampUnit s) (laneTau j) / (1 - min (clampUnit s) (laneTau j))

/-- The rise, from `0` to `1` after the lane. -/
noncomputable def laneB (j : ℕ) (s : ℝ) : ℝ := clampUnit (2 * ((j : ℝ) + 2) * (s - laneTau j))

/-- The way back, from `0` to `1` after the rise. -/
noncomputable def laneV (j : ℕ) (s : ℝ) : ℝ := clampUnit (2 * ((j : ℝ) + 2) * (s - laneTau j) - 1)

section Profile

variable {j : ℕ} {s t : ℝ}

theorem clampUnit_nonneg (t : ℝ) : 0 ≤ clampUnit t := le_max_left _ _

theorem clampUnit_le_one (t : ℝ) : clampUnit t ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem laneTau_pos (j : ℕ) : 0 < laneTau j := by unfold laneTau; positivity

theorem one_sub_laneTau (j : ℕ) : 1 - laneTau j = 1 / ((j : ℝ) + 2) := by
  unfold laneTau; field_simp; ring

theorem laneTau_lt_one (j : ℕ) : laneTau j < 1 := by
  have h : 0 < 1 / ((j : ℝ) + 2) := by positivity
  linarith [one_sub_laneTau j]

theorem laneTau_div (j : ℕ) : laneTau j / (1 - laneTau j) = (j : ℝ) + 1 := by
  rw [one_sub_laneTau]; unfold laneTau; field_simp

theorem div_one_sub_lt {x y : ℝ} (hxy : x < y) (hy : y < 1) : x / (1 - x) < y / (1 - y) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem div_one_sub_le {x y : ℝ} (hxy : x ≤ y) (hy : y < 1) : x / (1 - x) ≤ y / (1 - y) := by
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  · exact (div_one_sub_lt h hy).le

theorem min_laneTau_lt_one : min (clampUnit s) (laneTau j) < 1 :=
  (min_le_right _ _).trans_lt (laneTau_lt_one j)

theorem monotone_laneA (j : ℕ) : Monotone (laneA j) := fun _ _ h =>
  div_one_sub_le (min_le_min (monotone_clampUnit h) le_rfl) min_laneTau_lt_one

theorem monotone_laneB (j : ℕ) : Monotone (laneB j) := fun s t h =>
  monotone_clampUnit (by
    have : 0 ≤ 2 * ((j : ℝ) + 2) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this)

theorem monotone_laneV (j : ℕ) : Monotone (laneV j) := fun s t h =>
  monotone_clampUnit (by
    have : 0 ≤ 2 * ((j : ℝ) + 2) := by positivity
    have := mul_le_mul_of_nonneg_left (show s - laneTau j ≤ t - laneTau j by linarith) this
    linarith)

theorem laneA_nonneg : 0 ≤ laneA j s :=
  div_nonneg (le_min (clampUnit_nonneg s) (laneTau_pos j).le)
    (by linarith [min_laneTau_lt_one (j := j) (s := s)])

theorem laneA_le : laneA j s ≤ (j : ℝ) + 1 := by
  rw [← laneTau_div]; exact div_one_sub_le (min_le_right _ _) (laneTau_lt_one j)

theorem laneB_nonneg : 0 ≤ laneB j s := clampUnit_nonneg _
theorem laneB_le_one : laneB j s ≤ 1 := clampUnit_le_one _
theorem laneV_nonneg : 0 ≤ laneV j s := clampUnit_nonneg _
theorem laneV_le_one : laneV j s ≤ 1 := clampUnit_le_one _

theorem laneTau_lt_of_laneB_pos (h : 0 < laneB j s) : laneTau j < s := by
  by_contra hs
  push Not at hs
  have h0 : 2 * ((j : ℝ) + 2) * (s - laneTau j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have : laneB j s = 0 := max_eq_left ((min_le_left _ _).trans h0)
  linarith

/-- Off the lane the abscissa `A` is `j + 1`. -/
theorem laneA_eq_of_lt (h : laneTau j ≤ s) : laneA j s = (j : ℝ) + 1 := by
  have h1 : laneTau j ≤ clampUnit s := le_max_of_le_right (le_min h (laneTau_lt_one j).le)
  unfold laneA; rw [min_eq_right h1, laneTau_div]

theorem laneA_eq_of_laneB_pos (h : 0 < laneB j s) : laneA j s = (j : ℝ) + 1 :=
  laneA_eq_of_lt (laneTau_lt_of_laneB_pos h).le

/-- On the way back the rise is over. -/
theorem laneB_eq_one_of_laneV_pos (h : 0 < laneV j s) : laneB j s = 1 := by
  have h1 : 1 ≤ 2 * ((j : ℝ) + 2) * (s - laneTau j) := by
    by_contra hn
    push Not at hn
    have : laneV j s = 0 := max_eq_left ((min_le_left _ _).trans (by linarith))
    linarith
  unfold laneB clampUnit
  rw [min_eq_right h1, max_eq_right zero_le_one]

theorem laneA_of_le (h0 : 0 ≤ s) (h : s ≤ laneTau j) : laneA j s = s / (1 - s) := by
  unfold laneA
  rw [clampUnit_of_mem ⟨h0, h.trans (laneTau_lt_one j).le⟩, min_eq_left h]

/-- After the lane, `B + V` is affine in the parameter. -/
theorem laneB_add_laneV (h : laneTau j ≤ s) (h1 : s ≤ 1) :
    laneB j s + laneV j s = 2 * ((j : ℝ) + 2) * (s - laneTau j) := by
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have h0 : 0 ≤ 2 * ((j : ℝ) + 2) * (s - laneTau j) := mul_nonneg (by positivity) (by linarith)
  have h2 : 2 * ((j : ℝ) + 2) * (s - laneTau j) ≤ 2 := by
    have : ((j : ℝ) + 2) * (1 - laneTau j) = 1 := by rw [one_sub_laneTau]; field_simp
    nlinarith
  unfold laneB laneV
  set u := 2 * ((j : ℝ) + 2) * (s - laneTau j)
  rcases le_total u 1 with hu | hu
  · rw [clampUnit_of_mem ⟨h0, hu⟩]
    have : clampUnit (u - 1) = 0 := max_eq_left ((min_le_left _ _).trans (by linarith))
    rw [this, add_zero]
  · rw [clampUnit_of_mem (t := u - 1) ⟨by linarith, by linarith⟩]
    have : clampUnit u = 1 := by
      unfold clampUnit; rw [min_eq_right hu, max_eq_right zero_le_one]
    rw [this]; ring

theorem laneB_eq_zero_of_le (h : s ≤ laneTau j) : laneB j s = 0 :=
  le_antisymm (not_lt.1 fun hp => absurd h (not_le.2 (laneTau_lt_of_laneB_pos hp))) laneB_nonneg

theorem laneV_eq_zero_of_laneB_lt (h : laneB j s < 1) : laneV j s = 0 :=
  le_antisymm (not_lt.1 fun hp => h.ne (laneB_eq_one_of_laneV_pos hp)) laneV_nonneg

theorem le_laneTau_of_laneB_eq_zero (h1 : s ≤ 1) (h : laneB j s = 0) : s ≤ laneTau j := by
  by_contra hs
  push Not at hs
  have h2 := laneB_add_laneV hs.le h1
  rw [h, laneV_eq_zero_of_laneB_lt (by rw [h]; exact zero_lt_one)] at h2
  have : 0 < 2 * ((j : ℝ) + 2) * (s - laneTau j) := mul_pos (by positivity) (by linarith)
  linarith

/-- The profile moves strictly: along the lane the abscissa, after it `B + V`. -/
theorem lane_strict (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    (laneB j t = 0 ∧ laneA j s < laneA j t) ∨
      (0 < laneB j t ∧ laneB j s + laneV j s < laneB j t + laneV j t) := by
  rcases laneB_nonneg (j := j) (s := t) |>.eq_or_lt with h | h
  · left
    have ht' := le_laneTau_of_laneB_eq_zero ht h.symm
    refine ⟨h.symm, ?_⟩
    rw [laneA_of_le hs (hst.le.trans ht'), laneA_of_le (hs.trans hst.le) ht']
    exact div_one_sub_lt hst (ht'.trans_lt (laneTau_lt_one j))
  · right
    refine ⟨h, ?_⟩
    have ht' := laneTau_lt_of_laneB_pos h
    rcases le_total s (laneTau j) with hs' | hs'
    · have e := laneB_eq_zero_of_le hs'
      rw [e, laneV_eq_zero_of_laneB_lt (by rw [e]; exact zero_lt_one), add_zero]
      linarith [laneV_nonneg (j := j) (s := t)]
    · rw [laneB_add_laneV hs' (hst.le.trans ht), laneB_add_laneV ht'.le ht]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem continuous_laneA (j : ℕ) : Continuous (laneA j) := by
  have h : Continuous fun s => min (clampUnit s) (laneTau j) :=
    continuous_clampUnit.min continuous_const
  exact h.div (continuous_const.sub h) fun s => by
    have := min_laneTau_lt_one (j := j) (s := s)
    intro h0; linarith

theorem continuous_laneB (j : ℕ) : Continuous (laneB j) := continuous_clampUnit.comp (by fun_prop)
theorem continuous_laneV (j : ℕ) : Continuous (laneV j) := continuous_clampUnit.comp (by fun_prop)

end Profile

/-! ## 2. The arcs in the plane -/

/-- The scale of the stage `n`. -/
noncomputable def laneRho (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem laneRho_pos (n : ℕ) : 0 < laneRho n := by unfold laneRho; positivity

theorem laneRho_le_half {n m : ℕ} (h : n < m) : laneRho m ≤ laneRho n / 2 := by
  have : laneRho m ≤ laneRho (n + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have e : laneRho (n + 1) = laneRho n / 2 := by unfold laneRho; rw [pow_succ]; ring
  linarith

/-- The abscissa of the arc, in units of the scale. -/
noncomputable def laneX (j : ℕ) (s : ℝ) : ℝ := laneA j s - laneV j s

/-- The ordinate of the arc, in units of the scale. -/
noncomputable def laneY (j i : ℕ) (s : ℝ) : ℝ := 1 + laneB j s / 4 + combEps i * laneV j s / 4

/-- **The arc `(n, j, i)`**: along the lane `y = ρ_n` from `(0, ρ_n)` to `((j+1)ρ_n, ρ_n)`, up to
`((j+1)ρ_n, 5ρ_n/4)`, and back to `(jρ_n, (5 + ε_i)ρ_n/4)`, near the landing `(jρ_n, 5ρ_n/4)`. -/
noncomputable def laneArc (k : ℕ × ℕ × ℕ) (s : ℝ) : ℝ × ℝ :=
  (laneRho k.1 * laneX k.2.1 s, laneRho k.1 * laneY k.2.1 k.2.2 s)

theorem continuous_laneArc (k : ℕ × ℕ × ℕ) : Continuous (laneArc k) := by
  have h1 := continuous_laneA k.2.1
  have h2 := continuous_laneB k.2.1
  have h3 := continuous_laneV k.2.1
  unfold laneArc laneX laneY
  exact (continuous_const.mul (h1.sub h3)).prodMk (continuous_const.mul
    ((continuous_const.add (h2.div_const 4)).add ((continuous_const.mul h3).div_const 4)))

section Shape

variable {n j i : ℕ} {s r t : ℝ}

theorem one_le_laneY : 1 ≤ laneY j i s := by
  have h1 := laneB_nonneg (j := j) (s := s)
  have h2 := mul_nonneg (combEps_pos i).le (laneV_nonneg (j := j) (s := s))
  unfold laneY; linarith

theorem laneY_le : laneY j i s ≤ 3 / 2 := by
  have h1 := laneB_le_one (j := j) (s := s)
  have h2 := mul_le_one₀ (combEps_le_one i) (laneV_nonneg (j := j) (s := s)) laneV_le_one
  unfold laneY; linarith

theorem monotone_laneY (j i : ℕ) : Monotone (laneY j i) := fun s t h => by
  have h1 := monotone_laneB j h
  have h2 := mul_le_mul_of_nonneg_left (monotone_laneV j h) (combEps_pos i).le
  unfold laneY; linarith

/-- Between two points of an arc the abscissa is at least the smaller one. -/
theorem min_le_laneX (hsr : s ≤ r) (hrt : r ≤ t) : min (laneX j s) (laneX j t) ≤ laneX j r := by
  rcases (laneV_nonneg (j := j) (s := r)).eq_or_lt with h | h
  · refine (min_le_left _ _).trans ?_
    unfold laneX
    linarith [monotone_laneA j hsr, laneV_nonneg (j := j) (s := s)]
  · refine (min_le_right _ _).trans ?_
    have e := laneA_eq_of_laneB_pos (j := j) (s := r)
      (by rw [laneB_eq_one_of_laneV_pos h]; exact zero_lt_one)
    unfold laneX
    linarith [laneA_le (j := j) (s := t), monotone_laneV j hrt]

/-- … and it exceeds the later one by one step at most. -/
theorem laneX_le_add_one (hrt : r ≤ t) : laneX j r ≤ laneX j t + 1 := by
  unfold laneX
  linarith [monotone_laneA j hrt, laneV_nonneg (j := j) (s := r), laneV_le_one (j := j) (s := t)]

/-- … and it does not exceed the larger one unless the arc rises by `1/4`. -/
theorem laneX_le_max (hsr : s ≤ r) (hrt : r ≤ t) (h : laneY j i t - laneY j i s < 1 / 4) :
    laneX j r ≤ max (laneX j s) (laneX j t) := by
  rcases (laneV_nonneg (j := j) (s := t)).eq_or_lt with hV | hV
  · refine le_max_of_le_right ?_
    unfold laneX
    linarith [monotone_laneA j hrt, laneV_nonneg (j := j) (s := r)]
  · refine le_max_of_le_left ?_
    have hBt := laneB_eq_one_of_laneV_pos hV
    have hBs : 0 < laneB j s := by
      by_contra hn
      have h0 : laneB j s = 0 := le_antisymm (not_lt.1 hn) laneB_nonneg
      have hVs := laneV_eq_zero_of_laneB_lt (j := j) (s := s) (by rw [h0]; exact zero_lt_one)
      have := mul_nonneg (combEps_pos i).le hV.le
      unfold laneY at h
      rw [hBt, h0, hVs] at h
      linarith
    unfold laneX
    rw [laneA_eq_of_laneB_pos hBs]
    linarith [laneA_le (j := j) (s := r), monotone_laneV j hsr]

theorem laneArc_snd_mem (k : ℕ × ℕ × ℕ) (s : ℝ) :
    laneRho k.1 ≤ (laneArc k s).2 ∧ (laneArc k s).2 ≤ 3 / 2 * laneRho k.1 := by
  have h := laneRho_pos k.1
  constructor
  · show laneRho k.1 ≤ laneRho k.1 * laneY k.2.1 k.2.2 s
    nlinarith [one_le_laneY (j := k.2.1) (i := k.2.2) (s := s)]
  · show laneRho k.1 * laneY k.2.1 k.2.2 s ≤ 3 / 2 * laneRho k.1
    nlinarith [laneY_le (j := k.2.1) (i := k.2.2) (s := s)]

end Shape

theorem combEps_injective : Function.Injective combEps := combEps_strictAnti.injective

/-- **The arcs are coherent**: two arcs through one point reach it at the same parameter and agree
before it. The lanes `n` lie in the disjoint strips `[ρ_n, 3ρ_n/2]`; in a strip the arcs form a tree
with trunk the lane. -/
theorem laneArc_coherent : ArcCoherent laneArc := by
  rintro ⟨n, j, i⟩ ⟨n', j', i'⟩ s s' hs hs' h
  -- the stage
  obtain rfl : n = n' := by
    have h1 := laneArc_snd_mem (n, j, i) s
    have h2 := laneArc_snd_mem (n', j', i') s'
    rw [h] at h1
    simp only at h1 h2
    rcases lt_trichotomy n n' with hl | hl | hl
    · linarith [laneRho_le_half hl, laneRho_pos n]
    · exact hl
    · linarith [laneRho_le_half hl, laneRho_pos n']
  have hρ := (laneRho_pos n).ne'
  have hx : laneX j s = laneX j' s' := mul_left_cancel₀ hρ (congrArg Prod.fst h)
  have hy : laneY j i s = laneY j' i' s' := mul_left_cancel₀ hρ (congrArg Prod.snd h)
  have hε := combEps_pos i
  have hε' := combEps_pos i'
  have n1 := laneB_nonneg (j := j) (s := s)
  have n2 := laneB_nonneg (j := j') (s := s')
  have n3 := laneV_nonneg (j := j) (s := s)
  have n4 := laneV_nonneg (j := j') (s := s')
  have n5 := laneB_le_one (j := j) (s := s)
  have n6 := laneB_le_one (j := j') (s := s')
  have p1 := mul_nonneg hε.le n3
  have p2 := mul_nonneg hε'.le n4
  unfold laneX at hx
  unfold laneY at hy
  rcases n3.eq_or_lt with hV | hV
  · -- not on the way back: `V = 0`, then `V' = 0`
    have hV' : laneV j' s' = 0 := by
      by_contra hne
      have hp : 0 < laneV j' s' := lt_of_le_of_ne n4 (Ne.symm hne)
      have := mul_pos hε' hp
      rw [laneB_eq_one_of_laneV_pos hp, ← hV] at hy
      linarith
    rw [← hV, hV'] at hx hy
    have hB : laneB j s = laneB j' s' := by linarith
    have hA : laneA j s = laneA j' s' := by linarith
    rcases n1.eq_or_lt with h0 | h0
    · -- on the lane
      have l1 := le_laneTau_of_laneB_eq_zero hs.2 h0.symm
      have l2 := le_laneTau_of_laneB_eq_zero hs'.2 (hB ▸ h0.symm)
      have l3 := l1.trans_lt (laneTau_lt_one j)
      have l4 := l2.trans_lt (laneTau_lt_one j')
      rw [laneA_of_le hs.1 l1, laneA_of_le hs'.1 l2] at hA
      have e : s = s' := by
        rcases lt_trichotomy s s' with hl | hl | hl
        · exact absurd hA (div_one_sub_lt hl l4).ne
        · exact hl
        · exact absurd hA (div_one_sub_lt hl l3).ne'
      refine ⟨e, fun r hr => ?_⟩
      have r1 : r ≤ laneTau j := hr.2.trans l1
      have r2 : r ≤ laneTau j' := hr.2.trans (e.le.trans l2)
      have b1 := laneB_eq_zero_of_le r1
      have b2 := laneB_eq_zero_of_le r2
      have v1 := laneV_eq_zero_of_laneB_lt (j := j) (s := r) (by rw [b1]; exact zero_lt_one)
      have v2 := laneV_eq_zero_of_laneB_lt (j := j') (s := r) (by rw [b2]; exact zero_lt_one)
      simp only [laneArc, laneX, laneY, laneA_of_le hr.1 r1, laneA_of_le hr.1 r2, b1, b2, v1, v2,
        mul_zero]
    · -- on the rise
      have h0' : 0 < laneB j' s' := hB ▸ h0
      rw [laneA_eq_of_laneB_pos h0, laneA_eq_of_laneB_pos h0'] at hA
      obtain rfl : j = j' := by
        have : (j : ℝ) = j' := by linarith
        exact_mod_cast this
      have e1 := laneB_add_laneV (laneTau_lt_of_laneB_pos h0).le hs.2
      have e2 := laneB_add_laneV (laneTau_lt_of_laneB_pos h0').le hs'.2
      rw [← hV] at e1
      rw [hV'] at e2
      have e : s = s' := by
        have hj : (0 : ℝ) < 2 * ((j : ℝ) + 2) := by positivity
        have : 2 * ((j : ℝ) + 2) * (s - laneTau j) = 2 * ((j : ℝ) + 2) * (s' - laneTau j) := by
          linarith
        have := mul_left_cancel₀ hj.ne' this
        linarith
      refine ⟨e, fun r hr => ?_⟩
      have v1 : laneV j r = 0 := le_antisymm (hV ▸ monotone_laneV j hr.2) laneV_nonneg
      simp only [laneArc, laneX, laneY, v1, mul_zero]
  · -- on the way back
    have hB := laneB_eq_one_of_laneV_pos hV
    have hV' : 0 < laneV j' s' := by
      by_contra hne
      have h0 : laneV j' s' = 0 := le_antisymm (not_lt.1 hne) n4
      have := mul_pos hε hV
      rw [hB, h0] at hy
      linarith
    have hB' := laneB_eq_one_of_laneV_pos hV'
    rw [laneA_eq_of_laneB_pos (by rw [hB]; exact zero_lt_one),
      laneA_eq_of_laneB_pos (by rw [hB']; exact zero_lt_one)] at hx
    have m1 := laneV_le_one (j := j) (s := s)
    have m2 := laneV_le_one (j := j') (s := s')
    obtain rfl : j = j' := by
      have a1 : (j : ℝ) < j' + 1 := by linarith
      have a2 : (j' : ℝ) < j + 1 := by linarith
      have a1' : j < j' + 1 := by exact_mod_cast a1
      have a2' : j' < j + 1 := by exact_mod_cast a2
      omega
    have hVV : laneV j s = laneV j s' := by linarith
    obtain rfl : i = i' := by
      rw [hB, hB', ← hVV] at hy
      exact combEps_injective (mul_right_cancel₀ hV.ne' (by linarith))
    have e1 := laneB_add_laneV (laneTau_lt_of_laneB_pos (by rw [hB]; exact zero_lt_one)).le hs.2
    have e2 := laneB_add_laneV (laneTau_lt_of_laneB_pos (by rw [hB']; exact zero_lt_one)).le hs'.2
    have hj : (0 : ℝ) < 2 * ((j : ℝ) + 2) := by positivity
    have : 2 * ((j : ℝ) + 2) * (s - laneTau j) = 2 * ((j : ℝ) + 2) * (s' - laneTau j) := by
      linarith
    have := mul_left_cancel₀ hj.ne' this
    exact ⟨by linarith, fun _ _ => rfl⟩

/-- **The lanes**: the causality of the arcs `laneArc` on the plane `ℝ²`; `≪` is empty, and a point
on no arc is related to itself only. It glues (`arcPrecausality_glues`). -/
noncomputable def laneCausality : Causality (ℝ × ℝ) := arcCausality laneArc continuous_laneArc

theorem laneCausality_not_lt {U : Opens (ℝ × ℝ)} {x y : ℝ × ℝ} : ¬ laneCausality.lt U x y := id

theorem laneCausality_globallyHyperbolic : laneCausality.GloballyHyperbolic :=
  laneArc_coherent.globallyHyperbolic continuous_laneArc

/-! ## 3. Strongly causal -/

/-- **The lanes are strongly causal**: a causal curve between two points of a small box stays in a
box twice as large. Near a point with `y > 0` an arc that meets the small box twice does not rise by
a quarter of its scale between the two visits, so its abscissa is monotone there; near a point with
`y ≤ 0` the overshoot is at most the scale, which is less than `y`. -/
theorem laneCausality_stronglyCausal : laneCausality.StronglyCausal := by
  rw [Causality.stronglyCausal_iff_diamond_subset]
  intro q U hU
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hbox : ∀ (r : ℝ) (z : ℝ × ℝ), z ∈ Metric.ball q r ↔ |z.1 - q.1| < r ∧ |z.2 - q.2| < r := by
    intro r z
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  obtain ⟨r, hr, hre, hr'⟩ : ∃ r > 0, 2 * r ≤ e ∧ (0 < q.2 → 13 * r ≤ q.2) := by
    by_cases hq : 0 < q.2
    · exact ⟨min (e / 2) (q.2 / 13), lt_min (by linarith) (by linarith),
        by linarith [min_le_left (e / 2) (q.2 / 13)],
        fun _ => by linarith [min_le_right (e / 2) (q.2 / 13)]⟩
    · exact ⟨e / 2, by linarith, by linarith, fun h => absurd h hq⟩
  refine ⟨Metric.ball q r, Metric.ball_mem_nhds q hr,
    (Metric.ball_subset_ball (by linarith)).trans hball, fun a ha b hb z hz => hball ?_⟩
  rcases laneArc_coherent.mem_diamond continuous_laneArc hz with
    rfl | ⟨⟨n, j, i⟩, s, u, t, hs, hsu, hut, ht, rfl, rfl, rfl⟩
  · exact Metric.ball_subset_ball (by linarith) ha
  rw [hbox, abs_lt, abs_lt] at ha hb ⊢
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ha
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hb
  have hρ := laneRho_pos n
  have hya := laneArc_snd_mem (n, j, i) s
  have my1 : (laneArc (n, j, i) s).2 ≤ (laneArc (n, j, i) u).2 :=
    mul_le_mul_of_nonneg_left (monotone_laneY j i hsu) hρ.le
  have my2 : (laneArc (n, j, i) u).2 ≤ (laneArc (n, j, i) t).2 :=
    mul_le_mul_of_nonneg_left (monotone_laneY j i hut) hρ.le
  have mx1 : min (laneArc (n, j, i) s).1 (laneArc (n, j, i) t).1 ≤ (laneArc (n, j, i) u).1 := by
    show min (laneRho n * laneX j s) (laneRho n * laneX j t) ≤ laneRho n * laneX j u
    rw [← mul_min_of_nonneg _ _ hρ.le]
    exact mul_le_mul_of_nonneg_left (min_le_laneX hsu hut) hρ.le
  have mx1' : q.1 - r < (laneArc (n, j, i) u).1 :=
    (lt_min (by linarith) (by linarith)).trans_le mx1
  have mx2 : (laneArc (n, j, i) u).1 < q.1 + 2 * r := by
    by_cases hq : 0 < q.2
    · have hrise : laneY j i t - laneY j i s < 1 / 4 := by
        by_contra hn
        push Not at hn
        have h1 : laneRho n * (1 / 4) ≤ laneRho n * (laneY j i t - laneY j i s) :=
          mul_le_mul_of_nonneg_left hn hρ.le
        have h2 : (laneArc (n, j, i) t).2 - (laneArc (n, j, i) s).2 =
            laneRho n * (laneY j i t - laneY j i s) := by simp only [laneArc]; ring
        have h3 := hr' hq
        have h4 := hya.2
        simp only at h4
        linarith
      have : (laneArc (n, j, i) u).1 ≤ max (laneArc (n, j, i) s).1 (laneArc (n, j, i) t).1 := by
        show laneRho n * laneX j u ≤ max (laneRho n * laneX j s) (laneRho n * laneX j t)
        rw [← mul_max_of_nonneg _ _ hρ.le]
        exact mul_le_mul_of_nonneg_left (laneX_le_max hsu hut hrise) hρ.le
      exact this.trans_lt (max_lt (by linarith) (by linarith))
    · have h1 : (laneArc (n, j, i) u).1 ≤ (laneArc (n, j, i) t).1 + laneRho n := by
        show laneRho n * laneX j u ≤ laneRho n * laneX j t + laneRho n
        nlinarith [laneX_le_add_one (j := j) hut]
      have h2 := hya.1
      simp only at h2
      linarith
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ## 4. Not strongly causal in the open form -/

/-- `(jρ, ρ)`, `((j+1)ρ, ρ)`, `((j+1)ρ, 5ρ/4)`, `(jρ, (5+ε_i)ρ/4)` follow each other on the arc
`(n, j, i)`. -/
theorem laneCausality_le_chain (n j i : ℕ) :
    laneCausality.le ⊤ (laneRho n * j, laneRho n) (laneRho n * (j + 1), laneRho n) ∧
    laneCausality.le ⊤ (laneRho n * (j + 1), laneRho n) (laneRho n * (j + 1), laneRho n * (5 / 4)) ∧
    laneCausality.le ⊤ (laneRho n * (j + 1), laneRho n * (5 / 4))
      (laneRho n * j, laneRho n * (5 / 4 + combEps i / 4)) := by
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hτ : laneTau j = ((j : ℝ) + 1) / (j + 2) := rfl
  let s₀ : ℝ := (j : ℝ) / (j + 1)
  let σ : ℝ := laneTau j + 1 / (2 * ((j : ℝ) + 2))
  have h0 : 0 ≤ s₀ := by positivity
  have h01 : s₀ ≤ laneTau j := by
    show (j : ℝ) / (j + 1) ≤ laneTau j
    rw [hτ, div_le_div_iff₀ (by positivity) hj]; nlinarith
  have h12 : laneTau j ≤ σ := by
    have : (0 : ℝ) ≤ 1 / (2 * ((j : ℝ) + 2)) := by positivity
    show laneTau j ≤ laneTau j + _
    linarith
  have h2 : 2 * ((j : ℝ) + 2) * (σ - laneTau j) = 1 := by
    show 2 * ((j : ℝ) + 2) * (laneTau j + 1 / (2 * ((j : ℝ) + 2)) - laneTau j) = 1
    rw [add_sub_cancel_left]; field_simp
  have h3 : 2 * ((j : ℝ) + 2) * (1 - laneTau j) = 2 := by rw [one_sub_laneTau]; field_simp
  have h23 : σ ≤ 1 := by nlinarith
  have c0 : clampUnit 0 = 0 := clampUnit_of_mem ⟨le_rfl, zero_le_one⟩
  have c1 : clampUnit 1 = 1 := clampUnit_of_mem ⟨zero_le_one, le_rfl⟩
  have c2 : clampUnit 2 = 1 := by unfold clampUnit; norm_num
  have e0 : laneArc (n, j, i) s₀ = (laneRho n * j, laneRho n) := by
    have b := laneB_eq_zero_of_le h01
    have v := laneV_eq_zero_of_laneB_lt (j := j) (s := s₀) (by rw [b]; exact zero_lt_one)
    have a : laneA j s₀ = j := by
      rw [laneA_of_le h0 h01]
      show (j : ℝ) / (j + 1) / (1 - (j : ℝ) / (j + 1)) = j
      have : (1 : ℝ) - (j : ℝ) / (j + 1) = 1 / (j + 1) := by field_simp; ring
      rw [this]; field_simp
    simp only [laneArc, laneX, laneY, a, b, v]
    refine Prod.ext ?_ ?_ <;> simp
  have e1 : laneArc (n, j, i) (laneTau j) = (laneRho n * (j + 1), laneRho n) := by
    have b := laneB_eq_zero_of_le (j := j) le_rfl
    have v := laneV_eq_zero_of_laneB_lt (j := j) (s := laneTau j) (by rw [b]; exact zero_lt_one)
    simp only [laneArc, laneX, laneY, laneA_eq_of_lt (j := j) le_rfl, b, v]
    refine Prod.ext ?_ ?_ <;> simp
  have e2 : laneArc (n, j, i) σ = (laneRho n * (j + 1), laneRho n * (5 / 4)) := by
    have b : laneB j σ = 1 := by unfold laneB; rw [h2, c1]
    have v : laneV j σ = 0 := by unfold laneV; rw [h2, sub_self, c0]
    simp only [laneArc, laneX, laneY, laneA_eq_of_lt h12, b, v]
    refine Prod.ext ?_ ?_
    · simp
    · show laneRho n * (1 + 1 / 4 + combEps i * 0 / 4) = _
      ring
  have e3 : laneArc (n, j, i) 1 = (laneRho n * j, laneRho n * (5 / 4 + combEps i / 4)) := by
    have b : laneB j 1 = 1 := by unfold laneB; rw [h3, c2]
    have v : laneV j 1 = 1 := by unfold laneV; rw [h3]; norm_num [c1]
    simp only [laneArc, laneX, laneY, laneA_eq_of_lt (laneTau_lt_one j).le, b, v]
    refine Prod.ext ?_ ?_
    · simp
    · show laneRho n * (1 + 1 / 4 + combEps i * 1 / 4) = _
      ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← e0, ← e1]
    exact arcCausality_le_arc continuous_laneArc _ h0 h01 (laneTau_lt_one j).le
  · rw [← e1, ← e2]
    exact arcCausality_le_arc continuous_laneArc _ (laneTau_pos j).le h12 h23
  · rw [← e2, ← e3]
    exact arcCausality_le_arc continuous_laneArc _ ((laneTau_pos j).le.trans h12) h23 le_rfl

/-- **An open causally convex set follows the lane**: if it contains `(jρ, ρ)` and the landing
`(jρ, 5ρ/4)`, it contains `((j+1)ρ, ρ)` and `((j+1)ρ, 5ρ/4)`. -/
theorem laneCausality_step {W : Opens (ℝ × ℝ)} (hW : laneCausality.CausallyConvexIn W ⊤) {n j : ℕ}
    (h₁ : (laneRho n * j, laneRho n) ∈ W) (h₂ : (laneRho n * j, laneRho n * (5 / 4)) ∈ W) :
    (laneRho n * (j + 1), laneRho n) ∈ W ∧ (laneRho n * (j + 1), laneRho n * (5 / 4)) ∈ W := by
  have hlim : Tendsto (fun i : ℕ => ((laneRho n * j, laneRho n * (5 / 4 + combEps i / 4)) : ℝ × ℝ))
      atTop (𝓝 (laneRho n * j, laneRho n * (5 / 4))) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have := ((tendsto_combEps.div_const 4).const_add (5 / 4)).const_mul (laneRho n)
    simpa using this
  obtain ⟨i, hi⟩ := (hlim.eventually (W.isOpen.mem_nhds h₂)).exists
  obtain ⟨l1, l2, l3⟩ := laneCausality_le_chain n j i
  exact ⟨hW.2 _ h₁ _ hi (Causality.mem_diamond.2 ⟨l1, laneCausality.le_trans l2 l3⟩),
    hW.2 _ h₁ _ hi (Causality.mem_diamond.2 ⟨laneCausality.le_trans l1 l2, l3⟩)⟩

/-- **The lanes are not strongly causal in the open form**: an open causally convex set that contains
the origin contains a point of the line `x = 1`. -/
theorem laneCausality_not_stronglyCausalOpen : ¬ laneCausality.StronglyCausalOpen := by
  intro h
  obtain ⟨W, h0W, hWN, hW⟩ := h (0, 0) {z | z.1 < 1}
    ((isOpen_lt continuous_fst continuous_const).mem_nhds (by norm_num))
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 W.isOpen _ h0W
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < e / 2 by linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hρ := laneRho_pos n
  have hn' : laneRho n < e / 2 := hn
  have hstart : ∀ y : ℝ, 0 ≤ y → y < e → ((0, y) : ℝ × ℝ) ∈ W := fun y hy hye => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only [sub_self, abs_zero, sub_zero, abs_of_nonneg hy]
    exact ⟨he, hye⟩)
  have hall : ∀ j : ℕ, (laneRho n * j, laneRho n) ∈ W ∧ (laneRho n * j, laneRho n * (5 / 4)) ∈ W := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero]
      exact ⟨hstart _ hρ.le (by linarith), hstart _ (by linarith) (by linarith)⟩
    | succ j ih =>
      push_cast
      exact laneCausality_step hW ih.1 ih.2
  have h1 : laneRho n * ((2 ^ n : ℕ) : ℝ) = 1 := by
    unfold laneRho; push_cast; rw [← mul_pow]; norm_num
  have := hWN (hall (2 ^ n)).1
  simp only [mem_setOf_eq, h1] at this
  exact lt_irrefl _ this

/-! ## 5. A time function -/

/-- The distance to the ordinates of the lanes, corrected: `-ρ_n` on the lane `n`, increasing on its
strip, and `ρ_n` at the landings. -/
noncomputable def lanePhi (y : ℝ) : ℝ := 9 * Metric.infDist y (range laneRho) - y

theorem continuous_lanePhi : Continuous lanePhi :=
  (continuous_const.mul (Metric.continuous_infDist_pt _)).sub continuous_id

theorem lanePhi_eq {n : ℕ} {y : ℝ} (h1 : laneRho n ≤ y) (h2 : y ≤ 3 / 2 * laneRho n) :
    lanePhi y = 8 * y - 9 * laneRho n := by
  have hd : Metric.infDist y (range laneRho) = y - laneRho n := by
    refine le_antisymm ?_ ?_
    · refine (Metric.infDist_le_dist_of_mem (mem_range_self n)).trans_eq ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    · rw [Metric.le_infDist (range_nonempty _)]
      rintro _ ⟨m, rfl⟩
      rw [Real.dist_eq]
      rcases lt_or_ge m n with h | h
      · have := laneRho_le_half h
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · have : laneRho m ≤ laneRho n := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
        exact le_trans (by linarith) (le_abs_self _)
  unfold lanePhi; rw [hd]; ring

/-- **The lanes have a time function**, `Φ(y) / (1 + |x|)` with `Φ = lanePhi`: on a lane `Φ < 0` and
`x` increases, on the rise `x` is fixed and `Φ` increases, on the way back `Φ > 0` and `x` decreases. -/
theorem laneCausality_hasTimeFunction : laneCausality.HasTimeFunction := by
  refine laneArc_coherent.hasTimeFunction continuous_laneArc
    (T := fun z : ℝ × ℝ => lanePhi z.2 / (1 + |z.1|)) ?_ ?_
  · exact (continuous_lanePhi.comp continuous_snd).div (continuous_const.add continuous_fst.abs)
      fun z => by positivity
  rintro ⟨n, j, i⟩ s hs t ht hst
  have hρ := laneRho_pos n
  have hε := combEps_pos i
  have hX0 : ∀ r, 0 ≤ laneX j r := fun r => by
    rcases (laneV_nonneg (j := j) (s := r)).eq_or_lt with h | h
    · unfold laneX; rw [← h, sub_zero]; exact laneA_nonneg
    · have e := laneA_eq_of_laneB_pos (j := j) (s := r)
        (by rw [laneB_eq_one_of_laneV_pos h]; exact zero_lt_one)
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      unfold laneX; linarith [laneV_le_one (j := j) (s := r)]
  have hT : ∀ r, lanePhi (laneArc (n, j, i) r).2 / (1 + |(laneArc (n, j, i) r).1|) =
      laneRho n * (2 * laneB j r + 2 * combEps i * laneV j r - 1) / (1 + laneRho n * laneX j r) := by
    intro r
    have h := laneArc_snd_mem (n, j, i) r
    rw [lanePhi_eq h.1 h.2]
    have e : |(laneArc (n, j, i) r).1| = laneRho n * laneX j r :=
      abs_of_nonneg (mul_nonneg hρ.le (hX0 r))
    rw [e]
    congr 1
    simp only [laneArc, laneY]; ring
  show lanePhi (laneArc (n, j, i) s).2 / (1 + |(laneArc (n, j, i) s).1|) <
    lanePhi (laneArc (n, j, i) t).2 / (1 + |(laneArc (n, j, i) t).1|)
  rw [hT, hT]
  have dpos : ∀ r, 0 < 1 + laneRho n * laneX j r := fun r => by
    have := mul_nonneg hρ.le (hX0 r); linarith
  rw [div_lt_div_iff₀ (dpos s) (dpos t)]
  have mB := monotone_laneB j hst.le
  have mV := monotone_laneV j hst.le
  have nBs := laneB_nonneg (j := j) (s := s)
  have nVs := laneV_nonneg (j := j) (s := s)
  -- the numerators and the denominators, divided by the scale
  suffices H : (2 * laneB j s + 2 * combEps i * laneV j s - 1) * (1 + laneRho n * laneX j t) <
      (2 * laneB j t + 2 * combEps i * laneV j t - 1) * (1 + laneRho n * laneX j s) by
    have := mul_lt_mul_of_pos_left H hρ
    linarith
  rcases lane_strict (j := j) hs.1 hst ht.2 with ⟨hB, hA⟩ | ⟨hB, hBV⟩
  · -- on the lane
    have hBs : laneB j s = 0 := le_antisymm (hB ▸ mB) nBs
    have hVt := laneV_eq_zero_of_laneB_lt (j := j) (s := t) (by rw [hB]; exact zero_lt_one)
    have hVs := laneV_eq_zero_of_laneB_lt (j := j) (s := s) (by rw [hBs]; exact zero_lt_one)
    simp only [laneX, hB, hBs, hVt, hVs]
    nlinarith
  have hAt := laneA_eq_of_laneB_pos hB
  have hXs := dpos s
  have hXt := dpos t
  rcases (laneV_nonneg (j := j) (s := t)).eq_or_lt with hVt | hVt
  · -- on the rise
    have hVs : laneV j s = 0 := le_antisymm (hVt ▸ mV) nVs
    rw [← hVt, hVs, add_zero, add_zero] at hBV
    have hxx : laneX j s ≤ laneX j t := by
      simp only [laneX, ← hVt, hVs]; linarith [monotone_laneA j hst.le]
    rw [← hVt, hVs]
    rcases nBs.eq_or_lt with hBs | hBs
    · rw [← hBs]
      have h1 : laneRho n * laneX j s ≤ laneRho n * laneX j t :=
        mul_le_mul_of_nonneg_left hxx hρ.le
      nlinarith [mul_pos hB hXs]
    · have e : laneX j s = laneX j t := by
        simp only [laneX, ← hVt, hVs, hAt, laneA_eq_of_laneB_pos hBs]
      rw [e]
      nlinarith
  · -- on the way back
    have hBt := laneB_eq_one_of_laneV_pos hVt
    have q1 := mul_pos hε hVt
    rcases nBs.eq_or_lt with hBs | hBs
    · have hVs := laneV_eq_zero_of_laneB_lt (j := j) (s := s) (by rw [← hBs]; exact zero_lt_one)
      rw [← hBs, hVs, hBt]
      nlinarith [mul_pos q1 hXs]
    · have hVlt : laneV j s < laneV j t := by
        rcases nVs.eq_or_lt with h | h
        · rw [← h]; exact hVt
        · rw [laneB_eq_one_of_laneV_pos h, hBt] at hBV; linarith
      have hx : laneX j t < laneX j s := by
        simp only [laneX, hAt, laneA_eq_of_laneB_pos hBs]; linarith
      have h1 : laneRho n * laneX j t < laneRho n * laneX j s := mul_lt_mul_of_pos_left hx hρ
      have h2 : combEps i * laneV j s ≤ combEps i * laneV j t :=
        mul_le_mul_of_nonneg_left hVlt.le hε.le
      have h3 : 2 * laneB j s + 2 * combEps i * laneV j s - 1 ≤
          2 * laneB j t + 2 * combEps i * laneV j t - 1 := by linarith
      have h4 : 0 < 2 * laneB j t + 2 * combEps i * laneV j t - 1 := by rw [hBt]; linarith
      calc _ ≤ (2 * laneB j t + 2 * combEps i * laneV j t - 1) * (1 + laneRho n * laneX j t) :=
            mul_le_mul_of_nonneg_right h3 hXt.le
        _ < _ := mul_lt_mul_of_pos_left (by linarith) h4

/-! ## 6. What it lacks, and the conjoined theorem -/

/-- **The lanes are not causally open in the future**: `(1, 1) ∈ J⁺({x < 1/2})`, and the points just
below it are on no arc. -/
theorem laneCausality_not_causallyOpenFuture : ¬ laneCausality.CausallyOpenFuture := by
  intro h
  let O : Opens (ℝ × ℝ) := ⟨{z | z.1 < 1 / 2}, isOpen_lt continuous_fst continuous_const⟩
  have hO := h ⊤ O le_top
  have hmem : ((1, 1) : ℝ × ℝ) ∈ laneCausality.Jplus ⊤ O := by
    have := (laneCausality_le_chain 0 0 0).1
    simp only [laneRho, pow_zero, Nat.cast_zero, mul_zero, zero_add, mul_one] at this
    exact ⟨(0, 1), show (0 : ℝ) < 1 / 2 by norm_num, this⟩
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hO _ hmem
  set d := min (e / 2) (1 / 8) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by norm_num)
  have hd1 : d ≤ e / 2 := min_le_left _ _
  have hd2 : d ≤ 1 / 8 := min_le_right _ _
  obtain ⟨o, ho, hle⟩ : ((1, 1 - d) : ℝ × ℝ) ∈ laneCausality.Jplus ⊤ O := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only [sub_self, abs_zero]
    refine ⟨he, ?_⟩
    rw [show 1 - d - 1 = -d by ring, abs_neg, abs_of_pos hd0]; linarith)
  rcases (laneArc_coherent.le_top_iff continuous_laneArc).1 hle with
    rfl | ⟨k, s, t, -, -, -, -, h2⟩
  · have : (1 : ℝ) < 1 / 2 := ho
    norm_num at this
  · have hy := laneArc_snd_mem k t
    rw [h2] at hy
    simp only at hy
    rcases Nat.eq_zero_or_pos k.1 with h0 | h0
    · have e0 : laneRho k.1 = 1 := by rw [h0]; simp [laneRho]
      linarith
    · have := laneRho_le_half h0
      have e0 : laneRho 0 = 1 := by simp [laneRho]
      linarith

/-- **The lanes are not tarentin**: a point with `y < 0` is on no arc, so the diamonds of points near
it are points. -/
theorem laneCausality_not_tarentin : ¬ laneCausality.Tarentin := by
  intro h
  obtain ⟨p, hp, q, -, hx⟩ := h (0, -1) {z | z.2 < 0}
    ((isOpen_lt continuous_snd continuous_const).mem_nhds (by norm_num))
  have hsub : laneCausality.diamond ⊤ p q ⊆ {p} := fun z hz => by
    rcases laneArc_coherent.mem_diamond continuous_laneArc hz with
      hz | ⟨k, s, -, -, -, -, -, -, hs, -, -⟩
    · exact hz
    · have h1 := (laneArc_snd_mem k s).1
      rw [hs] at h1
      have h2 : p.2 < 0 := hp
      linarith [laneRho_pos k.1]
  have := interior_mono hsub hx
  rw [interior_singleton] at this
  exact this

/-- **Strong causality does not give the open form** (the pair `strongly_causal → strongly_causal_open`
of the causality ladder): the lanes, a causality on the plane `ℝ²` (Hausdorff, second countable, locally compact,
connected), which glues on every open set. It has: absolutely minimal, causally arc-connected,
causal, causally compact, **globally hyperbolic**, a **time function**, curves extend, push-up and
locally, future one-connected, locally strongly causal, **strongly causal**; and **not strongly causal
in the open form**. It lacks also: causal openness, two-sided or in the future, and locally; causal
plainness; tarentin; chronal neighbours; a chronal neighbour at every point; `Z⁺(M) = M`; and `≤_M` is
not closed. -/
theorem laneCausality_separates :
    laneCausality.StronglyCausal ∧ ¬ laneCausality.StronglyCausalOpen ∧
      T2Space (ℝ × ℝ) ∧ SecondCountableTopology (ℝ × ℝ) ∧ LocallyCompactSpace (ℝ × ℝ) ∧
      ConnectedSpace (ℝ × ℝ) ∧
      laneCausality.AbsolutelyMinimal ∧ (∀ W, laneCausality.AbsolutelyMinimalOn W) ∧
      laneCausality.CausallyArcConnected ∧ laneCausality.IsCausal ∧
      laneCausality.CausallyCompact ∧ laneCausality.GloballyHyperbolic ∧
      laneCausality.HasTimeFunction ∧ laneCausality.CurvesExtend ∧
      laneCausality.PushUp ∧ laneCausality.LocallyPushUp ∧
      laneCausality.FutureOneConnected ∧ laneCausality.LocallyStronglyCausal ∧
      ¬ laneCausality.CausallyOpen ∧ ¬ laneCausality.CausallyOpenFuture ∧
      ¬ laneCausality.LocallyCausallyOpen ∧ ¬ laneCausality.LocallyCausallyOpenFuture ∧
      ¬ laneCausality.CausallyPlain ∧ ¬ laneCausality.Tarentin ∧
      ¬ laneCausality.ChronalNeighbours ∧ ¬ laneCausality.HasChronalNeighbourEverywhere ∧
      ¬ laneCausality.StronglyTarentinFuture ∧
      ¬ IsClosed {z : (ℝ × ℝ) × (ℝ × ℝ) | laneCausality.le ⊤ z.1 z.2} := by
  have hlt : ∀ (U : Opens (ℝ × ℝ)) x y, ¬ laneCausality.lt U x y := fun _ _ _ => id
  have hSC := laneCausality_stronglyCausal
  have hAC : laneCausality.CausallyArcConnected :=
    arcCausality_causallyArcConnected continuous_laneArc
  have hGH := laneCausality_globallyHyperbolic
  have hTF := laneCausality_hasTimeFunction
  have hPU : laneCausality.PushUp := Causality.pushUp_of_forall_not_lt hlt
  have hNCOF := laneCausality_not_causallyOpenFuture
  have hNC : ¬ laneCausality.HasChronalNeighbourEverywhere :=
    Causality.not_hasChronalNeighbourEverywhere_of_forall_not_lt (hlt ⊤)
  refine ⟨hSC, laneCausality_not_stronglyCausalOpen, inferInstance, inferInstance, inferInstance,
    inferInstance, by causal_ladder, laneCausality.absolutelyMinimalOn, hAC, by causal_ladder,
    by causal_ladder, hGH, hTF, by causal_ladder, hPU, by causal_ladder,
    Causality.futureOneConnectedOn_of_forall_not_lt (hlt ⊤), by causal_ladder,
    fun h => hNCOF (by causal_ladder), hNCOF, fun h => hNCOF (by causal_ladder),
    fun h => hNCOF (by causal_ladder), Causality.not_causallyPlain_of_forall_not_lt (hlt ⊤),
    laneCausality_not_tarentin, fun h => hNC (by causal_ladder), hNC,
    fun h => hNC (by causal_ladder), fun h => laneCausality_not_stronglyCausalOpen
      (hSC.stronglyCausalOpen_of_isClosed_le h)⟩

end Causal
