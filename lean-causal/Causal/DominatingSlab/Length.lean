import Causal.DominatingSlab.Growth

/-!
# The theorem of Hopf and Rinow, for a distance given by lengths

Target `T-loc-dominating-slab` (`programme/roadmap.toml`, DEC-386), used by `thm:slab` for a Riemannian manifold (`lectures/ett/16-dominating.tex`: « this is
the theorem of Hopf and Rinow, for length spaces »). **No label is marked.** Mathlib has no such theorem at this pin.

* `LengthMetric N`: for each `r > d(x, y)` a `1`-Lipschitz path goes from `x` to `y` in the time `r`. A `GeodesicSpace` is one.
* **`properSpace_of_lengthMetric`**: complete and locally compact: the closed balls are compact.
* **`geodesicSpace_of_lengthMetric`**: proper: two points are joined by a shortest path (by the runs at the speed `1`).

## Hypothesis checklist

| Hopf–Rinow | here |
|---|---|
| a complete Riemannian manifold | ⚠ weakened: a complete, locally compact metric space whose distance is given by lengths |

## SCOPE (disclosed)

* The two assertions of the theorem of Hopf and Rinow which are used: compact closed balls, and shortest paths. Nothing is said of the geodesics as solutions of
  an equation, nor of the exponential map.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Metric

universe u

/-- **The distance of `N` is given by lengths**: for each `r > d(x, y)`, a `1`-Lipschitz path goes from `x` to `y` in the time `r`. -/
class LengthMetric (N : Type u) [MetricSpace N] : Prop where
  exists_path : ∀ (x y : N) (r : ℝ), dist x y < r → ∃ γ : ℝ → N, γ 0 = x ∧ γ r = y ∧ LipOn 1 γ 0 r

variable {N : Type u} [MetricSpace N]

/-- A geodesic space is one. -/
instance (priority := 100) [GeodesicSpace N] : LengthMetric N where
  exists_path x y r hr := by
    have hr0 : 0 < r := dist_nonneg.trans_lt hr
    obtain ⟨γ, h0, h1, h⟩ := exists_segment x y hr0
    refine ⟨γ, h0, h1, fun s hs s' hs' => (h s hs s' hs').le.trans ?_⟩
    exact mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).2 (by linarith)) (abs_nonneg _)

variable [LengthMetric N]

/-- A point at a distance at most `r` of `x`, and not far from `y`. -/
theorem LengthMetric.exists_between (x y : N) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ z, dist z x ≤ r ∧ dist y z ≤ max (dist x y - r) 0 + ε := by
  rcases le_or_gt (dist x y) r with h | h
  · exact ⟨y, by rwa [dist_comm], by rw [dist_self]; positivity⟩
  · obtain ⟨γ, h0, h1, hγ⟩ := LengthMetric.exists_path x y (dist x y + ε) (by linarith)
    have hL : (0 : ℝ) ≤ dist x y + ε := by linarith
    refine ⟨γ r, ?_, ?_⟩
    · have := hγ r ⟨hr, by linarith⟩ 0 ⟨le_rfl, hL⟩
      rwa [h0, sub_zero, abs_of_nonneg hr, one_mul] at this
    · have := hγ (dist x y + ε) ⟨hL, le_rfl⟩ r ⟨hr, by linarith⟩
      rw [h1, one_mul, abs_of_nonneg (by linarith)] at this
      linarith [le_max_left (dist x y - r) 0]

variable (N) in
/-- **Hopf–Rinow, first part**: a complete, locally compact space whose distance is given by lengths has compact closed balls. -/
theorem properSpace_of_lengthMetric [CompleteSpace N] [LocallyCompactSpace N] : ProperSpace N := by
  refine ⟨fun x r₁ => ?_⟩
  by_contra hr₁
  set S : Set ℝ := {r | IsCompact (closedBall x r)} with hS
  have hmono : ∀ r r', r ≤ r' → r' ∈ S → r ∈ S := fun r r' h hr' =>
    IsCompact.of_isClosed_subset hr' isClosed_closedBall (closedBall_subset_closedBall h)
  have h0 : (0 : ℝ) ∈ S := by rw [hS, mem_setOf_eq, closedBall_zero]; exact isCompact_singleton
  have hbdd : BddAbove S := ⟨r₁, fun r hr => le_of_not_gt fun h => hr₁ (hmono _ _ h.le hr)⟩
  set R := sSup S with hR
  have hR0 : 0 ≤ R := le_csSup hbdd h0
  -- the ball of radius `R` is compact
  have hRS : R ∈ S := by
    refine isCompact_iff_totallyBounded_isComplete.2 ⟨totallyBounded_iff.2 fun ε hε => ?_, isClosed_closedBall.isComplete⟩
    set r := max (R - ε / 3) 0 with hr
    have hrS : r ∈ S := by
      rcases le_total (R - ε / 3) 0 with h | h
      · rw [hr, max_eq_right h]; exact h0
      · obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (show R - ε / 3 < sSup S by rw [← hR]; linarith)
        rw [hr, max_eq_left h]; exact hmono _ _ hrs.le hs
    obtain ⟨t, ht, hcov⟩ := totallyBounded_iff.1 (IsCompact.totallyBounded hrS) (ε / 3) (by linarith)
    refine ⟨t, ht, fun y hy => ?_⟩
    obtain ⟨z, hz, hyz⟩ := LengthMetric.exists_between x y (le_max_right (R - ε / 3) 0) (show 0 < ε / 4 by linarith)
    have h1 := hcov (show z ∈ closedBall x r from hz)
    simp only [mem_iUnion, exists_prop, mem_ball] at h1 ⊢
    obtain ⟨p, hp, hzp⟩ := h1
    refine ⟨p, hp, (dist_triangle y z p).trans_lt ?_⟩
    have hy' : dist x y ≤ R := by rw [dist_comm]; exact hy
    have h2 : max (dist x y - r) 0 ≤ ε / 3 := max_le (by linarith [le_max_left (R - ε / 3) 0]) (by linarith)
    have h3 : dist y z ≤ max (dist x y - r) 0 + ε / 4 := hyz
    linarith
  -- so is a slightly larger one
  obtain ⟨K, hK, hKs⟩ := exists_compact_superset (show IsCompact (closedBall x R) from hRS)
  obtain ⟨δ, hδ, hδK⟩ := (show IsCompact (closedBall x R) from hRS).exists_cthickening_subset_open isOpen_interior hKs
  have h4 : R + δ / 2 ∈ S := by
    refine IsCompact.of_isClosed_subset hK isClosed_closedBall fun y hy => interior_subset (hδK ?_)
    obtain ⟨z, hz, hyz⟩ := LengthMetric.exists_between x y hR0 (show 0 < δ / 4 by linarith)
    refine mem_cthickening_of_dist_le y z δ _ hz (hyz.trans ?_)
    have hy' : dist x y ≤ R + δ / 2 := by rw [dist_comm]; exact hy
    have : max (dist x y - R) 0 ≤ δ / 2 := max_le (by linarith) (by linarith)
    linarith
  linarith [le_csSup hbdd h4]

variable (N) in
/-- **Hopf–Rinow, second part**: with compact closed balls, two points are joined by a shortest path. -/
theorem geodesicSpace_of_lengthMetric [ProperSpace N] : GeodesicSpace N where
  exists_geodesic x y := by
    set v := (slowGrowth_const one_pos).speedFn x with hv
    have hT : dist x y ∈ v.times x y := by
      refine SpeedFn.mem_times_of_forall_gt dist_nonneg fun T hT => ?_
      obtain ⟨γ, h0, h1, hγ⟩ := LengthMetric.exists_path x y T hT
      refine ⟨dist_nonneg.trans hT.le, γ, ⟨hγ.continuousOn, fun s s' hs hss hs' K hK => ?_⟩, h0, h1⟩
      have h2 := hγ s ⟨hs, hss.trans hs'⟩ s' ⟨hs.trans hss, hs'⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hss)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (hK s ⟨le_rfl, hss⟩) (sub_nonneg.2 hss))
    obtain ⟨-, γ, hγ, h0, h1⟩ := hT
    set T := dist x y with hTd
    have hT0 : 0 ≤ T := dist_nonneg
    have hle : ∀ s s', 0 ≤ s → s ≤ s' → s' ≤ T → dist (γ s) (γ s') ≤ s' - s := fun s s' h1 h2 h3 => by
      simpa using hγ.dist_le s s' h1 h2 h3 1 fun _ _ => le_rfl
    have key : ∀ s s', 0 ≤ s → s ≤ s' → s' ≤ T → dist (γ s) (γ s') = s' - s := fun s s' hs hss hs' => by
      have k1 := hle 0 s le_rfl hs (hss.trans hs')
      have k2 := hle s s' hs hss hs'
      have k3 := hle s' T (hs.trans hss) hs' le_rfl
      have k4 := dist_triangle4 (γ 0) (γ s) (γ s') (γ T)
      rw [h0, h1] at k4
      rw [h0] at k1
      rw [h1] at k3
      linarith
    refine ⟨fun s => γ (s * T), by simp [h0], by simp [h1], fun s hs s' hs' => ?_⟩
    rcases le_total s s' with h | h
    · rw [key _ _ (mul_nonneg hs.1 hT0) (mul_le_mul_of_nonneg_right h hT0) (mul_le_of_le_one_left hT0 hs'.2), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 h)]
      ring
    · rw [dist_comm, key _ _ (mul_nonneg hs'.1 hT0) (mul_le_mul_of_nonneg_right h hT0) (mul_le_of_le_one_left hT0 hs.2),
        abs_of_nonneg (sub_nonneg.2 h)]
      ring

end Causal
