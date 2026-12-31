import Causal.Cone.Local
import Causal.Static

/-!
# The distance given by a speed

Target `T-loc-dominating-slab` (`programme/roadmap.toml`, DEC-386), the distance `d'` of `thm:slab` (1) (`lectures/ett/16-dominating.tex`). **No label is marked.**

> Let $h'=\omega(\rho)^{-2}h$, a continuous Riemannian metric, and $d'(x,y)$ the infimum of the lengths, for $h'$, of the curves from $x$ to $y$ […] It is a
> distance which defines the topology of $N$. […] So $d'$ is complete, and two points are joined by a shortest path.

`N` is a metric space which is proper and geodesic, `w : N → ℝ` a continuous positive function, the speed which is allowed at each point. No derivative and no
Riemannian metric is needed: `d'(x, y)` is **the smallest time in which one goes from `x` to `y` at the speed `w`**.

* `IsRun w γ a b`: `γ` goes at most at the speed `w`: `d(γ s, γ s') ≤ K (s' - s)` for each bound `K` of `w ∘ γ` on `[s, s']`. Restriction, reversal, end to end.
* `SpeedFn N`: a speed `w` such that the runs do not go to infinity in a finite time (`confined`). For `w = ω(ρ)` it is the condition `∫ 1/ω = ∞`
  (`SlowGrowth.speedFn`, `Causal.DominatingSlab.Growth`).
* `SpeedFn.mem_times_of_forall_gt`: a limit of runs is a run (Arzelà–Ascoli); so the smallest time is attained (`runDist_mem`).
* `SpeedFn.Space v`: `N` with the distance `runDist`: a `MetricSpace`, which is a **`GeodesicSpace`** and a **`ProperSpace`**, hence complete; `SpeedFn.homeo`: the
  distance defines the topology of `N`.
* `IsRun.lipOn`: a run is `1`-Lipschitz for the new distance.

## Hypothesis checklist

| the text | here |
|---|---|
| `N` a complete Riemannian manifold | ⚠ weakened: a proper geodesic metric space |
| the speed `ω(ρ)` | ⚠ weakened: any continuous positive `w` without escape |

## SCOPE (disclosed)

* `runDist` is not compared in Lean with the infimum `δ` of the lengths for `h' = w⁻² h`; `thm:slab` (1) asks for a distance with the properties proved here, and
  names none. By hand, the two are equal on a Riemannian manifold.
  `runDist ≤ δ`: a path which is piecewise of class `C¹`, of length less than `L` for `h'`, can be followed in the time `L` with a speed at most `1` for `h'`, that is
  at most `w` for `h`; it is then a run.
  `δ ≤ runDist`: let `γ` be a run on `[0, T]`, `ε > 0`, and `z = γ r`. Since `w` is continuous, `δ(y, y') ≤ (1 + ε) d(y, y') / w(z)` for `y, y'` near `z` (follow an almost
  shortest path for `h`, which stays near `z`), and `d(γ s, γ s') ≤ (1 + ε) w(z) |s - s'|` for `s, s'` near `r`. So `δ(γ s, γ s') ≤ (1 + ε)² |s - s'|` near each `r`, and,
  by adding over a subdivision, `δ(γ 0, γ T) ≤ (1 + ε)² T`.
  An explicit value: `Growing.dist_zero` (`Causal.Model.DominatingSlab`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Metric
open scoped NNReal

universe u

variable {N : Type u} [MetricSpace N]

/-- **A run** on `[a, b]` for the speed `w : N → ℝ`: a continuous path which covers in the time `s' - s` a distance at most
`K (s' - s)`, for each bound `K` of the speed `w` along the path between `s` and `s'`. For `w` continuous this is
`d(γ s, γ s') ≤ ∫ w (γ r) dr` over `[s, s']`. -/
structure IsRun (w : N → ℝ) (γ : ℝ → N) (a b : ℝ) : Prop where
  continuousOn : ContinuousOn γ (Icc a b)
  dist_le : ∀ s s', a ≤ s → s ≤ s' → s' ≤ b → ∀ K, (∀ r ∈ Icc s s', w (γ r) ≤ K) → dist (γ s) (γ s') ≤ K * (s' - s)

namespace IsRun

variable {w : N → ℝ} {γ γ' : ℝ → N} {a b c a' b' : ℝ}

theorem restrict (h : IsRun w γ a b) (ha : a ≤ a') (hb : b' ≤ b) : IsRun w γ a' b' :=
  ⟨h.continuousOn.mono (Icc_subset_Icc ha hb), fun s s' h1 h2 h3 => h.dist_le s s' (ha.trans h1) h2 (h3.trans hb)⟩

theorem shift (h : IsRun w γ a b) (m : ℝ) : IsRun w (fun t => γ (t + m)) (a - m) (b - m) := by
  refine ⟨h.continuousOn.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun s s' h1 h2 h3 K hK => ?_⟩
  have := h.dist_le (s + m) (s' + m) (by linarith) (by linarith) (by linarith) K fun r hr => by
    have := hK (r - m) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simpa using this
  rwa [add_sub_add_right_eq_sub] at this

theorem reverse (h : IsRun w γ a b) : IsRun w (fun t => γ (-t)) (-b) (-a) := by
  refine ⟨h.continuousOn.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun s s' h1 h2 h3 K hK => ?_⟩
  have := h.dist_le (-s') (-s) (by linarith) (by linarith) (by linarith) K fun r hr => by
    have := hK (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simpa using this
  rw [dist_comm]
  rwa [neg_sub_neg] at this

theorem const (hw : ∀ x, 0 < w x) (x : N) (a b : ℝ) : IsRun w (fun _ => x) a b :=
  ⟨continuousOn_const, fun s s' _ h2 _ K hK => by
    rw [dist_self]
    exact mul_nonneg ((hw x).le.trans (hK s ⟨le_rfl, h2⟩)) (sub_nonneg.2 h2)⟩

theorem concat (h : IsRun w γ a b) (h' : IsRun w γ' b c) (hb : γ b = γ' b) :
    IsRun w (fun t => if t ≤ b then γ t else γ' t) a c := by
  set δ : ℝ → N := fun t => if t ≤ b then γ t else γ' t with hδ
  have e1 : ∀ t, t ≤ b → δ t = γ t := fun t ht => if_pos ht
  have e2 : ∀ t, b ≤ t → δ t = γ' t := fun t ht => by
    rcases ht.eq_or_lt with rfl | h
    · rw [e1 _ le_rfl, hb]
    · exact if_neg (not_le.2 h)
  refine ⟨?_, fun s s' h1 h2 h3 K hK => ?_⟩
  · have h1 : ContinuousOn δ (Icc a c ∩ Iic b) := (h.continuousOn.mono fun t ht => ⟨ht.1.1, ht.2⟩).congr fun t ht => e1 t ht.2
    have h2 : ContinuousOn δ (Icc a c ∩ Ici b) := (h'.continuousOn.mono fun t ht => ⟨ht.2, ht.1.2⟩).congr fun t ht => e2 t ht.2
    have h3 := h1.union_of_isClosed h2 (isClosed_Icc.inter isClosed_Iic) (isClosed_Icc.inter isClosed_Ici)
    rwa [← inter_union_distrib_left, Iic_union_Ici, inter_univ] at h3
  · rcases le_total s' b with hs' | hs'
    · rw [e1 s (h2.trans hs'), e1 s' hs']
      exact h.dist_le s s' h1 h2 hs' K fun r hr => by rw [← e1 r (hr.2.trans hs')]; exact hK r hr
    rcases le_total b s with hs | hs
    · rw [e2 s hs, e2 s' hs']
      exact h'.dist_le s s' hs h2 h3 K fun r hr => by rw [← e2 r (hs.trans hr.1)]; exact hK r hr
    · have k1 := h.dist_le s b h1 hs le_rfl K fun r hr => by rw [← e1 r hr.2]; exact hK r ⟨hr.1, hr.2.trans hs'⟩
      have k2 := h'.dist_le b s' le_rfl hs' h3 K fun r hr => by rw [← e2 r hr.1]; exact hK r ⟨hs.trans hr.1, hr.2⟩
      rw [e1 s hs, e2 s' hs']
      have := dist_triangle (γ s) (γ b) (γ' s')
      rw [hb] at this k1
      linarith

/-- A run goes on by standing still. -/
theorem extend (hw : ∀ x, 0 < w x) (h : IsRun w γ a b) (c : ℝ) :
    IsRun w (fun t => if t ≤ b then γ t else γ b) a c := h.concat (.const hw (γ b) b c) rfl

/-- Along a run whose speed is bounded by `K`, the path is `K`-Lipschitz. -/
theorem lipschitzOnWith (h : IsRun w γ a b) {K : ℝ≥0} (hK : ∀ r ∈ Icc a b, w (γ r) ≤ K) : LipschitzOnWith K γ (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
  rcases le_total s s' with hle | hle
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    exact h.dist_le s s' hs.1 hle hs'.2 K fun r hr => hK r ⟨hs.1.trans hr.1, hr.2.trans hs'.2⟩
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle)]
    exact h.dist_le s' s hs'.1 hle hs.2 K fun r hr => hK r ⟨hs'.1.trans hr.1, hr.2.trans hs.2⟩

end IsRun

/-- **A speed without escape**: a continuous positive function `w`, such that the runs which start at a point and last at most a given time
stay in a ball. -/
structure SpeedFn (N : Type u) [MetricSpace N] where
  /-- the speed allowed at a point -/
  w : N → ℝ
  continuous : Continuous w
  pos : ∀ x, 0 < w x
  confined : ∀ (x : N) (T : ℝ), ∃ R, ∀ (γ : ℝ → N) (b : ℝ), b ≤ T → IsRun w γ 0 b → γ 0 = x → ∀ s ∈ Icc 0 b, dist (γ s) x ≤ R

namespace SpeedFn

variable (v : SpeedFn N)

/-- The durations of the runs from `x` to `y`. -/
def times (x y : N) : Set ℝ := {T | 0 ≤ T ∧ ∃ γ, IsRun v.w γ 0 T ∧ γ 0 = x ∧ γ T = y}

variable {v} {x y z : N} {T T' : ℝ}

theorem times_mono (h : T ∈ v.times x y) (hT : T ≤ T') : T' ∈ v.times x y := by
  obtain ⟨h0, γ, h1, h2, h3⟩ := h
  refine ⟨h0.trans hT, _, h1.extend v.pos T', by simp [h0, h2], ?_⟩
  by_cases h : T' ≤ T
  · simp only [le_antisymm h hT, le_refl, if_true, h3]
  · simp only [h, if_false, h3]

theorem times_symm (h : T ∈ v.times x y) : T ∈ v.times y x := by
  obtain ⟨h0, γ, h1, h2, h3⟩ := h
  have := h1.reverse.shift (-T)
  refine ⟨h0, _, by simpa using this, by simpa using h3, by simpa using h2⟩

theorem times_add (h : T ∈ v.times x y) (h' : T' ∈ v.times y z) : T + T' ∈ v.times x z := by
  obtain ⟨h0, γ, h1, h2, h3⟩ := h
  obtain ⟨h0', γ', h1', h2', h3'⟩ := h'
  have h4 := h1'.shift (-T)
  rw [zero_sub, neg_neg, sub_neg_eq_add, add_comm T'] at h4
  refine ⟨add_nonneg h0 h0', _, h1.concat h4 (by simp [h2', h3]), by simp [h0, h2], ?_⟩
  by_cases h : T + T' ≤ T
  · have : T' = 0 := le_antisymm (by linarith) h0'
    subst this
    simp [h3, ← h2', ← h3']
  · simp [h, h3']

/-- A run of a time `T` gives a duration, wherever it is cut. -/
theorem _root_.Causal.IsRun.mem_times {γ : ℝ → N} {a b s s' : ℝ} (h : IsRun v.w γ a b) (hs : a ≤ s) (hss : s ≤ s') (hs' : s' ≤ b) :
    s' - s ∈ v.times (γ s) (γ s') := by
  have := (h.restrict hs hs').shift s
  rw [sub_self] at this
  exact ⟨sub_nonneg.2 hss, _, this, by simp, by simp⟩

variable (v) in
/-- A bound of the speed on a ball. -/
theorem exists_le_closedBall [ProperSpace N] (x : N) (R : ℝ) : ∃ K : ℝ≥0, 0 < K ∧ ∀ y ∈ closedBall x R, v.w y ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall x R).bddAbove_image v.continuous.continuousOn
  exact ⟨(max K 1).toNNReal, Real.toNNReal_pos.2 (zero_lt_one.trans_le (le_max_right K 1)),
    fun y hy => ((hK (mem_image_of_mem _ hy)).trans (le_max_left K 1)).trans (Real.le_coe_toNNReal _)⟩

variable (v) in
theorem exists_closedBall_le [ProperSpace N] (x : N) {R : ℝ} (hR : 0 ≤ R) : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ closedBall x R, m ≤ v.w y := by
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall x R).exists_isMinOn ⟨x, mem_closedBall_self hR⟩ v.continuous.continuousOn
  exact ⟨v.w z, v.pos z, fun y hy => hz hy⟩

/-- **A shortest path is a run**, at a speed `m` which is allowed in a ball. -/
theorem div_mem_times [GeodesicSpace N] {R m : ℝ} (hm : 0 < m) (h : ∀ z ∈ closedBall x R, m ≤ v.w z) (hR : dist x y ≤ R) :
    dist x y / m ∈ v.times x y := by
  rcases eq_or_ne x y with rfl | hne
  · rw [dist_self, zero_div]
    exact ⟨le_rfl, _, .const v.pos x 0 0, rfl, rfl⟩
  have hd : 0 < dist x y := dist_pos.2 hne
  have hT : 0 < dist x y / m := div_pos hd hm
  obtain ⟨γ, h0, h1, hγ⟩ := exists_segment x y hT
  have hγ' : ∀ τ ∈ Icc 0 (dist x y / m), ∀ τ' ∈ Icc 0 (dist x y / m), dist (γ τ) (γ τ') = m * |τ - τ'| := fun τ hτ τ' hτ' => by
    rw [hγ τ hτ τ' hτ', sub_zero, div_div_cancel₀ hd.ne']
  refine ⟨hT.le, γ, ⟨?_, fun s s' h1 h2 h3 K hK => ?_⟩, h0, h1⟩
  · refine LipschitzOnWith.continuousOn (K := m.toNNReal) (LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_)
    rw [Real.coe_toNNReal _ hm.le, Real.dist_eq]
    exact (hγ' s hs s' hs').le
  · rw [hγ' s ⟨h1, h2.trans h3⟩ s' ⟨h1.trans h2, h3⟩, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)]
    refine mul_le_mul_of_nonneg_right ((h (γ s) ?_).trans (hK s ⟨le_rfl, h2⟩)) (sub_nonneg.2 h2)
    have hs : s ∈ Icc 0 (dist x y / m) := ⟨h1, h2.trans h3⟩
    rw [mem_closedBall, ← h0, hγ' s hs 0 ⟨le_rfl, hT.le⟩, sub_zero, abs_of_nonneg h1]
    calc m * s ≤ m * (dist x y / m) := mul_le_mul_of_nonneg_left hs.2 hm.le
      _ = dist x y := mul_div_cancel₀ _ hm.ne'
      _ ≤ R := hR

theorem times_nonempty [ProperSpace N] [GeodesicSpace N] (x y : N) : (v.times x y).Nonempty := by
  obtain ⟨m, hm, h⟩ := v.exists_closedBall_le x (R := dist x y) dist_nonneg
  exact ⟨_, div_mem_times hm h le_rfl⟩

/-- **The durations are closed**: a limit of runs is a run (Arzelà–Ascoli). -/
theorem mem_times_of_forall_gt [ProperSpace N] (hT : 0 ≤ T) (h : ∀ T' > T, T' ∈ v.times x y) : T ∈ v.times x y := by
  -- runs of duration `T + 1/(n+1)`, prolonged until `T + 1`
  set u : ℕ → ℝ := fun n => T + 1 / ((n : ℝ) + 1) with hu
  have hu0 : ∀ n, T < u n := fun n => lt_add_of_pos_right _ (by positivity)
  have hu1 : ∀ n, u n ≤ T + 1 := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
    simp only [hu]; linarith
  have hrun : ∀ n, ∃ γ, IsRun v.w γ 0 (T + 1) ∧ γ 0 = x ∧ γ (u n) = y := fun n => by
    obtain ⟨h0, γ, h1, h2, h3⟩ := h _ (hu0 n)
    exact ⟨_, h1.extend v.pos (T + 1), by simp [h0, h2], by simp [h3]⟩
  choose g hg hg0 hgu using hrun
  have hL : 0 < T + 1 := by linarith
  obtain ⟨R, hR⟩ := v.confined x (T + 1)
  have hgR : ∀ n, ∀ s ∈ Icc 0 (T + 1), g n s ∈ closedBall x R := fun n s hs => hR _ _ le_rfl (hg n) (hg0 n) s hs
  obtain ⟨K, hK0, hK⟩ := v.exists_le_closedBall x R
  have hmap : ∀ r ∈ Icc (0 : ℝ) 1, (T + 1) * r ∈ Icc 0 (T + 1) := fun r hr =>
    ⟨mul_nonneg hL.le hr.1, by nlinarith [hr.2]⟩
  have hlip : ∀ n, LipschitzOnWith (K * (T + 1).toNNReal) (fun r => g n ((T + 1) * r)) (Icc 0 1) := fun n => by
    refine LipschitzOnWith.of_dist_le_mul fun r hr r' hr' => ?_
    refine ((hg n).lipschitzOnWith (fun s hs => hK _ (hgR n s hs)) |>.dist_le_mul _ (hmap r hr) _ (hmap r' hr')).trans_eq ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hL, Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ hL.le, mul_assoc]
  obtain ⟨φ, d, hφ, hd, -, hlim⟩ := exists_subseq_of_lipschitzOnWith (isCompact_closedBall x R) hlip
    fun n r hr => hgR n _ (hmap r hr)
  have hdiv : ∀ t ∈ Icc 0 (T + 1), t / (T + 1) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg ht.1 hL.le, (div_le_one hL).2 ht.2⟩
  have hpt : ∀ t ∈ Icc 0 (T + 1), Tendsto (fun n => g (φ n) t) atTop (𝓝 (d (t / (T + 1)))) := fun t ht => by
    have := (hlim _ (hdiv t ht)).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin (hdiv t ht)))
    refine this.congr fun n => ?_
    simp only [Function.comp, id]
    rw [mul_div_cancel₀ _ hL.ne']
  refine ⟨hT, fun t => d (t / (T + 1)), ⟨?_, fun s s' h1 h2 h3 K' hK' => ?_⟩, ?_, ?_⟩
  · exact hd.continuousOn.comp (by fun_prop) fun t ht => hdiv t ⟨ht.1, ht.2.trans (by linarith)⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set η := ε / (s' - s + 1) with hη
    have hη0 : 0 < η := div_pos hε (by linarith)
    -- the speed along the runs is at most `K' + η` between `s` and `s'`
    have hev : ∀ᶠ n in atTop, ∀ r ∈ Icc (s / (T + 1)) (s' / (T + 1)), v.w (g (φ n) ((T + 1) * r)) ≤ K' + η := by
      refine isCompact_Icc.induction_on (p := fun A => ∀ᶠ n in atTop, ∀ r ∈ A, v.w (g (φ n) ((T + 1) * r)) ≤ K' + η)
        (by simp) (fun A B hAB h => h.mono fun n hn r hr => hn r (hAB hr))
        (fun A B hA hB => (hA.and hB).mono fun n hn r hr => hr.elim (hn.1 r) (hn.2 r)) fun r hr => ?_
      have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨(div_nonneg h1 hL.le).trans hr.1, hr.2.trans ((div_le_one hL).2 (by linarith))⟩
      have hw : v.w (d r) < K' + η := by
        have := hK' ((T + 1) * r) ⟨by rw [mul_comm]; exact (div_le_iff₀ hL).1 hr.1, by rw [mul_comm]; exact (le_div_iff₀ hL).1 hr.2⟩
        rw [mul_div_cancel_left₀ _ hL.ne'] at this
        linarith
      have h4 := (v.continuous.tendsto _).comp (hlim r hrI) |>.eventually (Iio_mem_nhds hw)
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h4
      have hsub : Icc (s / (T + 1)) (s' / (T + 1)) ⊆ Icc 0 1 := fun q hq =>
        ⟨(div_nonneg h1 hL.le).trans hq.1, hq.2.trans ((div_le_one hL).2 (by linarith))⟩
      exact ⟨{q | Q q}, nhdsWithin_mono _ hsub hQ, hP.mono fun n hn q hq => le_of_lt (hPQ hn hq)⟩
    have h5 : ∀ᶠ n in atTop, dist (g (φ n) s) (g (φ n) s') ≤ (K' + η) * (s' - s) := hev.mono fun n hn =>
      (hg (φ n)).dist_le s s' h1 h2 (by linarith) _ fun r hr => by
        have := hn (r / (T + 1)) ⟨div_le_div_of_nonneg_right hr.1 hL.le, div_le_div_of_nonneg_right hr.2 hL.le⟩
        rwa [mul_div_cancel₀ _ hL.ne'] at this
    have h6 := le_of_tendsto ((hpt s ⟨h1, by linarith⟩).dist (hpt s' ⟨h1.trans h2, by linarith⟩)) h5
    refine h6.trans ?_
    have h7 : η * (s' - s) ≤ ε := by
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · refine tendsto_nhds_unique (hpt 0 ⟨le_rfl, hL.le⟩) ?_
    simp only [hg0]; exact tendsto_const_nhds
  · have hTI : T ∈ Icc 0 (T + 1) := ⟨hT, by linarith⟩
    have hun : ∀ n, u n / (T + 1) ∈ Icc (0 : ℝ) 1 := fun n => hdiv _ ⟨hT.trans (hu0 n).le, hu1 n⟩
    have hut : Tendsto (fun n => u (φ n) / (T + 1)) atTop (𝓝[Icc 0 1] (T / (T + 1))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.div_const ?_ _, Eventually.of_forall fun n => hun _⟩
      have : Tendsto u atTop (𝓝 (T + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at this
      exact this.comp hφ.tendsto_atTop
    refine tendsto_nhds_unique ((hlim _ (hdiv T hTI)).comp (tendsto_id.prodMk hut)) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    simp only [Function.comp, id]
    rw [mul_div_cancel₀ _ hL.ne', hgu]

/-! ### The distance -/

variable (v) in
/-- **The distance of the speed `w`**: the smallest duration of a run from `x` to `y`. -/
noncomputable def runDist (x y : N) : ℝ := sInf (v.times x y)

theorem runDist_le (h : T ∈ v.times x y) : v.runDist x y ≤ T := csInf_le ⟨0, fun _ h => h.1⟩ h

variable [ProperSpace N] [GeodesicSpace N]

/-- The smallest duration is the duration of a run. -/
theorem runDist_mem (x y : N) : v.runDist x y ∈ v.times x y := by
  have h0 := times_nonempty (v := v) x y
  refine mem_times_of_forall_gt (le_csInf h0 fun _ h => h.1) fun T' hT' => ?_
  obtain ⟨T, hT, h⟩ := exists_lt_of_csInf_lt h0 hT'
  exact times_mono hT h.le

theorem runDist_le_iff : v.runDist x y ≤ T ↔ T ∈ v.times x y := ⟨times_mono (runDist_mem x y), runDist_le⟩

theorem runDist_self (x : N) : v.runDist x x = 0 :=
  le_antisymm (runDist_le ⟨le_rfl, _, .const v.pos x 0 0, rfl, rfl⟩) (runDist_mem x x).1

theorem runDist_comm (x y : N) : v.runDist x y = v.runDist y x :=
  le_antisymm (runDist_le (times_symm (runDist_mem y x))) (runDist_le (times_symm (runDist_mem x y)))

theorem runDist_triangle (x y z : N) : v.runDist x z ≤ v.runDist x y + v.runDist y z :=
  runDist_le (times_add (runDist_mem x y) (runDist_mem y z))

theorem eq_of_runDist_eq_zero (h : v.runDist x y = 0) : x = y := by
  obtain ⟨-, γ, -, h0, h1⟩ := runDist_mem (v := v) x y
  rw [h] at h1
  exact h0.symm.trans h1

/-- `N` with the distance of the speed `w`. -/
def Space (_v : SpeedFn N) : Type u := N

noncomputable instance : MetricSpace v.Space where
  dist := v.runDist
  dist_self := runDist_self (N := N)
  dist_comm := runDist_comm (N := N)
  dist_triangle := runDist_triangle (N := N)
  eq_of_dist_eq_zero := eq_of_runDist_eq_zero (N := N)

variable (v) in
/-- The identity, from `N` to `N` with the new distance. -/
def toSpace : N ≃ v.Space := Equiv.refl N

theorem dist_toSpace_le_iff : dist (v.toSpace x) (v.toSpace y) ≤ T ↔ T ∈ v.times x y := runDist_le_iff

/-- **A run is `1`-Lipschitz for the new distance.** -/
theorem _root_.Causal.IsRun.lipOn {γ : ℝ → N} {a b : ℝ} (h : IsRun v.w γ a b) : LipOn 1 (fun t => v.toSpace (γ t)) a b := by
  intro s hs s' hs'
  rw [one_mul]
  rcases le_total s s' with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    exact dist_toSpace_le_iff.2 (h.mem_times hs.1 hle hs'.2)
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    exact dist_toSpace_le_iff.2 (h.mem_times hs'.1 hle hs.2)

/-- The new distance is geodesic. -/
instance : GeodesicSpace v.Space where
  exists_geodesic x y := by
    obtain ⟨hT, γ, hγ, h0, h1⟩ := runDist_mem (N := N) (v := v) x y
    set T := runDist (N := N) v x y with hTdef
    have hTd : dist x y = T := rfl
    refine ⟨fun s => v.toSpace (γ (s * T)), by simp only [zero_mul]; exact h0, by simp only [one_mul]; exact h1, ?_⟩
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s * T ∈ Icc 0 T := fun s hs => ⟨mul_nonneg hs.1 hT, mul_le_of_le_one_left hT hs.2⟩
    have hle : ∀ s ∈ Icc 0 T, ∀ s' ∈ Icc 0 T, dist (v.toSpace (γ s)) (v.toSpace (γ s')) ≤ |s - s'| := fun s hs s' hs' => by
      simpa using hγ.lipOn s hs s' hs'
    have key : ∀ s ∈ Icc 0 T, ∀ s' ∈ Icc 0 T, s ≤ s' → dist (v.toSpace (γ s)) (v.toSpace (γ s')) = s' - s := by
      intro s hs s' hs' hss
      have k1 := hle 0 ⟨le_rfl, hT⟩ s hs
      have k2 := hle s hs s' hs'
      have k3 := hle s' hs' T ⟨hT, le_rfl⟩
      rw [zero_sub, abs_neg, abs_of_nonneg hs.1] at k1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hss)] at k2
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs'.2)] at k3
      have k4 := dist_triangle4 (v.toSpace (γ 0)) (v.toSpace (γ s)) (v.toSpace (γ s')) (v.toSpace (γ T))
      have k5 : dist (v.toSpace (γ 0)) (v.toSpace (γ T)) = T := by rw [h0, h1]; exact hTd
      linarith
    intro s hs s' hs'
    rw [hTd]
    rcases le_total s s' with h | h
    · rw [key _ (hmem s hs) _ (hmem s' hs') (mul_le_mul_of_nonneg_right h hT), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      ring
    · rw [dist_comm, key _ (hmem s' hs') _ (hmem s hs) (mul_le_mul_of_nonneg_right h hT), abs_of_nonneg (sub_nonneg.2 h)]
      ring

/-- A ball of the new distance is in a ball of the old one. -/
theorem exists_dist_le (x : N) (T : ℝ) : ∃ R, ∀ y, dist (v.toSpace x) (v.toSpace y) ≤ T → dist y x ≤ R := by
  obtain ⟨R, hR⟩ := v.confined x T
  refine ⟨R, fun y hy => ?_⟩
  obtain ⟨h0, γ, h1, h2, h3⟩ := dist_toSpace_le_iff.1 hy
  exact h3 ▸ hR γ T le_rfl h1 h2 T ⟨h0, le_rfl⟩

theorem exists_dist_le_mul (x : N) : ∃ K > 0, ∀ y, dist (v.toSpace x) (v.toSpace y) ≤ 1 →
    dist x y ≤ K * dist (v.toSpace x) (v.toSpace y) := by
  obtain ⟨R, hR⟩ := v.confined x 1
  obtain ⟨K, hK0, hK⟩ := v.exists_le_closedBall x R
  refine ⟨K, hK0, fun y hy => ?_⟩
  obtain ⟨h0, γ, h1, h2, h3⟩ := runDist_mem (v := v) x y
  have h4 := h1.dist_le 0 _ le_rfl h0 le_rfl K fun r hr => hK _ (hR γ _ hy h1 h2 r hr)
  rwa [h2, h3, sub_zero] at h4

theorem exists_mul_dist_le (x : N) : ∃ m > 0, ∀ y, dist x y ≤ 1 → dist (v.toSpace x) (v.toSpace y) ≤ dist x y / m := by
  obtain ⟨m, hm, h⟩ := v.exists_closedBall_le x zero_le_one
  exact ⟨m, hm, fun y hy => runDist_le (div_mem_times hm h hy)⟩

theorem continuous_toSpace : Continuous v.toSpace := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨m, hm, h⟩ := exists_mul_dist_le (v := v) x
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 : Tendsto (fun y => dist x y / m) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y => dist x y / m := by fun_prop
    simpa using this.tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [closedBall_mem_nhds x one_pos] with y hy
  rw [dist_comm]
  exact h y (by rw [dist_comm]; exact hy)

theorem continuous_toSpace_symm : Continuous v.toSpace.symm := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨K, -, h⟩ := exists_dist_le_mul (v := v) (v.toSpace.symm x)
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 : Tendsto (fun y => K * dist x y) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y => K * dist x y := by fun_prop
    simpa using this.tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [closedBall_mem_nhds x one_pos] with y hy
  rw [dist_comm]
  exact h (v.toSpace.symm y) (by rw [dist_comm]; exact hy)

variable (v) in
/-- **The new distance defines the topology of `N`.** -/
def homeo : N ≃ₜ v.Space where
  toEquiv := v.toSpace
  continuous_toFun := continuous_toSpace
  continuous_invFun := continuous_toSpace_symm

@[simp] theorem homeo_apply : v.homeo x = v.toSpace x := rfl

/-- **The closed balls of the new distance are compact**; so it is complete. -/
instance : ProperSpace v.Space where
  isCompact_closedBall x r := by
    obtain ⟨R, hR⟩ := exists_dist_le (v := v) (v.toSpace.symm x) r
    refine ((isCompact_closedBall (v.toSpace.symm x) R).image v.homeo.continuous).of_isClosed_subset isClosed_closedBall
      fun y hy => ⟨v.toSpace.symm y, hR _ ?_, rfl⟩
    rw [dist_comm]; exact hy

end SpeedFn

end Causal
