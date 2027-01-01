import Causal.Model.HeatHorizontal.Analytic
import Causal.DeterminationGauge
import Causal.ExtensibleAlongCurve

/-!
# The equation of heat is dominated by the horizontal half-lines

Target `T-loc-heat-horizontal` (`programme/roadmap.toml`); layer 3: a model. **No label is marked**: there is no label. The claim is that of
`programme/pde/atlas.toml`, entry `heat`.

> The half-line of each vector (0,e), e != 0: t is constant along it. […] Every causality which is t-increasing, cone or not; the opposite
> ones too [do not dominate].

> The sentence « some equations are dominated by nothing useful » is not right for heat: the lateral causality is useful […]. What does not
> exist is a causality in which time passes.

* `determinedByPast_heat_of_horizontal`, `determinedByFuture_heat_of_horizontal`: for any causality such that, in each open set, `p` has
  another point before it (after it) on its horizontal line, each solution is determined by the past (the future).
* **`horizontal_dominates_heat`**: the causality of the half-line of `(0, a)`, `a ≠ 0`, dominates the equation of heat.
* **`rayCausality_dominates_heat_iff`**: the causality of the half-line of `e ≠ 0` dominates iff `e` is horizontal; if not, at no solution.
* **`heat_horizontal_not_in_time`**: both horizontal half-lines dominate, and no causality along which the time increases does, at any solution.
* `not_dominates_heat_of_decreasing`: nor does a causality along which the time decreases.
* `horizontal_domain`: for `S = T × {0}`, `D⁺(S) ∪ D⁻(S) = T × ℝ`.
* `heat_eventuallyEq_of_vertical`: two solutions on `ℝ²` equal near each point of `T × {0}`, `T` closed, are equal near each point of `T × ℝ`,
  by the theorem on the domains (`heat_eq_zero_of_vertical` with `0`). `exists_vertical_example`: the hypotheses hold for a solution which is
  not `0` everywhere; `heat_eq_of_slice`: for one `t`, it is enough that `f(t, ·) = g(t, ·)` near one point.

## Hypothesis checklist

| the claim | here |
|---|---|
| solutions of class `C^∞` on the open sets of `ℝ × ℝ` | ✓ `heatEquation` (`Causal.Model.Dominating`) |
| the half-line of `(0, 1)`, `≪` empty | ✓ `rayCausality (0, 1) _`; ⚠ weakened to `(0, a)`, `a ≠ 0` |

## SCOPE (disclosed)

* One space dimension, and half-lines only. For `ℝ × F`, `F` Euclidean, and for the closed cone fields with regular fibres, constant or not:
  `Causal.Model.HeatCones.Dominates`.
* Nothing is said of the existence of a solution with given data near `T × {0}`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.HeatHorizontal

open Set TopologicalSpace Topology Filter Metric Causality

variable {C : Causality (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}

/-! ### Domination -/

/-- **If each point has, in each open set, another point before it on its horizontal line, each solution is determined by the past.** -/
theorem determinedByPast_heat_of_horizontal
    (hC : ∀ (U : Opens (ℝ × ℝ)) (p : ℝ × ℝ), p ∈ U → ∃ y, C.le U y p ∧ y ≠ p ∧ y.1 = p.1) (hu : heatEquation.IsSolution u) :
    C.DeterminedByPast heatEquation u := by
  rintro ⟨t₀, x₀⟩ N hN
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  set U : Opens (ℝ × ℝ) := ⟨ball (t₀, x₀) r, isOpen_ball⟩ with hU
  have hmem : ∀ t x, (t, x) ∈ U ↔ t ∈ ball t₀ r ∧ x ∈ ball x₀ r := fun t x => by
    change (t, x) ∈ ball (t₀, x₀) r ↔ _
    rw [← ball_prod_same, mem_prod]
  have hpU : (t₀, x₀) ∈ U := mem_ball_self hr
  refine ⟨U, hpU, hrN, fun v hv h => ?_⟩
  obtain ⟨⟨t₁, x₁⟩, hy, hne, ht⟩ := hC U _ hpU
  obtain rfl : t₁ = t₀ := ht
  have hyU := C.le_mem_left hy
  have hnear : ∀ {g : ℝ × ℝ → ℝ}, (∀ q ∈ U, HeatAt g q) → ∀ q ∈ U, ∀ᶠ r in 𝓝 q, HeatAt g r := fun hg q hq =>
    eventually_of_mem (U.isOpen.mem_nhds hq) hg
  have h1 : ∀ᶠ z in 𝓝 (t₁, x₁), zeroExt U v z = u z := by
    filter_upwards [h _ hy hne, U.isOpen.mem_nhds hyU] with z hz hzU
    rw [zeroExt_of_mem hzU, hz hzU]
  have h2 : ∀ᶠ t in 𝓝 t₁, ∀ᶠ x in 𝓝 x₁, zeroExt U v (t, x) = u (t, x) := h1.curry_nhds
  filter_upwards [continuous_fst.continuousAt.eventually h2] with z hz hzU
  have h3 := (hmem z.1 z.2).1 hzU
  have h4 := eqOn_slice (f := zeroExt U v) (g := u) (J := ball x₀ r) (convex_ball x₀ r).isPreconnected
    (fun x hx => hnear hv _ ((hmem _ _).2 ⟨h3.1, hx⟩))
    (fun x hx => hnear (fun q _ => localEquation_isSolution_iff.1 hu q) _ ((hmem _ _).2 ⟨h3.1, hx⟩))
    ((hmem _ _).1 hyU).2 hz z.2 h3.2
  rw [← h4, zeroExt_of_mem hzU]

/-- **The same with a point after it, and the future.** -/
theorem determinedByFuture_heat_of_horizontal
    (hC : ∀ (U : Opens (ℝ × ℝ)) (p : ℝ × ℝ), p ∈ U → ∃ y, C.le U p y ∧ y ≠ p ∧ y.1 = p.1) (hu : heatEquation.IsSolution u) :
    C.DeterminedByFuture heatEquation u := determinedByPast_heat_of_horizontal (C := C.dual) hC hu

/-- The direction `(0, a)` is not `0`. -/
theorem zero_mk_ne_zero {a : ℝ} (ha : a ≠ 0) : ((0, a) : ℝ × ℝ) ≠ 0 := fun h => ha (congrArg Prod.snd h)

/-- **The horizontal half-lines dominate the equation of heat**, at every solution. -/
theorem horizontal_dominates_heat {a : ℝ} (ha : a ≠ 0) :
    (rayCausality (0, a) (zero_mk_ne_zero ha)).DominatesEquation heatEquation := fun u hu =>
  ⟨determinedByPast_heat_of_horizontal (fun U p hp =>
      let ⟨k, hk, h, _⟩ := rayCausality_exists_ball (he := zero_mk_ne_zero ha) hp
      ⟨_, h, fun h' => by simpa [hk.ne', ha] using congrArg Prod.snd h', by simp⟩) hu,
    determinedByFuture_heat_of_horizontal (fun U p hp =>
      let ⟨k, hk, _, h⟩ := rayCausality_exists_ball (he := zero_mk_ne_zero ha) hp
      ⟨_, h, fun h' => by simpa [hk.ne', ha] using congrArg Prod.snd h', by simp⟩) hu⟩

/-- **The half-line of a vector which is not horizontal dominates at no solution.** -/
theorem not_dominates_heat_of_fst_ne_zero {e : ℝ × ℝ} (he : e ≠ 0) (h1 : e.1 ≠ 0) (hu : heatEquation.IsSolution u) :
    ¬ (rayCausality e he).Dominates heatEquation u := by
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [← dual_dominates_iff]
    refine not_dominates_heat (fun U y p hy hne => ?_) hu
    obtain ⟨k, hk, hk'⟩ := rayCausality_sub_mem (show (rayCausality e he).le U p y from hy)
    have h2 : y.1 - p.1 = k * e.1 := by simpa using congrArg Prod.fst hk'
    have h3 : k ≠ 0 := fun h0 => hne (sub_eq_zero.1 (by rw [hk', h0, zero_smul]))
    have h4 : k * e.1 < 0 := mul_neg_of_pos_of_neg (lt_of_le_of_ne hk h3.symm) h
    linarith
  · exact not_dominates_heat (fun U y p hy hne => rayCausality_fst_lt h hy hne) hu

/-- **No causality along which the time decreases dominates the equation of heat**, at any solution. -/
theorem not_dominates_heat_of_decreasing (hC : ∀ (U : Opens (ℝ × ℝ)) (y p : ℝ × ℝ), C.le U y p → y ≠ p → p.1 < y.1)
    (hu : heatEquation.IsSolution u) : ¬ C.Dominates heatEquation u := fun h =>
  not_dominates_heat (C := C.dual) (fun U y p hy hne => hC U p y hy hne.symm) hu (dual_dominates_iff.2 h)

/-- **The half-line of `e` dominates the equation of heat iff `e` is horizontal.** -/
theorem rayCausality_dominates_heat_iff {e : ℝ × ℝ} (he : e ≠ 0) :
    (rayCausality e he).DominatesEquation heatEquation ↔ e.1 = 0 := by
  constructor
  · intro h
    by_contra h1
    have h0 : heatEquation.IsSolution fun _ => 0 := heatEquation_isSolution_iff.2 ⟨contDiff_const, by simp⟩
    exact not_dominates_heat_of_fst_ne_zero he h1 h0 (h _ h0)
  · intro h
    obtain ⟨t, a⟩ := e
    obtain rfl : t = 0 := h
    exact horizontal_dominates_heat fun ha => he (by rw [ha]; rfl)

/-- **The equation of heat is dominated by both horizontal half-lines, and by no causality along which the time increases**, at
any solution. -/
theorem heat_horizontal_not_in_time :
    (rayCausality (0, 1) (zero_mk_ne_zero one_ne_zero)).DominatesEquation heatEquation ∧
      (rayCausality (0, -1) (zero_mk_ne_zero (neg_ne_zero.2 one_ne_zero))).DominatesEquation heatEquation ∧
      ∀ C : Causality (ℝ × ℝ), (∀ (U : Opens (ℝ × ℝ)) (y p : ℝ × ℝ), C.le U y p → y ≠ p → y.1 < p.1) →
        ∀ u : ℝ × ℝ → ℝ, heatEquation.IsSolution u → ¬ C.Dominates heatEquation u :=
  ⟨horizontal_dominates_heat one_ne_zero, horizontal_dominates_heat (neg_ne_zero.2 one_ne_zero), fun _ hC _ hu => not_dominates_heat hC hu⟩

/-! ### What a vertical segment determines -/

/-- For one `t`: two solutions near the line `{t} × ℝ`, equal at its points near one of them, are equal on it. -/
theorem heat_eq_of_slice {t x₁ : ℝ} (hu : heatEquation.IsSolution u) (hv : heatEquation.IsSolution v)
    (h : ∀ᶠ x in 𝓝 x₁, v (t, x) = u (t, x)) (x : ℝ) : v (t, x) = u (t, x) :=
  eqOn_slice isPreconnected_univ (fun _ _ => Eventually.of_forall (localEquation_isSolution_iff.1 hv))
    (fun _ _ => Eventually.of_forall (localEquation_isSolution_iff.1 hu)) (mem_univ x₁) h x (mem_univ x)

/-- The causality of the half-line of `(0, 1)`. -/
noncomputable abbrev rightward : Causality (ℝ × ℝ) := rayCausality (0, 1) (zero_mk_ne_zero one_ne_zero)

theorem rightward_le {U : Opens (ℝ × ℝ)} {x y : ℝ × ℝ} (h : rightward.le U x y) : x.1 = y.1 ∧ x.2 ≤ y.2 := by
  obtain ⟨k, hk, h⟩ := rayCausality_sub_mem h
  have h1 : y.1 - x.1 = 0 := by simpa using congrArg Prod.fst h
  have h2 : y.2 - x.2 = k := by simpa using congrArg Prod.snd h
  exact ⟨by linarith, by linarith⟩

/-- The horizontal line of `t` is a causal curve. -/
theorem line_causalCurveIn (t : ℝ) : rightward.CausalCurveIn ⊤ univ fun x => (t, x) := by
  refine ⟨univ_nonempty, ordConnected_univ, fun _ _ _ _ => ⟨fun _ _ => trivial, fun x _ N _ hxN => ?_⟩⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 N.isOpen (t, x) hxN
  refine ⟨x - δ, x + δ, by linarith, by linarith, fun s _ s' _ h1 h2 h3 => ?_⟩
  have hmem : ∀ y, x - δ < y → y < x + δ → (t, y) ∈ ball (t, x) δ := fun y h h' => by
    rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt hδ (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hle : (⟨ball (t, x) δ, isOpen_ball⟩ : Opens (ℝ × ℝ)) ≤ N := hb
  exact rightward.le_mono hle ((rayCausality_le_iff_of_convex (convex_ball _ _)).2
    ⟨hmem s h1 (h2.trans h3), hmem s' (h1.trans h2) h3, s' - s, sub_nonneg.2 h2.le, by simp⟩)

/-- **The domain of a vertical set**: for `S = T × {0}`, `D⁺(S) ∪ D⁻(S) = T × ℝ`. -/
theorem horizontal_domain (T : Set ℝ) :
    rightward.futureDomain ⊤ (T ×ˢ {0}) ∪ rightward.pastDomain ⊤ (T ×ˢ {0}) = T ×ˢ univ := by
  refine Subset.antisymm (union_subset (fun p hp => ?_) fun p hp => ?_) ?_
  · obtain ⟨s, hs, hsp⟩ := futureDomain_subset_Jplus hp
    exact ⟨(rightward_le hsp).1 ▸ hs.1, mem_univ _⟩
  · obtain ⟨s, hs, hsp⟩ := futureDomain_subset_Jplus (C := rightward.dual) hp
    exact ⟨(rightward_le (show rightward.le ⊤ p s from hsp)).1.symm ▸ hs.1, mem_univ _⟩
  rintro ⟨t, x⟩ ⟨ht, -⟩
  refine dependenceDomain_subset_union ⟨trivial, ?_⟩
  rintro I c hc ⟨t₀, ht₀, hcp⟩
  by_contra hno
  have hrel : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → (c s).1 = (c s').1 ∧ (c s).2 ≤ (c s').2 := fun s hs s' hs' h =>
    rightward_le (hc.1.le_of_le hs hs' h)
  have hfst : ∀ s ∈ I, (c s).1 = t := fun s hs => by
    rcases le_total s t₀ with h | h
    · rw [(hrel s hs t₀ ht₀ h).1, hcp]
    · rw [← (hrel t₀ ht₀ s hs h).1, hcp]
  have hne : ∀ s ∈ I, (c s).2 ≠ 0 := fun s hs h =>
    hno ⟨c s, ⟨s, hs, rfl⟩, show (c s).1 ∈ T from (hfst s hs).symm ▸ ht, h⟩
  have hcont : ContinuousOn (fun s => (c s).2) I := continuous_snd.comp_continuousOn hc.1.continuousOn_interval
  have hord : ((fun s => (c s).2) '' I).OrdConnected := (hc.1.ordConnected.isPreconnected.image _ hcont).ordConnected
  rcases lt_or_gt_of_ne (hne t₀ ht₀) with h0 | h0
  · -- on the left of `T × {0}`: the curve goes on to `x = 0`
    have hneg : ∀ s ∈ I, (c s).2 < 0 := fun s hs => by
      by_contra h
      obtain ⟨s', hs', h'⟩ := hord.out ⟨t₀, ht₀, rfl⟩ ⟨s, hs, rfl⟩ ⟨h0.le, not_lt.1 h⟩
      exact hne s' hs' h'
    exact hc.2 (extensible_of_eq_comp_monotoneOn (h := fun s => (c s).2) (t' := 0) (line_causalCurveIn t) hc.1
      (fun s hs s' hs' h => (hrel s hs s' hs' h).2) hcont (fun _ _ => mem_univ _)
      (fun s hs => Prod.ext (hfst s hs).symm rfl) (mem_univ _) (fun s hs => (hneg s hs).le)
      fun s hs h => hne s hs (congrArg Prod.snd h).symm)
  · -- on the right: it comes from `x = 0`
    have hpos : ∀ s ∈ I, 0 < (c s).2 := fun s hs => by
      by_contra h
      obtain ⟨s', hs', h'⟩ := hord.out ⟨s, hs, rfl⟩ ⟨t₀, ht₀, rfl⟩ ⟨not_lt.1 h, h0.le⟩
      exact hne s' hs' h'
    exact hc.2 (Extensible.of_dual_reverse (extensible_of_eq_comp_monotoneOn (C := rightward.dual) (γ := fun s => (t, -s))
      (h := fun s => -(c (-s)).2) (t' := 0) (line_causalCurveIn t).reverse hc.1.reverse
      (fun s hs s' hs' h => neg_le_neg (hrel (-s') hs' (-s) hs (neg_le_neg h)).2)
      (hcont.comp continuous_neg.continuousOn fun s hs => hs).neg (fun _ _ => mem_univ _)
      (fun s hs => Prod.ext (hfst (-s) hs).symm (neg_neg _)) (mem_univ _) (fun s hs => neg_nonpos.2 (hpos (-s) hs).le)
      fun s hs h => hne (-s) hs ((congrArg Prod.snd h).symm.trans neg_zero)))

/-- **A vertical segment determines the strip**: two solutions on `ℝ²` equal near each point of `T × {0}`, with `T` closed, are equal near
each point of `T × ℝ`. By the theorem on the domains of dependence. -/
theorem heat_eventuallyEq_of_vertical {T : Set ℝ} (hT : IsClosed T) (hu : heatEquation.IsSolution u) (hv : heatEquation.IsSolution v)
    (huv : ∀ t ∈ T, v =ᶠ[𝓝 (t, 0)] u) {t : ℝ} (ht : t ∈ T) (x : ℝ) : v =ᶠ[𝓝 (t, x)] u :=
  (horizontal_dominates_heat one_ne_zero u hu).eventuallyEq_of_mem_union rayCausality_causallyArcConnected
    (hT.prod isClosed_singleton) hv (by rintro ⟨s, y⟩ ⟨hs, rfl⟩; exact huv s hs)
    ((horizontal_domain T).symm.subset ⟨ht, mem_univ x⟩)

/-- **A solution which is `0` near `T × {0}` is `0` on `T × ℝ`.** -/
theorem heat_eq_zero_of_vertical {T : Set ℝ} (hT : IsClosed T) (hv : heatEquation.IsSolution v)
    (h : ∀ t ∈ T, ∀ᶠ z in 𝓝 (t, (0 : ℝ)), v z = 0) : ∀ z ∈ T ×ˢ (univ : Set ℝ), v z = 0 := fun z hz =>
  (heat_eventuallyEq_of_vertical hT (heatEquation_isSolution_iff.2 ⟨contDiff_const, by simp⟩) hv h hz.1 z.2).self_of_nhds

/-- An instance with `v ≠ 0`: the solution of Tychonoff is `0` near `]-∞, -1] × {0}`, and it is not `0` at `(1, 0)`. So
`v = 0` near `T × {0}` does not imply `v = 0` on `ℝ²`. -/
theorem exists_vertical_example : ∃ v : ℝ × ℝ → ℝ, heatEquation.IsSolution v ∧
    (∀ t ∈ Iic (-1 : ℝ), ∀ᶠ z in 𝓝 (t, (0 : ℝ)), v z = 0) ∧ v (1, 0) ≠ 0 := by
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_tychonoff
  refine ⟨h, heatEquation_isSolution_iff.2 ⟨h1, h2⟩, fun t ht => ?_, by rw [h4 1 one_pos]; exact (Real.exp_pos _).ne'⟩
  have h5 : ∀ᶠ z : ℝ × ℝ in 𝓝 (t, (0 : ℝ)), z.1 < 0 :=
    continuous_fst.continuousAt.eventually_lt continuousAt_const (show t < 0 by linarith [mem_Iic.1 ht])
  filter_upwards [h5] with z hz using h3 z.1 z.2 hz.le

end Causal.HeatHorizontal
