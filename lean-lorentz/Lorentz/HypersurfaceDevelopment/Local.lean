import Lorentz.QuasilinearEquation.Theorems
import Lorentz.BornInfeldGHDs.PastSets
import Causal.ErsUnions

/-!
# A small globally hyperbolic box around a point of an acausal graph

Programme target T-loc-minkowski-hypersurface-development (`programme/roadmap.toml`; layer 3, model `minkowski`). **No label is marked.**
`F` is a finite-dimensional real inner product space, of any dimension, 0 and 1 included; `m` is the metric of `ℝ × F`.

* `minkowskiTime_not_isFutureEnd_of_inextensible`, `minkowskiTime_not_isPastEnd_of_inextensible`: an inextensible causal curve of an
  open `W` (ETT's, only continuous) has no end point in `W`.
* `graphBox f a r`: the points `(t, x)` with `|t - f(a)| < r`, `‖x - a‖ < r`, and `|t - f(y)| < ‖x - y‖` for every `y` of the sphere
  `‖y - a‖ = r`. The last condition says that `(t, x)` is not causally related to the points of the graph over the sphere.
* `graphBox_isCauchySurfaceOn`: if `|f(x) - f(y)| < ‖x - y‖` for `x ≠ y` in the closed ball, the graph of `f` over the open ball is a Cauchy
  surface of the box, for ETT's causal curves.

**The proof.** Let `c` be an inextensible causal curve of the box that misses the graph, above it, say. Its time is bounded below, so it has a past
end point `e`, `e ≤ c(t)` for all `t`, and `e` is on the graph or above it. For `y` in the sphere, `t_e - f(y) < ‖x_e - y‖`, because this holds
at `c(t)`. So `x_e` is not in the sphere: `y = x_e` would give `t_e < f(x_e)`. And `f(y) - t_e ≤ f(y) - f(x_e) < ‖x_e - y‖`. So `e` is in the box,
which is excluded. No tangent plane is used, so the graph may have null tangent vectors.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the graph of `f` acausal | ✓ `|f(x) - f(y)| < ‖x - y‖` for `x ≠ y`, in the closed ball only |
| `f` differentiable | ⚠ weakened: not asked; `f` is 1-Lipschitz on the ball |
| `r > 0` | ⚠ weakened: not asked in `graphBox_isCauchySurfaceOn`; for `r ≤ 0` the box is empty |
| `dim F` finite | ✓ for the end points and for the openness of the box; not asked in the two lemmas on inextensible curves |

## SCOPE (disclosed)

* `minkowskiTime_not_isFutureEnd_of_inextensible` and its twin are, for `F` of finite dimension, cases of `TimeOrientation.not_isFutureEnd_of_inextensible`
  (`Lorentz.TimelikeLines.EndPoints`, a causal C² metric on `W`). Here the proof is direct, for any `F`.
* `IsPastEnd.norm_le` is a step of `exists_isPastEnd_le_of_bddBelow` (`Lorentz.BornInfeldGHDs.PastSets`), stated for any end point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Inextensible causal curves have no end point -/

/-- Along a causal curve of an open `W`, `‖Δx‖ ≤ Δt`. -/
theorem minkowskiTime_norm_le_of_causalCurveIn {W : Opens (ℝ × F)} {I : Set ℝ} {c : ℝ → ℝ × F}
    (hc : (minkowskiTime F).causality.CausalCurveIn W I c) :
    ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1 := fun _ hs _ ht h ↦
  minkowskiTime_le_iff.1 ((minkowskiTime F).causality.le_mono le_top (hc.le_of_le hs ht h))

/-- From a point `y` of `W` a causal curve of `W` leaves to the future, and one arrives from the past. -/
theorem minkowskiTime_exists_vertical {W : Opens (ℝ × F)} {y : ℝ × F} (hy : y ∈ W) :
    (∃ q, q ≠ y ∧ (minkowskiTime F).causality.le W y q) ∧ ∃ q, q ≠ y ∧ (minkowskiTime F).causality.le W q y := by
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 W.isOpen y hy
  have hmem : ∀ δ : ℝ, |δ| < ε → y + (δ, (0 : F)) ∈ Metric.ball y ε := fun δ hδ ↦ by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Prod.norm_def]
    simpa [hε] using hδ
  have h1 : |ε / 2| < ε := by rw [abs_of_pos (by positivity)]; linarith
  have h2 : |-(ε / 2)| < ε := by rwa [abs_neg]
  have hy0 : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
  refine ⟨⟨_, fun h ↦ ?_, minkowskiTime_le_of_norm_le ?_ fun t ht ↦
      hεW ((convex_ball y ε).add_smul_sub_mem hy0 (hmem _ h1) ht)⟩,
    ⟨_, fun h ↦ ?_, minkowskiTime_le_of_norm_le ?_ fun t ht ↦
      hεW ((convex_ball y ε).add_smul_sub_mem (hmem _ h2) hy0 ht)⟩⟩
  · have := congrArg Prod.fst h
    simp at this; linarith
  · simp; positivity
  · have := congrArg Prod.fst h
    simp at this; linarith
  · simp; positivity

/-- Near an end point of a curve with `‖Δx‖ ≤ Δt` the relation to the end point holds in every neighbourhood of it. -/
theorem minkowskiTime_le_of_ball {N : Opens (ℝ × F)} {y z : ℝ × F} {ε : ℝ} (hεN : Metric.ball y ε ⊆ N)
    (hz : z ∈ Metric.ball y ε) :
    (‖y.2 - z.2‖ ≤ y.1 - z.1 → (minkowskiTime F).causality.le N z y) ∧
      (‖z.2 - y.2‖ ≤ z.1 - y.1 → (minkowskiTime F).causality.le N y z) := by
  have hy : y ∈ Metric.ball y ε := Metric.mem_ball_self (dist_nonneg.trans_lt hz)
  exact ⟨fun h ↦ minkowskiTime_le_of_norm_le h fun t ht ↦ hεN ((convex_ball y ε).add_smul_sub_mem hz hy ht),
    fun h ↦ minkowskiTime_le_of_norm_le h fun t ht ↦ hεN ((convex_ball y ε).add_smul_sub_mem hy hz ht)⟩

omit [InnerProductSpace ℝ F] in
/-- A future end point of a curve with `‖Δx‖ ≤ Δt` is in the future of each of its points. -/
theorem IsFutureEnd.norm_le {I : Set ℝ} {c : ℝ → ℝ × F} {y : ℝ × F} (hy : IsFutureEnd I c y)
    (hc : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1) :
    ∀ t ∈ I, ‖y.2 - (c t).2‖ ≤ y.1 - (c t).1 := by
  intro t ht
  have hcl : IsClosed {z : ℝ × F | ‖z.2 - (c t).2‖ ≤ z.1 - (c t).1} := isClosed_le (by fun_prop) (by fun_prop)
  by_contra hn
  obtain ⟨s, hs, h1⟩ := hy _ (hcl.isOpen_compl.mem_nhds hn)
  have h5 : max s t ∈ I := by rcases max_choice s t with h | h <;> rw [h] <;> assumption
  exact h1 _ h5 (le_max_left _ _) (hc t ht _ h5 (le_max_right _ _))

omit [InnerProductSpace ℝ F] in
/-- A past end point of a curve with `‖Δx‖ ≤ Δt` is in the past of each of its points. -/
theorem IsPastEnd.norm_le {I : Set ℝ} {c : ℝ → ℝ × F} {y : ℝ × F} (hy : IsPastEnd I c y)
    (hc : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1) :
    ∀ t ∈ I, ‖(c t).2 - y.2‖ ≤ (c t).1 - y.1 := by
  intro t ht
  have hcl : IsClosed {z : ℝ × F | ‖(c t).2 - z.2‖ ≤ (c t).1 - z.1} := isClosed_le (by fun_prop) (by fun_prop)
  by_contra hn
  obtain ⟨s, hs, h1⟩ := hy _ (hcl.isOpen_compl.mem_nhds hn)
  have h5 : min s t ∈ I := by rcases min_choice s t with h | h <;> rw [h] <;> assumption
  exact h1 _ h5 (min_le_left _ _) (hc _ h5 t ht (min_le_right _ _))

/-- **An inextensible causal curve of an open `W` of Minkowski space has no future end point in `W`.** -/
theorem minkowskiTime_not_isFutureEnd_of_inextensible {W : Opens (ℝ × F)} {I : Set ℝ} {c : ℝ → ℝ × F}
    (hc : (minkowskiTime F).causality.Inextensible W I c) {y : ℝ × F} (hy : y ∈ W) : ¬ IsFutureEnd I c y := fun hend ↦ by
  have hle := hend.norm_le (minkowskiTime_norm_le_of_causalCurveIn hc.1)
  obtain ⟨⟨q, hq, hyq⟩, -⟩ := minkowskiTime_exists_vertical hy
  obtain ⟨e, he, he0, he1⟩ := ((minkowskiTime F).causality_causallyArcConnected W le_top y q).1.1 hyq
  refine hc.2 (Causal.Causality.futureExtensible_of_isCausalFutureEnd (fun _ _ h h' ↦ Quasilinear.minkowskiTime_isCausal F
    ((minkowskiTime F).causality.le_mono le_top h) ((minkowskiTime F).causality.le_mono le_top h')) hc.1 hy
    (fun N _ hyN ↦ ?_) he he0 (he1 ▸ hq)).extensible
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 N.isOpen y hyN
  obtain ⟨t, ht, h⟩ := hend _ (Metric.ball_mem_nhds y hε)
  exact ⟨t, ht, fun s hs hts ↦ (minkowskiTime_le_of_ball hεN (h s hs hts)).1 (hle s hs)⟩

/-- **An inextensible causal curve of an open `W` of Minkowski space has no past end point in `W`.** -/
theorem minkowskiTime_not_isPastEnd_of_inextensible {W : Opens (ℝ × F)} {I : Set ℝ} {c : ℝ → ℝ × F}
    (hc : (minkowskiTime F).causality.Inextensible W I c) {y : ℝ × F} (hy : y ∈ W) : ¬ IsPastEnd I c y := fun hend ↦ by
  have hle := hend.norm_le (minkowskiTime_norm_le_of_causalCurveIn hc.1)
  have hcd := hc.dual_reverse
  obtain ⟨-, ⟨q, hq, hyq⟩⟩ := minkowskiTime_exists_vertical hy
  have hyq' : (minkowskiTime F).causality.dual.le W y q := hyq
  obtain ⟨e, he, he0, he1⟩ := ((Causal.Causality.dual_causallyArcConnectedOn.2
    (minkowskiTime F).causality_causallyArcConnected) W le_top y q).1.1 hyq'
  refine hcd.2 (Causal.Causality.futureExtensible_of_isCausalFutureEnd (fun _ _ h h' ↦ Quasilinear.minkowskiTime_isCausal F
    ((minkowskiTime F).causality.le_mono le_top h') ((minkowskiTime F).causality.le_mono le_top h)) hcd.1 hy
    (fun N _ hyN ↦ ?_) he he0 (he1 ▸ hq)).extensible
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 N.isOpen y hyN
  obtain ⟨t, ht, h⟩ := hend _ (Metric.ball_mem_nhds y hε)
  refine ⟨-t, by simpa using ht, fun s hs hts ↦ ?_⟩
  exact (minkowskiTime_le_of_ball hεN (h (-s) hs (by linarith))).2 (hle (-s) hs)

/-! ### The box -/

variable {f : F → ℝ} {a : F} {r : ℝ}

/-- **The box** of radius `r` around the point `(f(a), a)` of the graph of `f`, less the points causally related to the graph over the sphere. -/
def graphBox (f : F → ℝ) (a : F) (r : ℝ) : Set (ℝ × F) :=
  {z | |z.1 - f a| < r ∧ ‖z.2 - a‖ < r ∧ ∀ y, ‖y - a‖ = r → |z.1 - f y| < ‖z.2 - y‖}

omit [InnerProductSpace ℝ F] in
theorem abs_sub_le_of_strict {P : Set F} (hf : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → |f x - f y| < ‖x - y‖) {x y : F} (hx : x ∈ P)
    (hy : y ∈ P) : |f x - f y| ≤ ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · exact (hf x hx y hy h).le

omit [InnerProductSpace ℝ F] in
theorem continuousOn_of_strict {P : Set F} (hf : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → |f x - f y| < ‖x - y‖) : ContinuousOn f P :=
  (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx y hy ↦ by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; exact abs_sub_le_of_strict hf hx hy).continuousOn

variable (hf : ∀ x ∈ Metric.closedBall a r, ∀ y ∈ Metric.closedBall a r, x ≠ y → |f x - f y| < ‖x - y‖)
include hf

theorem isOpen_graphBox [FiniteDimensional ℝ F] : IsOpen (graphBox f a r) := by
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  have h3 : IsOpen {z : ℝ × F | ∀ y, ‖y - a‖ = r → |z.1 - f y| < ‖z.2 - y‖} := by
    have hsph : ∀ y, ‖y - a‖ = r ↔ y ∈ Metric.sphere a r := fun y ↦ by rw [mem_sphere_iff_norm]
    refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
    rcases (Metric.sphere a r).eq_empty_or_nonempty with h0 | hne
    · exact univ_mem' fun w y hy ↦ absurd ((hsph y).1 hy) (h0 ▸ notMem_empty y)
    have hcont : ContinuousOn (fun y ↦ ‖z.2 - y‖ - |z.1 - f y|) (Metric.sphere a r) :=
      (by fun_prop : Continuous fun y ↦ ‖z.2 - y‖).continuousOn.sub
        (continuousOn_const.sub ((continuousOn_of_strict hf).mono Metric.sphere_subset_closedBall)).abs
    obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere a r).exists_isMinOn hne hcont
    have hδ := sub_pos.2 (hz y₀ ((hsph _).2 hy₀))
    set δ := ‖z.2 - y₀‖ - |z.1 - f y₀|
    refine mem_of_superset (Metric.ball_mem_nhds z (half_pos hδ)) fun w hw y hy ↦ ?_
    rw [mem_ball_iff_norm, Prod.norm_def, max_lt_iff] at hw
    have h1 : δ ≤ ‖z.2 - y‖ - |z.1 - f y| := hmin ((hsph y).1 hy)
    have h2 : ‖z.2 - y‖ ≤ ‖w.2 - z.2‖ + ‖w.2 - y‖ := by
      rw [norm_sub_rev w.2 z.2]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h3 : |w.1 - f y| ≤ |w.1 - z.1| + |z.1 - f y| := abs_sub_le _ _ _
    have h4 : |w.1 - z.1| < δ / 2 := hw.1
    have h5 : ‖w.2 - z.2‖ < δ / 2 := hw.2
    change |w.1 - f y| < ‖w.2 - y‖
    linarith
  have h1 : IsOpen {z : ℝ × F | |z.1 - f a| < r} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {z : ℝ × F | ‖z.2 - a‖ < r} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

omit [InnerProductSpace ℝ F] hf in
theorem graphBox_subset_ball : graphBox f a r ⊆ Metric.ball (f a, a) r := fun z hz ↦ by
  rw [mem_ball_iff_norm, Prod.norm_def, max_lt_iff]
  exact ⟨hz.1, hz.2.1⟩

omit [InnerProductSpace ℝ F] in
theorem mem_graphBox_of_graph {x : F} (hx : x ∈ Metric.ball a r) : (f x, x) ∈ graphBox f a r := by
  have h1 := mem_ball_iff_norm.1 hx
  have hr : 0 < r := (norm_nonneg _).trans_lt h1
  have hxc := Metric.ball_subset_closedBall hx
  refine ⟨(abs_sub_le_of_strict hf hxc (Metric.mem_closedBall_self hr.le)).trans_lt h1, h1, fun y hy ↦
    hf x hxc y (mem_closedBall_iff_norm.2 hy.le) fun h ↦ ?_⟩
  rw [h, hy] at h1
  exact lt_irrefl _ h1

/-- **The graph over the open ball is a Cauchy surface of the box**, for the inextensible causal curves of ETT. -/
theorem graphBox_isCauchySurfaceOn [FiniteDimensional ℝ F] {W : Opens (ℝ × F)} (hW : (W : Set (ℝ × F)) = graphBox f a r) :
    (minkowskiTime F).causality.IsCauchySurfaceOn W {z | z.2 ∈ Metric.ball a r ∧ z.1 = f z.2} := by
  have hWm : ∀ z, z ∈ W ↔ z ∈ graphBox f a r := fun z ↦ by rw [← hW]; rfl
  refine Causal.Causality.isCauchySurfaceOn_of_meets_of_isAcausalOn (fun I c hc ↦ ?_) ?_
  · by_contra hno
    have hbox : ∀ t ∈ I, c t ∈ graphBox f a r := fun t ht ↦ (hWm _).1 (hc.1.mem ht)
    have hcb : ∀ t ∈ I, (c t).2 ∈ Metric.closedBall a r := fun t ht ↦ mem_closedBall_iff_norm.2 (hbox t ht).2.1.le
    have hno' : ∀ t ∈ I, (c t).1 - f (c t).2 ≠ 0 := fun t ht h ↦
      hno ⟨c t, mem_image_of_mem c ht, mem_ball_iff_norm.2 (hbox t ht).2.1, sub_eq_zero.1 h⟩
    have hn := minkowskiTime_norm_le_of_causalCurveIn hc.1
    have hcc : ContinuousOn c I := hc.1.continuousOn
    have hφ : ContinuousOn (fun t ↦ (c t).1 - f (c t).2) I :=
      (continuous_fst.comp_continuousOn hcc).sub
        ((continuousOn_of_strict hf).comp (continuous_snd.comp_continuousOn hcc) hcb)
    have hpre := hc.1.ordConnected.isPreconnected
    obtain ⟨t₀, ht₀⟩ := hc.1.nonempty
    have hsign : (∀ t ∈ I, 0 < (c t).1 - f (c t).2) ∨ ∀ t ∈ I, (c t).1 - f (c t).2 < 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨s, hs, h1⟩, t, ht, h2⟩ := hcon
      obtain ⟨q, hq, h3⟩ := hpre.intermediate_value hs ht hφ ⟨h1, h2⟩
      exact hno' q hq h3
    have hflip : ∀ x y : F, |f x - f y| ≤ ‖x - y‖ → f x - f y ≤ ‖x - y‖ ∧ f y - f x ≤ ‖x - y‖ := fun x y h ↦
      ⟨(abs_le.1 h).2, by linarith [(abs_le.1 h).1]⟩
    rcases hsign with hs | hs
    · -- above the graph: the past end point is in the box
      obtain ⟨e, -, he⟩ := Quasilinear.exists_isPastEnd_of_bddBelow F hc.1.nonempty hn (B := f a - r)
        fun t ht ↦ by linarith [(abs_lt.1 (hbox t ht).1).1]
      have hle := he.norm_le hn
      refine minkowskiTime_not_isPastEnd_of_inextensible hc ((hWm e).2 ?_) he
      have hecl : ‖e.2 - a‖ ≤ r := by
        by_contra hcon
        obtain ⟨t, ht, h⟩ := he {z | r < ‖z.2 - a‖} ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (not_le.1 hcon))
        exact lt_asymm (hbox t ht).2.1 (h t ht le_rfl)
      have hec : e.2 ∈ Metric.closedBall a r := mem_closedBall_iff_norm.2 hecl
      have habove : f e.2 ≤ e.1 := by
        by_contra hcon
        have ho : IsOpen {z : ℝ × F | z.1 + ‖z.2 - e.2‖ < f e.2} := isOpen_lt (by fun_prop) continuous_const
        obtain ⟨t, ht, h⟩ := he _ (ho.mem_nhds (by simpa using hcon))
        have h1 : (c t).1 + ‖(c t).2 - e.2‖ < f e.2 := h t ht le_rfl
        have h2 := (hflip _ _ (abs_sub_le_of_strict hf (hcb t ht) hec)).2
        linarith [hs t ht]
      have hupper : ∀ y, ‖y - a‖ = r → e.1 - f y < ‖e.2 - y‖ := fun y hy ↦ by
        have h1 := (abs_lt.1 ((hbox t₀ ht₀).2.2 y hy)).2
        have h2 := hle t₀ ht₀
        have h3 := norm_sub_le_norm_sub_add_norm_sub (c t₀).2 e.2 y
        linarith
      have helt : ‖e.2 - a‖ < r := lt_of_le_of_ne hecl fun h ↦ by
        have := hupper e.2 h
        rw [sub_self, norm_zero] at this
        linarith
      have hr : 0 < r := (norm_nonneg _).trans_lt helt
      refine ⟨abs_lt.2 ⟨?_, ?_⟩, helt, fun y hy ↦ abs_lt.2 ⟨?_, hupper y hy⟩⟩
      · have := (hflip _ _ (abs_sub_le_of_strict hf hec (Metric.mem_closedBall_self hr.le))).2
        linarith
      · have h1 := (abs_lt.1 (hbox t₀ ht₀).1).2
        have h2 := (norm_nonneg _).trans (hle t₀ ht₀)
        linarith
      · have hne : e.2 ≠ y := fun h ↦ by rw [h, hy] at helt; exact lt_irrefl _ helt
        have := (abs_lt.1 (hf _ hec y (mem_closedBall_iff_norm.2 hy.le) hne)).1
        linarith
    · -- below the graph: the future end point is in the box
      obtain ⟨e, -, he⟩ := exists_isFutureEnd_of_bddAbove hc.1.nonempty hn (B := f a + r)
        fun t ht ↦ by linarith [(abs_lt.1 (hbox t ht).1).2]
      have hle := he.norm_le hn
      refine minkowskiTime_not_isFutureEnd_of_inextensible hc ((hWm e).2 ?_) he
      have hecl : ‖e.2 - a‖ ≤ r := by
        by_contra hcon
        obtain ⟨t, ht, h⟩ := he {z | r < ‖z.2 - a‖} ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (not_le.1 hcon))
        exact lt_asymm (hbox t ht).2.1 (h t ht le_rfl)
      have hec : e.2 ∈ Metric.closedBall a r := mem_closedBall_iff_norm.2 hecl
      have hbelow : e.1 ≤ f e.2 := by
        by_contra hcon
        have ho : IsOpen {z : ℝ × F | f e.2 < z.1 - ‖z.2 - e.2‖} := isOpen_lt continuous_const (by fun_prop)
        obtain ⟨t, ht, h⟩ := he _ (ho.mem_nhds (by simpa using hcon))
        have h1 : f e.2 < (c t).1 - ‖(c t).2 - e.2‖ := h t ht le_rfl
        have h2 := (hflip _ _ (abs_sub_le_of_strict hf (hcb t ht) hec)).1
        linarith [hs t ht]
      have hlower : ∀ y, ‖y - a‖ = r → f y - e.1 < ‖e.2 - y‖ := fun y hy ↦ by
        have h1 := (abs_lt.1 ((hbox t₀ ht₀).2.2 y hy)).1
        have h2 := hle t₀ ht₀
        have h3 := norm_sub_le_norm_sub_add_norm_sub (c t₀).2 e.2 y
        rw [norm_sub_rev (c t₀).2 e.2] at h3
        linarith
      have helt : ‖e.2 - a‖ < r := lt_of_le_of_ne hecl fun h ↦ by
        have := hlower e.2 h
        rw [sub_self, norm_zero] at this
        linarith
      have hr : 0 < r := (norm_nonneg _).trans_lt helt
      refine ⟨abs_lt.2 ⟨?_, ?_⟩, helt, fun y hy ↦ abs_lt.2 ⟨by linarith [hlower y hy], ?_⟩⟩
      · have h1 := (abs_lt.1 (hbox t₀ ht₀).1).1
        have h2 := (norm_nonneg _).trans (hle t₀ ht₀)
        linarith
      · have := (hflip _ _ (abs_sub_le_of_strict hf hec (Metric.mem_closedBall_self hr.le))).1
        linarith
      · have hne : e.2 ≠ y := fun h ↦ by rw [h, hy] at helt; exact lt_irrefl _ helt
        have := (abs_lt.1 (hf _ hec y (mem_closedBall_iff_norm.2 hy.le) hne)).2
        linarith
  · rintro x ⟨hx, hx1⟩ y ⟨hy, hy1⟩ hxy
    have h1 := minkowskiTime_le_iff.1 ((minkowskiTime F).causality.le_mono le_top hxy)
    by_contra hne
    have h2 : y.2 ≠ x.2 := fun h ↦ hne (Prod.ext (by rw [hx1, hy1, h]) h.symm)
    have h3 := (abs_lt.1 (hf _ (Metric.ball_subset_closedBall hy) _ (Metric.ball_subset_closedBall hx) h2)).2
    rw [hx1, hy1] at h1
    linarith

end Lorentz
