import Causal.Cone.Local

/-!
# Steps of causal curves in a chart ball, and their limits

Target `T-cone-limit-enlargements`, part (a). No label of ETT is certified. Source: Bernard–Suhr, arXiv 1512.08410, § 2.3; their arc
length for a complete Riemannian metric is replaced by a count of steps in finitely many charts.

* `StepChart E M`: a chart, a linear form `p`, `δ > 0` and a radius `r > 0`, the closed ball of radius `2r` in the target; `σ.big` is this ball
  in `M`, compact, and `σ.ball ρ` the open ball of radius `ρ`; « the small ball » is `σ.ball σ.r`. `σ.Bounds D K`: `δ ‖w‖ ≤ p w` on the vectors of `D` at the points of `K ∩ σ.big`.
* A **step** of `D` in `K`: a causal curve of `D` in `K ∩ σ.big`, i.e. `ConeLe D.withZero (K ∩ σ.big) x y`. It is **full** when its ends are
  at distance at least `r` in the chart.
* `ClosedConeField.exists_stepCharts`: a compact set at whose points the cones of `G` are regular is covered by finitely many small balls
  with bounds for `G`.
* **`StepChart.coneLe_of_mem_closure`**: `D n` closed cone fields decreasing to a subset of `C`, `K` compact, bounds over `K`. If for every `n`
  the pair `(a, b)` is a limit of pairs joined by a step of `D n`, a step of `C` joins `a` to `b`. The constant sequence is allowed.

## SCOPE (disclosed)

* `M` is Hausdorff, of class `C¹` and finite dimension. A step is counted in a chart: the number of steps depends on the charts chosen, and has no meaning of its own.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

variable (E M) in
/-- A chart ball with a linear form. -/
structure StepChart where
  /-- the centre -/
  y : M
  /-- the form -/
  p : E →L[ℝ] ℝ
  /-- the bound -/
  δ : ℝ
  /-- the radius -/
  r : ℝ
  δ_pos : 0 < δ
  r_pos : 0 < r
  ball_subset : Metric.closedBall (chartAt E y y) (2 * r) ⊆ (chartAt E y).target

namespace StepChart

variable (σ : StepChart E M)

/-- The coordinates of the chart. -/
def coord (x : M) : E := chartAt E σ.y x

/-- The closed ball of radius `2r`, in `M`. -/
def big : Set M := {x | x ∈ (chartAt E σ.y).source ∧ σ.coord x ∈ Metric.closedBall (σ.coord σ.y) (2 * σ.r)}

/-- The open ball of radius `ρ`, in `M`. -/
def ball (ρ : ℝ) : Set M := {x | x ∈ (chartAt E σ.y).source ∧ σ.coord x ∈ Metric.ball (σ.coord σ.y) ρ}

theorem isOpen_ball (ρ : ℝ) : IsOpen (σ.ball ρ) := (chartAt E σ.y).isOpen_inter_preimage Metric.isOpen_ball

theorem ball_subset_big : σ.ball (2 * σ.r) ⊆ σ.big := fun _ h ↦ ⟨h.1, Metric.ball_subset_closedBall h.2⟩

theorem continuousAt_coord {x : M} (hx : x ∈ σ.big) : ContinuousAt σ.coord x := (chartAt E σ.y).continuousAt hx.1

theorem big_eq_image : σ.big = (chartAt E σ.y).symm '' Metric.closedBall (σ.coord σ.y) (2 * σ.r) := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, (chartAt E σ.y).left_inv h1⟩
  · rintro ⟨q, hq, rfl⟩
    have hq' := σ.ball_subset hq
    refine ⟨(chartAt E σ.y).map_target hq', ?_⟩
    rw [show σ.coord ((chartAt E σ.y).symm q) = q from (chartAt E σ.y).right_inv hq']
    exact hq

theorem isCompact_big [FiniteDimensional ℝ E] : IsCompact σ.big := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  rw [big_eq_image]
  exact (isCompact_closedBall _ _).image_of_continuousOn ((chartAt E σ.y).continuousOn_symm.mono σ.ball_subset)

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- **The bound over `K`**: `δ ‖w‖ ≤ p w` on the vectors of `D` at the points of `K` in the ball. -/
def Bounds (D : ClosedConeField E M) (K : Set M) : Prop :=
  ∀ x ∈ K ∩ σ.big, ∀ w, chartVec σ.y (σ.coord x, w) ∈ D.withZero → σ.δ * ‖w‖ ≤ σ.p w

variable {σ}

theorem Bounds.mono {D D' : ClosedConeField E M} {K K' : Set M} (h : σ.Bounds D K) (hD : ∀ p ∈ D'.carrier, p.1 ∈ K' → p ∈ D.carrier)
    (hK : K' ⊆ K) : σ.Bounds D' K' := fun x hx w hw ↦ by
  refine h x ⟨hK hx.1, hx.2⟩ w (hw.imp_left fun hw ↦ hD _ hw ?_)
  change (chartAt E σ.y).symm (chartAt E σ.y x) ∈ K'
  rw [(chartAt E σ.y).left_inv hx.2.1]
  exact hx.1

/-- **A limit of steps is a step.** `D n` closed cone fields decreasing to a subset of `C`, `K` compact, the bound asked over `K` only. If for
every `n` the pair `(a, b)` is a limit of pairs joined by a causal curve of `D n` in `K ∩ σ.big`, then `C` has such a curve from `a` to `b`. -/
theorem coneLe_of_mem_closure [FiniteDimensional ℝ E] [T2Space M] {C : ClosedConeField E M} {D : ℕ → ClosedConeField E M}
    (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier) (hDC : ⋂ n, (D n).carrier ⊆ C.carrier) {K : Set M}
    (hK : IsCompact K) (hσ : ∀ n, σ.Bounds (D n) K) {a b : M}
    (h : ∀ n, (a, b) ∈ closure {z : M × M | ConeLe (D n).withZero (K ∩ σ.big) z.1 z.2}) :
    ConeLe C.withZero (K ∩ σ.big) a b := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  set e := chartAt E σ.y with he
  have hcoord : ∀ x, σ.coord x = e x := fun _ ↦ rfl
  set B : Set M := K ∩ σ.big with hB
  have hBc : IsClosed B := hK.isClosed.inter σ.isCompact_big.isClosed
  have hab : a ∈ B ∧ b ∈ B := by
    have h1 : closure {z : M × M | ConeLe (D 0).withZero B z.1 z.2} ⊆ B ×ˢ B :=
      closure_minimal (fun z hz ↦ ⟨hz.mem_left, hz.mem_right⟩) (hBc.prod hBc)
    exact h1 (h 0)
  -- pairs near `(a, b)`, one for each `n`
  have hcont : ContinuousAt (fun z : M × M ↦ (e z.1, e z.2)) (a, b) :=
    ((e.continuousAt hab.1.2.1).comp continuousAt_fst).prodMk ((e.continuousAt hab.2.2.1).comp continuousAt_snd)
  have hex : ∀ n : ℕ, ∃ z : M × M, ConeLe (D n).withZero B z.1 z.2 ∧ dist (e z.1, e z.2) (e a, e b) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have h1 := hcont.preimage_mem_nhds (Metric.ball_mem_nhds (e a, e b) (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 (h n) _ h1
    exact ⟨z, hz2, hz1⟩
  choose z hz hzd using hex
  have hzlim : Tendsto (fun n ↦ (e (z n).1, e (z n).2)) atTop (𝓝 (e a, e b)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hzd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hγex : ∀ n, ∃ γ : ℝ → M, IsLipCurve (D n).withZero B γ 0 1 ∧ γ 0 = (z n).1 ∧ γ 1 = (z n).2 := fun n ↦ (hz n).exists_unit
  choose γ hγ hγ0 hγ1 using hγex
  -- a common Lipschitz constant
  have hdiam : ∀ x ∈ B, ∀ x' ∈ B, ‖e x' - e x‖ ≤ 4 * σ.r := fun x hx x' hx' ↦ by
    have h1 := Metric.mem_closedBall.1 hx.2.2
    have h2 := Metric.mem_closedBall.1 hx'.2.2
    rw [← dist_eq_norm]
    have h3 := dist_triangle_right (e x') (e x) (σ.coord σ.y)
    rw [hcoord] at h1 h2
    linarith
  set Λ : ℝ := ‖σ.p‖ * (4 * σ.r) + 1 with hΛ
  have hΛn : ∀ n, σ.p (e (γ n 1) - e (γ n 0)) + 1 ≤ Λ := fun n ↦ by
    have h1 := (le_abs_self _).trans (σ.p.le_opNorm (e (γ n 1) - e (γ n 0)))
    have h2 := mul_le_mul_of_nonneg_left (hdiam _ ((hγ n).mem 0 ⟨le_rfl, zero_le_one⟩) _ ((hγ n).mem 1 ⟨zero_le_one, le_rfl⟩))
      (norm_nonneg σ.p)
    rw [hΛ]; linarith
  have hrep : ∀ n, ∃ γ' : ℝ → M, IsLipCurve (D n).withZero B γ' 0 1 ∧ γ' 0 = γ n 0 ∧ γ' 1 = γ n 1 ∧
      LipschitzOnWith (Real.toNNReal (Λ / σ.δ)) (fun t ↦ e (γ' t)) (Icc 0 1) := fun n ↦
    (hγ n).exists_reparam σ.δ_pos (fun t ht ↦ ((hγ n).mem t ht).2.1) (fun t ht ↦ hσ n _ ((hγ n).mem t ht)) (hΛn n)
  choose c hc hc0 hc1 hcL using hrep
  -- a convergent subsequence
  obtain ⟨φ, d, hφ, hdL, hdB, hlim⟩ := exists_subseq_of_lipschitzOnWith (isCompact_closedBall (σ.coord σ.y) (2 * σ.r)) hcL
    fun n t ht ↦ ((hc n).mem t ht).2.2
  have hdt : ∀ t ∈ Icc (0 : ℝ) 1, d t ∈ e.target := fun t ht ↦ σ.ball_subset (hdB t ht)
  have hlim' : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℕ × ℝ ↦ c (φ z.1) z.2) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ((e.symm ∘ d) t)) := by
    intro t ht
    refine ((e.continuousAt_symm (hdt t ht)).tendsto.comp (hlim t ht)).congr' ?_
    have h2 : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝[Icc 0 1] t, z.2 ∈ Icc (0 : ℝ) 1 := tendsto_snd.eventually eventually_mem_nhdsWithin
    filter_upwards [h2] with z hz
    exact e.left_inv ((hc (φ z.1)).mem z.2 hz).2.1
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ c (φ n) t) atTop (𝓝 ((e.symm ∘ d) t)) := fun t ht ↦
    (hlim' t ht).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin ht))
  have hcausal : IsLipCurve C.withZero B (e.symm ∘ d) 0 1 := by
    refine IsLipCurve.of_tendsto (D := fun n ↦ D (φ n)) (V := B) (fun m n hmn ↦ hD _ _ (hφ.monotone hmn))
      (fun p hp ↦ hDC (mem_iInter.2 fun n ↦ hD n (φ n) (hφ.id_le n) (mem_iInter.1 hp n))) zero_le_one (fun n ↦ hc (φ n)) hlim'
      (fun t ht ↦ ?_) fun t ht ↦ hBc.mem_of_tendsto (hpt t ht) (Eventually.of_forall fun n ↦ (hc (φ n)).mem t ht)
    have h1 : LipAt E d (Icc 0 1) t := ⟨hdL.continuousOn t ht, _, Icc 0 1, self_mem_nhdsWithin, hdL⟩
    exact h1.comp (contMDiffAt_chart_symm (hdt t ht))
  -- its ends
  have hends : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ e (c (φ n) t)) atTop (𝓝 (d t)) := fun t ht ↦
    (hlim t ht).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin ht))
  have hd0 : d 0 = e a := by
    refine tendsto_nhds_unique (hends 0 ⟨le_rfl, zero_le_one⟩) ?_
    refine (((continuous_fst.tendsto _).comp hzlim).comp hφ.tendsto_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    rw [hc0, hγ0]
  have hd1 : d 1 = e b := by
    refine tendsto_nhds_unique (hends 1 ⟨zero_le_one, le_rfl⟩) ?_
    refine (((continuous_snd.tendsto _).comp hzlim).comp hφ.tendsto_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    rw [hc1, hγ1]
  exact ⟨_, 0, 1, hcausal, by rw [Function.comp_apply, hd0, e.left_inv hab.1.2.1],
    by rw [Function.comp_apply, hd1, e.left_inv hab.2.2.1]⟩

end StepChart

/-- **Finitely many chart balls with bounds cover a compact set** at whose points no cone of `G` is full. The bounds hold over the whole balls. -/
theorem ClosedConeField.exists_stepCharts [IsManifold 𝓘(ℝ, E) 1 M] [FiniteDimensional ℝ E] (G : ClosedConeField E M) {K : Set M}
    (hK : IsCompact K) (hG : ∀ x ∈ K, IsRegularCone (coneAt G.carrier x)) :
    ∃ (m : ℕ) (σ : Fin m → StepChart E M), (∀ i, (σ i).Bounds G univ) ∧ K ⊆ ⋃ i, (σ i).ball (σ i).r := by
  have hloc : ∀ y : M, ∃ σ : StepChart E M, y ∈ K → σ.y = y ∧ σ.Bounds G univ := by
    intro y
    set e := chartAt E y with he
    have hy : y ∈ e.source := mem_chart_source E y
    have hq₀ : e y ∈ e.target := e.map_source hy
    by_cases hyK : y ∈ K
    · obtain ⟨p, hp⟩ : IsRegularCone (G.inChart y (e y)) := by
        obtain ⟨p', hp'⟩ : IsRegularCone (coneAt G.carrier (e.symm (e y))) := by rw [e.left_inv hy]; exact hG y hyK
        exact ⟨p'.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e y)), fun v hv ↦ hp' _ hv⟩
      obtain ⟨δ, hδ, hev⟩ := G.exists_norm_le_form hq₀ hp
      obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hev (e.open_target.mem_nhds hq₀))
      have h2 : 2 * (ε / 2) = ε := by ring
      refine ⟨⟨y, p, δ, ε / 2, hδ, half_pos hε, fun q hq ↦ (hball (by rwa [h2] at hq)).2⟩, fun _ ↦ ⟨rfl, fun x hx w hw ↦ ?_⟩⟩
      have h3 : e x ∈ Metric.closedBall (e y) (2 * (ε / 2)) := hx.2.2
      rw [h2] at h3
      exact (hball h3).1 w hw
    · obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (e.open_target.mem_nhds hq₀)
      have h2 : 2 * (ε / 2) = ε := by ring
      exact ⟨⟨y, 0, 1, ε / 2, one_pos, half_pos hε, fun q hq ↦ hball (by rwa [h2] at hq)⟩, fun h ↦ absurd h hyK⟩
  choose τ hτ using hloc
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun y ↦ (τ y).ball (τ y).r) fun y hy ↦ ((τ y).isOpen_ball _).mem_nhds (by
    have h1 := (hτ y hy).1
    refine ⟨?_, ?_⟩
    · rw [h1]; exact mem_chart_source E y
    · rw [StepChart.coord, StepChart.coord, h1]; exact Metric.mem_ball_self (τ y).r_pos)
  refine ⟨t.card, fun i ↦ τ (t.equivFin.symm i), fun i ↦ (hτ _ (htK _ (t.equivFin.symm i).2)).2, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩

end Causal
