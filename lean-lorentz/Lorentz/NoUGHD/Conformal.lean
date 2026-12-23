import Lorentz.QuasilinearUniqueness.Examples

/-!
# A domain of dependence of Minkowski space with a conformal metric

Programme target T-loc-quasilinear-no-ughd (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
A tool for `Lorentz.NoUGHD.Dimension`; no statement of a paper.

* `depSlab O a b`, for `O` open in the inner product space `E`: the points `(t, y)`, `a < t < b`, whose closed ball `B(y, |t|)` is in `O`. For `a < 0 < b` it is
  the domain of dependence of `{0} × O` in `ℝ × E`, cut at the times `a` and `b`.
* `confTime`: the metric `λ (-dt² + |dy|²)`, `λ > 0` continuous, on an open `W`, with the time orientation `∂_t`. `confTime_le_iff`: its causality is
  Minkowski's. `confTime_depSlab`: `depSlab O a b` is globally hyperbolic for it, with Cauchy surface `{0} × O`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The slab -/

/-- The points `(t, y)`, `a < t < b`, with `B(y, |t|) ⊆ O`. -/
def depSlab (O : Opens E) (a b : ℝ) : Opens (ℝ × E) :=
  ⟨{p | (a < p.1 ∧ p.1 < b) ∧ Metric.closedBall p.2 |p.1| ⊆ O}, by
    haveI := FiniteDimensional.proper ℝ E
    refine (band E a b).isOpen.inter (isOpen_iff_mem_nhds.2 fun p hp ↦ ?_)
    obtain ⟨ε, hε, h⟩ := (isCompact_closedBall p.2 |p.1|).exists_cthickening_subset_open O.isOpen hp
    rw [cthickening_closedBall hε.le (abs_nonneg _)] at h
    have h1 : Continuous fun q : ℝ × E ↦ |q.1| + dist q.2 p.2 := by fun_prop
    have h2 : ∀ᶠ q in 𝓝 p, |q.1| + dist q.2 p.2 < ε + |p.1| :=
      h1.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
    filter_upwards [h2] with q hq
    exact (Metric.closedBall_subset_closedBall' hq.le).trans h⟩

variable {O : Opens E} {a b : ℝ}

theorem mem_depSlab {p : ℝ × E} : p ∈ depSlab O a b ↔ (a < p.1 ∧ p.1 < b) ∧ Metric.closedBall p.2 |p.1| ⊆ O := Iff.rfl

theorem zero_mem_depSlab (ha : a < 0) (hb : 0 < b) {y : E} (hy : y ∈ O) : ((0, y) : ℝ × E) ∈ depSlab O a b :=
  ⟨⟨ha, hb⟩, by simpa using hy⟩

/-- For `O = E` the slab is the band. -/
theorem depSlab_top : depSlab (⊤ : Opens E) a b = band E a b := by
  ext p; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ ↦ trivial⟩⟩

theorem depSlab_causallyConvexIn : (minkowskiTime E).causality.CausallyConvexIn (depSlab O a b : Set (ℝ × E)) ⊤ := by
  refine ⟨subset_univ _, fun p hp q hq z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
  have h1 := minkowskiTime_le_iff.1 h1
  have h2 := minkowskiTime_le_iff.1 h2
  have h3 := (norm_nonneg _).trans h1
  have h4 := (norm_nonneg _).trans h2
  refine ⟨⟨by linarith [hp.1.1], by linarith [hq.1.2]⟩, ?_⟩
  rcases le_total 0 z.1 with h0 | h0
  · refine (Metric.closedBall_subset_closedBall' ?_).trans hq.2
    rw [dist_comm, dist_eq_norm, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    linarith
  · refine (Metric.closedBall_subset_closedBall' ?_).trans hp.2
    rw [dist_eq_norm, abs_of_nonpos h0, abs_of_nonpos (by linarith)]
    linarith

/-- `{0} × O` is a Cauchy surface of the slab for Minkowski's causality. -/
theorem minkowskiTime_isCauchySurfaceOn_depSlab (ha : a < 0) (hb : 0 < b) :
    (minkowskiTime E).causality.IsCauchySurfaceOn (depSlab O a b) {z : ℝ × E | z.1 = 0 ∧ z.2 ∈ O} := by
  haveI := FiniteDimensional.proper ℝ E
  have h1 : (minkowskiTime E).causality.IsCauchySurfaceOn (depSlab O a b) {z : ℝ × E | z.1 = 0} := by
    refine Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn_of_related (B := ⊤) minkowskiTime_isCauchySurface depSlab_causallyConvexIn ?_
    rintro ⟨t, y⟩ (rfl : t = 0) x hx h
    refine zero_mem_depSlab ha hb (hx.2 ?_)
    rw [Metric.mem_closedBall, dist_eq_norm]
    rcases h with h | h
    · have := minkowskiTime_le_iff.1 h
      rw [norm_sub_rev]
      exact this.trans (by simpa using le_abs_self x.1)
    · have := minkowskiTime_le_iff.1 h
      exact this.trans (by simpa using neg_le_abs x.1)
  have key : ∀ z ∈ depSlab O a b, z ∈ {z : ℝ × E | z.1 = 0} → z ∈ {z : ℝ × E | z.1 = 0 ∧ z.2 ∈ O} := fun z hz h ↦
    ⟨h, hz.2 (Metric.mem_closedBall_self (abs_nonneg _))⟩
  intro I c hc
  obtain ⟨_, ⟨⟨t, ht, rfl⟩, hS⟩, hu⟩ := h1 I c hc
  exact ⟨c t, ⟨⟨t, ht, rfl⟩, key _ (hc.1.mem ht) hS⟩, fun y hy ↦ hu y ⟨hy.1, hy.2.1⟩⟩

/-! ### The conformal metric -/

section Conf

variable {l : ℝ × E → ℝ} (hl : ∀ p, 0 < l p) (hc : Continuous l) (W : Opens (ℝ × E))

include hl in
omit [FiniteDimensional ℝ E] in
theorem confForm_isLorentzForm (p : ℝ × E) : IsLorentzForm (l p • minkowskiForm E) := by
  have hm := waveG_isLorentzForm E 0 0
  refine ⟨fun v w ↦ congrArg (_ * ·) (hm.symm v w), ?_⟩
  obtain ⟨t, h1, h2⟩ := hm.signature
  exact ⟨t, mul_neg_of_pos_of_neg (hl p) h1, fun v hv hv0 ↦ mul_pos (hl p) (h2 v ((mul_eq_zero.1 hv).resolve_left (hl p).ne') hv0)⟩

/-- The metric `λ (-dt² + |dy|²)` on `W`. -/
def confMetric : Metric (ℝ × E) W :=
  Metric.ofFormOn W (fun p ↦ l p • minkowskiForm E) (fun p _ ↦ confForm_isLorentzForm hl p) (hc.smul continuous_const).continuousOn

/-- Its time orientation by `∂_t`. -/
def confTime : TimeOrientation (confMetric hl hc W) :=
  TimeOrientation.ofFieldOn (fun _ ↦ ((1, 0) : ℝ × E)) continuousOn_const fun x ↦ mul_neg_of_pos_of_neg (hl x) (by simp)

omit [FiniteDimensional ℝ E] in
/-- **The causality of a metric conformal to Minkowski's is Minkowski's.** -/
theorem confTime_le_iff {N : Opens (ℝ × E)} (hN : N ≤ W) (x y : ℝ × E) :
    (confTime hl hc W).ambientCausality.le N x y ↔ (minkowskiTime E).causality.le N x y := by
  have key : ∀ (z : ℝ × E) (hz : z ∈ W) (v : ℝ × E), (confTime hl hc W).IsFutureCausal (x := ⟨z, hz⟩) v ↔
      ((minkowskiTime E).restrict W).IsFutureCausal (x := ⟨z, hz⟩) v := fun z hz v ↦ by
    have h0 := hl z
    refine and_congr (and_congr Iff.rfl ?_) ?_
    · change l z * minkowskiForm E v v ≤ 0 ↔ minkowskiForm E v v ≤ 0
      exact ⟨fun h ↦ not_lt.1 fun h' ↦ absurd (mul_pos h0 h') (not_lt.2 h), fun h ↦ mul_nonpos_of_nonneg_of_nonpos h0.le h⟩
    · change l z * minkowskiForm E (1, 0) v < 0 ↔ minkowskiForm E (1, 0) v < 0
      exact ⟨fun h ↦ not_le.1 fun h' ↦ absurd (mul_nonneg h0.le h') (not_le.2 h), fun h ↦ mul_neg_of_pos_of_neg h0 h⟩
  have h1 : (confTime hl hc W).ambientCausality.le N x y ↔ ((minkowskiTime E).restrict W).ambientCausality.le N x y :=
    ⟨TimeOrientation.ambientCausality_le_of_cones hN hN fun z hz _ _ v ↦ (key z hz v).1,
      TimeOrientation.ambientCausality_le_of_cones hN hN fun z hz _ _ v ↦ (key z hz v).2⟩
  rw [h1]
  constructor
  · intro H
    exact ((minkowskiTime E).restrict_ambientCausality_iff hN ⟨x, hN (Causal.Precausality.le_mem_left _ H)⟩
      ⟨y, hN (Causal.Precausality.le_mem_right _ H)⟩).1.1 H
  · intro H
    exact ((minkowskiTime E).restrict_ambientCausality_iff hN ⟨x, hN (Causal.Precausality.le_mem_left _ H)⟩
      ⟨y, hN (Causal.Precausality.le_mem_right _ H)⟩).1.2 H

/-- **The slab is globally hyperbolic for the conformal metric, with Cauchy surface `{0} × O`.** -/
theorem confTime_depSlab (ha : a < 0) (hb : 0 < b) : (confTime hl hc (depSlab O a b)).causality.GloballyHyperbolic ∧
    (confTime hl hc (depSlab O a b)).causality.IsCauchySurface (Subtype.val ⁻¹' {z : ℝ × E | z.1 = 0 ∧ z.2 ∈ O}) := by
  haveI := FiniteDimensional.proper ℝ E
  refine ⟨(confTime hl hc (depSlab O a b)).ambientCausality_globallyHyperbolicOn_iff.1
    (Causal.Causality.globallyHyperbolicOn_of_agree (fun x y ↦ (confTime_le_iff hl hc _ le_rfl x y).symm) ?_),
    (confTime hl hc (depSlab O a b)).ambientCausality_isCauchySurfaceOn_iff.1 (Causal.Causality.isCauchySurfaceOn_of_agree
      (fun _ hN x y ↦ (confTime_le_iff hl hc _ hN x y).symm) (minkowskiTime_isCauchySurfaceOn_depSlab ha hb))⟩
  exact .of_causallyConvexIn (minkowskiTime E).causality_causallyArcConnected
    (Causal.Causality.globallyHyperbolicOn_top.2 (minkowskiTime_globallyHyperbolic (F := E))) depSlab_causallyConvexIn

end Conf

end Quasilinear

end Lorentz
