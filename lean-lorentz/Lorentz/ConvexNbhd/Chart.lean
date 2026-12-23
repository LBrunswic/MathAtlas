import Lorentz.Exp

/-!
# Convex neighbourhoods in a chart (Whitehead)

The balls are those of a **Hilbert norm** `y ↦ ‖L y‖`, where `L : E ≃L[ℝ] H` and `H` is a real inner
product space: `L ⁻¹' ball (L p) r`. In finite dimension `L = toEuclidean` is one choice, for any norm
of `E`, and then the ball is mathlib's `Euclidean.ball p r`. The metric `g` itself is indefinite and
is not used to measure anything.

* `convexOn_norm_sq_of_geodesic`: along a solution of `x'' = -Γ_x(x', x')`, the function
  `t ↦ ‖L (x t - p)‖²` is convex as long as `‖L (x - p)‖ ‖L Γ_x(v, v)‖ ≤ ‖L v‖²`.
* `Metric.exists_convexity_ball`: this inequality holds for `x` and `p` in a small ball.
* `Metric.IsGeodesicIn.mem_ball`: so a geodesic that stays in this ball, and whose ends are in a smaller
  one `B(p, r)`, of any centre, stays in `B(p, r)`.
* `Metric.exists_uniform_convex_ball`: **Whitehead's theorem in a chart**.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `E` finite-dimensional | ⚠ weakened: `g.IsStrong`, and `E` linearly homeomorphic to an inner product space |
| `g` of class C^n on a C^{n+1} manifold, `m + 1 ≤ n`, `m ≠ 0` | ✓ carried, for `w` of class C^m; C² on C³ gives C¹ |
| `M` Hausdorff | not used |

## SCOPE (disclosed)

* `m : ℕ∞`, as for the exponential map.
* The initial velocities are in the ball `B(0, ρ)` of the norm of `E`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : E ≃L[ℝ] H)

/-! ### The convexity function -/

/-- Along a solution of `x' = v`, `v' = -Γ_x(v, v)`, the squared distance to `p` is convex as long as
`‖L (x - p)‖ ‖L Γ_x(v, v)‖ ≤ ‖L v‖²`: its second derivative is
`2 (‖L v‖² - ⟨L (x - p), L Γ_x(v, v)⟩)`. -/
theorem convexOn_norm_sq_of_geodesic {x v a : ℝ → E} {p : E} {J : Set ℝ} (hJ : Convex ℝ J)
    (hx : ∀ t ∈ J, HasDerivWithinAt x (v t) J t) (hv : ∀ t ∈ J, HasDerivWithinAt v (-a t) J t)
    (h : ∀ t ∈ J, ‖L (x t - p)‖ * ‖L (a t)‖ ≤ ‖L (v t)‖ ^ 2) :
    ConvexOn ℝ J fun t ↦ ‖L (x t - p)‖ ^ 2 := by
  have hx' : ∀ t ∈ J, HasDerivWithinAt (fun t ↦ L (x t - p)) (L (v t)) J t := fun t ht ↦
    (L : E →L[ℝ] H).hasFDerivAt.comp_hasDerivWithinAt t ((hx t ht).sub_const p)
  have hv' : ∀ t ∈ J, HasDerivWithinAt (fun t ↦ L (v t)) (-L (a t)) J t := fun t ht ↦ by
    have h1 := (L : E →L[ℝ] H).hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)
    rw [map_neg] at h1
    exact h1
  refine convexOn_of_hasDerivWithinAt2_nonneg hJ (f' := fun t ↦ 2 * inner ℝ (L (x t - p)) (L (v t)))
    (f'' := fun t ↦ 2 * (inner ℝ (L (x t - p)) (-L (a t)) + inner ℝ (L (v t)) (L (v t))))
    (fun t ht ↦ (hx' t ht).norm_sq.continuousWithinAt)
    (fun t ht ↦ (hx' t (interior_subset ht)).norm_sq.mono interior_subset)
    (fun t ht ↦ (((hx' t (interior_subset ht)).inner ℝ
      (hv' t (interior_subset ht))).const_mul 2).mono interior_subset) fun t ht ↦ ?_
  have h1 := h t (interior_subset ht)
  have h2 := real_inner_le_norm (L (x t - p)) (L (a t))
  rw [inner_neg_right, real_inner_self_eq_norm_sq]
  linarith

/-- A linear homeomorphism onto an inner product space gives small balls that are neighbourhoods. -/
theorem exists_hilbertBall_subset {x : E} {W : Set E} (hW : W ∈ 𝓝 x) :
    ∃ r > 0, L ⁻¹' _root_.Metric.ball (L x) r ⊆ W := by
  rw [show 𝓝 x = comap L (𝓝 (L x)) from L.toHomeomorph.nhds_eq_comap x] at hW
  obtain ⟨S, hS, hSW⟩ := hW
  obtain ⟨r, hr, hrS⟩ := _root_.Metric.mem_nhds_iff.1 hS
  exact ⟨r, hr, (preimage_mono hrS).trans hSW⟩

theorem isOpen_hilbertBall (p : E) (r : ℝ) : IsOpen (L ⁻¹' _root_.Metric.ball (L p) r) :=
  _root_.Metric.isOpen_ball.preimage L.continuous

theorem convex_hilbertBall (p : E) (r : ℝ) : Convex ℝ (L ⁻¹' _root_.Metric.ball (L p) r) :=
  (convex_ball (L p) r).is_linear_preimage (L : E →ₗ[ℝ] H).isLinear

variable {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable {g : Metric E M} {e : OpenPartialHomeomorph M E} {γ γ' : ℝ → M}

/-- **The bound on `Γ`**: near `x₀`, twice the radius times `‖L Γ_y(v, v)‖` is at most `‖L v‖²`. It
needs a metric of class C¹ only. -/
theorem exists_convexity_ball [g.IsStrong] [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsCkMetric 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {x₀ : E} (hx₀ : x₀ ∈ e.target) {W : Set E}
    (hW : W ∈ 𝓝 x₀) : ∃ ε > 0, L ⁻¹' _root_.Metric.ball (L x₀) ε ⊆ W ∩ e.target ∧
      ∀ y ∈ L ⁻¹' _root_.Metric.ball (L x₀) ε, ∀ v,
        2 * ε * ‖L (g.christoffelIn e y v v)‖ ≤ ‖L v‖ ^ 2 := by
  have hc : ContinuousAt (g.christoffelIn e) x₀ :=
    (contDiffOn_christoffelIn (m := 0) (n := 1) (k := 2) (by norm_num) (by norm_num) hg
      he).continuousOn.continuousAt (e.open_target.mem_nhds hx₀)
  set C : ℝ := ‖g.christoffelIn e x₀‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have hb : ∀ᶠ y in 𝓝 x₀, ‖g.christoffelIn e y‖ < C :=
    hc.norm.eventually_lt continuousAt_const (by simp [hC])
  obtain ⟨r, hr, hrW⟩ := exists_hilbertBall_subset L
    (inter_mem (inter_mem hW (e.open_target.mem_nhds hx₀)) hb)
  set A : ℝ := ‖(L : E →L[ℝ] H)‖
  set B : ℝ := ‖(L.symm : H →L[ℝ] E)‖
  set K : ℝ := A * C * B ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hε : 0 < min r (1 / (2 * (K + 1))) := lt_min hr (by positivity)
  refine ⟨min r (1 / (2 * (K + 1))), hε, fun y hy ↦ (hrW (_root_.Metric.ball_subset_ball
    (min_le_left _ _) hy)).1, fun y hy v ↦ ?_⟩
  have h1 : ‖g.christoffelIn e y‖ < C :=
    (hrW (_root_.Metric.ball_subset_ball (min_le_left _ _) hy)).2
  have h2 : ‖v‖ ≤ B * ‖L v‖ := by
    simpa using (L.symm : H →L[ℝ] E).le_opNorm (L v)
  have h3 : ‖L (g.christoffelIn e y v v)‖ ≤ K * ‖L v‖ ^ 2 := by
    calc ‖L (g.christoffelIn e y v v)‖ ≤ A * ‖g.christoffelIn e y v v‖ :=
          (L : E →L[ℝ] H).le_opNorm _
      _ ≤ A * (‖g.christoffelIn e y‖ * ‖v‖ * ‖v‖) := by gcongr; exact le_opNorm₂ _ v v
      _ ≤ A * (C * (B * ‖L v‖) * (B * ‖L v‖)) := by gcongr
      _ = K * ‖L v‖ ^ 2 := by rw [hK]; ring
  have h4 : 2 * min r (1 / (2 * (K + 1))) * K ≤ 1 := by
    have h5 : min r (1 / (2 * (K + 1))) ≤ 1 / (2 * (K + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h5
    nlinarith [hε]
  calc 2 * min r (1 / (2 * (K + 1))) * ‖L (g.christoffelIn e y v v)‖
      ≤ 2 * min r (1 / (2 * (K + 1))) * (K * ‖L v‖ ^ 2) := by gcongr
    _ = 2 * min r (1 / (2 * (K + 1))) * K * ‖L v‖ ^ 2 := by ring
    _ ≤ 1 * ‖L v‖ ^ 2 := by gcongr
    _ = ‖L v‖ ^ 2 := one_mul _

/-- **The maximum principle.** In a ball `B(x₀, ε)` where the bound of `exists_convexity_ball` holds, the
distance to any point `p` of the ball, along a geodesic that stays in it, is at most its value at one of
the ends. -/
theorem IsGeodesicIn.norm_sub_le {x₀ : E} {ε : ℝ}
    (hΓ : ∀ y ∈ L ⁻¹' _root_.Metric.ball (L x₀) ε, ∀ v,
      2 * ε * ‖L (g.christoffelIn e y v v)‖ ≤ ‖L v‖ ^ 2) {a b : ℝ}
    (h : g.IsGeodesicIn e γ (Icc a b))
    (hs : ∀ t ∈ Icc a b, e (γ t) ∈ L ⁻¹' _root_.Metric.ball (L x₀) ε) {p : E}
    (hp : p ∈ L ⁻¹' _root_.Metric.ball (L x₀) ε) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖L (e (γ t) - p)‖ ≤ max ‖L (e (γ a) - p)‖ ‖L (e (γ b) - p)‖ := by
  obtain ⟨-, v, hv⟩ := h
  rw [isIntegralCurveOn_sprayIn_iff] at hv
  have hc := convexOn_norm_sq_of_geodesic L (p := p) (convex_Icc a b) (fun t ht ↦ (hv t ht).1)
    (fun t ht ↦ (hv t ht).2) fun t ht ↦ by
      have h1 : ‖L (e (γ t) - p)‖ ≤ 2 * ε := by
        have h2 : ‖L (e (γ t)) - L x₀‖ < ε := mem_ball_iff_norm.1 (hs t ht)
        have h3 : ‖L p - L x₀‖ < ε := mem_ball_iff_norm.1 hp
        rw [map_sub]
        calc ‖L (e (γ t)) - L p‖ = ‖(L (e (γ t)) - L x₀) - (L p - L x₀)‖ := by congr 1; abel
          _ ≤ ‖L (e (γ t)) - L x₀‖ + ‖L p - L x₀‖ := _root_.norm_sub_le _ _
          _ ≤ 2 * ε := by linarith
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (hΓ _ (hs t ht) _)
  have hab : a ≤ b := ht.1.trans ht.2
  have h1 := hc.le_max_of_mem_Icc (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) ht
  rcases le_max_iff.1 h1 with h2 | h2
  · exact le_max_of_le_left ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2)
  · exact le_max_of_le_right ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2)

/-- **Balls are convex for the geodesics**: a geodesic of `B(x₀, ε)` whose ends are in a ball
`B(p, r)`, `p ∈ B(x₀, ε)`, stays in `B(p, r)`. -/
theorem IsGeodesicIn.mem_ball {x₀ : E} {ε : ℝ}
    (hΓ : ∀ y ∈ L ⁻¹' _root_.Metric.ball (L x₀) ε, ∀ v,
      2 * ε * ‖L (g.christoffelIn e y v v)‖ ≤ ‖L v‖ ^ 2) {a b : ℝ}
    (h : g.IsGeodesicIn e γ (Icc a b))
    (hs : ∀ t ∈ Icc a b, e (γ t) ∈ L ⁻¹' _root_.Metric.ball (L x₀) ε) {p : E} {r : ℝ}
    (hp : p ∈ L ⁻¹' _root_.Metric.ball (L x₀) ε) (ha : e (γ a) ∈ L ⁻¹' _root_.Metric.ball (L p) r)
    (hb : e (γ b) ∈ L ⁻¹' _root_.Metric.ball (L p) r) {t : ℝ} (ht : t ∈ Icc a b) :
    e (γ t) ∈ L ⁻¹' _root_.Metric.ball (L p) r := by
  have h1 := h.norm_sub_le L hΓ hs hp ht
  simp only [mem_preimage, mem_ball_iff_norm, map_sub] at ha hb h1 ⊢
  exact h1.trans_lt (max_lt ha hb)

/-! ### Uniqueness among the geodesics that stay inside -/

/-- Let `w (x, y)` be the only initial velocity in `B(0, ρ)` of a geodesic from `x` to `y`, for `x, y` in
`S`, and let `w` be continuous. Then a geodesic that stays in `S` over `[0, 1]` has the initial velocity
`w (x, y)`, whatever its size. -/
theorem eq_of_expIn_mem [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] (hg : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {S : Set E} {ρ : ℝ} {w : E × E → E}
    (hw : ∀ x ∈ S, ∀ y ∈ S, w (x, y) ∈ _root_.Metric.ball (0 : E) ρ ∧
      ∀ v ∈ _root_.Metric.ball (0 : E) ρ, g.expIn e (x, v) = y → v = w (x, y))
    (hwc : ContinuousOn w (S ×ˢ S)) {x v : E} (hv : (x, v) ∈ g.expDomainIn e)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, g.expIn e (x, t • v) ∈ S) :
    v = w (x, g.expIn e (x, v)) := by
  have hx : x ∈ S := by
    have h := hS 0 (by simp)
    rwa [zero_smul, expIn_zero hg he (fst_mem_target_of_mem_expDomainIn hv)] at h
  have hE1 : g.expIn e (x, v) ∈ S := by simpa using hS 1 (by simp)
  have hρ : 0 < ρ := by
    have h := mem_ball_zero_iff.1 (hw x hx x hx).1
    exact (norm_nonneg _).trans_lt h
  by_cases hvρ : ‖v‖ < ρ
  · exact (hw x hx _ hE1).2 v (mem_ball_zero_iff.2 hvρ) rfl
  exfalso
  rw [not_lt] at hvρ
  have hv0 : 0 < ‖v‖ := hρ.trans_le hvρ
  -- `T` is the first time with `‖T v‖ = ρ`
  set T : ℝ := ρ / ‖v‖ with hT
  have hT0 : 0 < T := div_pos hρ hv0
  have hT1 : T ≤ 1 := (div_le_one hv0).2 hvρ
  have hTv : T * ‖v‖ = ρ := div_mul_cancel₀ _ hv0.ne'
  have h1 : ∀ t ∈ Ico (0 : ℝ) T, t • v = w (x, g.expIn e (x, t • v)) := fun t ht ↦
    (hw x hx _ (hS t ⟨ht.1, ht.2.le.trans hT1⟩)).2 _ (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1, ← hTv]
      gcongr
      exact ht.2) rfl
  have hc : ContinuousOn (fun t : ℝ ↦ g.expIn e (x, t • v)) (Icc 0 1) :=
    (contDiffOn_expIn (m := 1) one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num) hg
      he).continuousOn.comp (by fun_prop) fun t ht ↦ smul_mem_expDomainIn hg he ht hv
  have hc2 : ContinuousOn (fun t : ℝ ↦ w (x, g.expIn e (x, t • v))) (Icc 0 1) :=
    hwc.comp (continuousOn_const.prodMk hc) fun t ht ↦ ⟨hx, hS t ht⟩
  -- the equality passes to the limit `t → T`
  have h2 : T • v = w (x, g.expIn e (x, T • v)) := by
    have hTm : T ∈ closure (Ico (0 : ℝ) T) := by
      rw [closure_Ico hT0.ne]; exact right_mem_Icc.2 hT0.le
    haveI : NeBot (𝓝[Ico (0 : ℝ) T] T) := mem_closure_iff_nhdsWithin_neBot.1 hTm
    have h3 : Tendsto (fun t : ℝ ↦ w (x, g.expIn e (x, t • v))) (𝓝[Ico 0 T] T)
        (𝓝 (w (x, g.expIn e (x, T • v)))) :=
      (hc2 T ⟨hT0.le, hT1⟩).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans hT1⟩
    have h4 : Tendsto (fun t : ℝ ↦ t • v) (𝓝[Ico 0 T] T) (𝓝 (T • v)) :=
      ((continuous_id.smul continuous_const).tendsto T).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h4 (h3.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ (h1 t ht).symm))
  have h3 := (hw x hx _ (hS T ⟨hT0.le, hT1⟩)).1
  rw [← h2, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hT0.le, hTv] at h3
  exact lt_irrefl _ h3

/-! ### Whitehead's theorem in a chart -/

/-- **Whitehead's theorem in a chart.** For every neighbourhood `W` of `x₀` there are a Hilbert ball
`B = B(x₀, R)` in `W`, a radius `ρ` and a map `w`, of class C^m on `B × B`, such that:

1. for `x ∈ B`, `exp_x` is a C^m diffeomorphism of the ball `B(0, ρ)` onto an open set that contains `B`,
   and `w (x, ·)` is its inverse: `B` is in the normal ball of each of its points;
2. for `x, y ∈ B`, `w (x, y) ∈ B(0, ρ)` and `exp (x, w (x, y)) = y`;
3. **uniqueness inside**: a geodesic over `[0, 1]` that stays in `B` has the initial velocity `w (x, y)`,
   `x` and `y` being its ends, whatever the size of its initial velocity;
4. **convexity**: for every ball `B(p, r) ⊆ B`, of any centre, and `x, y ∈ B(p, r)`, the geodesic
   `t ↦ exp (x, t w (x, y))` stays in `B(p, r)`. In particular it stays in `B`. -/
theorem exists_uniform_convex_ball [g.IsStrong] {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω}
    (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M] (h : g.IsCkMetric n)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) {x₀ : E} (hx₀ : x₀ ∈ e.target) {W : Set E}
    (hW : W ∈ 𝓝 x₀) :
    ∃ R > 0, ∃ ρ > 0, ∃ w : E × E → E, ∃ B, B = L ⁻¹' _root_.Metric.ball (L x₀) R ∧
      B ⊆ W ∩ e.target ∧
      (∀ x ∈ B, (∀ v ∈ _root_.Metric.ball (0 : E) ρ, (x, v) ∈ g.expDomainIn e) ∧
        ∃ Φ : OpenPartialHomeomorph E E,
          (⇑Φ = fun v ↦ g.expIn e (x, v)) ∧ Φ.source = _root_.Metric.ball 0 ρ ∧
          B ⊆ Φ.target ∧ (∀ y, Φ.symm y = w (x, y)) ∧
          ContDiffOn ℝ m Φ Φ.source ∧ ContDiffOn ℝ m Φ.symm Φ.target) ∧
      (∀ x ∈ B, ∀ y ∈ B, w (x, y) ∈ _root_.Metric.ball (0 : E) ρ ∧ g.expIn e (x, w (x, y)) = y) ∧
      (∀ x v, (x, v) ∈ g.expDomainIn e → (∀ t ∈ Icc (0 : ℝ) 1, g.expIn e (x, t • v) ∈ B) →
        v = w (x, g.expIn e (x, v))) ∧
      (∀ p r, L ⁻¹' _root_.Metric.ball (L p) r ⊆ B →
        ∀ x ∈ L ⁻¹' _root_.Metric.ball (L p) r, ∀ y ∈ L ⁻¹' _root_.Metric.ball (L p) r,
          ∀ t ∈ Icc (0 : ℝ) 1, g.expIn e (x, t • w (x, y)) ∈ L ⁻¹' _root_.Metric.ball (L p) r) ∧
      ContDiffOn ℝ m w (B ×ˢ B) := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have he3 := IsManifold.maximalAtlas_subset_of_le h3 he
  have he2 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) he3
  have hg2 := h.of_le h2
  -- first the ball where the bound on `Γ` holds, then the normal ball
  obtain ⟨ε, hε, hεW, hΓ⟩ := exists_convexity_ball L (hg2.of_le (by norm_num)) he2 hx₀ hW
  obtain ⟨δ, hδ, ρ, hρ, w, h4, h5, h6, h7, h8⟩ := exists_uniform_normal_ball hm hmn hk h he hx₀
    ((isOpen_hilbertBall L x₀ ε).mem_nhds (_root_.Metric.mem_ball_self hε))
  obtain ⟨R, hR, hRδ⟩ := exists_hilbertBall_subset L (_root_.Metric.ball_mem_nhds x₀ hδ)
  refine ⟨R, hR, ρ, hρ, w, _, rfl, fun y hy ↦ hεW (h4 (hRδ hy)).1, fun x hx ↦
    ⟨fun v hv ↦ (h5 x (hRδ hx) v hv).1, ?_⟩, fun x hx y hy ↦ ?_, fun x v hv hS ↦ ?_,
    fun p r hpr x hx y hy t ht ↦ ?_, h8.mono (prod_mono hRδ hRδ)⟩
  · obtain ⟨Φ, h9, h10, h11, h12⟩ := h6 x (hRδ hx)
    exact ⟨Φ, h9, h10, hRδ.trans h11, h12⟩
  · obtain ⟨h9, h10, -⟩ := h7 x (hRδ hx) y (hRδ hy)
    exact ⟨h9, h10⟩
  · exact eq_of_expIn_mem hg2 he3 (S := _root_.Metric.ball x₀ δ)
      (fun x hx y hy ↦ ⟨(h7 x hx y hy).1, (h7 x hx y hy).2.2⟩) h8.continuousOn hv
      fun t ht ↦ hRδ (hS t ht)
  · have hr : 0 < r := _root_.Metric.pos_of_mem_ball hx
    have hpε := (h4 (hRδ (hpr (_root_.Metric.mem_ball_self hr : L p ∈ _)))).1
    obtain ⟨h9, h10, -⟩ := h7 x (hRδ (hpr hx)) y (hRδ (hpr hy))
    obtain ⟨hD, hin⟩ := h5 x (hRδ (hpr hx)) _ h9
    have hxt := fst_mem_target_of_mem_expDomainIn hD
    have hγ := (isGeodesicIn_expIn hg2 he3 x (w (x, y))).mono (J' := Icc 0 1)
      fun s hs ↦ smul_mem_expDomainIn hg2 he3 hs hD
    have hr1 : ∀ s ∈ Icc (0 : ℝ) 1, e (e.symm (g.expIn e (x, s • w (x, y)))) =
        g.expIn e (x, s • w (x, y)) := fun s hs ↦
      e.right_inv (expIn_mem_target hg2 he3 (smul_mem_expDomainIn hg2 he3 hs hD))
    have h11 := hγ.mem_ball L hΓ (fun s hs ↦ by rw [hr1 s hs]; exact hin s hs) hpε (r := r)
      (by rw [hr1 0 (by simp), zero_smul, expIn_zero hg2 he3 hxt]; exact hx)
      (by rw [hr1 1 (by simp), one_smul, h10]; exact hy) ht
    rwa [hr1 t ht] at h11

end Metric

end Lorentz
