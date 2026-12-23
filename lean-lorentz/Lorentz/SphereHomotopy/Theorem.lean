import Lorentz.SphereHomotopy.Clock

/-!
# In `B × S^n`, `n ≥ 2`, a timelike curve is timelike homotopic to one over a great circle

Programme target T-lor-warped-sphere-homotopy (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), part 4. **No label is marked.**

`(B, g_B)` is a time-oriented Lorentzian manifold with a continuous metric, `r : B → ]0, ∞[` is continuous, `S^n` is the unit sphere of a Euclidean space `V` of dimension `n + 1 ≥ 3` (`S^{d-1}`, `d ≥ 3`,
in Sbierski 1507.00601), and `B × S^n` has the metric `g_B + r² γ`. Curves are piecewise of class C^m, `m ≠ 0` (`m = ∞` in the paper), over `[0, 1]`; homotopies are those of Definition 2.13.

* **`timelikeHomotopic_circle`**: a future-directed timelike curve `c` from `(b, p)` to `(b', q)` is timelike homotopic with fixed ends to `t ↦ (π(c(t)), cos θ(t) p + sin θ(t) e)`, for every unit vector
  `e ⊥ p` and `φ ∈ [0, π]` with `q = cos φ p + sin φ e`; `θ` increases from `0` to `φ`, with `θ(t) - θ(s) ≥ κ φ (t - s)`, `κ > 0`, so for `φ > 0` it is a parameter. Every curve of the homotopy has the projection to `B` of `c`. If `q ≠ -p` the arc is the shortest one. If
  `q = -p`, then `φ = π` and `e` is any one: the half great circle can be prescribed. `exists_timelikeHomotopic_circle`: such `e` and `φ` exist.
* **`timelikeHomotopic_of_fst_eq`**: two future-directed timelike curves with the same ends and the same projection to `B` are timelike homotopic.
* `greatCircleMap p e`: the map `(b, θ) ↦ (b, cos θ p + sin θ e)` from `B × ℝ` with `g_B + r² dθ²`; a curve `(β, θ)`, `θ` piecewise of class C^m,
  is future timelike iff its image is (`isFutureDirectedCurve_circle_iff`), and timelike homotopies go to timelike homotopies (`timelikeHomotopic_greatCircleMap`).
* **`isFutureOneConnected_of_line`**: if `(B × ℝ, g_B + r² dθ²)` is future one-connected, so is `(B × S^n, g_B + r² γ)`, `n ≥ 2`. It is the use made of Steps 2.1–2.4 of the proof of Proposition 4.12
  and of the first half of that of Proposition 6.5: the sphere is replaced by a line.
* `TimelikeHomotopic.symm`, `TimelikeHomotopic.trans`: the relation of Definition 2.13 is symmetric and transitive (« by concatenation of homotopies », `:879`).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `B` a half-plane or a strip with coordinates `t`, `r` and the metric of Schwarzschild | ⚠ weakened: any time-oriented Lorentzian manifold with a continuous metric, any continuous `r > 0` |
| smooth curves | ⚠ weakened: class C^m, `m ≠ 0` |
| `d ≥ 3` | ✓ carried, `n = d - 1 ≥ 2` |
| for Proposition 6.5, the assumption (Asump), that the curve avoids `-ω₁` | ✓ removed |

## SCOPE (disclosed)

* The curves with values in `B × ℝ` are not straightened: this is Step 2.5 for the exterior, and the convex combination at the end of the proof of Proposition 6.5 for the interior. Neither Proposition is
  proved here.
* That `n ≥ 2` is needed is not proved here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Module Function
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

/-! ### The relation of Definition 2.13 -/

namespace TimeOrientation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}
  {τ : TimeOrientation g} {m : ℕ∞ω} {γ₀ γ₁ γ₂ : ℝ → M}

theorem TimelikeHomotopic.symm (h : τ.TimelikeHomotopic m γ₀ γ₁) : τ.TimelikeHomotopic m γ₁ γ₀ := by
  obtain ⟨h0, h1, ha, hb, Γ, hΓ⟩ := h
  have hs : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨h1, h0, ha.symm, hb.symm, fun u ↦ Γ (1 - u), ?_, fun u hu ↦ hΓ.futureDirected _ (hs u hu), fun u hu ↦ (hΓ.source _ (hs u hu)).trans ha,
    fun u hu ↦ (hΓ.target _ (hs u hu)).trans hb, by simpa using hΓ.eqOn_one, by simpa using hΓ.eqOn_zero⟩
  exact hΓ.continuousOn.comp (f := fun z : ℝ × ℝ ↦ (1 - z.1, z.2)) (by fun_prop) fun z hz ↦ ⟨hs _ hz.1, hz.2⟩

theorem TimelikeHomotopic.trans (h : τ.TimelikeHomotopic m γ₀ γ₁) (h' : τ.TimelikeHomotopic m γ₁ γ₂) : τ.TimelikeHomotopic m γ₀ γ₂ := by
  obtain ⟨h0, h1, ha, hb, Γ, hΓ⟩ := h
  obtain ⟨-, h2, ha', hb', Δ, hΔ⟩ := h'
  have hG : ∀ u ∈ Icc (0 : ℝ) (1 / 2), 2 * u ∈ Icc (0 : ℝ) 1 := fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hD : ∀ u ∈ Icc (1 / 2 : ℝ) 1, 2 * u - 1 ∈ Icc (0 : ℝ) 1 := fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let G : ℝ → ℝ → M := fun u ↦ if u ≤ 1 / 2 then Γ (2 * u) else Δ (2 * u - 1)
  have hcase : ∀ R : (ℝ → M) → Prop, (∀ u ∈ Icc (0 : ℝ) 1, R (Γ u)) → (∀ u ∈ Icc (0 : ℝ) 1, R (Δ u)) → ∀ u ∈ Icc (0 : ℝ) 1, R (G u) := fun R k1 k2 u hu ↦ by
    simp only [G]
    split_ifs with h
    · exact k1 _ (hG u ⟨hu.1, h⟩)
    · exact k2 _ (hD u ⟨(not_le.1 h).le, hu.2⟩)
  refine ⟨h0, h2, ha.trans ha', hb.trans hb', G, ?_, hcase _ hΓ.futureDirected hΔ.futureDirected, hcase (fun f ↦ f 0 = γ₀ 0) hΓ.source fun u hu ↦ (hΔ.source u hu).trans ha.symm,
    hcase (fun f ↦ f 1 = γ₀ 1) hΓ.target fun u hu ↦ (hΔ.target u hu).trans hb.symm, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have e1 : ContinuousOn (uncurry G) (Icc 0 (1 / 2) ×ˢ Icc 0 1) :=
      (hΓ.continuousOn.comp (f := fun z : ℝ × ℝ ↦ (2 * z.1, z.2)) (by fun_prop) fun z hz ↦ ⟨hG _ hz.1, hz.2⟩).congr fun z hz ↦ by
        simp only [uncurry, G, hz.1.2, if_true, comp_apply]
    have e2 : ContinuousOn (uncurry G) (Icc (1 / 2) 1 ×ˢ Icc 0 1) := by
      refine (hΔ.continuousOn.comp (f := fun z : ℝ × ℝ ↦ (2 * z.1 - 1, z.2)) (by fun_prop) fun z hz ↦ ⟨hD _ hz.1, hz.2⟩).congr fun z hz ↦ ?_
      rcases hz.1.1.eq_or_lt with h | h
      · have e3 : 2 * z.1 = 1 := by linarith
        simp only [uncurry, G, ← h, le_refl, if_true, comp_apply]
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, hΓ.eqOn_one hz.2, hΔ.eqOn_zero hz.2]
      · simp only [uncurry, G, not_le.2 h, if_false, comp_apply]
    have := e1.union_of_isClosed e2 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    rwa [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  · simp only [G]
    rw [if_pos (by norm_num), mul_zero, hΓ.eqOn_zero ht]
  · simp only [G]
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, hΔ.eqOn_one ht]

end TimeOrientation

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)] {m : ℕ∞ω}

/-! ### Great circles of the sphere -/

/-- **The point `cos θ p + sin θ e` of the unit sphere**, for a point `p` of it and a unit vector `e ⊥ p`. -/
def circlePoint (p : Metric.sphere (0 : V) 1) {e : V} (he : ‖e‖ = 1) (hpe : inner ℝ (p : V) e = 0) (θ : ℝ) : Metric.sphere (0 : V) 1 :=
  ⟨greatCircle (p : V) e θ, mem_sphere_zero_iff_norm.2 (norm_greatCircle (norm_eq_of_mem_sphere p) he hpe θ)⟩

section Circle

variable (p : Metric.sphere (0 : V) 1) {e : V} (he : ‖e‖ = 1) (hpe : inner ℝ (p : V) e = 0)

theorem coe_circlePoint (θ : ℝ) : (circlePoint p he hpe θ : V) = Real.cos θ • (p : V) + Real.sin θ • e := rfl

@[simp] theorem circlePoint_zero : circlePoint p he hpe 0 = p := Subtype.ext greatCircle_zero

theorem contMDiff_circlePoint : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) m (circlePoint p he hpe) :=
  contMDiffOn_univ.1 (contMDiffOn_sphere_iff.2 contDiff_greatCircle.contDiffOn)

end Circle

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type v} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) 1 B]
  {g : Metric E B} {r : B → ℝ} {hr : Continuous r} {hr0 : ∀ b, 0 < r b} {τ : TimeOrientation g}

/-! ### From homotopies of the spherical part to timelike homotopies -/

/-- A homotopy of the spherical part through curves clocked by a clock for `β` gives a timelike homotopy over `β`. -/
theorem exists_isTimelikeHomotopy_of_sphereHomotopic (hm : m ≠ 0) {β : ℝ → B} {σ₀ σ₁ σ σ' : ℝ → Metric.sphere (0 : V) 1} {S : ℝ → ℝ} {C ε : ℝ}
    (hβ : ContinuousOn β (Icc 0 1)) (hS : IsClockFor V n m hr hr0 τ β σ₀ σ₁ S C ε 0 1) (h : SphereHomotopic m S 0 1 (fun t ↦ (σ t : V)) fun t ↦ (σ' t : V)) :
    ∃ Γ, (warpedTime (roundMetric V n) hr hr0 τ).IsTimelikeHomotopy m Γ (fun t ↦ (β t, σ t)) (fun t ↦ (β t, σ' t)) ∧ ∀ u t, (Γ u t).1 = β t := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h.exists_continuousOn hS.isClock
  -- the values of `G` are in the sphere for the times of `[0, 1]`
  let P : ℝ → ℝ → Metric.sphere (0 : V) 1 := fun u t ↦ if hx : ‖G u t‖ = 1 then ⟨G u t, mem_sphere_zero_iff_norm.2 hx⟩ else σ t
  have hP : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (P u t : V) = G u t := fun u hu t ht ↦ by
    simp only [P, dif_pos ((h2 u hu).1.norm_eq t ht)]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨fun u t ↦ (β t, P u t), ⟨?_, fun u hu ↦ (TimeOrientation.isFutureDirectedCurve_iff hm).2 ⟨⟨0, h01, 1, h11, zero_ne_one⟩, hS.timelike _ ((h2 u hu).1.congr fun t ht ↦ hP u hu t ht)⟩,
    fun u hu ↦ Prod.ext rfl (Subtype.ext ((hP u hu 0 h01).trans (h2 u hu).2.1)), fun u hu ↦ Prod.ext rfl (Subtype.ext ((hP u hu 1 h11).trans (h2 u hu).2.2)),
    fun t ht ↦ Prod.ext rfl (Subtype.ext ((hP 0 h01 t ht).trans (h3 ht))), fun t ht ↦ Prod.ext rfl (Subtype.ext ((hP 1 h11 t ht).trans (h4 ht)))⟩, fun _ _ ↦ rfl⟩
  refine (hβ.comp continuousOn_snd fun z hz ↦ hz.2).prodMk ?_
  refine continuousOn_iff_continuous_restrict.2 (continuous_induced_rng.2 (continuousOn_iff_continuous_restrict.1 (h1.congr fun z hz ↦ hP z.1 hz.1 z.2 hz.2)))

/-- For two curves over `β`, the clock and what is needed of it. -/
theorem exists_clock_pair (hm : m ≠ 0) {β : ℝ → B} {σ₀ σ₁ : ℝ → Metric.sphere (0 : V) 1}
    (h0 : (warpedTime (roundMetric V n) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) fun t ↦ (β t, σ₀ t))
    (h1 : (warpedTime (roundMetric V n) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) fun t ↦ (β t, σ₁ t)) :
    ∃ S C ε, IsClockFor V n m hr hr0 τ β σ₀ σ₁ S C ε 0 1 ∧ IsSphereCurve m S 0 1 (fun t ↦ (σ₀ t : V)) ∧ IsSphereCurve m S 0 1 (fun t ↦ (σ₁ t : V)) := by
  have h0' := ((TimeOrientation.isFutureDirectedCurve_iff hm).1 h0).2
  have h1' := ((TimeOrientation.isFutureDirectedCurve_iff hm).1 h1).2
  obtain ⟨S, C, ε, hS⟩ := exists_clock hm zero_lt_one h0' h1'
  have key : ∀ σ : ℝ → Metric.sphere (0 : V) 1, (warpedTime (roundMetric V n) hr hr0 τ).IsPiecewiseTimelike m (Icc 0 1) (fun t ↦ (β t, σ t)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → ‖(σ t : V) - σ s‖ ≤ S t - S s - ε * (t - s)) → IsSphereCurve m S 0 1 fun t ↦ (σ t : V) := fun σ hσ hroom ↦
    ⟨⟨hσ.isPiecewiseContMDiff.map_contMDiffOn (U := univ) (ψ := fun x : B × Metric.sphere (0 : V) 1 ↦ (x.2 : V))
      (contMDiff_coe_sphere.comp contMDiff_snd).contMDiffOn (mapsTo_univ _ _), fun s hs t ht hst ↦ (hroom s hs t ht hst).trans (by
        have := mul_nonneg hS.pos.le (sub_nonneg.2 hst); linarith)⟩, fun t _ ↦ norm_eq_of_mem_sphere (σ t)⟩
  exact ⟨S, C, ε, hS, key σ₀ h0' hS.room_zero, key σ₁ h1' hS.room_one⟩

theorem finiteDimensional_of_fact (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (n : ℕ) [h : Fact (finrank ℝ V = n + 1)] : FiniteDimensional ℝ V :=
  FiniteDimensional.of_finrank_pos (by rw [h.out]; omega)

/-- **A future-directed timelike curve `c` of `(B × S^n, g_B + r² γ)`, `n ≥ 2`, is timelike homotopic, with fixed ends, to a curve with the same projection to `B` whose spherical part runs along a
great circle arc.** Its spherical part goes from `p` to `q`; `e` is a unit vector orthogonal to `p` and `q = cos φ p + sin φ e` with `0 ≤ φ ≤ π`. The spherical part of the new curve is
`cos θ(t) p + sin θ(t) e`, `θ` increasing from `0` to `φ`, by at least `κ φ (t - s)` over `[s, t]`, `κ > 0`, and every curve of the homotopy has the projection of `c`. For antipodal `p` and `q`, `φ = π` and `e` is arbitrary. -/
theorem timelikeHomotopic_circle (hn : 2 ≤ n) (hm : m ≠ 0) {c : ℝ → B × Metric.sphere (0 : V) 1} (hc : (warpedTime (roundMetric V n) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) c)
    {e : V} (he : ‖e‖ = 1) (hpe : inner ℝ ((c 0).2 : V) e = 0) {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) (hq : (c 1).2 = circlePoint (c 0).2 he hpe φ) :
    ∃ θ : ℝ → ℝ, IsPiecewiseContMDiff ℝ m (Icc 0 1) θ ∧ MonotoneOn θ (Icc 0 1) ∧
      (∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → φ * (κ * (t - s)) ≤ θ t - θ s) ∧ θ 0 = 0 ∧ θ 1 = φ ∧
      (warpedTime (roundMetric V n) hr hr0 τ).TimelikeHomotopic m c (fun t ↦ ((c t).1, circlePoint (c 0).2 he hpe (θ t))) ∧
      ∃ Γ, (warpedTime (roundMetric V n) hr hr0 τ).IsTimelikeHomotopy m Γ c (fun t ↦ ((c t).1, circlePoint (c 0).2 he hpe (θ t))) ∧ ∀ u t, (Γ u t).1 = (c t).1 := by
  haveI := finiteDimensional_of_fact V n
  have hV : 3 ≤ finrank ℝ V := by rw [(Fact.out : finrank ℝ V = n + 1)]; omega
  obtain ⟨S, C, ε, hS, hW, -⟩ := exists_clock_pair (β := fun t ↦ (c t).1) (σ₀ := fun t ↦ (c t).2) (σ₁ := fun t ↦ (c t).2) hm hc hc
  have h1 := sphereHomotopic_arc hV hm zero_lt_one hS.isClock hW hS.pos hS.room_zero he hpe hφ (congrArg Subtype.val hq)
  have hS01 := sub_pos.2 (hS.isClock.lt 0 (by simp) 1 (by simp) zero_lt_one)
  have hβ : ContinuousOn (fun t ↦ (c t).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn (((TimeOrientation.isFutureDirectedCurve_iff hm).1 hc).2.continuousOn hm)
  obtain ⟨Γ, hΓ, hΓ1⟩ := exists_isTimelikeHomotopy_of_sphereHomotopic (σ := fun t ↦ (c t).2) (σ' := fun t ↦ circlePoint (c 0).2 he hpe (φ * ((S t - S 0) / (S 1 - S 0)))) hm hβ hS h1
  refine ⟨fun t ↦ φ * ((S t - S 0) / (S 1 - S 0)), ?_, fun s hs t ht hst ↦ ?_, ⟨ε / (S 1 - S 0), div_pos hS.pos hS01, fun s hs t ht hst ↦ ?_⟩, by simp,
    by dsimp only; rw [div_self hS01.ne', mul_one], ⟨hc, ?_, ?_, ?_, Γ, hΓ⟩, Γ, hΓ, hΓ1⟩
  · exact hS.isClock.piecewise.map_contMDiffOn (U := univ) (ψ := fun x : ℝ ↦ φ * ((x - S 0) / (S 1 - S 0))) (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) (mapsTo_univ _ _)
  · have := hS.isClock.mono_le hs ht hst
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hS01.le) hφ.1
  · have h2 := (norm_nonneg _).trans (hS.room_zero s hs t ht hst)
    dsimp only
    rw [← mul_sub, div_sub_div_same, div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hS01.le) hφ.1
  · have h2 := hΓ.futureDirected 1 (by simp)
    rw [TimeOrientation.isFutureDirectedCurve_iff hm] at h2 ⊢
    exact ⟨h2.1, h2.2.congr hΓ.eqOn_one.symm⟩
  · simp
  · dsimp only
    rw [div_self hS01.ne', mul_one, ← hq]

/-- **The form with nothing chosen**: `e` and `φ` exist, and `φ` is the angle of the ends of the spherical part; so the arc is a shortest one, and for `φ < π` the only one. -/
theorem exists_timelikeHomotopic_circle (hn : 2 ≤ n) (hm : m ≠ 0) {c : ℝ → B × Metric.sphere (0 : V) 1}
    (hc : (warpedTime (roundMetric V n) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) c) :
    ∃ (e : V) (he : ‖e‖ = 1) (hpe : inner ℝ ((c 0).2 : V) e = 0) (θ : ℝ → ℝ), IsPiecewiseContMDiff ℝ m (Icc 0 1) θ ∧ MonotoneOn θ (Icc 0 1) ∧
      (∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → InnerProductGeometry.angle ((c 0).2 : V) (c 1).2 * (κ * (t - s)) ≤ θ t - θ s) ∧ θ 0 = 0 ∧
      θ 1 = InnerProductGeometry.angle ((c 0).2 : V) (c 1).2 ∧
      (warpedTime (roundMetric V n) hr hr0 τ).TimelikeHomotopic m c (fun t ↦ ((c t).1, circlePoint (c 0).2 he hpe (θ t))) := by
  haveI := finiteDimensional_of_fact V n
  obtain ⟨e, he, hpe, hq⟩ := exists_eq_greatCircle (V := V) (by rw [(Fact.out : finrank ℝ V = n + 1)]; omega) (norm_eq_of_mem_sphere (c 0).2) (norm_eq_of_mem_sphere (c 1).2)
  obtain ⟨θ, h1, h2, h6, h3, h4, h5, -⟩ := timelikeHomotopic_circle hn hm hc he hpe ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ (Subtype.ext hq)
  exact ⟨e, he, hpe, θ, h1, h2, h6, h3, h4, h5⟩

/-- **Two future-directed timelike curves of `(B × S^n, g_B + r² γ)`, `n ≥ 2`, with the same ends and the same projection to `B` are timelike homotopic**, through curves with this projection. -/
theorem timelikeHomotopic_of_fst_eq (hn : 2 ≤ n) (hm : m ≠ 0) {β : ℝ → B} {σ₀ σ₁ : ℝ → Metric.sphere (0 : V) 1}
    (h0 : (warpedTime (roundMetric V n) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) fun t ↦ (β t, σ₀ t))
    (h1 : (warpedTime (roundMetric V n) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) fun t ↦ (β t, σ₁ t)) (ha : σ₀ 0 = σ₁ 0) (hb : σ₀ 1 = σ₁ 1) :
    (warpedTime (roundMetric V n) hr hr0 τ).TimelikeHomotopic m (fun t ↦ (β t, σ₀ t)) (fun t ↦ (β t, σ₁ t)) ∧
      ∃ Γ, (warpedTime (roundMetric V n) hr hr0 τ).IsTimelikeHomotopy m Γ (fun t ↦ (β t, σ₀ t)) (fun t ↦ (β t, σ₁ t)) ∧ ∀ u t, (Γ u t).1 = β t := by
  haveI := finiteDimensional_of_fact V n
  have hV : 3 ≤ finrank ℝ V := by rw [(Fact.out : finrank ℝ V = n + 1)]; omega
  obtain ⟨S, C, ε, hS, hW0, hW1⟩ := exists_clock_pair hm h0 h1
  obtain ⟨e, he, hpe, hq⟩ := exists_eq_greatCircle (V := V) (by omega) (norm_eq_of_mem_sphere (σ₀ 0)) (norm_eq_of_mem_sphere (σ₀ 1))
  have hφ := (⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ : InnerProductGeometry.angle (σ₀ 0 : V) (σ₀ 1) ∈ Icc 0 Real.pi)
  have k0 := sphereHomotopic_arc hV hm zero_lt_one hS.isClock hW0 hS.pos hS.room_zero he hpe hφ hq
  have k1 := sphereHomotopic_arc hV hm zero_lt_one hS.isClock hW1 hS.pos hS.room_one he (by rw [← ha]; exact hpe) hφ (by rw [← ha, ← hb]; exact hq)
  rw [← ha] at k1
  have hβ : ContinuousOn β (Icc 0 1) := continuous_fst.comp_continuousOn (((TimeOrientation.isFutureDirectedCurve_iff hm).1 h0).2.continuousOn hm)
  obtain ⟨Γ, hΓ, hΓ1⟩ := exists_isTimelikeHomotopy_of_sphereHomotopic hm hβ hS (k0.trans zero_le_one (k1.symm zero_le_one))
  exact ⟨⟨h0, h1, Prod.ext rfl ha, Prod.ext rfl hb, Γ, hΓ⟩, Γ, hΓ, hΓ1⟩

/-! ### The sphere replaced by a line -/

/-- The metric `dθ²` of the line, in mathlib's type of Riemannian metrics. -/
abbrev flatLine : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ω ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) := riemannianMetricVectorSpace ℝ

/-- The future timelike segments of `g_B + r² dθ²`. -/
theorem isTimelikeSegment_line_iff (hm : m ≠ 0) {β : ℝ → B} {θ : ℝ → ℝ} {a b : ℝ} (hab : a < b) : (warpedTime flatLine hr hr0 τ).IsTimelikeSegment m (fun t ↦ (β t, θ t)) a b ↔
    τ.IsTimelikeSegment m β a b ∧ ContDiffOn ℝ m θ (Icc a b) ∧ ∀ t ∈ Icc a b,
      r (β t) ^ 2 * derivWithin θ (Icc a b) t ^ 2 < -g.form (β t) (Metric.velocityOn (E := E) β (Icc a b) t) (Metric.velocityOn (E := E) β (Icc a b) t) := by
  rw [isTimelikeSegment_warped_iff hm hab, contMDiffOn_iff_contDiffOn]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  have h1 : ∀ x : ℝ, formAt (flatLine).inner (θ t) x x = x ^ 2 := fun x ↦ (real_inner_self_eq_norm_sq x).trans (by rw [Real.norm_eq_abs, sq_abs])
  rw [← velocityOn_eq_derivWithin]
  exact iff_of_eq (congrArg (fun x : ℝ ↦ r (β t) ^ 2 * x < _) (h1 _))

variable (p : Metric.sphere (0 : V) 1) {e : V} (he : ‖e‖ = 1) (hpe : inner ℝ (p : V) e = 0)

/-- **A curve `(β, θ)` of `(B × ℝ, g_B + r² dθ²)`, `θ` of class C^m, is a future timelike segment if and only if its image `(β, cos θ p + sin θ e)` in `B × S^n` is one.** -/
theorem isTimelikeSegment_circle_iff (hm : m ≠ 0) {β : ℝ → B} {θ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hθ : ContDiffOn ℝ m θ (Icc a b)) :
    (warpedTime (roundMetric V n) hr hr0 τ).IsTimelikeSegment m (fun t ↦ (β t, circlePoint p he hpe (θ t))) a b ↔
      (warpedTime flatLine hr hr0 τ).IsTimelikeSegment m (fun t ↦ (β t, θ t)) a b := by
  rw [isTimelikeSegment_sphere_iff hm hab, isTimelikeSegment_line_iff hm hab]
  refine and_congr_right fun _ ↦ and_congr (iff_of_true (contDiff_greatCircle.comp_contDiffOn hθ) hθ) (forall₂_congr fun t ht ↦ ?_)
  have h1 := (hasDerivAt_greatCircle (p := (p : V)) (e := e) (θ t)).scomp_hasDerivWithinAt t (hθ.differentiableOn hm t ht).hasDerivWithinAt
  have h2 : derivWithin (fun t ↦ (circlePoint p he hpe (θ t) : V)) (Icc a b) t = _ := h1.derivWithin (uniqueDiffOn_Icc hab t ht)
  rw [h2, norm_smul, norm_deriv_greatCircle (norm_eq_of_mem_sphere p) he hpe, mul_one, Real.norm_eq_abs, sq_abs]

/-- The same for curves, `θ` piecewise of class C^m. -/
theorem isFutureDirectedCurve_circle_iff (hm : m ≠ 0) {β : ℝ → B} {θ : ℝ → ℝ} {a b : ℝ} (hθ : IsPiecewiseContMDiff ℝ m (Icc a b) θ) :
    (warpedTime (roundMetric V n) hr hr0 τ).IsFutureDirectedCurve m (Icc a b) (fun t ↦ (β t, circlePoint p he hpe (θ t))) ↔
      (warpedTime flatLine hr hr0 τ).IsFutureDirectedCurve m (Icc a b) (fun t ↦ (β t, θ t)) := by
  rw [TimeOrientation.isFutureDirectedCurve_iff hm, TimeOrientation.isFutureDirectedCurve_iff hm]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h.1, fun t ht s hs hst ↦ ?_, fun t ht s hs hst ↦ ?_⟩, fun h ↦ ⟨h.1, fun t ht s hs hst ↦ ?_, fun t ht s hs hst ↦ ?_⟩⟩
  · obtain ⟨x, hx, h1⟩ := h.left t ht s hs hst
    obtain ⟨y, hy, h2⟩ := hθ.left t ht s hs hst
    have h3 : max x y < t := max_lt hx.2 hy.2
    exact ⟨max x y, ⟨hx.1.trans (le_max_left _ _), h3⟩, (isTimelikeSegment_circle_iff p he hpe hm h3
      ((contMDiffOn_iff_contDiffOn.1 h2).mono (Icc_subset_Icc (le_max_right _ _) le_rfl))).1 (h1.mono hm (le_max_left _ _) h3 le_rfl)⟩
  · obtain ⟨x, hx, h1⟩ := h.right t ht s hs hst
    obtain ⟨y, hy, h2⟩ := hθ.right t ht s hs hst
    have h3 : t < min x y := lt_min hx.1 hy.1
    exact ⟨min x y, ⟨h3, (min_le_left _ _).trans hx.2⟩, (isTimelikeSegment_circle_iff p he hpe hm h3
      ((contMDiffOn_iff_contDiffOn.1 h2).mono (Icc_subset_Icc le_rfl (min_le_right _ _)))).1 (h1.mono hm le_rfl h3 (min_le_left _ _))⟩
  · obtain ⟨x, hx, h1⟩ := h.left t ht s hs hst
    exact ⟨x, hx, (isTimelikeSegment_circle_iff p he hpe hm hx.2 (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_prod_iff.1 h1.1).2)).2 h1⟩
  · obtain ⟨x, hx, h1⟩ := h.right t ht s hs hst
    exact ⟨x, hx, (isTimelikeSegment_circle_iff p he hpe hm hx.1 (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_prod_iff.1 h1.1).2)).2 h1⟩

/-- The map `(b, θ) ↦ (b, cos θ p + sin θ e)`, from `B × ℝ` to `B × S^n`. -/
def greatCircleMap (x : B × ℝ) : B × Metric.sphere (0 : V) 1 := (x.1, circlePoint p he hpe x.2)

/-- **A timelike homotopy of `(B × ℝ, g_B + r² dθ²)` gives one of `(B × S^n, g_B + r² γ)`**, by `greatCircleMap`. -/
theorem timelikeHomotopic_greatCircleMap (hm : m ≠ 0) {γ₀ γ₁ : ℝ → B × ℝ} (h : (warpedTime flatLine hr hr0 τ).TimelikeHomotopic m γ₀ γ₁) :
    (warpedTime (roundMetric V n) hr hr0 τ).TimelikeHomotopic m (fun t ↦ greatCircleMap p he hpe (γ₀ t)) fun t ↦ greatCircleMap p he hpe (γ₁ t) := by
  have key : ∀ γ : ℝ → B × ℝ, (warpedTime flatLine hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) γ →
      (warpedTime (roundMetric V n) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) fun t ↦ greatCircleMap p he hpe (γ t) := fun γ hγ ↦ by
    have h1 : IsPiecewiseContMDiff ℝ m (Icc 0 1) fun t ↦ (γ t).2 :=
      ((TimeOrientation.isFutureDirectedCurve_iff hm).1 hγ).2.isPiecewiseContMDiff.map_contMDiffOn (U := univ) contMDiff_snd.contMDiffOn (mapsTo_univ _ _)
    exact (isFutureDirectedCurve_circle_iff p he hpe hm h1).2 hγ
  have hcont : Continuous (greatCircleMap (B := B) p he hpe) :=
    continuous_fst.prodMk (continuous_induced_rng.2 (((contDiff_greatCircle (n := 0)).continuous).comp continuous_snd))
  obtain ⟨h0, h1, ha, hb, Γ, hΓ⟩ := h
  exact ⟨key _ h0, key _ h1, congrArg _ ha, congrArg _ hb, fun u t ↦ greatCircleMap p he hpe (Γ u t), hcont.comp_continuousOn hΓ.continuousOn, fun u hu ↦ key _ (hΓ.futureDirected u hu),
    fun u hu ↦ congrArg _ (hΓ.source u hu), fun u hu ↦ congrArg _ (hΓ.target u hu), fun t ht ↦ congrArg _ (hΓ.eqOn_zero ht), fun t ht ↦ congrArg _ (hΓ.eqOn_one ht)⟩

/-- Two timelike curves of `B × S^n`, `n ≥ 2`, with the same ends `(b, p)`, `(b', q)` are timelike homotopic if any two timelike curves of `(B × ℝ, g_B + r² dθ²)` from `(b, 0)` to `(b', φ)` are,
`φ ∈ [0, π]` the angle of `p` and `q`. It is enough to know the curves `γ` whose component in `ℝ` increases with `γ(t) - γ(s) ≥ κ φ (t - s)`, for some `κ > 0`: for `φ > 0` they can be
parametrised by it, for `φ = 0` it is `0`. -/
theorem timelikeHomotopic_of_line (hn : 2 ≤ n) (hm : m ≠ 0) {c₀ c₁ : ℝ → B × Metric.sphere (0 : V) 1} (h0 : (warpedTime (roundMetric V n) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) c₀)
    (h1 : (warpedTime (roundMetric V n) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) c₁) (ha : c₀ 0 = c₁ 0) (hb : c₀ 1 = c₁ 1)
    (H : ∀ γ₀ γ₁ : ℝ → B × ℝ, (warpedTime flatLine hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) γ₀ → (warpedTime flatLine hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) γ₁ →
      γ₀ 0 = ((c₀ 0).1, 0) → γ₁ 0 = ((c₀ 0).1, 0) → γ₀ 1 = ((c₀ 1).1, InnerProductGeometry.angle ((c₀ 0).2 : V) (c₀ 1).2) →
      γ₁ 1 = ((c₀ 1).1, InnerProductGeometry.angle ((c₀ 0).2 : V) (c₀ 1).2) →
      (∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → InnerProductGeometry.angle ((c₀ 0).2 : V) (c₀ 1).2 * (κ * (t - s)) ≤ (γ₀ t).2 - (γ₀ s).2) →
      (∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → InnerProductGeometry.angle ((c₀ 0).2 : V) (c₀ 1).2 * (κ * (t - s)) ≤ (γ₁ t).2 - (γ₁ s).2) →
      (warpedTime flatLine hr hr0 τ).TimelikeHomotopic m γ₀ γ₁) :
    (warpedTime (roundMetric V n) hr hr0 τ).TimelikeHomotopic m c₀ c₁ := by
  obtain ⟨e, he, hpe, θ₀, k1, -, k6, k3, k4, k5⟩ := exists_timelikeHomotopic_circle hn hm h0
  haveI := finiteDimensional_of_fact V n
  have hq : (c₀ 1).2 = circlePoint (c₀ 0).2 he hpe (InnerProductGeometry.angle ((c₀ 0).2 : V) (c₀ 1).2) := by
    rw [← k4]
    exact congrArg Prod.snd k5.2.2.2.1
  have hφ : InnerProductGeometry.angle ((c₀ 0).2 : V) (c₀ 1).2 ∈ Icc 0 Real.pi := ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have key : ∀ (c : ℝ → B × Metric.sphere (0 : V) 1) (p : Metric.sphere (0 : V) 1) (hpe : inner ℝ (p : V) e = 0) (φ : ℝ), (warpedTime (roundMetric V n) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) c →
      (c 0).2 = p → φ ∈ Icc 0 Real.pi → (c 1).2 = circlePoint p he hpe φ → ∃ θ : ℝ → ℝ, IsPiecewiseContMDiff ℝ m (Icc 0 1) θ ∧
        (∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → φ * (κ * (t - s)) ≤ θ t - θ s) ∧ θ 0 = 0 ∧ θ 1 = φ ∧
        (warpedTime (roundMetric V n) hr hr0 τ).TimelikeHomotopic m c (fun t ↦ ((c t).1, circlePoint p he hpe (θ t))) := by
    rintro c p hpe φ hc rfl hφ hq
    obtain ⟨θ, l1, -, l6, l3, l4, l5, -⟩ := timelikeHomotopic_circle hn hm hc he hpe hφ hq
    exact ⟨θ, l1, l6, l3, l4, l5⟩
  obtain ⟨θ₁, l1, l6, l3, l4, l5⟩ := key c₁ (c₀ 0).2 hpe _ h1 (by rw [ha]) hφ (by rw [← hb]; exact hq)
  have h2 := H (fun t ↦ ((c₀ t).1, θ₀ t)) (fun t ↦ ((c₁ t).1, θ₁ t)) ((isFutureDirectedCurve_circle_iff _ he hpe hm k1).1 k5.2.1) ((isFutureDirectedCurve_circle_iff _ he hpe hm l1).1 l5.2.1)
    (by rw [k3]) (by rw [l3, ha]) (by rw [k4]) (by rw [l4, hb]) k6 l6
  exact (k5.trans (timelikeHomotopic_greatCircleMap (c₀ 0).2 he hpe hm h2)).trans l5.symm

/-- **If `(B × ℝ, g_B + r² dθ²)` is future one-connected, so is `(B × S^n, g_B + r² γ)`, `n ≥ 2`** (Definition 2.13). With `B` the plane `(t, r)` of Schwarzschild this reduces Propositions 4.12 and 6.5
of Sbierski 1507.00601 to a spacetime of dimension `2 + 1`. -/
theorem isFutureOneConnected_of_line (hn : 2 ≤ n) (hm : m ≠ 0) (H : (warpedTime flatLine hr hr0 τ).IsFutureOneConnected m) :
    (warpedTime (roundMetric V n) hr hr0 τ).IsFutureOneConnected m := by
  rintro p q c₀ c₁ h0 h0p h0q h1 h1p h1q
  exact timelikeHomotopic_of_line hn hm h0 h1 (h0p.trans h1p.symm) (h0q.trans h1q.symm) fun γ₀ γ₁ k0 k1 k2 k3 k4 k5 _ _ ↦ H _ _ γ₀ γ₁ k0 k2 k4 k1 k3 k5

end WarpedProduct

end Lorentz
