import Lorentz.FlrwHyperbolicTifs.Limit

/-!
# Proposition 3.8: the futures of the past-inextendible timelike curves, `K = -1`

Programme target T-loc-flrw-hyperbolic-tifs (`programme/roadmap.toml`; layer 3, model `flrw`), part 2. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, Proposition 3.8,
quoted by the lines of `references/sbierski/text/sbierski2023c.txt`, a text extraction.

> (`:749–785`) Consider […] K = −1 and without particle horizons. […] spherical normal coordinates centred at p […] u := r + τ. a) […] either i) lim u(γ(s)) = −∞ or ii) lim u(γ(s)) = u₀ > −∞ and lim r(γ(s)) = ∞ and
> lim ω(γ(s)) = ω₀ ∈ S^{d−1}. b) In the case i) we have ⋃ I⁺(γ(s), M) = M. c) […] 1) If ω₁ = ω₂ and u₁ = u₂, then ⋃ I⁺(γ₁(s), M) = ⋃ I⁺(γ₂(s), M). 2) If ω₁ = ω₂ and u₁ < u₂, then ⋃ I⁺(γ₁(s), M) ⊇ ⋃ I⁺(γ₂(s), M).

* `polarRadius p`, `polarAngle p`: `r` and `ω` around `p`; they invert the coordinates of (1.1) (`polar_hypPolarMap`). `flrwU a t₀ p = r + ∫_{t₀}^t dt'/a`; `exp_flrwU`: `e^u = Y₁ + |Y₂|`, `Y` the image point after the
  boost that takes `p` to `0`.
* **`flrwHyp_prop_3_8`**: the Proposition as printed, around any `p`, and the remark that follows it (`:787–793`), which the paper does not prove: two curves with the same union have the same `u₀` and `ω₀`.
* `prop_3_8_ab`, `prop_3_8_b`, **`prop_3_8_c`**: the same for chronal curves, an open interval of times and `a` continuous; `⋃ I⁺(γ₁) ⊆ ⋃ I⁺(γ₂)` if and only if `ω₁ = ω₂` and `u₂ ≤ u₁`.
* **`flrwHyp_tif_dichotomy`**, **`flrwHyp_tif_comparable`**, **`flrwHyp_tif_exists_ne`**: the form that the proof of Theorem 1.6 uses, with the direction `|x|⁻¹ x` in the chart of `hypMetric` (centre `0`). `flrwHyp_tendsto_time`: `t → 0`.

## The proof

Case i) is `P = 0`, case ii) is `P = (e^{u₀}/2) (1, ω₀)` up to the boost of `p`. Part c) is `P₂ ≤ P₁` for two points of the light cone (`nullPoint_le_iff`).

## Hypothesis checklist

| paper | here |
|---|---|
| no particle horizons | ✓ needed: `restCurve_horizon` |
| `a` of class C², `a → 0` | ⚠ weakened: continuous; the limit is not used |
| `d ≥ 2` | ⚠ weakened: every finite `d` |
| `γ : (0, 1] → M` timelike, future directed, past inextendible | ✓ piecewise smooth, no past end point (`IsPastEnd`); any parameter |
| the unions over `0 < s` | ✓ over `]0, 1]`, where the curve is defined; in c) the print has `⋃_{s<0}` (`:778–782`), a misprint |

## SCOPE (disclosed)

* `ω` is a unit vector of `V`, not a point of the type of the sphere.
* That every `(u₀, ω₀)` is attained is not proved; for `a(t) = t` every `ω₀` is (`nullEndCurve_facts`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module Function Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Polar normal coordinates around a point -/

@[simp] theorem hypTrans_center_zero (x : V) : hypTrans 0 x = x := by simp [hypTrans, boost_apply, hypPoint]

/-- **The coordinate `r`** of the polar normal coordinates around `p`. -/
def polarRadius (p x : V) : ℝ := Real.arsinh ‖hypTrans (-p) x‖

/-- **The coordinate `ω`** of the polar normal coordinates around `p`, for `x ≠ p`. -/
def polarAngle (p x : V) : V := ‖hypTrans (-p) x‖⁻¹ • hypTrans (-p) x

theorem polarAngle_zero (x : V) : polarAngle 0 x = ‖x‖⁻¹ • x := by simp [polarAngle]

/-- They are the coordinates `(r, ω)` in which the metric is `dr² + sinh²(r) g_{S^{d-1}}` (`hypForm_hypPolarMap_at`). -/
theorem polar_hypPolarMap (p : V) (z : posLine × Metric.sphere (0 : V) 1) :
    polarRadius p (hypTrans p (hypPolarMap z)) = z.1 ∧ polarAngle p (hypTrans p (hypPolarMap z)) = z.2 := by
  have h1 : 0 < Real.sinh z.1 := Real.sinh_pos_iff.2 z.1.2
  have h2 : ‖hypPolarMap z‖ = Real.sinh z.1 := by rw [hypPolarMap, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h1.le]
  rw [polarRadius, polarAngle, hypTrans_neg_hypTrans, h2, Real.arsinh_sinh]
  exact ⟨rfl, by rw [hypPolarMap, inv_smul_smul₀ h1.ne']⟩

/-! ### The boosts and the cones -/

/-- A boost keeps the closed future cone. -/
theorem norm_boost_le (p : V) {X : ℝ × V} (hX : ‖X.2‖ ≤ X.1) : ‖(boost p X).2‖ ≤ (boost p X).1 := by
  have h1 := minkowskiForm_boost p X X
  rw [minkowskiForm_apply, minkowskiForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have h2 := (abs_le.1 (abs_real_inner_le_norm p X.2)).1
  have h3 : 0 ≤ (boost p X).1 := by
    rw [boost_apply]
    change 0 ≤ hypW p * X.1 + inner ℝ p X.2
    linarith [mul_le_mul (norm_lt_hypW p).le hX (norm_nonneg _) (hypW_pos p).le]
  refine le_of_sq_le_sq ?_ h3
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hX 2]

theorem norm_boost_eq (p : V) {X : ℝ × V} (hX : ‖X.2‖ = X.1) : ‖(boost p X).2‖ = (boost p X).1 := by
  have h1 := minkowskiForm_boost p X X
  rw [minkowskiForm_apply, minkowskiForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hX] at h1
  have h2 := norm_boost_le p hX.le
  exact (sq_eq_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h2)).1 (by linarith)

/-- The point `(e^u/2) (1, θ)` of the light cone, `|θ| = 1`. -/
def nullPoint (u : ℝ) (θ : V) : ℝ × V := (Real.exp u / 2) • (1, θ)

theorem nullPoint_fst (u : ℝ) (θ : V) : (nullPoint u θ).1 = Real.exp u / 2 := by simp [nullPoint]

theorem nullPoint_snd (u : ℝ) (θ : V) : (nullPoint u θ).2 = (Real.exp u / 2) • θ := by simp [nullPoint]

/-- **The causal relation between null points**: `P(u₂, ω₂) ≤ P(u₁, ω₁)` if and only if `ω₁ = ω₂` and `u₂ ≤ u₁`. -/
theorem nullPoint_le_iff {u₁ u₂ : ℝ} {ω₁ ω₂ : V} (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) :
    ‖(nullPoint u₁ ω₁).2 - (nullPoint u₂ ω₂).2‖ ≤ (nullPoint u₁ ω₁).1 - (nullPoint u₂ ω₂).1 ↔ ω₁ = ω₂ ∧ u₂ ≤ u₁ := by
  rw [nullPoint_fst, nullPoint_fst, nullPoint_snd, nullPoint_snd]
  have e1 := Real.exp_pos u₁
  have e2 := Real.exp_pos u₂
  constructor
  · intro h
    have h0 := (norm_nonneg _).trans h
    have h3 : u₂ ≤ u₁ := Real.exp_le_exp.1 (by linarith)
    refine ⟨(inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) h₁ h₂).1 (le_antisymm ?_ ?_), h3⟩
    · simpa [h₁, h₂] using real_inner_le_norm ω₁ ω₂
    · have h4 := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [@norm_sub_sq_real, norm_smul, norm_smul, h₁, h₂, inner_smul_left, inner_smul_right, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h4
      simp only [conj_trivial] at h4
      have h5 : 0 < Real.exp u₁ * Real.exp u₂ := mul_pos e1 e2
      nlinarith
  · rintro ⟨rfl, h⟩
    rw [← sub_smul, norm_smul, h₁, mul_one, Real.norm_of_nonneg (by linarith [Real.exp_le_exp.2 h])]

section Flrw

variable {J : Opens ℝ} {a : ℝ → ℝ} {t₀ : ℝ}

/-- **The coordinate `u = r + τ`**, `τ = ∫_{t₀}^t dt'/a`; `t₀ = 1` in the paper. -/
def flrwU (a : ℝ → ℝ) (t₀ : ℝ) (p : V) (z : J × V) : ℝ := polarRadius p z.2 + flrwConformalTime a t₀ z.1

theorem boost_coneMap (p : V) (z : J × V) : boost (-p) (coneMap a t₀ z) = flrwRadius a t₀ z.1 • hypPoint (hypTrans (-p) z.2) := by
  rw [coneMap, map_smul, boost_hypPoint]

theorem exp_flrwU (p : V) (z : J × V) : Real.exp (flrwU a t₀ p z) = (boost (-p) (coneMap a t₀ z)).1 + ‖(boost (-p) (coneMap a t₀ z)).2‖ := by
  have hρ := flrwRadius_pos (a := a) (t₀ := t₀) z.1
  rw [boost_coneMap, flrwU, Real.exp_add, polarRadius, Real.exp_arsinh]
  change (_ + _) * flrwRadius a t₀ z.1 = flrwRadius a t₀ z.1 * hypW _ + ‖flrwRadius a t₀ z.1 • hypTrans (-p) z.2‖
  rw [norm_smul, Real.norm_of_nonneg hρ.le, hypW]; ring

theorem polarAngle_eq (a : ℝ → ℝ) (t₀ : ℝ) (p : V) (z : J × V) : polarAngle p z.2 = ‖(boost (-p) (coneMap a t₀ z)).2‖⁻¹ • (boost (-p) (coneMap a t₀ z)).2 := by
  have hρ := flrwRadius_pos (a := a) (t₀ := t₀) z.1
  rw [boost_coneMap]
  change _ = ‖flrwRadius a t₀ z.1 • hypTrans (-p) z.2‖⁻¹ • (flrwRadius a t₀ z.1 • hypTrans (-p) z.2)
  rw [norm_smul, Real.norm_of_nonneg hρ.le, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hρ.ne', one_mul, polarAngle]

variable {γ : ℝ → J × V} {P : ℝ × V} (p : V)

/-- **The first case**: the limit is the vertex of the cone. -/
theorem IsConeLimit.tendsto_atBot (h : IsConeLimit a t₀ γ P) (h0 : P = 0) : Tendsto (fun s ↦ flrwU a t₀ p (γ s)) (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun s ↦ Real.exp (flrwU a t₀ p (γ s))) (𝓝[>] 0) (𝓝 0) := by
    simp only [exp_flrwU]
    have h2 := ((boost (-p)).continuous.tendsto P).comp h.tendsto
    have h3 := ((continuous_fst.tendsto _).comp h2).add ((continuous_snd.tendsto _).comp h2).norm
    simpa [h0] using h3
  exact Real.tendsto_exp_comp_nhds_zero.1 h1

/-- **The second case**: the limit is a point `(e^{u₀}/2) (1, ω₀)` of the light cone, up to the boost of `p`. -/
theorem IsConeLimit.tendsto_of_ne (h : IsConeLimit a t₀ γ P) (hP : ‖P.2‖ = P.1) (h0 : P ≠ 0) : ∃ (u₀ : ℝ) (ω₀ : V), ‖ω₀‖ = 1 ∧ P = boost p (nullPoint u₀ ω₀) ∧
    Tendsto (fun s ↦ flrwU a t₀ p (γ s)) (𝓝[>] 0) (𝓝 u₀) ∧ Tendsto (fun s ↦ polarRadius p (γ s).2) (𝓝[>] 0) atTop ∧ Tendsto (fun s ↦ polarAngle p (γ s).2) (𝓝[>] 0) (𝓝 ω₀) := by
  set Q := boost (-p) P with hQ
  have hPQ : boost p Q = P := by have := boost_neg_boost (-p) P; rwa [neg_neg] at this
  have hQ0 : ‖Q.2‖ = Q.1 := norm_boost_eq (-p) hP
  have hpos : 0 < ‖Q.2‖ := (norm_nonneg _).lt_of_ne fun he ↦ h0 (by
    have h1 : Q = 0 := Prod.ext (by rw [← hQ0, ← he]; rfl) (norm_eq_zero.1 he.symm)
    rw [← hPQ, h1, map_zero])
  have h2 := ((boost (-p)).continuous.tendsto P).comp h.tendsto
  have hf := (continuous_fst.tendsto _).comp h2
  have hs := (continuous_snd.tendsto _).comp h2
  have hu : Tendsto (fun s ↦ flrwU a t₀ p (γ s)) (𝓝[>] 0) (𝓝 (Real.log (2 * ‖Q.2‖))) := by
    have h3 := (hf.add hs.norm).log (by change Q.1 + ‖Q.2‖ ≠ 0; rw [← hQ0]; positivity)
    have e : Q.1 + ‖Q.2‖ = 2 * ‖Q.2‖ := by rw [← hQ0]; ring
    refine (e ▸ h3 : Tendsto _ _ (𝓝 (Real.log (2 * ‖Q.2‖)))).congr fun s ↦ ?_
    change Real.log ((boost (-p) (coneMap a t₀ (γ s))).1 + ‖(boost (-p) (coneMap a t₀ (γ s))).2‖) = _
    rw [← exp_flrwU, Real.log_exp]
  refine ⟨Real.log (2 * ‖Q.2‖), ‖Q.2‖⁻¹ • Q.2, ?_, ?_, hu, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · rw [← hPQ]
    congr 1
    refine Prod.ext ?_ ?_
    · rw [nullPoint_fst, Real.exp_log (by positivity), ← hQ0]; ring
    · rw [nullPoint_snd, Real.exp_log (by positivity), mul_div_cancel_left₀ _ two_ne_zero, smul_inv_smul₀ hpos.ne']
  · -- `τ → -∞`, since `ρ → |P| = 0`
    have h3 : Tendsto (fun s ↦ flrwRadius a t₀ (γ s).1) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (coneNorm (V := V)) := by unfold coneNorm; fun_prop
      have h4 := (hc.tendsto P).comp h.tendsto
      have h5 : coneNorm P = 0 := by rw [coneNorm, hP, sub_self, Real.sqrt_zero]
      rw [h5] at h4
      exact h4.congr fun s ↦ coneNorm_coneMap _
    have h4 : Tendsto (fun s ↦ flrwConformalTime a t₀ (γ s).1) (𝓝[>] 0) atBot := Real.tendsto_exp_comp_nhds_zero.1 h3
    refine (hu.add_atTop (tendsto_neg_atBot_atTop.comp h4)).congr fun s ↦ ?_
    change flrwU a t₀ p (γ s) + -flrwConformalTime a t₀ (γ s).1 = _
    rw [flrwU]; ring
  · simp only [polarAngle_eq a t₀]
    exact (hs.norm.inv₀ hpos.ne').smul hs

/-- The limits of `u` and `ω` give the limit in Minkowski space. -/
theorem IsConeLimit.eq_nullPoint (h : IsConeLimit a t₀ γ P) (hP : ‖P.2‖ = P.1) {u₀ : ℝ} {ω₀ : V} (hu : Tendsto (fun s ↦ flrwU a t₀ p (γ s)) (𝓝[>] 0) (𝓝 u₀))
    (hω : Tendsto (fun s ↦ polarAngle p (γ s).2) (𝓝[>] 0) (𝓝 ω₀)) : ‖ω₀‖ = 1 ∧ P = boost p (nullPoint u₀ ω₀) := by
  have h0 : P ≠ 0 := fun h0 ↦ not_tendsto_nhds_of_tendsto_atBot (h.tendsto_atBot p h0) _ hu
  obtain ⟨u₁, ω₁, h1, h2, h3, -, h4⟩ := h.tendsto_of_ne p hP h0
  rw [tendsto_nhds_unique hu h3, tendsto_nhds_unique hω h4]
  exact ⟨h1, h2⟩

end Flrw

/-! ### The futures of two limits -/

section Unions

variable {J : Opens ℝ} {a : ℝ → ℝ} {t₀ : ℝ} (hJ : (J : Set ℝ).OrdConnected) {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t} (h₀ : t₀ ∈ J) {γ γ₁ γ₂ : ℝ → J × V} {P P₁ P₂ : ℝ × V}
include hJ h₀

theorem IsConeLimit.futureUnion_eq_univ (h : IsConeLimit a t₀ γ P) (h0 : P = 0) : futureUnion ha ha0 γ = univ := by
  refine eq_univ_of_forall fun y ↦ (h.mem_futureUnion_iff hJ h₀).2 ?_
  rw [h0]; simpa using coneMap_mem_cone (a := a) (t₀ := t₀) y

/-- **`⋃ I⁺(γ₁) ⊆ ⋃ I⁺(γ₂)` if and only if `P₂ ≤ P₁`**, for limits on the light cone, without particle horizons. -/
theorem IsConeLimit.futureUnion_subset_iff (hH : HasNoHorizon J a) (h₁ : IsConeLimit a t₀ γ₁ P₁) (h₂ : IsConeLimit a t₀ γ₂ P₂) (hP₁ : ‖P₁.2‖ = P₁.1) :
    futureUnion ha ha0 γ₁ ⊆ futureUnion ha ha0 γ₂ ↔ ‖P₁.2 - P₂.2‖ ≤ P₁.1 - P₂.1 := by
  constructor
  · intro h
    -- the points `P₁ + ε (1, 0)`, `ε > 0` small, are in the image
    have hK : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P₁ + (ε, 0) ∈ coneBand V (radiusInterval hJ ha ha0 h₀) := by
      have hc : Tendsto (fun ε : ℝ ↦ coneNorm (P₁ + (ε, (0 : V)))) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Continuous fun ε : ℝ ↦ coneNorm (P₁ + (ε, (0 : V))) := by unfold coneNorm; fun_prop
        have h2 : coneNorm (P₁ + ((0 : ℝ), (0 : V))) = 0 := by simp [coneNorm, hP₁]
        have h3 := h1.tendsto 0
        rw [h2] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      filter_upwards [hc.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin] with ε h1 h2
      have h2 : 0 < ε := h2
      have h3 : ‖(P₁ + (ε, (0 : V))).2‖ < (P₁ + (ε, (0 : V))).1 := by simp [hP₁, h2]
      exact ⟨h3, Ioc_subset_radiusInterval hH one_mem_radiusInterval ⟨coneNorm_pos h3, h1.le⟩⟩
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖P₁.2 - P₂.2‖ ≤ P₁.1 + ε - P₂.1 := by
      filter_upwards [hK, self_mem_nhdsWithin] with ε h1 h2
      have h2 : 0 < ε := h2
      have h1' : P₁ + (ε, 0) ∈ (coneBand V (radiusInterval hJ ha ha0 h₀) : Set (ℝ × V)) := h1
      rw [image_coneMap hJ h₀] at h1'
      obtain ⟨y, -, hy⟩ := h1'
      have h3 := (h₂.mem_futureUnion_iff hJ h₀).1 (h ((h₁.mem_futureUnion_iff hJ h₀ (ha := ha) (ha0 := ha0) (y := y)).2 (by rw [hy]; simpa using h2)))
      rw [hy] at h3
      simpa using h3.le
    have h2 : Continuous fun ε : ℝ ↦ P₁.1 + ε - P₂.1 := by fun_prop
    have h3 := h2.tendsto 0
    rw [add_zero] at h3
    exact ge_of_tendsto (h3.mono_left nhdsWithin_le_nhds) h1
  · intro h y hy
    rw [h₁.mem_futureUnion_iff hJ h₀] at hy
    rw [h₂.mem_futureUnion_iff hJ h₀]
    linarith [norm_sub_le_norm_sub_add_norm_sub (coneMap a t₀ y).2 P₁.2 P₂.2]

end Unions

theorem boost_le_iff (p : V) (X Y : ℝ × V) : ‖(boost p X).2 - (boost p Y).2‖ ≤ (boost p X).1 - (boost p Y).1 ↔ ‖X.2 - Y.2‖ ≤ X.1 - Y.1 := by
  have key : ∀ (q : V) (X Y : ℝ × V), ‖X.2 - Y.2‖ ≤ X.1 - Y.1 → ‖(boost q X).2 - (boost q Y).2‖ ≤ (boost q X).1 - (boost q Y).1 := fun q X Y h ↦ by
    have := norm_boost_le q (X := X - Y) h
    rwa [map_sub] at this
  refine ⟨fun h ↦ ?_, key p X Y⟩
  have := key (-p) _ _ h
  rwa [boost_neg_boost, boost_neg_boost] at this

/-! ### Proposition 3.8 -/

section Main

variable [FiniteDimensional ℝ V] {J : Opens ℝ} {a : ℝ → ℝ} {t₀ : ℝ} (hJ : (J : Set ℝ).OrdConnected) {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t} (h₀ : t₀ ∈ J) (hH : HasNoHorizon J a)
  {γ γ₁ γ₂ : ℝ → J × V} (p : V)
include hJ h₀ hH

/-- **Proposition 3.8, a) and b)**, for a chronal curve over `]0, 1]` without a past end point: either `u → -∞`, and the futures of its points cover the spacetime, or `u → u₀`, `r → ∞` and `ω → ω₀`. -/
theorem prop_3_8_ab (hc : IsChronalPast ha ha0 γ) (hend : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ x) :
    (Tendsto (fun s ↦ flrwU a t₀ p (γ s)) (𝓝[>] 0) atBot ∧ futureUnion ha ha0 γ = univ) ∨
    ∃ (u₀ : ℝ) (ω₀ : V), ‖ω₀‖ = 1 ∧ Tendsto (fun s ↦ flrwU a t₀ p (γ s)) (𝓝[>] 0) (𝓝 u₀) ∧ Tendsto (fun s ↦ polarRadius p (γ s).2) (𝓝[>] 0) atTop ∧
      Tendsto (fun s ↦ polarAngle p (γ s).2) (𝓝[>] 0) (𝓝 ω₀) := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨P, h⟩ := hc.exists_isConeLimit hJ h₀
  by_cases h0 : P = 0
  · exact .inl ⟨h.tendsto_atBot p h0, h.futureUnion_eq_univ hJ h₀ h0⟩
  · obtain ⟨u₀, ω₀, h1, -, h2⟩ := h.tendsto_of_ne p (h.norm_eq hJ (ha := ha) (ha0 := ha0) h₀ hH hend) h0
    exact .inr ⟨u₀, ω₀, h1, h2⟩

/-- **b)**: if `u → -∞`, the futures of the points of the curve cover the spacetime. -/
theorem prop_3_8_b (hc : IsChronalPast ha ha0 γ) (hend : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ x) (hu : Tendsto (fun s ↦ flrwU a t₀ p (γ s)) (𝓝[>] 0) atBot) : futureUnion ha ha0 γ = univ := by
  rcases prop_3_8_ab hJ h₀ hH p hc hend with h | ⟨u₀, -, -, h, -⟩
  · exact h.2
  · exact absurd h (not_tendsto_nhds_of_tendsto_atBot hu _)

/-- **c), with its converse**: for two curves of the second kind, `⋃ I⁺(γ₁) ⊆ ⋃ I⁺(γ₂)` if and only if `ω₁ = ω₂` and `u₂ ≤ u₁`. -/
theorem prop_3_8_c (hc₁ : IsChronalPast ha ha0 γ₁) (hend₁ : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ₁ x) (hc₂ : IsChronalPast ha ha0 γ₂) (hend₂ : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ₂ x)
    {u₁ u₂ : ℝ} {ω₁ ω₂ : V} (hu₁ : Tendsto (fun s ↦ flrwU a t₀ p (γ₁ s)) (𝓝[>] 0) (𝓝 u₁)) (hu₂ : Tendsto (fun s ↦ flrwU a t₀ p (γ₂ s)) (𝓝[>] 0) (𝓝 u₂))
    (hω₁ : Tendsto (fun s ↦ polarAngle p (γ₁ s).2) (𝓝[>] 0) (𝓝 ω₁)) (hω₂ : Tendsto (fun s ↦ polarAngle p (γ₂ s).2) (𝓝[>] 0) (𝓝 ω₂)) :
    futureUnion ha ha0 γ₁ ⊆ futureUnion ha ha0 γ₂ ↔ ω₁ = ω₂ ∧ u₂ ≤ u₁ := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨P₁, h₁⟩ := hc₁.exists_isConeLimit hJ h₀
  obtain ⟨P₂, h₂⟩ := hc₂.exists_isConeLimit hJ h₀
  have hP₁ := h₁.norm_eq hJ (ha := ha) (ha0 := ha0) h₀ hH hend₁
  obtain ⟨n₁, e₁⟩ := h₁.eq_nullPoint p hP₁ hu₁ hω₁
  obtain ⟨n₂, e₂⟩ := h₂.eq_nullPoint p (h₂.norm_eq hJ (ha := ha) (ha0 := ha0) h₀ hH hend₂) hu₂ hω₂
  rw [h₁.futureUnion_subset_iff hJ h₀ hH h₂ hP₁, e₁, e₂, boost_le_iff, nullPoint_le_iff n₁ n₂]

end Main

/-! ### The spacetimes of the paper -/

section Paper

variable [FiniteDimensional ℝ V] {a : ℝ → ℝ} {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t} {γ γ₁ γ₂ : ℝ → posLine × V} (hH : NoParticleHorizons a)
include hH

/-- **Along such a curve `t → 0`**. -/
theorem flrwHyp_tendsto_time (hc : (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ) (hend : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ x) : Tendsto (fun s ↦ ((γ s).1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hH' := (hasNoHorizon_iff ha ha0).2 hH
  obtain ⟨P, h⟩ := (isChronalPast_of_isPiecewiseTimelike (by simp) hc).exists_isConeLimit ordConnected_posLine one_mem_posLine
  have hP := h.norm_eq ordConnected_posLine (ha := ha) (ha0 := ha0) one_mem_posLine hH' hend
  have hcn : Continuous (coneNorm (V := V)) := by unfold coneNorm; fun_prop
  have h4 := (hcn.tendsto P).comp h.tendsto
  rw [show coneNorm P = 0 by rw [coneNorm, hP, sub_self, Real.sqrt_zero]] at h4
  refine tendsto_order.2 ⟨fun ε hε ↦ .of_forall fun s ↦ hε.trans (γ s).1.2, fun ε hε ↦ ?_⟩
  filter_upwards [h4.eventually (gt_mem_nhds (flrwRadius_pos (a := a) (t₀ := 1) ε))] with s hs
  change coneNorm (coneMap a 1 (γ s)) < _ at hs
  rw [coneNorm_coneMap] at hs
  exact ((flrwRadius_strictMonoOn ordConnected_posLine ha ha0 one_mem_posLine).lt_iff_lt (γ s).1.2 (show ε ∈ posLine from hε)).1 hs

/-- **Sbierski 2312.07443, Proposition 3.8**, around any point `p` of `ℍ`, for future directed timelike curves over `]0, 1]`, piecewise smooth, without a past end point. -/
theorem flrwHyp_prop_3_8 (p : V) :
    (∀ γ, (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ → (∀ x, ¬ IsPastEnd (Ioc 0 1) γ x) →
      -- a)
      (Tendsto (fun s ↦ flrwU a 1 p (γ s)) (𝓝[>] 0) atBot ∨ ∃ (u₀ : ℝ) (ω₀ : V), ‖ω₀‖ = 1 ∧ Tendsto (fun s ↦ flrwU a 1 p (γ s)) (𝓝[>] 0) (𝓝 u₀) ∧
        Tendsto (fun s ↦ polarRadius p (γ s).2) (𝓝[>] 0) atTop ∧ Tendsto (fun s ↦ polarAngle p (γ s).2) (𝓝[>] 0) (𝓝 ω₀)) ∧
      -- b)
      (Tendsto (fun s ↦ flrwU a 1 p (γ s)) (𝓝[>] 0) atBot → ⋃ s ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ s} = univ)) ∧
    -- c)
    ∀ γ₁ γ₂, (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ₁ → (∀ x, ¬ IsPastEnd (Ioc 0 1) γ₁ x) → (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ₂ → (∀ x, ¬ IsPastEnd (Ioc 0 1) γ₂ x) →
      ∀ (u₁ u₂ : ℝ) (ω₁ ω₂ : V), Tendsto (fun s ↦ flrwU a 1 p (γ₁ s)) (𝓝[>] 0) (𝓝 u₁) → Tendsto (fun s ↦ flrwU a 1 p (γ₂ s)) (𝓝[>] 0) (𝓝 u₂) →
        Tendsto (fun s ↦ polarAngle p (γ₁ s).2) (𝓝[>] 0) (𝓝 ω₁) → Tendsto (fun s ↦ polarAngle p (γ₂ s).2) (𝓝[>] 0) (𝓝 ω₂) →
        (ω₁ = ω₂ → u₁ = u₂ → ⋃ s ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₁ s} = ⋃ s ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₂ s}) ∧
        (ω₁ = ω₂ → u₁ < u₂ → ⋃ s ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₂ s} ⊆ ⋃ s ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₁ s}) ∧
        -- the remark after the statement
        (⋃ s ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₁ s} = ⋃ s ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₂ s} → ω₁ = ω₂ ∧ u₁ = u₂) := by
  have hH' := (hasNoHorizon_iff ha ha0).2 hH
  have hJ := ordConnected_posLine
  have h1 := one_mem_posLine
  refine ⟨fun γ hγ hend ↦ ?_, fun γ₁ γ₂ hγ₁ hend₁ hγ₂ hend₂ u₁ u₂ ω₁ ω₂ hu₁ hu₂ hω₁ hω₂ ↦ ?_⟩
  · have hc := isChronalPast_of_isPiecewiseTimelike (by simp) hγ
    exact ⟨(prop_3_8_ab hJ h1 hH' p hc hend).imp And.left id, prop_3_8_b hJ h1 hH' p hc hend⟩
  · have hc₁ := isChronalPast_of_isPiecewiseTimelike (by simp) hγ₁
    have hc₂ := isChronalPast_of_isPiecewiseTimelike (by simp) hγ₂
    have k1 := prop_3_8_c hJ h1 hH' p hc₁ hend₁ hc₂ hend₂ hu₁ hu₂ hω₁ hω₂
    have k2 := prop_3_8_c hJ h1 hH' p hc₂ hend₂ hc₁ hend₁ hu₂ hu₁ hω₂ hω₁
    refine ⟨fun e e' ↦ Subset.antisymm (k1.2 ⟨e, e'.ge⟩) (k2.2 ⟨e.symm, e'.le⟩), fun e e' ↦ k2.2 ⟨e.symm, e'.le⟩, fun e ↦ ?_⟩
    have k3 := k1.1 (show futureUnion ha ha0 γ₁ ⊆ futureUnion ha ha0 γ₂ from e.subset)
    exact ⟨k3.1, le_antisymm (k2.1 (show futureUnion ha ha0 γ₂ ⊆ futureUnion ha ha0 γ₁ from e.superset)).2 k3.2⟩

/-- **The form that the proof of Theorem 1.6 uses, one curve**: the futures of its points cover the spacetime, or the direction of its space part has a limit `ω`. -/
theorem flrwHyp_tif_dichotomy (hγ : (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ) (hend : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ x) :
    ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ t} = univ ∨ ∃ ω₀ : V, ‖ω₀‖ = 1 ∧ Tendsto (fun s ↦ ‖(γ s).2‖⁻¹ • (γ s).2) (𝓝[>] 0) (𝓝 ω₀) := by
  simp only [← polarAngle_zero]
  exact (prop_3_8_ab ordConnected_posLine one_mem_posLine ((hasNoHorizon_iff ha ha0).2 hH) 0 (isChronalPast_of_isPiecewiseTimelike (by simp) hγ) hend).imp And.right
    fun ⟨_, ω₀, h1, _, _, h2⟩ ↦ ⟨ω₀, h1, h2⟩

/-- **Two curves with the same limit direction**: one of the two unions is in the other. -/
theorem flrwHyp_tif_comparable (hγ₁ : (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ₁) (hend₁ : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ₁ x)
    (hγ₂ : (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ₂) (hend₂ : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ₂ x) {ω₀ : V}
    (h₁ : Tendsto (fun s ↦ ‖(γ₁ s).2‖⁻¹ • (γ₁ s).2) (𝓝[>] 0) (𝓝 ω₀)) (h₂ : Tendsto (fun s ↦ ‖(γ₂ s).2‖⁻¹ • (γ₂ s).2) (𝓝[>] 0) (𝓝 ω₀)) :
    ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₁ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₂ t} ∨
      ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₂ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₁ t} := by
  simp only [← polarAngle_zero] at h₁ h₂
  have hH' := (hasNoHorizon_iff ha ha0).2 hH
  have hJ := ordConnected_posLine
  have h1 := one_mem_posLine
  have hc₁ := isChronalPast_of_isPiecewiseTimelike (by simp) hγ₁
  have hc₂ := isChronalPast_of_isPiecewiseTimelike (by simp) hγ₂
  rcases prop_3_8_ab hJ h1 hH' 0 hc₁ hend₁ with h | ⟨u₁, -, -, hu₁, -⟩
  · exact .inr ((subset_univ _).trans h.2.superset)
  rcases prop_3_8_ab hJ h1 hH' 0 hc₂ hend₂ with h | ⟨u₂, -, -, hu₂, -⟩
  · exact .inl ((subset_univ _).trans h.2.superset)
  rcases le_total u₂ u₁ with h | h
  · exact .inl ((prop_3_8_c hJ h1 hH' 0 hc₁ hend₁ hc₂ hend₂ hu₁ hu₂ h₁ h₂).2 ⟨rfl, h⟩)
  · exact .inr ((prop_3_8_c hJ h1 hH' 0 hc₂ hend₂ hc₁ hend₁ hu₂ hu₁ h₂ h₁).2 ⟨rfl, h⟩)

/-- **The two together**: two curves whose unions are not one in the other have limit directions `ω₁ ≠ ω₂`. -/
theorem flrwHyp_tif_exists_ne (hγ₁ : (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ₁) (hend₁ : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ₁ x)
    (hγ₂ : (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ₂) (hend₂ : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ₂ x)
    (h₁₂ : ¬ ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₁ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₂ t})
    (h₂₁ : ¬ ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₂ t} ⊆ ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {γ₁ t}) :
    ∃ ω₁ ω₂ : V, ‖ω₁‖ = 1 ∧ ‖ω₂‖ = 1 ∧ ω₁ ≠ ω₂ ∧ Tendsto (fun s ↦ ‖(γ₁ s).2‖⁻¹ • (γ₁ s).2) (𝓝[>] 0) (𝓝 ω₁) ∧ Tendsto (fun s ↦ ‖(γ₂ s).2‖⁻¹ • (γ₂ s).2) (𝓝[>] 0) (𝓝 ω₂) := by
  rcases flrwHyp_tif_dichotomy hH hγ₁ hend₁ with h | ⟨ω₁, n₁, h₁⟩
  · exact absurd ((subset_univ _).trans h.superset) h₂₁
  rcases flrwHyp_tif_dichotomy hH hγ₂ hend₂ with h | ⟨ω₂, n₂, h₂⟩
  · exact absurd ((subset_univ _).trans h.superset) h₁₂
  refine ⟨ω₁, ω₂, n₁, n₂, ?_, h₁, h₂⟩
  rintro rfl
  exact (flrwHyp_tif_comparable hH hγ₁ hend₁ hγ₂ hend₂ h₁ h₂).elim h₁₂ h₂₁

end Paper

end WarpedProduct

end Lorentz
