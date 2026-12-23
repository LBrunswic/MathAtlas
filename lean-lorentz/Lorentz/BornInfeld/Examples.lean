import Lorentz.BornInfeld.Solution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Born–Infeld solutions: instances for `c = 1` and `c = -1`

Programme target T-loc-born-infeld-solution (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/labeled/ghd_02_19.tex` (same line numbers as `legacy/orig`).

With `Φ₁ = Φ₂ = k arctan (sinh x)`, of derivative `k / cosh x`:

1. `k = 1/2`: `instance_ers_theorem_3_35`, a solution on the whole plane, not constant, for `c = 1` and for `c = -1`; `instance_ers_lemma_3_27`, its metric at
   `Ψ(0, 0)` is `(25/16) m̂`.
2. `k² = 1 / tanh 1`: `Ψ(-1, -1) = Ψ(1, 1)` (`hodograph_fold`), so `instance_ers_lemma_3_32`; and `ers_lemma_3_23_not_sufficient`, the words « although not
   sufficient » of Lemma 3.23 (`erslem:nec_cond`, `:305`). The paper shows it later on the profiles (3.41), numerically (`:458–466`).
3. `k = 1`, `V = {ρ > 0, σ > 0}`: `instance_ers_lemma_3_25`, the gradient diverges at the image of `(0, 0) ∈ ∂V`.
4. `k = 2`: `instance_ers_lemma_3_23_gt`, the second alternative of Lemma 3.23, `Φ₁'² Φ₂'² > 1` on `V`, occurs.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| all the hypotheses of the theorems applied | ✓ proved |

## SCOPE (disclosed)

* The profiles are not those of (3.41), `a e^{-t²}`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace BornInfeld

/-! ### The profiles `k arctan (sinh x)` -/

/-- `k arctan (sinh x)`, of derivative `k / cosh x`. -/
def gdProfile (k x : ℝ) : ℝ := k * Real.arctan (Real.sinh x)

theorem deriv_gdProfile (k : ℝ) : deriv (gdProfile k) = fun x ↦ k / Real.cosh x := by
  funext x
  refine (((Real.hasDerivAt_sinh x).arctan.const_mul k).deriv).trans ?_
  have := Real.cosh_pos x
  rw [← Real.cosh_sq']
  field_simp

theorem contDiff_gdProfile (k : ℝ) : ContDiff ℝ ∞ (gdProfile k) :=
  contDiff_const.mul (Real.contDiff_arctan.comp Real.contDiff_sinh)

theorem hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ Real.tanh_eq_sinh_div_cosh y)).congr_deriv ?_
  congr 1
  linear_combination Real.cosh_sq x

theorem integrable_gdProfile (k : ℝ) : Integrable fun x ↦ deriv (gdProfile k) x ^ 2 := by
  rw [deriv_gdProfile]
  have hc : Continuous fun x : ℝ ↦ (k / Real.cosh x) ^ 2 :=
    (continuous_const.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne').pow 2
  refine (integrable_inv_one_add_sq.const_mul (k ^ 2)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (sq_nonneg k)
  rw [Real.cosh_sq']
  have : x ^ 2 ≤ Real.sinh x ^ 2 := sq_le_sq.2 (by rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg x))
  linarith

theorem isProfile_gdProfile (k l : ℝ) : IsProfile (gdProfile k) (gdProfile l) :=
  .of_integrable (contDiff_gdProfile k) (contDiff_gdProfile l) (integrable_gdProfile k) (integrable_gdProfile l)

theorem integral_gdProfile (k a b : ℝ) : ∫ x in a..b, deriv (gdProfile k) x ^ 2 = k ^ 2 * (Real.tanh b - Real.tanh a) := by
  have hc : Continuous fun x : ℝ ↦ deriv (gdProfile k) x ^ 2 :=
    ((isProfile_gdProfile k k).contDiff_deriv₁.continuous).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ k ^ 2 * Real.tanh x) (fun x _ ↦ ?_)
    (hc.intervalIntegrable _ _)]
  · ring
  · refine ((hasDerivAt_tanh' x).const_mul (k ^ 2)).congr_deriv ?_
    rw [deriv_gdProfile]; ring

theorem hodograph_gdProfile_eq_iff (k : ℝ) (p q : ℝ × ℝ) :
    hodograph (gdProfile k) (gdProfile k) p = hodograph (gdProfile k) (gdProfile k) q ↔
      q.1 - p.1 = k ^ 2 * (Real.tanh q.2 - Real.tanh p.2) ∧ q.2 - p.2 = k ^ 2 * (Real.tanh q.1 - Real.tanh p.1) := by
  rw [(isProfile_gdProfile k k).hodograph_eq_iff, integral_gdProfile, integral_gdProfile]

/-! ### A global solution, `c = 1` and `c = -1` -/

/-- `Φ₁'² Φ₂'² < 1` for `k = 1/2`. -/
theorem gdProfile_half_lt (ρ σ : ℝ) : deriv (gdProfile (1 / 2)) ρ ^ 2 * deriv (gdProfile (1 / 2)) σ ^ 2 < 1 := by
  have key : ∀ x, deriv (gdProfile (1 / 2)) x ^ 2 ≤ 1 / 4 := fun x ↦ by
    rw [deriv_gdProfile]
    have h1 : 1 / 2 / Real.cosh x ≤ 1 / 2 := div_le_self (by norm_num) (Real.one_le_cosh x)
    have h2 : 0 ≤ 1 / 2 / Real.cosh x := by positivity
    simp only
    nlinarith
  nlinarith [key ρ, key σ, sq_nonneg (deriv (gdProfile (1 / 2)) ρ), sq_nonneg (deriv (gdProfile (1 / 2)) σ)]

/-- The solution of Theorem 3.22 for `Φ₁ = Φ₂ = (1/2) arctan (sinh x)`, on the whole plane. -/
def globalSolution : ℝ × ℝ → ℝ := hodographSolution (gdProfile (1 / 2)) (gdProfile (1 / 2)) ⊤

/-- **Theorem 3.35 applied, one solution for each `c`**: the subluminal equation `c = 1` and the superluminal equation
`c = -1`. The solution is not constant: `∂₁Φ = 4/3` at `Ψ(0, 0)`. -/
theorem instance_ers_theorem_3_35 :
    IsSolution (biForm 1) (fun _ _ ↦ 0) ⊤ globalSolution ∧ IsSolution (biForm (-1)) (fun _ _ ↦ 0) ⊤ globalSolution ∧
      fderiv ℝ globalSolution (hodographPt (gdProfile (1 / 2)) (gdProfile (1 / 2)) (0, 0)) (0, 1) = 4 / 3 := by
  have h := isProfile_gdProfile (1 / 2) (1 / 2)
  obtain ⟨hd, hs⟩ := h.ers_theorem_3_35 gdProfile_half_lt
  refine ⟨hs 1 one_ne_zero, hs (-1) (by norm_num), ?_⟩
  rw [globalSolution, h.fderiv_solution hd hd.isHodographSolution (p := (0, 0)) trivial, nullCovec_apply, deriv_gdProfile]
  norm_num

/-- **Lemma 3.27 applied**, at `(ρ, σ) = (0, 0)`, every `c`: the metric is `(1 + 1/4)² m̂`. -/
theorem instance_ers_lemma_3_27 (c : ℝ) :
    (field (biForm c) globalSolution (hodographPt (gdProfile (1 / 2)) (gdProfile (1 / 2)) (0, 0))).bilinearComp
      (fderiv ℝ (hodographPt (gdProfile (1 / 2)) (gdProfile (1 / 2))) (0, 0))
      (fderiv ℝ (hodographPt (gdProfile (1 / 2)) (gdProfile (1 / 2))) (0, 0)) = (25 / 16 : ℝ) • mhat c := by
  have h := isProfile_gdProfile (1 / 2) (1 / 2)
  have hd := (h.ers_theorem_3_35 gdProfile_half_lt).1
  refine (h.ers_lemma_3_27 hd hd.isHodographSolution c (p := (0, 0)) trivial).trans ?_
  rw [deriv_gdProfile]
  norm_num

/-- **Lemma 3.23, the second alternative**: near `(0, 0)`, for `k = 2`, `Ψ` is a diffeomorphism and `Φ₁'² Φ₂'² > 1`. -/
theorem instance_ers_lemma_3_23_gt : ∃ V U : Opens (ℝ × ℝ), IsConnected (V : Set (ℝ × ℝ)) ∧
    IsDiffeoOn (hodograph (gdProfile 2) (gdProfile 2)) V U ∧
      ∀ p ∈ V, 1 < deriv (gdProfile 2) p.1 ^ 2 * deriv (gdProfile 2) p.2 ^ 2 := by
  have h := isProfile_gdProfile 2 2
  have h0 : deriv (gdProfile 2) 0 = 2 := by rw [deriv_gdProfile]; simp
  have hj : 1 - deriv (gdProfile 2) 0 ^ 2 * deriv (gdProfile 2) 0 ^ 2 ≠ 0 := by rw [h0]; norm_num
  have hs : HasStrictFDerivAt (hodograph (gdProfile 2) (gdProfile 2)) (jacEquiv hj : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (0, 0) :=
    h.contDiff_hodograph.contDiffAt.hasStrictFDerivAt' (h.hasFDerivAt_hodograph (0, 0)) (by simp)
  have h1 : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), 1 < deriv (gdProfile 2) p.1 ^ 2 * deriv (gdProfile 2) p.2 ^ 2 :=
    h.continuous_prod_sq.continuousAt.eventually_const_lt (by simp only [h0]; norm_num)
  let e := hs.toOpenPartialHomeomorph _
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source) h1)
  let V : Opens (ℝ × ℝ) := ⟨Metric.ball (0, 0) ε, Metric.isOpen_ball⟩
  have hgt : ∀ p ∈ V, 1 < deriv (gdProfile 2) p.1 ^ 2 * deriv (gdProfile 2) p.2 ^ 2 := fun p hp ↦ (hb hp).2
  obtain ⟨U, hU⟩ := h.isDiffeoOn_of_injOn (V := V) (e.injOn.mono fun p hp ↦ (hb hp).1) fun p hp ↦ (hgt p hp).ne'
  exact ⟨V, U, (convex_ball _ _).isConnected ⟨_, Metric.mem_ball_self hε⟩, hU, hgt⟩

/-! ### Two preimages of one point -/

/-- `k` with `k² = 1 / tanh 1`. -/
def foldK : ℝ := √(1 / Real.tanh 1)

theorem tanh_one_pos : 0 < Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 one_pos) (Real.cosh_pos 1)

theorem foldK_sq : foldK ^ 2 = 1 / Real.tanh 1 := Real.sq_sqrt (one_div_nonneg.2 tanh_one_pos.le)

/-- **`Ψ(-1, -1) = Ψ(1, 1)`** for `Φ₁ = Φ₂ = k arctan (sinh x)`, `k² = 1 / tanh 1`. -/
theorem hodograph_fold : hodograph (gdProfile foldK) (gdProfile foldK) (-1, -1) = hodograph (gdProfile foldK) (gdProfile foldK) (1, 1) := by
  rw [hodograph_gdProfile_eq_iff, foldK_sq, Real.tanh_neg]
  have := tanh_one_pos.ne'
  constructor <;> field_simp

/-- **Lemma 3.32 applied, `c = 1` and `c = -1`**: the segment from `(-1, -1)` to `(1, 1)` is spacelike for `dρ dσ`, timelike for
`-dρ dσ`. -/
theorem instance_ers_lemma_3_32 :
    0 < mhat 1 ((1, 1) - (-1, -1)) ((1, 1) - (-1, -1)) ∧ mhat (-1) ((1, 1) - (-1, -1)) ((1, 1) - (-1, -1)) < 0 := by
  have hne : ((-1, -1) : ℝ × ℝ) ≠ (1, 1) := fun h ↦ by
    have := congrArg Prod.fst h; norm_num at this
  exact ⟨((isProfile_gdProfile foldK foldK).ers_lemma_3_32 hne hodograph_fold).1 one_pos,
    ((isProfile_gdProfile foldK foldK).ers_lemma_3_32 hne hodograph_fold).2 (by norm_num)⟩

theorem foldK_sq_lt : foldK ^ 2 < Real.cosh 1 := by
  have h1 : (1 : ℝ) < Real.sinh 1 := Real.self_lt_sinh_iff.2 one_pos
  rw [foldK_sq, Real.tanh_eq_sinh_div_cosh, one_div_div]
  exact div_lt_self (Real.cosh_pos 1) h1

/-- **ERS Lemma 3.23, "although not sufficient"** (`ghd_02_19.tex:305`): there are `Φ₁`, `Φ₂` and a connected open `V` with
`Φ₁'(ρ)² Φ₂'(σ)² < 1` on the whole of `V`, on which `Ψ` is not injective, so it is a diffeomorphism of `V` onto no `U`. -/
theorem ers_lemma_3_23_not_sufficient : ∃ (Φ₁ Φ₂ : ℝ → ℝ) (V : Opens (ℝ × ℝ)), IsProfile Φ₁ Φ₂ ∧ IsConnected (V : Set (ℝ × ℝ)) ∧
    (∀ p ∈ V, deriv Φ₁ p.1 ^ 2 * deriv Φ₂ p.2 ^ 2 < 1) ∧ ¬ InjOn (hodograph Φ₁ Φ₂) V ∧
      ∀ U, ¬ IsDiffeoOn (hodograph Φ₁ Φ₂) V U := by
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ foldK ^ 2 < Real.cosh s := by
    have h1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), foldK ^ 2 < Real.cosh s :=
      (Real.continuous_cosh.continuousAt.eventually_const_lt foldK_sq_lt).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    exact ⟨s, h3.1, h3.2, h2⟩
  let V : Opens (ℝ × ℝ) := ⟨{p | p.1 < -s} ∪ {p | s < p.2},
    (isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_const continuous_snd)⟩
  have hi : ¬ InjOn (hodograph (gdProfile foldK) (gdProfile foldK)) V := fun h ↦ by
    have h1 := h (show ((-1, -1) : ℝ × ℝ) ∈ V from Or.inl (by simpa using hs1)) (show ((1, 1) : ℝ × ℝ) ∈ V from Or.inr hs1)
      hodograph_fold
    have := congrArg Prod.fst h1; norm_num at this
  refine ⟨gdProfile foldK, gdProfile foldK, V, isProfile_gdProfile _ _, ?_, ?_, hi, fun U h ↦ hi h.injOn⟩
  · refine IsConnected.union ⟨(-(s + 1), s + 1), ?_, ?_⟩ ?_ ?_
    · change -(s + 1) < -s; linarith
    · change s < s + 1; linarith
    · exact (convex_halfSpace_lt (f := Prod.fst) ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ (-s)).isConnected
        ⟨(-(s + 1), 0), by change -(s + 1) < -s; linarith⟩
    · exact (convex_halfSpace_gt (f := Prod.snd) ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ s).isConnected
        ⟨(0, s + 1), by change s < s + 1; linarith⟩
  · intro p hp
    rw [deriv_gdProfile]
    have key : ∀ x y : ℝ, foldK ^ 2 < Real.cosh x → (foldK / Real.cosh x) ^ 2 * (foldK / Real.cosh y) ^ 2 < 1 := fun x y hx ↦ by
      have h1 := Real.one_le_cosh y
      have h2 := Real.cosh_pos x
      have h3 : foldK ^ 2 < Real.cosh x * Real.cosh y := hx.trans_le (le_mul_of_one_le_right h2.le h1)
      have h4 : foldK ^ 2 / (Real.cosh x * Real.cosh y) < 1 := (div_lt_one (by positivity)).2 h3
      calc _ = (foldK ^ 2 / (Real.cosh x * Real.cosh y)) ^ 2 := by field_simp
        _ < 1 := pow_lt_one₀ (by positivity) h4 two_ne_zero
    rcases hp with hp | hp
    · refine key p.1 p.2 (hs.trans_le (Real.cosh_le_cosh.2 ?_))
      have h1 : p.1 < -s := hp
      rw [abs_of_pos hs0, abs_of_neg (by linarith)]; linarith
    · rw [mul_comm]
      refine key p.2 p.1 (hs.trans_le (Real.cosh_le_cosh.2 ?_))
      have h1 : s < p.2 := hp
      rw [abs_of_pos hs0, abs_of_pos (by linarith)]; exact h1.le

/-! ### A singular point of the boundary -/

/-- The quadrant `ρ > 0`, `σ > 0`. -/
def quadrant : Opens (ℝ × ℝ) :=
  ⟨{p | 0 < p.1 ∧ 0 < p.2}, (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)⟩

theorem strictMonoOn_sub_tanh : StrictMonoOn (fun x ↦ x - Real.tanh x) (Ici 0) := by
  have hd : ∀ x, HasDerivAt (fun x ↦ x - Real.tanh x) (1 - 1 / Real.cosh x ^ 2) x := fun x ↦
    (hasDerivAt_id x).sub (hasDerivAt_tanh' x)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hd x).deriv, sub_pos, div_lt_one (by have := Real.cosh_pos x; positivity)]
  exact one_lt_pow₀ (Real.one_lt_cosh.2 (ne_of_gt hx)) two_ne_zero

/-- `Ψ` is injective on the quadrant for `Φ₁ = Φ₂ = arctan (sinh x)`. -/
theorem injOn_quadrant : InjOn (hodograph (gdProfile 1) (gdProfile 1)) quadrant := by
  intro p hp q hq he
  by_contra hne
  have h1 := (isProfile_gdProfile 1 1).delta_mul_pos hne he
  obtain ⟨e1, e2⟩ := (hodograph_gdProfile_eq_iff 1 p q).1 he
  rw [one_pow, one_mul] at e1 e2
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → x < y → Real.tanh y - Real.tanh x < y - x := fun {x y} hx hy hxy ↦ by
    have := strictMonoOn_sub_tanh hx.le hy.le hxy
    simp only at this
    linarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨a, b⟩ | ⟨a, b⟩
  · have k1 := key hp.1 hq.1 (sub_pos.1 a)
    have k2 := key hp.2 hq.2 (sub_pos.1 b)
    linarith
  · have k1 := key hq.1 hp.1 (sub_neg.1 a)
    have k2 := key hq.2 hp.2 (sub_neg.1 b)
    linarith

/-- **Theorem 3.22 and Lemma 3.25 applied, `c = 1` and `c = -1`**: on the quadrant `V`, with `Φ₁ = Φ₂ = arctan (sinh x)`, `Ψ` is a
diffeomorphism onto an open `U`; `Φ₁' Φ₂' → 1` at the boundary point `(0, 0)`, and the gradient of the solution diverges
along `t ↦ Ψ(1 - t, 1 - t)`. -/
theorem instance_ers_lemma_3_25 : ∃ U, IsDiffeoOn (hodograph (gdProfile 1) (gdProfile 1)) quadrant U ∧
    IsSolution (biForm 1) (fun _ _ ↦ 0) (inMink U) (hodographSolution (gdProfile 1) (gdProfile 1) quadrant) ∧
    IsSolution (biForm (-1)) (fun _ _ ↦ 0) (inMink U) (hodographSolution (gdProfile 1) (gdProfile 1) quadrant) ∧
    Tendsto (fun t : ℝ ↦ ‖fderiv ℝ (hodographSolution (gdProfile 1) (gdProfile 1) quadrant)
      (hodographPt (gdProfile 1) (gdProfile 1) (1 - t, 1 - t))‖) (𝓝[<] 1) atTop := by
  have h := isProfile_gdProfile 1 1
  obtain ⟨U, hd⟩ := h.isDiffeoOn_of_injOn injOn_quadrant fun p hp ↦ by
    rw [deriv_gdProfile]
    have h1 := Real.one_lt_cosh.2 (ne_of_gt hp.1)
    have h2 := Real.one_lt_cosh.2 (ne_of_gt hp.2)
    have h3 : ∀ x : ℝ, 1 < Real.cosh x → (1 / Real.cosh x) ^ 2 < 1 := fun x hx ↦
      pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).2 hx) two_ne_zero
    exact (mul_lt_one_of_nonneg_of_lt_one_left (sq_nonneg _) (h3 _ h1) (h3 _ h2).le).ne
  have hcurve : Tendsto (fun t : ℝ ↦ ((1 - t, 1 - t) : ℝ × ℝ)) (𝓝[<] 1) (𝓝 (0, 0)) := by
    have hc : Continuous fun t : ℝ ↦ ((1 - t, 1 - t) : ℝ × ℝ) := by fun_prop
    have := hc.tendsto 1
    simp only [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, ((1 - t, 1 - t) : ℝ × ℝ) ∈ quadrant := fun t ht ↦ ⟨sub_pos.2 ht.2, sub_pos.2 ht.2⟩
  have hfr : ((0, 0) : ℝ × ℝ) ∈ frontier (quadrant : Set (ℝ × ℝ)) := by
    rw [quadrant.isOpen.frontier_eq]
    refine ⟨mem_closure_of_tendsto hcurve ?_, fun h0 ↦ lt_irrefl _ h0.1⟩
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using hmem t ht
  refine ⟨U, hd, h.ers_theorem_3_22 hd one_ne_zero, h.ers_theorem_3_22 hd (by norm_num),
    (h.ers_lemma_3_25 hd hd.isHodographSolution hfr ?_ hmem hcurve).2.2⟩
  have hc : Continuous fun p : ℝ × ℝ ↦ deriv (gdProfile 1) p.1 * deriv (gdProfile 1) p.2 :=
    (h.contDiff_deriv₁.continuous.comp continuous_fst).mul (h.contDiff_deriv₂.continuous.comp continuous_snd)
  have := hc.tendsto (0, 0)
  simp only [deriv_gdProfile, Real.cosh_zero, div_one, mul_one] at this
  simp only [deriv_gdProfile]
  exact this.mono_left nhdsWithin_le_nhds

end BornInfeld

end Quasilinear

end Lorentz
