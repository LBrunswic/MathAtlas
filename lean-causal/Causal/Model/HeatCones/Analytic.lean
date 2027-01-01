import Causal.Model.HeatCones.Equation

/-!
# The solutions of the equation of heat on `ℝ × F` are analytic along the lines of `F`

Target `T-loc-heat-cones` (`programme/roadmap.toml`); layer 3: a model. **No label is marked**: there is no label. With one variable of space,
this is `Causal.Model.HeatHorizontal.Analytic`.

* **`max_principle`**: the weak maximum principle for `∂ₜ - ∑ᵢ ∂ᵢ²` on a cylinder `[a, c] × K`, `K ⊆ F` compact.
* **`abs_dir_le`**: Bernstein's estimate, `|∂ₑf(p)| ≤ √(13 + 2n) M / s` for `|e| ≤ 1`, if `f` is a solution near the product of the closed
  interval and of the closed ball of radius `s ≤ 1` around `p`, with `|f| ≤ M` there; `n = dim F`.
* `abs_iterate_dir_le_pow`: `|∂ₑᵏf| ≤ (√(13 + 2n) k/δ)ᵏ M` on the radius `δ ≤ 1`, if `|f| ≤ M` on the radius `2δ`.
* **`analyticAt_line`**: if `f` is a solution near `(t, x)`, then `z ↦ f(t, x + z e)` is analytic at `0`, for each `e ∈ F`.
* **`eqOn_line`**: two solutions near a horizontal segment, equal on it near one of its points, are equal on it.

## The proof

Let `p = (t₀, x₀)`, `r = s² - |x - x₀|²`, `τ = t - t₀ + s²`, `χ = r τ`, `g = ∂ₑf`. On `[t₀ - s², t₀] × {|x - x₀| ≤ s}`, let
`P = χ² g² + (13 + 2n) s⁶ f²`. In an orthonormal basis, with `aᵢ = ∂ᵢχ = -2 (x - x₀)ᵢ τ`, `∂ᵢ²χ = -2τ`:
`∑ᵢ ∂ᵢ²P - ∂ₜP = ∑ᵢ 2 (χ ∂ᵢg + 2 g aᵢ)² - 6 g² ∑ᵢ aᵢ² - 4n χ τ g² - 2 χ r g² + 2 (13 + 2n) s⁶ |∇f|²`. Here `|∇f|² ≥ g²`, `∑ᵢ aᵢ² ≤ 4 s⁶`,
`χ τ ≤ s⁶` and `χ r ≤ s⁶`, and `24 + 4n + 2 = 2 (13 + 2n)`, so this is `≥ 0`. As `χ = 0` on the parabolic boundary,
`s⁸ g(p)² ≤ P(p) ≤ (13 + 2n) s⁶ M²`. For `n = 1` this is the function with the constant `15`.

## Hypothesis checklist

| the claim | here |
|---|---|
| a solution of class `C^∞` | ✓ `HeatSolAt f`, at the points near `(t, x)` |
| along each line of `F` | ✓ every direction `e`, and `e = 0` |

## SCOPE (disclosed)

* The joint analyticity in `x ∈ F` is not stated. Nothing is said in `t`, where the solutions are not analytic in general
  (`exists_planeTychonoff`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.HeatCones

open Set Topology Filter Metric
open scoped ContDiff Nat

universe u

/-! ### The maximum principle -/

section Max

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The weak maximum principle** for `∂ₜ - ∑ᵢ ∂ᵢ²` on `[a, c] × K`, `K` compact, where `∂ᵢ` is the derivative along the vector `b i`: a
subsolution over the open set `W ⊆ K` is at most its bound `m` on `{a} × K` and on `[a, c] × (K \ W)`. -/
theorem max_principle {ι : Type*} [Fintype ι] (b : ι → F) {P : ℝ × F → ℝ} {a c m : ℝ} {K W : Set F} (hK : IsCompact K) (hW : IsOpen W)
    (hWK : W ⊆ K) (hP : ContinuousOn P (Icc a c ×ˢ K))
    (hsub : ∀ t ∈ Ioc a c, ∀ x ∈ W, ∃ (P₀ : ℝ) (P₁ : ι → ℝ → ℝ) (P₂ : ι → ℝ), HasDerivAt (fun τ => P (τ, x)) P₀ t ∧
      (∀ i, (∀ᶠ z in 𝓝 0, HasDerivAt (fun z : ℝ => P (t, x + z • b i)) (P₁ i z) z) ∧ HasDerivAt (P₁ i) (P₂ i) 0) ∧ P₀ ≤ ∑ i, P₂ i)
    (hbot : ∀ x ∈ K, P (a, x) ≤ m) (hside : ∀ t ∈ Icc a c, ∀ x ∈ K \ W, P (t, x) ≤ m) : ∀ q ∈ Icc a c ×ˢ K, P q ≤ m := by
  intro q hq
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hca : 0 ≤ c - a := by linarith [hq.1.1, hq.1.2]
  set η := ε / (c - a + 1) with hη
  have hη0 : 0 < η := by positivity
  have hηε : η * (c - a) ≤ ε := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set Q : ℝ × F → ℝ := fun z => P z - η * (z.1 - a) with hQ
  have hQc : ContinuousOn Q (Icc a c ×ˢ K) := hP.sub (by fun_prop)
  obtain ⟨z, hz, hzmax⟩ := (isCompact_Icc.prod hK).exists_isMaxOn ⟨q, hq⟩ hQc
  have hzm : Q z ≤ m := by
    obtain ⟨t, x⟩ := z
    obtain ⟨ht, hx⟩ := hz
    simp only at ht hx
    have h0 : 0 ≤ η * (t - a) := mul_nonneg hη0.le (by linarith [ht.1])
    rcases ht.1.eq_or_lt with h1 | h1
    · have := hbot x hx; subst h1; simp only [hQ]; linarith
    by_cases hxW : x ∈ W
    swap
    · have := hside t ht x ⟨hx, hxW⟩; simp only [hQ]; linarith
    exfalso
    obtain ⟨P₀, P₁, P₂, d0, d1, hle⟩ := hsub t ⟨h1, ht.2⟩ x hxW
    have hd0 : HasDerivAt (fun τ => Q (τ, x)) (P₀ - η) t :=
      (d0.sub (((hasDerivAt_id t).sub_const a).const_mul η)).congr_deriv (by simp)
    have k1 := HeatHorizontal.deriv_nonneg_of_max_left h1 hd0 fun s hs => hzmax (show (s, x) ∈ _ from ⟨⟨hs.1, hs.2.trans ht.2⟩, hx⟩)
    have k2 : ∀ i, P₂ i ≤ 0 := fun i => by
      have hd1 : ∀ᶠ y in 𝓝 0, HasDerivAt (fun z : ℝ => Q (t, x + z • b i)) (P₁ i y) y := (d1 i).1.mono fun y hy => by
        simpa [hQ] using hy.sub_const (η * (t - a))
      refine HeatHorizontal.deriv2_nonpos_of_max hd1 (d1 i).2 ?_
      have hc : Tendsto (fun z : ℝ => x + z • b i) (𝓝 0) (𝓝 x) := by
        simpa using (by fun_prop : Continuous fun z : ℝ => x + z • b i).tendsto 0
      filter_upwards [hc.eventually (hW.mem_nhds hxW)] with y hy
      have := hzmax (show (t, x + y • b i) ∈ _ from ⟨ht, hWK hy⟩)
      simpa using this
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => k2 i]
  have h1 : Q q ≤ Q z := hzmax hq
  have h2 : η * (q.1 - a) ≤ η * (c - a) := mul_le_mul_of_nonneg_left (by linarith [hq.1.2]) hη0.le
  simp only [hQ] at h1 hzm
  linarith

end Max

/-! ### The gradient estimate -/

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : ℝ × F → ℝ} {p : ℝ × F} {s M : ℝ} {e : F}

variable (F) in
/-- The constant of Bernstein's estimate, `√(13 + 2n)`, `n = dim F`. -/
noncomputable def bernstein : ℝ := √(13 + 2 * Module.finrank ℝ F)

omit [FiniteDimensional ℝ F] in
theorem bernstein_pos : 0 < bernstein F := by unfold bernstein; positivity

/-- One term of the sum: the square `2 (X G₁ - 4 β τ G)²` is dropped. -/
theorem bernstein_term (X G A β τ k G₁ G₂ A₁ A₂ : ℝ) :
    (-(24 * τ ^ 2 * G ^ 2)) * β ^ 2 + (-(4 * X * τ * G ^ 2)) * 1 + 2 * k * A₁ ^ 2 + 2 * X ^ 2 * G * G₂ + 2 * k * A * A₂ ≤
      (2 * (-(2 * β) * τ) * (-(2 * β) * τ) + 2 * X * (-2 * τ)) * G ^ 2 + 2 * X * (-(2 * β) * τ) * (2 * G * G₁) +
        (2 * X * (-(2 * β) * τ) * (2 * G * G₁) + X ^ 2 * (2 * G₁ * G₁ + 2 * G * G₂)) + k * (2 * A₁ * A₁ + 2 * A * A₂) := by
  linear_combination 2 * sq_nonneg (X * G₁ - 4 * β * τ * G)

/-- **Bernstein's estimate**: if `f` is a solution near the closed ball of centre `p` and radius `s ≤ 1` of `ℝ × F` (the product of an
interval and of a Euclidean ball), and `|f| ≤ M` there, then `|∂ₑf(p)| ≤ √(13 + 2n) M / s` for each `e ∈ F` with `|e| ≤ 1`. -/
theorem abs_dir_le (he : ‖e‖ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hf : ∀ q ∈ closedBall p s, ∀ᶠ r in 𝓝 q, HeatSolAt f r)
    (hM : ∀ q ∈ closedBall p s, |f q| ≤ M) : |dir (0, e) f p| ≤ bernstein F / s * M := by
  obtain ⟨t₀, x₀⟩ := p
  set b := stdOrthonormalBasis ℝ F with hb
  set n : ℝ := ((Module.finrank ℝ F : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hbox : ∀ q ∈ Icc (t₀ - s ^ 2) t₀ ×ˢ closedBall x₀ s, q ∈ closedBall (t₀, x₀) s := by
    rintro ⟨t, x⟩ ⟨⟨h1, h2⟩, h3⟩
    simp only at h1 h2 h3
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le]
    exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, h3⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (t₀, x₀) (mem_closedBall_self hs.le))
  set k : ℝ := (13 + 2 * n) * s ^ 6 with hk
  have hk0 : 0 ≤ k := by positivity
  set g := dir (0, e) f with hg
  set χ : ℝ → F → ℝ := fun t x => (s ^ 2 - ‖x - x₀‖ ^ 2) * (t - t₀ + s ^ 2) with hχ
  set P : ℝ × F → ℝ := fun q => χ q.1 q.2 ^ 2 * g q ^ 2 + k * f q ^ 2 with hPdef
  have hfsq : ∀ q ∈ Icc (t₀ - s ^ 2) t₀ ×ˢ closedBall x₀ s, k * f q ^ 2 ≤ k * M ^ 2 := fun q hq => by
    have := sq_le_sq' (abs_le.1 (hM q (hbox q hq))).1 (abs_le.1 (hM q (hbox q hq))).2
    gcongr
  have hmain := max_principle (fun i => b i) (P := P) (a := t₀ - s ^ 2) (c := t₀) (K := closedBall x₀ s) (W := ball x₀ s) (m := k * M ^ 2)
    (isCompact_closedBall _ _) isOpen_ball ball_subset_closedBall ?_ ?_ ?_ ?_ (t₀, x₀) ⟨⟨by nlinarith, le_rfl⟩, mem_closedBall_self hs.le⟩
  · simp only [hPdef, hχ] at hmain
    have h1 : s ^ 8 * g (t₀, x₀) ^ 2 ≤ k * M ^ 2 := by
      have : 0 ≤ k * f (t₀, x₀) ^ 2 := by positivity
      simp only [sub_self, norm_zero] at hmain
      nlinarith
    have h2 : (s * g (t₀, x₀)) ^ 2 ≤ (bernstein F * M) ^ 2 := by
      have h3 : s ^ 6 * (s * g (t₀, x₀)) ^ 2 ≤ s ^ 6 * ((13 + 2 * n) * M ^ 2) := by rw [hk] at h1; nlinarith
      have h4 := le_of_mul_le_mul_left h3 (by positivity)
      rwa [mul_pow (bernstein F) M, bernstein, Real.sq_sqrt (by positivity)]
    have h3 := abs_le_of_sq_le_sq h2 (mul_nonneg bernstein_pos.le hM0)
    rw [abs_mul, abs_of_pos hs] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  · intro q hq
    have h1 := (hf q (hbox q hq)).self_of_nhds.1
    have h2 := (contDiffAt_dir (0, e) h1).continuousAt
    have h3 := h1.continuousAt
    have h4 : Continuous fun q : ℝ × F => χ q.1 q.2 := by simp only [hχ]; fun_prop
    exact (((h4.continuousAt.pow 2).mul (h2.pow 2)).add (continuousAt_const.mul (h3.pow 2))).continuousWithinAt
  · intro t ht x hx
    have hq : (t, x) ∈ closedBall (t₀, x₀) s := hbox _ ⟨⟨ht.1.le, ht.2⟩, ball_subset_closedBall hx⟩
    have hG := hf _ hq
    have hG' := eventually_heatSolAt_dir (0, e) hG
    have w := (heatSolAt_iff b).1 hG.self_of_nhds
    have v := (heatSolAt_iff b).1 hG'.self_of_nhds
    have hdiff : ∀ {g : ℝ × F → ℝ} {q}, ContDiffAt ℝ ∞ g q → DifferentiableAt ℝ g q := fun h => h.differentiableAt (by simp)
    set τ := t - t₀ + s ^ 2 with hτ
    set β : Fin (Module.finrank ℝ F) → ℝ := fun i => inner ℝ (b i) (x - x₀) with hβ
    have a1 : HasDerivAt (fun τ => χ τ x) (s ^ 2 - ‖x - x₀‖ ^ 2) t := by
      simpa [hχ] using (((hasDerivAt_id t).sub_const t₀).add_const (s ^ 2)).const_mul (s ^ 2 - ‖x - x₀‖ ^ 2)
    have hχz : ∀ i (z : ℝ), χ t (x + z • b i) = (s ^ 2 - (‖x - x₀‖ ^ 2 + 2 * z * β i + z ^ 2)) * τ := fun i z => by
      simp only [hχ, hβ, hτ]
      rw [show x + z • b i - x₀ = (x - x₀) + z • b i by abel, norm_add_sq_real, norm_smul, b.orthonormal.1 i, real_inner_smul_right,
        real_inner_comm, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have a2 : ∀ i z, HasDerivAt (fun z : ℝ => χ t (x + z • b i)) (-(2 * β i + 2 * z) * τ) z := fun i z => by
      have h1 : HasDerivAt (fun z : ℝ => (s ^ 2 - (‖x - x₀‖ ^ 2 + 2 * z * β i + z ^ 2)) * τ) (-(2 * β i + 2 * z) * τ) z := by
        have h2 := ((((((hasDerivAt_id z).const_mul 2).mul_const (β i)).const_add (‖x - x₀‖ ^ 2)).add (hasDerivAt_pow 2 z)).const_sub
          (s ^ 2)).mul_const τ
        exact h2.congr_deriv (by push_cast; ring)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall (hχz i))
    have a3 : ∀ i, HasDerivAt (fun z : ℝ => -(2 * β i + 2 * z) * τ) (-2 * τ) 0 := fun i =>
      ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * β i)).neg.mul_const τ).congr_deriv (by ring)
    have hline : ∀ i, Tendsto (fun z : ℝ => (t, x + z • b i)) (𝓝 0) (𝓝 (t, x)) := fun i => by
      simpa using (by fun_prop : Continuous fun z : ℝ => (t, x + z • b i)).tendsto 0
    have hx0 : ∀ i, (t, x + (0 : ℝ) • b i) = (t, x) := fun i => by simp
    have hfl : ∀ {h : ℝ × F → ℝ} (_ : ContDiffAt ℝ ∞ h (t, x)) i,
        HasDerivAt (fun z : ℝ => h (t, x + z • b i)) (dir (0, b i) h (t, x + (0 : ℝ) • b i)) 0 := fun hh i =>
      hasDerivAt_line (by rw [hx0]; exact hdiff hh)
    refine ⟨_, fun i z => 2 * χ t (x + z • b i) * (-(2 * β i + 2 * z) * τ) * g (t, x + z • b i) ^ 2 +
        χ t (x + z • b i) ^ 2 * (2 * g (t, x + z • b i) * dir (0, b i) g (t, x + z • b i)) +
        k * (2 * f (t, x + z • b i) * dir (0, b i) f (t, x + z • b i)), _,
      ((a1.pow 2).mul ((hasDerivAt_time (hdiff v.1)).pow 2)).add (((hasDerivAt_time (hdiff w.1)).pow 2).const_mul k),
      fun i => ⟨((hline i).eventually (hG.and hG')).mono fun z hz => ?_,
        ((((((a2 i 0).const_mul 2).mul (a3 i)).mul ((hfl v.1 i).pow 2)).add
          (((a2 i 0).pow 2).mul (((hfl v.1 i).const_mul 2).mul (hfl (contDiffAt_dir (0, b i) v.1) i)))).add
          ((((hfl w.1 i).const_mul 2).mul (hfl (contDiffAt_dir (0, b i) w.1) i)).const_mul k))⟩, ?_⟩
    · refine (((a2 i z).pow 2).mul ((hasDerivAt_line (hdiff hz.2.1)).pow 2)).add
        (((hasDerivAt_line (hdiff hz.1.1)).pow 2).const_mul k) |>.congr_deriv ?_
      simp only [Pi.pow_apply]; push_cast; ring
    · simp only [Pi.pow_apply, Pi.mul_apply, zero_smul, add_zero, mul_zero]
      rw [w.2, v.2]
      have hχv : χ t x = (s ^ 2 - ‖x - x₀‖ ^ 2) * τ := rfl
      set r := s ^ 2 - ‖x - x₀‖ ^ 2 with hr
      set X := χ t x with hX
      set G := g (t, x) with hGdef
      set A := f (t, x)
      set G₁ : Fin (Module.finrank ℝ F) → ℝ := fun i => dir (0, b i) g (t, x) with hG₁
      set G₂ : Fin (Module.finrank ℝ F) → ℝ := fun i => dir (0, b i) (dir (0, b i) g) (t, x) with hG₂
      set A₁ : Fin (Module.finrank ℝ F) → ℝ := fun i => dir (0, b i) f (t, x) with hA₁
      set A₂ : Fin (Module.finrank ℝ F) → ℝ := fun i => dir (0, b i) (dir (0, b i) f) (t, x) with hA₂
      have hy : ‖x - x₀‖ < s := by rwa [mem_ball, dist_eq_norm] at hx
      have hy2 : ‖x - x₀‖ ^ 2 ≤ s ^ 2 := by gcongr
      have hτ0 : 0 ≤ τ := by linarith [ht.1]
      have hτ1 : τ ≤ s ^ 2 := by linarith [ht.2]
      have hr0 : 0 ≤ r := by linarith
      have hr1 : r ≤ s ^ 2 := by nlinarith [sq_nonneg ‖x - x₀‖]
      -- the sums
      have sβ : ∑ i, β i ^ 2 = ‖x - x₀‖ ^ 2 := b.sum_sq_inner_right (x - x₀)
      have sA : G ^ 2 ≤ ∑ i, A₁ i ^ 2 := by
        have h1 : ((0, e) : ℝ × F) = ∑ i, inner ℝ (b i) e • ((0, b i) : ℝ × F) := by
          refine Prod.ext ?_ ?_
          · rw [Prod.fst_sum]; simp
          · rw [Prod.snd_sum]; simpa using (b.sum_repr' e).symm
        have h2 : G = ∑ i, inner ℝ (b i) e * A₁ i := by
          simp only [hGdef, hg, hA₁, dir]
          rw [h1, map_sum]
          simp only [map_smul, smul_eq_mul]
        have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => inner ℝ (b i) e) A₁
        rw [← h2, b.sum_sq_inner_right e] at h3
        refine h3.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_)
        exact pow_le_one₀ (norm_nonneg _) he
      have hcard : ∑ _i : Fin (Module.finrank ℝ F), (1 : ℝ) = n := by simp [hn]
      -- the three bounds
      have b1 : X * r ≤ s ^ 6 := by
        rw [hχv]
        calc r * τ * r ≤ s ^ 2 * s ^ 2 * s ^ 2 := by gcongr
          _ = s ^ 6 := by ring
      have b2 : X * τ ≤ s ^ 6 := by
        rw [hχv]
        calc r * τ * τ ≤ s ^ 2 * s ^ 2 * s ^ 2 := by gcongr
          _ = s ^ 6 := by ring
      have b3 : ‖x - x₀‖ ^ 2 * (τ * τ) ≤ s ^ 6 := by
        calc ‖x - x₀‖ ^ 2 * (τ * τ) ≤ s ^ 2 * (s ^ 2 * s ^ 2) := by gcongr
          _ = s ^ 6 := by ring
      have key : ∑ i, ((-(24 * τ ^ 2 * G ^ 2)) * β i ^ 2 + (-(4 * X * τ * G ^ 2)) * 1 + 2 * k * A₁ i ^ 2 + 2 * X ^ 2 * G * G₂ i + 2 * k * A * A₂ i) ≤
          ∑ i, ((2 * (-(2 * β i) * τ) * (-(2 * β i) * τ) + 2 * X * (-2 * τ)) * G ^ 2 + 2 * X * (-(2 * β i) * τ) * (2 * G * G₁ i) +
            (2 * X * (-(2 * β i) * τ) * (2 * G * G₁ i) + X ^ 2 * (2 * G₁ i * G₁ i + 2 * G * G₂ i)) +
            k * (2 * A₁ i * A₁ i + 2 * A * A₂ i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact bernstein_term X G A (β i) τ k (G₁ i) (G₂ i) (A₁ i) (A₂ i)
      have hleft : ∑ i, ((-(24 * τ ^ 2 * G ^ 2)) * β i ^ 2 + (-(4 * X * τ * G ^ 2)) * 1 + 2 * k * A₁ i ^ 2 + 2 * X ^ 2 * G * G₂ i +
          2 * k * A * A₂ i) = -(24 * τ ^ 2 * G ^ 2) * ‖x - x₀‖ ^ 2 + -(4 * X * τ * G ^ 2) * n + 2 * k * ∑ i, A₁ i ^ 2 +
            2 * X ^ 2 * G * ∑ i, G₂ i + 2 * k * A * ∑ i, A₂ i := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sβ, hcard]
      rw [hleft] at key
      have h6 : 0 ≤ (2 * k - 24 * (‖x - x₀‖ ^ 2 * (τ * τ)) - 4 * n * (X * τ) - 2 * (X * r)) * G ^ 2 := by
        refine mul_nonneg ?_ (sq_nonneg _)
        have := mul_le_mul_of_nonneg_left b2 hn0
        rw [hk]; linarith
      have h7 := mul_le_mul_of_nonneg_left sA (by positivity : 0 ≤ 2 * k)
      refine le_trans ?_ (key.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)))
      · push_cast
        linarith
      · push_cast; ring
  · intro x hx
    have := hfsq (t₀ - s ^ 2, x) ⟨⟨le_rfl, by simp; positivity⟩, hx⟩
    simp only [hPdef, hχ]; convert this using 1; ring
  · intro t ht x hx
    have := hfsq (t, x) ⟨ht, hx.1⟩
    have h1 : ‖x - x₀‖ = s := by
      have h2 := mem_closedBall_iff_norm.1 hx.1
      have h3 := hx.2
      rw [mem_ball_iff_norm, not_lt] at h3
      exact le_antisymm h2 h3
    simp only [hPdef, hχ, h1]; convert this using 1; ring

/-! ### All the derivatives along a line, and the analyticity -/

/-- `j` steps of Bernstein's estimate, on closed balls whose radii decrease by `s`. -/
theorem abs_iterate_dir_le {R : ℝ} (he : ‖e‖ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hf : ∀ q ∈ closedBall p R, ∀ᶠ r in 𝓝 q, HeatSolAt f r)
    (hM : ∀ q ∈ closedBall p R, |f q| ≤ M) (j : ℕ) : ∀ q ∈ closedBall p (R - j * s),
      (∀ᶠ r in 𝓝 q, HeatSolAt ((dir (0, e))^[j] f) r) ∧ |(dir (0, e))^[j] f q| ≤ (bernstein F / s) ^ j * M := by
  induction j with
  | zero => intro q hq; simp only [CharP.cast_eq_zero, zero_mul, sub_zero] at hq; exact ⟨hf q hq, by simpa using hM q hq⟩
  | succ j ih =>
    intro q hq
    have hsub : closedBall q s ⊆ closedBall p (R - j * s) := closedBall_subset_closedBall' (by
      rw [mem_closedBall] at hq; push_cast at hq; linarith)
    rw [Function.iterate_succ_apply']
    refine ⟨eventually_heatSolAt_dir _ (ih q (hsub (mem_closedBall_self hs.le))).1, ?_⟩
    refine (abs_dir_le he hs hs1 (fun r hr => (ih r (hsub hr)).1) fun r hr => (ih r (hsub hr)).2).trans_eq ?_
    rw [pow_succ]; ring

/-- **The derivatives of a solution along a line**: `|∂ₑᵏf| ≤ M (√(13 + 2n) k/δ)ᵏ` on the ball of radius `δ`, if `|f| ≤ M` on that of
radius `2δ`. -/
theorem abs_iterate_dir_le_pow {δ : ℝ} (he : ‖e‖ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hf : ∀ q ∈ closedBall p (2 * δ), ∀ᶠ r in 𝓝 q, HeatSolAt f r) (hM : ∀ q ∈ closedBall p (2 * δ), |f q| ≤ M) (k : ℕ) :
    ∀ q ∈ closedBall p δ, |(dir (0, e))^[k] f q| ≤ (bernstein F * k / δ) ^ k * M := by
  rcases k.eq_zero_or_pos with rfl | hk
  · intro q hq; simpa using hM q (closedBall_subset_closedBall (by linarith) hq)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  intro q hq
  have h := (abs_iterate_dir_le (s := δ / k) he (by positivity) ((div_le_self hδ.le hk1).trans hδ1) hf hM k q (by
    rwa [mul_div_cancel₀ _ hk'.ne', two_mul, add_sub_cancel_right])).2
  rwa [div_div_eq_mul_div] at h

/-- The derivatives of the function `z ↦ f(t, x + z e)`. -/
theorem iteratedDeriv_line {t : ℝ} {x : F} {V : Set ℝ} (hV : IsOpen V) (hf : ∀ z ∈ V, ∀ᶠ r in 𝓝 (t, x + z • e), HeatSolAt f r) (k : ℕ) :
    ∀ z ∈ V, iteratedDeriv k (fun z => f (t, x + z • e)) z = (dir (0, e))^[k] f (t, x + z • e) ∧
      ∀ᶠ r in 𝓝 (t, x + z • e), HeatSolAt ((dir (0, e))^[k] f) r := by
  induction k with
  | zero => intro z hz; exact ⟨by simp, hf z hz⟩
  | succ k ih =>
    intro z hz
    have h1 : iteratedDeriv k (fun z => f (t, x + z • e)) =ᶠ[𝓝 z] fun z => (dir (0, e))^[k] f (t, x + z • e) := by
      filter_upwards [hV.mem_nhds hz] with y hy using (ih y hy).1
    rw [iteratedDeriv_succ, h1.deriv_eq, Function.iterate_succ_apply']
    exact ⟨(hasDerivAt_line ((ih z hz).2.self_of_nhds.1.differentiableAt (by simp))).deriv, eventually_heatSolAt_dir _ (ih z hz).2⟩

/-- **A solution of class `C^∞` of the equation of heat on `ℝ × F`, near `(t, x)`, is analytic along each line of `F` through `x`.** -/
theorem analyticAt_line {t : ℝ} {x : F} (e : F) (hf : ∀ᶠ r in 𝓝 (t, x), HeatSolAt f r) :
    AnalyticAt ℝ (fun z : ℝ => f (t, x + z • e)) 0 := by
  -- a direction of norm at most `1`
  wlog he : ‖e‖ ≤ 1 generalizing e
  · have he0 : ‖e‖ ≠ 0 := by rw [not_le] at he; linarith
    have h1 := this (‖e‖⁻¹ • e) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ he0])
    have h2 : AnalyticAt ℝ (fun z : ℝ => z * ‖e‖) 0 := analyticAt_id.mul analyticAt_const
    have h3 := AnalyticAt.fun_comp (f := fun z : ℝ => z * ‖e‖) (x := 0) (by simpa using h1) h2
    refine h3.congr (Eventually.of_forall fun z => ?_)
    simp only [smul_smul, mul_assoc, mul_inv_cancel₀ he0, mul_one]
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_nhds
  set δ := min 1 (ε / 3) with hδd
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδε : 2 * δ < ε := by have : δ ≤ ε / 3 := min_le_right _ _; linarith
  have hG : ∀ q ∈ closedBall (t, x) (2 * δ), ∀ᶠ r in 𝓝 q, HeatSolAt f r := fun q hq => hεf q (closedBall_subset_ball hδε hq)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (t, x) (2 * δ)).exists_bound_of_continuousOn (f := f)
    fun q hq => (hG q hq).self_of_nhds.1.continuousAt.continuousWithinAt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (t, x) (mem_closedBall_self (by positivity)))
  have hin : ∀ z ∈ ball (0 : ℝ) δ, (t, x + z • e) ∈ closedBall (t, x) δ := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall, Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact max_le hδ.le ((mul_le_of_le_one_right (norm_nonneg _) he).trans hz.le)
  have hV : ∀ z ∈ ball (0 : ℝ) δ, ∀ᶠ r in 𝓝 (t, x + z • e), HeatSolAt f r := fun z hz =>
    hG _ (closedBall_subset_closedBall (by linarith) (hin z hz))
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ => f (t, x + z • e)) (ball 0 δ) := fun z hz =>
    ((hV z hz).self_of_nhds.1.comp z
      (contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)))).contDiffWithinAt
  have hB : 0 < bernstein F := bernstein_pos
  refine HeatHorizontal.analyticAt_of_bound (K := M) (A := bernstein F * Real.exp 1 / δ) hδ (by positivity) hsm fun k z hz => ?_
  rw [(iteratedDeriv_line isOpen_ball hV k z hz).1]
  refine (abs_iterate_dir_le_pow he hδ (min_le_left _ _) hG hM k _ (hin z hz)).trans ?_
  have hk : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * k ! := by
    have := Real.pow_div_factorial_le_exp (x := k) (by positivity) k
    rwa [div_le_iff₀ (by exact_mod_cast k.factorial_pos), ← mul_one (k : ℝ), Real.exp_nat_mul, mul_one] at this
  calc (bernstein F * k / δ) ^ k * M = (bernstein F / δ) ^ k * (k : ℝ) ^ k * M := by rw [← mul_pow]; ring
    _ ≤ (bernstein F / δ) ^ k * (Real.exp 1 ^ k * k !) * M := by gcongr
    _ = M * (bernstein F * Real.exp 1 / δ) ^ k * k ! := by rw [mul_div_right_comm, mul_pow]; ring

/-- **What a solution is near one point of a horizontal segment determines it on the whole segment.** -/
theorem eqOn_line {f g : ℝ × F → ℝ} {t : ℝ} {x e : F} {z₁ : ℝ} {J : Set ℝ} (hJ : IsPreconnected J)
    (hf : ∀ z ∈ J, ∀ᶠ r in 𝓝 (t, x + z • e), HeatSolAt f r) (hg : ∀ z ∈ J, ∀ᶠ r in 𝓝 (t, x + z • e), HeatSolAt g r)
    (hz₁ : z₁ ∈ J) (h : ∀ᶠ z in 𝓝 z₁, f (t, x + z • e) = g (t, x + z • e)) : ∀ z ∈ J, f (t, x + z • e) = g (t, x + z • e) := by
  have key : ∀ {f : ℝ × F → ℝ} {z : ℝ}, (∀ᶠ r in 𝓝 (t, x + z • e), HeatSolAt f r) → AnalyticAt ℝ (fun z : ℝ => f (t, x + z • e)) z :=
    fun {f z} hf => by
      have h1 := analyticAt_line e hf
      have h2 : AnalyticAt ℝ (fun y : ℝ => y - z) z := analyticAt_id.sub analyticAt_const
      have h3 := AnalyticAt.fun_comp (f := fun y : ℝ => y - z) (x := z) (by simpa using h1) h2
      refine h3.congr (Eventually.of_forall fun y => ?_)
      simp only [add_assoc, ← add_smul, add_sub_cancel]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => key (hf z hz)) (fun z hz => key (hg z hz)) hJ hz₁ h

end Causal.HeatCones
