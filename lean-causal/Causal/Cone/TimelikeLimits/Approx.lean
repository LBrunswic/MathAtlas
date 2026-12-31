import Causal.Cone.Local
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Solutions of a continuous equation, and solutions with a velocity in an open set near them

Target `T-loc-timelike-limits` (`programme/roadmap.toml`): the analytic step. **No label is marked.** No cone field and no causality: `E` is a normed
space of finite dimension, `F` a continuous field on a closed ball, and `𝒞 ⊆ E × E` an open set with convex fibres such that `F q` is in the closure
of the fibre of `𝒞` at `q`.

* `exists_field_near`: a field of class `C¹`, as near to `F` as one wants, with values in the fibres of `𝒞` (partition of unity).
* `exists_solution_of_contDiff`: a bounded field of class `C¹` has a solution over `[0, 1]` which ends at a given point (Picard–Lindelöf).
* `hasDerivWithinAt_of_tendsto`: a limit of solutions is a solution of the limit equation.
* **`exists_solution_tendsto`**: a solution `z` of `z' = F(z)` over `[0, 1]` ends at `q`, and it is the uniform limit of curves `c_k` of class `C¹` which end
  at `q`, with `(c_k, c_k')` in `𝒞`. This contains Peano's theorem, which is not in mathlib;
  `Causal.Cone.Viability` has it up to the change of parameter.

The text of R6 perturbs `V` to `V + εT` and uses the integral curves of this field, which is only continuous. Here the perturbed field is of class
`C¹`: so its integral curves are given by Picard–Lindelöf, and Peano's theorem comes out of the limit.

## SCOPE (disclosed)

* Curves over `[0, 1]`, which end at a point; the field is bounded by `L`, and the ball has to contain the ball of radius `L` around `q`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Metric
open scoped ContDiff NNReal Manifold

noncomputable section

namespace Causal

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A field of class `C¹` near a continuous one, with values in an open set with convex fibres.** -/
theorem exists_field_near [FiniteDimensional ℝ E] {F : E → E} {B : Set E} (hB : IsClosed B) (hF : ContinuousOn F B) {𝒞 : Set (E × E)}
    (h𝒞 : IsOpen 𝒞) (hconv : ∀ q ∈ B, Convex ℝ {w | (q, w) ∈ 𝒞}) (hcl : ∀ q ∈ B, F q ∈ closure {w | (q, w) ∈ 𝒞}) {L η : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ q ∈ B, ‖F q‖ < L) (hη : 0 < η) :
    ∃ g : E → E, ContDiff ℝ 1 g ∧ (∀ q, ‖g q‖ ≤ L) ∧ ∀ q ∈ B, (q, g q) ∈ 𝒞 ∧ dist (g q) (F q) < η := by
  set T : E → Set E := fun q ↦ closedBall (0 : E) L ∩ {w | q ∈ B → (q, w) ∈ 𝒞 ∧ dist w (F q) < η} with hT
  have hTc : ∀ q, Convex ℝ (T q) := fun q ↦ by
    refine (convex_closedBall _ _).inter ?_
    by_cases hq : q ∈ B
    · simpa only [hq, true_imp_iff] using! (hconv q hq).inter (convex_ball (F q) η)
    · simpa only [hq, false_imp_iff] using! convex_univ
  have hloc : ∀ x, ∃ c : E, ∀ᶠ y in 𝓝 x, c ∈ T y := fun x ↦ by
    by_cases hx : x ∈ B
    · obtain ⟨c, hc, hcF⟩ := Metric.mem_closure_iff.1 (hcl x hx) (min η (L - ‖F x‖)) (lt_min hη (sub_pos.2 (hL x hx)))
      rw [dist_comm] at hcF
      refine ⟨c, ?_⟩
      have h1 : ∀ᶠ y in 𝓝 x, (y, c) ∈ 𝒞 := (Continuous.prodMk_left c).continuousAt.eventually (h𝒞.mem_nhds hc)
      have h2 : ∀ᶠ y in 𝓝[B] x, dist c (F y) < η :=
        (tendsto_const_nhds.dist (hF x hx)).eventually (Iio_mem_nhds (hcF.trans_le (min_le_left _ _)))
      filter_upwards [h1, eventually_nhdsWithin_iff.1 h2] with y h1 h2
      refine ⟨?_, fun hy ↦ ⟨h1, h2 hy⟩⟩
      have h3 := hcF.trans_le (min_le_right _ _)
      rw [dist_eq_norm] at h3
      have h4 := norm_le_norm_add_norm_sub' c (F x)
      simpa using (by linarith : ‖c‖ ≤ L)
    · refine ⟨0, ?_⟩
      filter_upwards [hB.isOpen_compl.mem_nhds hx] with y hy
      exact ⟨by simpa using hL0, fun h ↦ absurd h hy⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := 1) 𝓘(ℝ, E) hTc hloc
  exact ⟨g, contMDiff_iff_contDiff.1 g.contMDiff, fun q ↦ by simpa using (hg q).1, fun q hq ↦ (hg q).2 hq⟩

/-- **A bounded field of class `C¹` has a solution over `[0, 1]` which ends at `q`.** -/
theorem exists_solution_of_contDiff [FiniteDimensional ℝ E] {g : E → E} (hg : ContDiff ℝ 1 g) {L : ℝ} (hL : 0 ≤ L) (hgL : ∀ q, ‖g q‖ ≤ L) (q : E) :
    ∃ c : ℝ → E, c 1 = q ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt c (g (c t)) t ∧ ContDiffAt ℝ 1 c t := by
  obtain ⟨K, hK⟩ := (hg.contDiffOn (s := closedBall q (2 * L))).exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have h1 : IsPicardLindelof (fun _ ↦ g) (tmin := -1) (tmax := 3) ⟨1, by norm_num⟩ q ⟨2 * L, by linarith⟩ 0 ⟨L, hL⟩ K :=
    .of_time_independent (fun x _ ↦ hgL x) hK (by
      change L * max (3 - 1) (1 - -1) ≤ 2 * L - 0
      norm_num; linarith)
  obtain ⟨c, hc1, hc⟩ := h1.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hd : ∀ t ∈ Ioo (-1 : ℝ) 3, HasDerivAt c (g (c t)) t := fun t ht ↦ (hc t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨c, hc1, fun t ht ↦ ?_⟩
  have ht' : t ∈ Ioo (-1 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hd t ht', contDiffAt_one_iff.2 ⟨fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ (g (c s)), Ioo (-1) 3, isOpen_Ioo.mem_nhds ht', ?_,
    fun s hs ↦ (hd s hs).hasFDerivAt⟩⟩
  have h2 : ContinuousOn c (Ioo (-1) 3) := fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
  exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.comp_continuousOn (hg.continuous.comp_continuousOn h2)

/-- **A limit of solutions is a solution**: if `c_n' = v_n` on `[0, 1]`, `c_n → d` at each point, and `v_n(s) → w(t)` as `n → ∞` and `s → t`, then
`d'(t) = w(t)`. -/
theorem hasDerivWithinAt_of_tendsto {c v : ℕ → ℝ → E} {d : ℝ → E} {w : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (c n) (v n s) (Icc 0 1) s) (hd : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ c n s) atTop (𝓝 (d s)))
    (hv : Tendsto (fun z : ℕ × ℝ ↦ v z.1 z.2) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 w)) : HasDerivWithinAt d w (Icc 0 1) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hv.eventually (closedBall_mem_nhds w hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hQ
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds t hδ)] with x hx
  have hx' : x ∈ ball t δ ∩ Icc (0 : ℝ) 1 := ⟨hx.2, hx.1⟩
  have ht' : t ∈ ball t δ ∩ Icc (0 : ℝ) 1 := ⟨mem_ball_self hδ, ht⟩
  have key : ∀ n, P n → ‖c n x - c n t - (x - t) • w‖ ≤ ε * ‖x - t‖ := fun n hn ↦ by
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ c n s - s • w) (f' := fun s ↦ v n s - (1 : ℝ) • w) (C := ε)
      (s := ball t δ ∩ Icc (0 : ℝ) 1) (x := t) (y := x)
      (fun s hs ↦ ((hc n s hs.2).mono inter_subset_right).sub ((hasDerivWithinAt_id s _).smul_const w))
      (fun s hs ↦ by
        have := hPQ hn (hball hs)
        rw [one_smul, ← dist_eq_norm]
        exact this) ((convex_ball t δ).inter (convex_Icc 0 1)) ht' hx'
    rwa [show c n x - x • w - (c n t - t • w) = c n x - c n t - (x - t) • w by rw [sub_smul]; abel] at h1
  exact le_of_tendsto ((((hd x hx.1).sub (hd t ht)).sub_const _).norm) (hP.mono key)

/-- **A solution of a continuous equation, and a curve of class `C¹` with velocity in `𝒞` near it.** `F` is continuous and `‖F‖ < L` on the closed
ball of centre `q₀` and radius `R`, `𝒞` is open with convex fibres, `F q` is in the closure of the fibre at `q`; the ball of radius `L` around `q` is in
the first ball. Then a solution `z` of `z' = F(z)` over `[0, 1]`, with end `q`, is the uniform limit of curves `c_k` of class `C¹` with end `q`, with a
common Lipschitz constant, and with `(c_k, c_k') ∈ 𝒞`. -/
theorem exists_solution_tendsto [FiniteDimensional ℝ E] {F : E → E} {q₀ q : E} {R L : ℝ} (hF : ContinuousOn F (closedBall q₀ R)) {𝒞 : Set (E × E)}
    (h𝒞 : IsOpen 𝒞) (hconv : ∀ q ∈ closedBall q₀ R, Convex ℝ {w | (q, w) ∈ 𝒞})
    (hcl : ∀ q ∈ closedBall q₀ R, F q ∈ closure {w | (q, w) ∈ 𝒞}) (hL0 : 0 ≤ L) (hL : ∀ q ∈ closedBall q₀ R, ‖F q‖ < L)
    (hq : closedBall q L ⊆ closedBall q₀ R) :
    ∃ (z : ℝ → E) (c : ℕ → ℝ → E), z 1 = q ∧ (∀ k, c k 1 = q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, z t ∈ closedBall q L ∧ HasDerivWithinAt z (F (z t)) (Icc 0 1) t) ∧
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, c k t ∈ closedBall q L ∧ ContDiffAt ℝ 1 (c k) t ∧ ∃ w, (c k t, w) ∈ 𝒞 ∧ HasDerivAt (c k) w t) ∧
      (∀ k, LipschitzOnWith (Real.toNNReal L) (c k) (Icc 0 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℕ × ℝ ↦ c z.1 z.2) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (z t))) ∧
      TendstoUniformlyOn c z atTop (Icc 0 1) := by
  have hεn : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n ↦ by positivity
  choose g hg hgL hgC using fun n : ℕ ↦ exists_field_near isClosed_closedBall hF h𝒞 hconv hcl hL0 hL (hεn n)
  choose c hc1 hc using fun n ↦ exists_solution_of_contDiff (hg n) hL0 (hgL n) q
  have hLip : ∀ n, LipschitzOnWith (Real.toNNReal L) (c n) (Icc 0 1) := fun n ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ hL0, dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs ↦ (hc n s hs).1.hasDerivWithinAt) (fun s _ ↦ hgL n _) (convex_Icc 0 1) hy hx
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmem : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, c n t ∈ closedBall q L := fun n t ht ↦ by
    have h2 := (hLip n).dist_le_mul t ht 1 h1
    rw [hc1, Real.coe_toNNReal _ hL0, Real.dist_eq] at h2
    refine h2.trans (mul_le_of_le_one_right hL0 (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  obtain ⟨φ, d, hφ, hd1, hd2, hd3⟩ := exists_subseq_of_lipschitzOnWith (isCompact_closedBall q L) hLip hmem
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ c (φ n) t) atTop (𝓝 (d t)) := fun t ht ↦
    (hd3 t ht).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin ht))
  -- the convergence is uniform
  have hunif : TendstoUniformlyOn (fun n ↦ c (φ n)) d atTop (Icc 0 1) := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc, tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro t ht
    refine Tendsto.mono_right (Tendsto.prodMk_nhds ((hd1.continuousOn t ht).tendsto.comp tendsto_snd) (hd3 t ht)) ?_
    exact nhds_le_uniformity (d t)
  refine ⟨d, fun n ↦ c (φ n), tendsto_nhds_unique (hpt 1 h1) (by simp only [hc1]; exact tendsto_const_nhds), fun _ ↦ hc1 _, fun t ht ↦ ⟨hd2 t ht, ?_⟩,
    fun _ t ht ↦ ⟨hmem _ t ht, (hc _ t ht).2, _, (hgC _ _ (hq (hmem _ t ht))).1, (hc _ t ht).1⟩, fun _ ↦ hLip _, hd3, hunif⟩
  refine hasDerivWithinAt_of_tendsto (c := fun n ↦ c (φ n)) (v := fun n s ↦ g (φ n) (c (φ n) s)) ht
      (fun n s hs ↦ (hc _ s hs).1.hasDerivWithinAt) hpt ?_
  have h2 : Tendsto (fun z : ℕ × ℝ ↦ F (c (φ z.1) z.2)) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (F (d t))) := by
    refine (hF _ (hq (hd2 t ht))).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hd3 t ht, ?_⟩)
    filter_upwards [prod_mem_prod univ_mem self_mem_nhdsWithin] with z hz using hq (hmem _ _ hz.2)
  refine tendsto_of_tendsto_of_dist h2 (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (g := fun z : ℕ × ℝ ↦ 1 / ((φ z.1 : ℝ) + 1)) ?_ ?_)
  · filter_upwards [prod_mem_prod univ_mem self_mem_nhdsWithin] with z hz
    rw [dist_comm]
    exact (hgC _ _ (hq (hmem _ _ hz.2))).2.le
  · exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).comp tendsto_fst

end Causal
