import Lorentz.FlrwFutureDivergence.Theorem

/-!
# The three fibres, the future boundary, and instances

Programme target T-loc-flrw-future-divergence (`programme/roadmap.toml`; layer 3, model `flrw`), part 3. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, `:226–236` of
`references/sbierski/text/sbierski2023c.txt`, a text extraction, where the condition is quoted from another paper; the proof here is not the paper's.

> (`:228–236`) It is shown in Theorem 3.5 of [14] that for scale factors satisfying ∫_1^∞ a(t)/√(a(t)² + 1) dt = ∞ the FLRW spacetime is future timelike geodesically complete, which implies the future C⁰-inextendibility by [5] (read on the PDF, page 4: the text extraction breaks the integral)

* `FutureComplete a`: the condition, as printed; `futureComplete_of_le`: it holds when `a ≥ c > 0` for large `t`.
* **`flrwSphere_tendsto_lorentzDist`**, **`flrwFlat_tendsto_lorentzDist`**, **`flrwHyp_tendsto_lorentzDist`**: `K = 1, 0, -1`.
* `flrw_futureBoundary_eq_empty`: what the criterion of the package gives: if the spacetime is also future one-connected, no extension of it, of class C⁰ or better, has a future boundary point.
* **`future_divergence_instances`**: `a(t) = t` over `S³`, `a = 1` over `ℝ³`, `a(t) = t²` over `ℍ³`. `futureRest`: the observer at rest, a curve that satisfies the hypotheses.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `K = 1, 0, -1` | ✓ every dimension; for `K = 0` a complete inner product space |

## SCOPE (disclosed)

* Completeness of the timelike geodesics is not proved.
* The paper has the future `C⁰`-inextendibility from the completeness of the timelike geodesics, by a theorem of its [5], which asks global hyperbolicity and not that the spacetime is future one-connected. Here
  `flrw_futureBoundary_eq_empty` asks it; the package has it for `K = 1` in dimension `d ≥ 2`, and for `K = 0, -1` in every dimension. So the circle, `K = 1` and `d = 1`, is not covered.
* « Future `C⁰`-inextendible » as a definition, and « no `C⁰`-extension at all », are in `Lorentz.FlrwInextendibleBoth`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter MeasureTheory
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v' w

namespace WarpedProduct

variable {a : ℝ → ℝ}

/-! ### The condition on the scale factor -/

/-- **`∫^∞ a/√(1 + a²) dt = ∞`** (`:228–236`, from Theorem 3.5 of the paper's [14]). It is a condition on the function `a` only; the name is for what it gives there, the completeness of the timelike geodesics to the future, which
is not proved here. -/
def FutureComplete (a : ℝ → ℝ) : Prop := Tendsto (fun T ↦ ∫ t in (1 : ℝ)..T, a t / √(1 + a t ^ 2)) atTop atTop

/-- It holds when `a` is bounded below by a positive number for large `t`. -/
theorem futureComplete_of_le (ha : ContinuousOn a posLine) {c T₀ : ℝ} (hc : 0 < c) (h : ∀ t, T₀ ≤ t → c ≤ a t) : FutureComplete a := by
  have k0 : ContinuousOn (fun t ↦ a t / √(1 + a t ^ 2)) posLine := (contDiff_satur (n := 0)).continuous.comp_continuousOn ha
  have hmono : ∀ {x y : ℝ}, 0 < x → x ≤ y → satur x ≤ satur y := fun {x y} hx hxy ↦ by
    have hy := hx.trans_le hxy
    have h1 := Real.sqrt_pos.2 (by positivity : 0 < 1 + x ^ 2)
    have h2 := Real.sqrt_pos.2 (by positivity : 0 < 1 + y ^ 2)
    rw [satur, satur, div_le_div_iff₀ h1 h2]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [pow_le_pow_left₀ hx.le hxy 2]
  set S := max T₀ 1 with hS
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS0 : 0 < S := one_pos.trans_le hS1
  have h1 : Tendsto (fun T : ℝ ↦ satur c * (T - S) + ∫ t in (1 : ℝ)..S, a t / √(1 + a t ^ 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_atTop_add_const_right _ (-S) tendsto_id).const_mul_atTop (satur_pos hc))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop S] with T hT
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_posLine k0 one_pos hS0) (integrable_posLine k0 hS0 (hS0.trans_le hT)), add_comm]
  gcongr
  have h2 := intervalIntegral.integral_mono_on (f := fun _ ↦ satur c) (g := fun t ↦ a t / √(1 + a t ^ 2)) hT (by simp) (integrable_posLine k0 hS0 (hS0.trans_le hT)) fun t ht ↦
    hmono hc (h t ((le_max_left _ _).trans ht.1))
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h2

/-! ### The three fibres -/

section Fibres

variable {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t} (hD : FutureComplete a) {k : ℕ∞} (hk : k ≠ 0)
include hD hk

/-- **`K = 1`**: the round sphere of any dimension `n`. -/
theorem flrwSphere_tendsto_lorentzDist {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)] {γ : ℝ → posLine × Metric.sphere (0 : V) 1}
    (hγ : (flrwSphere V n ha ha0).IsPiecewiseTimelike k (Ico (-1) 0) γ) (hend : ∀ x, ¬ IsFutureEnd (Ico (-1) 0) γ x) :
    ∀ r ∈ Ico (-1 : ℝ) 0, Tendsto (fun s ↦ (flrwSphere V n ha ha0).lorentzDist k (γ r) (γ s)) (𝓝[<] 0) (𝓝 ⊤) := by
  haveI := finiteDimensional_of_fact V n
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  exact flrw_tendsto_lorentzDist isBoundedEmbedding_sphere hD hk hγ hend

/-- **`K = 0`**: a Euclidean space. -/
theorem flrwFlat_tendsto_lorentzDist {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {γ : ℝ → posLine × V}
    (hγ : (flrwTime posLine (riemannianMetricVectorSpace V) ha ha0).IsPiecewiseTimelike k (Ico (-1) 0) γ) (hend : ∀ x, ¬ IsFutureEnd (Ico (-1) 0) γ x) :
    ∀ r ∈ Ico (-1 : ℝ) 0, Tendsto (fun s ↦ (flrwTime posLine (riemannianMetricVectorSpace V) ha ha0).lorentzDist k (γ r) (γ s)) (𝓝[<] 0) (𝓝 ⊤) :=
  flrw_tendsto_lorentzDist (isBoundedEmbedding_flat V) hD hk hγ hend

/-- **`K = -1`**: hyperbolic space. -/
theorem flrwHyp_tendsto_lorentzDist {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {γ : ℝ → posLine × V}
    (hγ : (flrwHyp V ha ha0).IsPiecewiseTimelike k (Ico (-1) 0) γ) (hend : ∀ x, ¬ IsFutureEnd (Ico (-1) 0) γ x) :
    ∀ r ∈ Ico (-1 : ℝ) 0, Tendsto (fun s ↦ (flrwHyp V ha ha0).lorentzDist k (γ r) (γ s)) (𝓝[<] 0) (𝓝 ⊤) := by
  haveI : CompleteSpace (WithLp 2 (ℝ × V)) := FiniteDimensional.complete ℝ _
  exact flrw_tendsto_lorentzDist isBoundedEmbedding_hyp hD hk hγ hend

end Fibres

/-! ### No future boundary point -/

section Boundary

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v} [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') 1 F] [IsManifold 𝓘(ℝ, E') ∞ F]
  {n : ℕ∞ω} {h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)} {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t}
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] {j : F → W} {K : ℝ}

/-- **The criterion of the package is met**: under the hypotheses of `flrw_tendsto_lorentzDist`, and if the spacetime is future one-connected (Definition 2.13 of 1507.00601), no extension of it, with a metric of any class `C^k`, has a future
boundary point (Definition 1.3 of 2312.07443). `flrw_tendsto_lorentzDist` needs a curve without a future end point; the criterion does not, and here it is proved, since `p ∉ ι(N)`. -/
theorem flrw_futureBoundary_eq_empty (hj : IsBoundedEmbedding h j K) (hD : FutureComplete a) (hN : (flrwTime posLine h ha ha0).IsFutureOneConnected ∞) {E₂ : Type u'} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {M : Type v'}
    [TopologicalSpace M] [ChartedSpace E₂ M] [IsManifold 𝓘(ℝ, E₂) 1 M] {gM : Metric E₂ M} {ι : posLine × F → M} {l k : ℕ∞} (X : (flrwTime posLine h ha ha0).IsExtensionOfClass gM l k ι) :
    (flrwTime posLine h ha ha0).futureBoundary gM ι = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨hfr, γ', hs, hT, h0, γ, hγ, he⟩ := hp
  haveI := X.setting.finiteDimensional
  haveI := X.setting.smooth
  haveI := X.setting.t2
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hpr : p ∉ range ι := by rw [X.isOpenEmbedding.isOpen_range.frontier_eq] at hfr; exact hfr.2
  -- `γ` has no future end point, since `p` is not in `ι(N)`
  have hlim : Tendsto (fun s ↦ ι (γ s)) (𝓝[<] 0) (𝓝 p) := by
    have h1 : ContinuousWithinAt γ' (Icc (-1) 0) 0 := hs.continuousOn 0 (by norm_num)
    rw [ContinuousWithinAt, h0] at h1
    have h2 : 𝓝[<] (0 : ℝ) ≤ 𝓝[Icc (-1) 0] 0 := nhdsWithin_le_iff.2 (Filter.mem_of_superset (Ico_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)) Ico_subset_Icc_self)
    refine (h1.mono_left h2).congr' ?_
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with s hs using he hs
  have hend : ∀ x, ¬ IsFutureEnd (Ico (-1) 0) γ x := fun x hx ↦ hpr ⟨x, tendsto_nhds_unique (tendsto_def.2 fun O hO ↦ ?_) hlim⟩
  · refine not_extends_of_tendsto_lorentzDist (k := ⊤) (by simp) X.isIsometricMap X.contMDiff hN hγ ?_ ⟨γ', hT, he⟩
    exact flrw_tendsto_lorentzDist hj hD (by simp) ((TimeOrientation.isFutureDirectedCurve_iff hn).1 hγ).2 hend
  · obtain ⟨t, ht, h1⟩ := hx _ (X.isEmbedding.continuous.continuousAt.preimage_mem_nhds hO)
    filter_upwards [Ico_mem_nhdsLT ht.2] with s hs using h1 s ⟨ht.1.trans hs.1, hs.2⟩ hs.1

end Boundary

/-! ### Instances -/

section Instances

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v} [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') 1 F]
  {n : ℕ∞ω} {h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)} {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t}

/-- The observer at rest at `q`, over `[-1, 0[`: `s ↦ (-1/s, q)`. -/
def futureRest (q : F) (s : ℝ) : posLine × F := (posTime (fun s ↦ -s⁻¹) s, q)

/-- It is a future timelike curve without a future end point, for every scale factor and every fibre. -/
theorem futureRest_facts (q : F) : (flrwTime posLine h ha ha0).IsPiecewiseTimelike ∞ (Ico (-1) 0) (futureRest q) ∧ ∀ x, ¬ IsFutureEnd (Ico (-1) 0) (futureRest q) x := by
  have h0 : ∀ s : ℝ, s < 0 → 0 < -s⁻¹ := fun s hs ↦ neg_pos.2 (inv_lt_zero.2 hs)
  have key : ∀ x y : ℝ, x < y → y < 0 → (lineTime.restrict posLine).IsTimelikeSegment ∞ (posTime fun s ↦ -s⁻¹) x y := fun x y hxy hy ↦ by
    have hs0 : ∀ s ∈ Icc x y, s < 0 := fun s hs ↦ hs.2.trans_lt hy
    refine ⟨contMDiffOn_curve_opens_iff.1 (contMDiffOn_iff_contDiffOn.2 ?_), fun s hs ↦ ?_⟩
    · exact ((contDiffOn_id.inv fun s hs ↦ (hs0 s hs).ne).neg).congr fun s hs ↦ coe_posTime (G := fun s ↦ -s⁻¹) (h0 s (hs0 s hs))
    · have h1 : HasDerivWithinAt (fun u ↦ (posTime (fun s ↦ -s⁻¹) u : ℝ)) (s ^ 2)⁻¹ (Icc x y) s :=
        (((hasDerivAt_inv (hs0 s hs).ne).fun_neg.congr_deriv (neg_neg _)).hasDerivWithinAt).congr (fun u hu ↦ coe_posTime (G := fun s ↦ -s⁻¹) (h0 u (hs0 u hu))) (coe_posTime (G := fun s ↦ -s⁻¹) (h0 s (hs0 s hs)))
      have h2 : (Metric.velocityOn (E := ℝ) (posTime fun s ↦ -s⁻¹) (Icc x y) s : ℝ) = (s ^ 2)⁻¹ :=
        (Metric.velocityOn_opens (E := ℝ) (c := posTime fun s ↦ -s⁻¹) (J := Icc x y) (t := s)).symm.trans ((velocityOn_eq_derivWithin _ _ _).trans (h1.derivWithin (uniqueDiffOn_Icc hxy s hs)))
      refine (iff_of_eq (congrArg (fun v : ℝ ↦ (lineTime.restrict posLine).IsFutureTimelike (x := posTime (fun s ↦ -s⁻¹) s) v) h2)).2 ?_
      exact (lineTime_isFutureTimelike_iff (t := (posTime (fun s ↦ -s⁻¹) s : ℝ))).2 (inv_pos.2 (sq_pos_of_neg (hs0 s hs)))
  refine ⟨(isPiecewiseTimelike_slice_iff (h := h) (τ := lineTime.restrict posLine) q (by simp)).2 ⟨ordConnected_Ico, fun t ht r _ hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, key r t hrt ht.2⟩,
    fun t _ r hr htr ↦ ⟨r, ⟨htr, le_rfl⟩, key t r htr hr.2⟩⟩, fun x hx ↦ ?_⟩
  have h1 : IsOpen {z : posLine × F | (z.1 : ℝ) < x.1 + 1} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨t, ht, h2⟩ := hx _ (h1.mem_nhds (lt_add_one (x.1 : ℝ)))
  have hx0 : (0 : ℝ) < x.1 := x.1.2
  have h3 : -((x.1 : ℝ) + 1)⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 (by linarith))
  have h4 : max t (-((x.1 : ℝ) + 1)⁻¹) < 0 := max_lt ht.2 h3
  have h5 := h2 (max t (-((x.1 : ℝ) + 1)⁻¹)) ⟨ht.1.trans (le_max_left _ _), h4⟩ (le_max_left _ _)
  change ((posTime (fun s ↦ -s⁻¹) (max t (-((x.1 : ℝ) + 1)⁻¹))) : ℝ) < x.1 + 1 at h5
  rw [coe_posTime (G := fun s ↦ -s⁻¹) (h0 _ h4)] at h5
  have h6 : ((x.1 : ℝ) + 1)⁻¹ ≥ -max t (-((x.1 : ℝ) + 1)⁻¹) := by linarith [le_max_right t (-((x.1 : ℝ) + 1)⁻¹)]
  have h7 := inv_anti₀ (neg_pos.2 h4) h6
  rw [inv_inv, inv_neg] at h7
  linarith

/-- **Instances for each `K`**: `a(t) = t` over `S³`, `a = 1` over `ℝ³` (half of Minkowski space), `a(t) = t²` over `ℍ³`. The condition holds, and the distance diverges along the observers at rest, which are
future timelike curves without a future end point (`futureRest_facts`); for the other curves use the theorems for the three fibres. -/
theorem future_divergence_instances :
    (FutureComplete id ∧ FutureComplete (fun _ ↦ 1) ∧ FutureComplete fun t ↦ t ^ 2) ∧
    (haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := fact_finrank_succ 3
      ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1, ∀ r ∈ Ico (-1 : ℝ) 0,
        Tendsto (fun s ↦ (flrwSphere (EuclideanSpace ℝ (Fin (3 + 1))) 3 (a := id) continuousOn_id fun _ ht ↦ ht).lorentzDist ∞ (futureRest q r) (futureRest q s)) (𝓝[<] 0) (𝓝 ⊤)) ∧
    (∀ q : EuclideanSpace ℝ (Fin 3), ∀ r ∈ Ico (-1 : ℝ) 0,
      Tendsto (fun s ↦ (flrwTime posLine (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))) (a := fun _ ↦ 1) continuousOn_const fun _ _ ↦ one_pos).lorentzDist ∞ (futureRest q r) (futureRest q s)) (𝓝[<] 0) (𝓝 ⊤)) ∧
    ∀ q : EuclideanSpace ℝ (Fin 3), ∀ r ∈ Ico (-1 : ℝ) 0,
      Tendsto (fun s ↦ (flrwHyp (EuclideanSpace ℝ (Fin 3)) (a := fun t ↦ t ^ 2) (continuous_pow 2).continuousOn fun _ ht ↦ pow_pos ht 2).lorentzDist ∞ (futureRest q r) (futureRest q s)) (𝓝[<] 0) (𝓝 ⊤) := by
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := fact_finrank_succ 3
  have k1 : FutureComplete id := futureComplete_of_le continuousOn_id one_pos (T₀ := 1) fun _ ht ↦ ht
  have k2 : FutureComplete fun _ ↦ 1 := futureComplete_of_le continuousOn_const one_pos (T₀ := 1) fun _ _ ↦ le_rfl
  have k3 : FutureComplete fun t : ℝ ↦ t ^ 2 := futureComplete_of_le (continuous_pow 2).continuousOn one_pos (T₀ := 1) fun _ ht ↦ one_le_pow₀ ht
  have ht : (⊤ : ℕ∞) ≠ 0 := by simp
  exact ⟨⟨k1, k2, k3⟩, fun q ↦ flrwSphere_tendsto_lorentzDist k1 ht (futureRest_facts q).1 (futureRest_facts (h := roundMetric (EuclideanSpace ℝ (Fin (3 + 1))) 3) (ha := continuousOn_id) (ha0 := fun _ ht ↦ ht) q).2,
    fun q ↦ flrwFlat_tendsto_lorentzDist k2 ht (futureRest_facts q).1 (futureRest_facts (h := riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))) (a := fun _ ↦ 1) (ha := continuousOn_const) (ha0 := fun _ _ ↦ one_pos) q).2,
    fun q ↦ flrwHyp_tendsto_lorentzDist k3 ht (futureRest_facts q).1 (futureRest_facts (h := hypMetric (EuclideanSpace ℝ (Fin 3))) (a := fun _ ↦ 1) (ha := continuousOn_const) (ha0 := fun _ _ ↦ one_pos) q).2⟩

end Instances

end WarpedProduct

end Lorentz
