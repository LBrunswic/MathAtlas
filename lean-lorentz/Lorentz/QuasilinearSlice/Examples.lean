import Lorentz.QuasilinearSlice.Developments

/-!
# The restart: instances

Programme target T-loc-quasilinear-slice (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**

1. **`uniqueNear_waveG_real`: `UniqueNear` is proved for the wave equation `-∂_t² u + ∂_x² u = 0` in dimension `1 + 1`.**
2. **Theorem 4.64 and the restart applied to the wave equation on `ℝ × X`**, `X` of any finite dimension, every hypothesis proved but `UniqueNear`:
   `wave_eq_of_eqOn_band`, two solutions equal on a band `{a < t < b}` around `{t = 0}` are equal; `wave_restart_band`, the restart at the point
   `(b, 0)`, with (4.65) checked; `wave_restart_coneTwo`, the restart in a region `L` that does not contain `S`, the form of
   Theorem 4.75.
3. `wave_real_eq_of_eqOn_band`: the first of these in dimension `1 + 1`, with no hypothesis left.

## SCOPE (disclosed)

* `UniqueNear` for the wave equation is proved here in dimension `1 + 1`, by the null lines. In every dimension it is
  `Lorentz.Quasilinear.smoothUniqueNear`; the instances with it are in `Smooth`.
* `g` is Minkowski's metric in all of them. An instance with a `g` that depends on `u` is in `Smooth`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u

/-! ### Local uniqueness for the wave equation in dimension `1 + 1` -/

/-- A function `f` with `f(x₀) = 0`, `df_{x₀}(v) ≠ 0`: near `x₀` every line of direction `v` meets `{f = 0}`, close to `x₀`. -/
theorem eventually_exists_eq_zero_on_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} {x₀ v : V}
    (hf : ∀ᶠ y in 𝓝 x₀, ContinuousAt f y) (hd : DifferentiableAt ℝ f x₀) (h0 : f x₀ = 0) (hv : fderiv ℝ f x₀ v ≠ 0) {r : ℝ}
    (hr : 0 < r) : ∀ᶠ x in 𝓝 x₀, ∃ s : ℝ, |s| < r ∧ f (x + s • v) = 0 := by
  -- it is enough to have `df(v) > 0`
  wlog hpos : 0 < fderiv ℝ f x₀ v generalizing v
  · have hneg : 0 < fderiv ℝ f x₀ (-v) := by
      rw [map_neg]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hv)
    filter_upwards [this hneg.ne' hneg] with x ⟨s, hs, h⟩
    exact ⟨-s, by rwa [abs_neg], by rwa [neg_smul, ← smul_neg]⟩
  have hl : HasDerivAt (fun s : ℝ ↦ f (x₀ + s • v)) (fderiv ℝ f x₀ v) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hd.hasFDerivAt) h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf
  -- a `δ` with `f(x₀ - δ v) < 0 < f(x₀ + δ v)`
  have hsl := hl.tendsto_slope_zero
  simp only [zero_add, zero_smul, add_zero, h0, sub_zero, smul_eq_mul] at hsl
  have h1 := hsl.eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hvn : 0 < ‖v‖ + 1 := by positivity
  set δ := min (min (η / 2) (r / 2)) (ε / (2 * (‖v‖ + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδη : δ < η := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hδr : δ < r := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hδε : δ * ‖v‖ < ε / 2 := by
    have := min_le_right (min (η / 2) (r / 2)) (ε / (2 * (‖v‖ + 1)))
    calc δ * ‖v‖ < δ * (‖v‖ + 1) := by nlinarith
      _ ≤ ε / (2 * (‖v‖ + 1)) * (‖v‖ + 1) := by gcongr
      _ = ε / 2 := by field_simp
  have hp : 0 < f (x₀ + δ • v) := by
    have := @h2 δ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδη) hδ0.ne'
    exact (mul_pos_iff_of_pos_left (inv_pos.2 hδ0)).1 this
  have hm : f (x₀ + (-δ) • v) < 0 := by
    have := @h2 (-δ) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ0]; exact hδη) (by simpa using hδ0.ne')
    rw [inv_neg, neg_mul, neg_pos] at this
    exact not_le.1 fun h ↦ not_le.2 this (mul_nonneg (inv_pos.2 hδ0).le h)
  have hin : ∀ s : ℝ, |s| ≤ δ → ∀ x, dist x x₀ < ε / 2 → x + s • v ∈ Metric.ball x₀ ε := fun s hs x hx ↦ by
    rw [mem_ball_iff_norm]
    rw [dist_eq_norm] at hx
    calc ‖x + s • v - x₀‖ = ‖(x - x₀) + s • v‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + |s| * ‖v‖ := (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
      _ < ε := by nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg v)]
  have hcs : ∀ s : ℝ, |s| ≤ δ → ContinuousAt (fun x ↦ f (x + s • v)) x₀ := fun s hs ↦
    ContinuousAt.comp (f := fun x ↦ x + s • v) (hball _ (hin s hs x₀ (by simpa using half_pos hε))) (by fun_prop)
  filter_upwards [(hcs δ (abs_of_pos hδ0).le).eventually (lt_mem_nhds hp),
    (hcs (-δ) (by rw [abs_neg, abs_of_pos hδ0])).eventually (gt_mem_nhds hm),
    Metric.ball_mem_nhds x₀ (half_pos hε)] with x hx1 hx2 hx3
  have hc : ContinuousOn (fun s : ℝ ↦ f (x + s • v)) (Icc (-δ) δ) := fun s hs ↦
    (ContinuousAt.comp (f := fun s : ℝ ↦ x + s • v) (hball _ (hin s (abs_le.2 hs) x hx3)) (by fun_prop)).continuousWithinAt
  obtain ⟨s, hs, h⟩ := intermediate_value_Icc (by linarith) hc ⟨hx2.le, hx1.le⟩
  exact ⟨s, (abs_le.2 hs).trans_lt hδr, h⟩

/-- `D²u((1, e), (1, -e)) = 0` for `e = ±1` and a solution of `-∂_t² u + ∂_x² u = 0`. -/
theorem waveG_real_fderiv_fderiv_null {W : Opens (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} (h : IsSolution (waveG ℝ) (fun _ _ ↦ 0) W u) {x : ℝ × ℝ}
    (hx : x ∈ W) {e : ℝ} (he : e * e = 1) : fderiv ℝ (fderiv ℝ u) x (1, e) (1, -e) = 0 := by
  have hc := h.contDiffOn.contDiffAt (W.isOpen.mem_nhds hx)
  have hsym := (hc.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)).eq (1, 0) (0, 1)
  have heq : formTrace (minkowskiForm ℝ) (fderiv ℝ (fderiv ℝ u) x) = 0 := h.equation x hx
  rw [formTrace_minkowskiForm ℝ (OrthonormalBasis.singleton Unit ℝ)] at heq
  simp only [Finset.univ_unique, Finset.sum_singleton, OrthonormalBasis.singleton_apply] at heq
  have e1 : ((1, e) : ℝ × ℝ) = (1, 0) + e • (0, 1) := by simp
  have e2 : ((1, -e) : ℝ × ℝ) = (1, 0) + (-e) • (0, 1) := by simp
  rw [e1, e2]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hsym]
  linear_combination (-1) * heq - (fderiv ℝ (fderiv ℝ u) x (0, 1) (0, 1)) * he

/-- **`UniqueNear` holds for the wave equation `-∂_t² u + ∂_x² u = 0` in dimension `1 + 1`.** For `w = u₁ - u₂`, `(∂_t ± ∂_x) w` is constant
along the null lines of direction `(1, ∓1)`, which cross `{f = 0}`, where `dw = 0`. -/
theorem uniqueNear_waveG_real : UniqueNear (waveG ℝ) (fun _ _ ↦ 0) := by
  intro W u₁ u₂ f h₁ h₂ hf hjet x₀ hx₀ h0 ⟨n, hn, hnf⟩
  have hWn := W.isOpen.mem_nhds hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hWn
  have hd2 : ∀ {u : ℝ × ℝ → ℝ}, IsSolution (waveG ℝ) (fun _ _ ↦ 0) W u → ∀ x ∈ W, DifferentiableAt ℝ (fderiv ℝ u) x ∧
      DifferentiableAt ℝ u x := fun h x hx ↦
    have hc := h.contDiffOn.contDiffAt (W.isOpen.mem_nhds hx)
    ⟨(hc.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero, hc.differentiableAt (by simp)⟩
  -- `df` does not vanish on the null directions
  have hdf : ∀ e : ℝ, e * e = 1 → fderiv ℝ f x₀ (1, e) ≠ 0 := fun e he h ↦ by
    rw [← hnf] at h
    have := (waveG_isLorentzForm ℝ 0 0).pos_of_orthogonal hn h (v := (1, e)) (by simp)
    have h3 : waveG ℝ 0 0 (1, e) (1, e) = 0 := by
      change minkowskiForm ℝ (1, e) (1, e) = 0
      simp
      linarith [he, sq e]
    exact absurd h3 this.ne'
  have hfc : ∀ᶠ y in 𝓝 x₀, ContinuousAt f y := by
    filter_upwards [hWn] with y hy
    exact hf.continuousOn.continuousAt (W.isOpen.mem_nhds hy)
  have hfd := (hf.contDiffAt hWn).differentiableAt (by simp)
  -- `dw` vanishes on the two null vectors near `x₀`
  have key : ∀ e : ℝ, e * e = 1 → ∀ᶠ x in 𝓝 x₀, fderiv ℝ u₁ x (1, -e) = fderiv ℝ u₂ x (1, -e) := fun e he ↦ by
    have hv : ‖((1, e) : ℝ × ℝ)‖ ≤ 1 := by
      rw [Prod.norm_def]
      refine max_le (by simp) ?_
      rw [Real.norm_eq_abs]
      nlinarith [abs_mul_abs_self e, abs_nonneg e]
    filter_upwards [eventually_exists_eq_zero_on_line hfc hfd h0 (hdf e he) (half_pos hε), Metric.ball_mem_nhds x₀ (half_pos hε)]
      with x ⟨s, hs, hsf⟩ hx
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, x + (t * s) • ((1, e) : ℝ × ℝ) ∈ W := fun t ht ↦ hball (by
      rw [mem_ball_iff_norm] at hx ⊢
      have h1 : |t * s| * ‖((1, e) : ℝ × ℝ)‖ ≤ |s| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        nlinarith [mul_le_mul ht.2 hv (norm_nonneg _) zero_le_one, abs_nonneg s,
          mul_nonneg ht.1 (norm_nonneg ((1, e) : ℝ × ℝ))]
      calc ‖x + (t * s) • ((1, e) : ℝ × ℝ) - x₀‖ = ‖(x - x₀) + (t * s) • ((1, e) : ℝ × ℝ)‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + |t * s| * ‖((1, e) : ℝ × ℝ)‖ := (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
        _ < ε := by linarith)
    have hconst : ∀ {u : ℝ × ℝ → ℝ}, IsSolution (waveG ℝ) (fun _ _ ↦ 0) W u →
        fderiv ℝ u (x + s • ((1, e) : ℝ × ℝ)) (1, -e) = fderiv ℝ u x (1, -e) := fun {u} h ↦ by
      have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (x + (t * s) • ((1, e) : ℝ × ℝ)) (1, -e)) 0 t :=
        fun t ht ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ x + (t * s) • ((1, e) : ℝ × ℝ)) (s • ((1, e) : ℝ × ℝ)) t := by
            simpa using (((hasDerivAt_id t).mul_const s).smul_const ((1, e) : ℝ × ℝ)).const_add x
          have h2 := ((hd2 h _ (hin t ht)).1.hasFDerivAt.comp_hasDerivAt t h1).clm_apply (hasDerivAt_const t ((1, -e) : ℝ × ℝ))
          refine h2.congr_deriv ?_
          rw [map_smul, smul_apply, waveG_real_fderiv_fderiv_null h (hin t ht) he]
          simp
      have := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun t : ℝ ↦ fderiv ℝ u (x + (t * s) • ((1, e) : ℝ × ℝ)) (1, -e))
        (fun t ht ↦ (hder t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
          have h3 := (hder t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
          rw [h3]; ext; simp) (x := 1) (y := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
      simpa using this
    have h1 := (hjet _ (by simpa using hin 1 ⟨zero_le_one, le_rfl⟩) hsf).2
    rw [← hconst h₁, ← hconst h₂, h1]
  have hdw : ∀ᶠ x in 𝓝 x₀, x ∈ W ∧ fderiv ℝ u₁ x = fderiv ℝ u₂ x := by
    filter_upwards [key 1 (by norm_num), key (-1) (by norm_num), hWn] with x a b hx
    refine ⟨hx, ContinuousLinearMap.ext fun v ↦ ?_⟩
    have e : v = ((v.1 - v.2) / 2) • ((1, -1) : ℝ × ℝ) + ((v.1 + v.2) / 2) • ((1, - -1) : ℝ × ℝ) := by
      refine Prod.ext ?_ ?_
      · change v.1 = (v.1 - v.2) / 2 * 1 + (v.1 + v.2) / 2 * 1; ring
      · change v.2 = (v.1 - v.2) / 2 * (-1) + (v.1 + v.2) / 2 * (- -1); ring
    rw [e, map_add, map_add, map_smul, map_smul, map_smul, map_smul, a, b]
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 hdw
  refine eventually_of_mem (Metric.ball_mem_nhds x₀ hρ) fun x hx ↦ ?_
  exact Metric.isOpen_ball.eqOn_of_fderiv_eq (convex_ball x₀ ρ).isPreconnected
    (fun y hy ↦ (hd2 h₁ y (h3 y hy).1).2.differentiableWithinAt) (fun y hy ↦ (hd2 h₂ y (h3 y hy).1).2.differentiableWithinAt)
    (fun y hy ↦ (h3 y hy).2) (Metric.mem_ball_self hρ) (hjet x₀ hx₀ h0).1 hx

/-! ### The wave equation: the restart and Theorem 4.64 applied -/

section Wave

variable (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- The data on `{t = 0}` of a solution `u` of the wave equation on `ℝ × X`. -/
def waveDataOf {u : ℝ × X → ℝ} (h : IsSolution (waveG X) (fun _ _ ↦ 0) ⊤ u) : WaveData (waveG X) X X :=
  WaveData.ofSolution h (ι := graphMap (0 : X))
    (IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd (graphMap (0 : X)).continuous)
    (graphMap (0 : X)).contDiff.contMDiff (by simp [finrank_prod, add_comm]) (fun _ ↦ trivial)
    fun p v hv ↦ (minkowski_slice_isSpacelikeHypersurface X).val_pos p v hv

theorem waveDataOf_surface {u : ℝ × X → ℝ} (h : IsSolution (waveG X) (fun _ _ ↦ 0) ⊤ u) :
    (waveDataOf X h).surface = {z : ℝ × X | z.1 = 0} := range_graphMap_zero

/-- A solution `u'` equal to `u` near `{t = 0}` has the data of `u`: it is a GHD on every band around `{t = 0}`, and on `ℝ × X`. -/
theorem waveDataOf_isGHD {u u' : ℝ × X → ℝ} (h : IsSolution (waveG X) (fun _ _ ↦ 0) ⊤ u)
    (h' : IsSolution (waveG X) (fun _ _ ↦ 0) ⊤ u') {a b : ℝ} (ha : a < 0) (hb : 0 < b) (he : EqOn u u' (band X a b)) :
    (waveDataOf X h).IsGHD (fun _ _ ↦ 0) ⊤ u' ∧ (waveDataOf X h).IsGHD (fun _ _ ↦ 0) (band X a b) u' := by
  haveI := FiniteDimensional.proper ℝ X
  have hsol : (waveDataOf X h).Solves (fun _ _ ↦ 0) ⊤ u' := ⟨h', fun p _ ↦ by
    have hp : (waveDataOf X h).emb p ∈ band X a b := zero_subset_band X ha hb
      (by rw [← waveDataOf_surface X h]; exact ⟨p, rfl⟩)
    have h1 : u =ᶠ[𝓝 ((waveDataOf X h).emb p)] u' := eventuallyEq_of_mem ((band X a b).isOpen.mem_nhds hp) he
    exact ⟨h1.self_of_nhds.symm, h1.fderiv_eq.symm⟩⟩
  have hconv : (minkowskiTime X).causality.CausallyConvexIn (band X a b : Set (ℝ × X)) ⊤ :=
    ⟨subset_univ _, fun p hp q hq z hz ↦ by
      obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
      have h1 := (norm_nonneg _).trans (minkowskiTime_le_iff.1 h1)
      have h2 := (norm_nonneg _).trans (minkowskiTime_le_iff.1 h2)
      exact ⟨by linarith [hp.1], by linarith [hq.2]⟩⟩
  have hG := Causal.Causality.globallyHyperbolicOn_top.2 (minkowskiTime_globallyHyperbolic (F := X))
  constructor
  · refine ((waveDataOf X h).isGHD_iff (waveG_isSubluminal X) (contDiff_waveG X ∞)).2 ⟨⟨hsol, subset_univ _, ?_⟩, ?_⟩
    · rw [waveCausality_waveG, waveDataOf_surface]; exact minkowskiTime_isCauchySurface
    · rw [waveCausality_waveG]; exact hG
  · refine ((waveDataOf X h).isGHD_iff (waveG_isSubluminal X) (contDiff_waveG X ∞)).2
      ⟨⟨(waveDataOf X h).solves_solutionRestricts le_top hsol, ?_, ?_⟩, ?_⟩
    · rw [waveDataOf_surface]; exact zero_subset_band X ha hb
    · rw [waveCausality_waveG, waveDataOf_surface]
      exact .of_causallyConvexIn (B := ⊤) minkowskiTime_isCauchySurface hconv (zero_subset_band X ha hb)
    · rw [waveCausality_waveG]
      exact .of_causallyConvexIn (minkowskiTime X).causality_causallyArcConnected hG hconv

/-- **Theorem 4.64 applied, `UniqueNear` the only hypothesis left**: two solutions of the wave equation on `ℝ × X` equal for `a < t < b`,
`a < 0 < b`, are equal. The common development that Prop 4.63 gives is here the band. -/
theorem wave_eq_of_eqOn_band (hU : UniqueNear (waveG X) (fun _ _ ↦ 0)) {u₁ u₂ : ℝ × X → ℝ}
    (h₁ : IsSolution (waveG X) (fun _ _ ↦ 0) ⊤ u₁) (h₂ : IsSolution (waveG X) (fun _ _ ↦ 0) ⊤ u₂) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (he : EqOn u₁ u₂ (band X a b)) : u₁ = u₂ := by
  haveI : PreconnectedSpace X := inferInstance
  have key := (WaveData.ers_theorem_4_64_printed (contDiff_waveG X ∞) hU (waveDataOf_isGHD X h₁ h₁ ha hb fun _ _ ↦ rfl).1
    (waveDataOf_isGHD X h₁ h₂ ha hb he).1 (by rw [inf_idem]; exact isPreconnected_univ)
    ⟨band X a b, le_inf le_top le_top, (waveDataOf_isGHD X h₁ h₁ ha hb fun _ _ ↦ rfl).2, he⟩).1
  exact funext fun x ↦ key ⟨trivial, trivial⟩

/-- **The restart applied** at the point `(b, 0)` of the frontier of the band `{a < t < b}`, where (4.65) is checked: two solutions of the wave equation
on `ℝ × X` equal on the band are equal on a strictly larger GHD. -/
theorem wave_restart_band (hU : UniqueNear (waveG X) (fun _ _ ↦ 0)) {u₁ u₂ : ℝ × X → ℝ}
    (h₁ : IsSolution (waveG X) (fun _ _ ↦ 0) ⊤ u₁) (h₂ : IsSolution (waveG X) (fun _ _ ↦ 0) ⊤ u₂) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (he : EqOn u₁ u₂ (band X a b)) : ((b, 0) : ℝ × X) ∈ frontier (band X a b : Set (ℝ × X)) ∧
      (minkowskiTime X).causality.IsSpacelikeBoundaryPoint ⊤ {z | z.1 = 0} (frontier (band X a b : Set (ℝ × X))) (b, 0) ∧
      ∃ O', (waveDataOf X h₁).IsGHD (fun _ _ ↦ 0) O' u₁ ∧ EqOn u₁ u₂ O' ∧ band X a b < O' := by
  haveI : PreconnectedSpace X := inferInstance
  have hfr : frontier (band X a b : Set (ℝ × X)) = {z | z.1 = a ∨ z.1 = b} := by
    have h1 : (band X a b : Set (ℝ × X)) = Ioo a b ×ˢ univ := by ext z; simp [band]
    rw [h1, frontier_prod_univ_eq, frontier_Ioo (ha.trans hb)]
    ext z; simp
  have hp : ((b, 0) : ℝ × X) ∈ frontier (band X a b : Set (ℝ × X)) := by rw [hfr]; exact .inr rfl
  have h465 : (minkowskiTime X).causality.IsSpacelikeBoundaryPoint ⊤ {z | z.1 = 0} (frontier (band X a b : Set (ℝ × X))) (b, 0) := by
    refine .inl (Subset.antisymm ?_ ?_)
    · rintro z ⟨⟨h1, h2⟩, h3⟩
      have h1 := minkowskiTime_le_iff.1 (Causal.Precausality.mem_Jminus_singleton.1 h1)
      have h3 := minkowski_mem_Jplus_slice.1 h3
      rw [hfr] at h2
      have hz : z.1 = b := h2.resolve_left fun h ↦ by rw [h] at h3; linarith
      rw [hz, sub_self, norm_le_zero_iff, sub_eq_zero] at h1
      exact Prod.ext hz h1.symm
    · rintro _ rfl
      exact ⟨⟨Causal.Precausality.mem_Jminus_singleton.2 ((minkowskiTime X).causality.le_refl trivial), hp⟩,
        minkowski_mem_Jplus_slice.2 hb.le⟩
  refine ⟨hp, h465, ?_⟩
  obtain ⟨O', -, h2, h3, h4⟩ := WaveData.sliceRestart_of_isGHD (waveG_isSubluminal X) (contDiff_waveG X ∞) hU
    (waveDataOf_isGHD X h₁ h₁ ha hb fun _ _ ↦ rfl).1 (waveDataOf_isGHD X h₁ h₂ ha hb he).1 (le_inf le_top le_top)
    (waveDataOf_isGHD X h₁ h₁ ha hb fun _ _ ↦ rfl).2 he (b, 0) ⟨hp, trivial, trivial⟩
    (by rw [waveCausality_waveG, waveDataOf_surface]; exact h465)
  exact ⟨O', h2, h3, h4⟩

/-- The double cone `{|t| + |x| < 2}`. -/
def coneTwo : Opens (ℝ × X) := ⟨{z | |z.1| + ‖z.2‖ < 2}, isOpen_lt (by fun_prop) continuous_const⟩

/-- **The restart applied where `S` is not in the region** (Theorem 4.75's form): `S = {t = 0}`, `L = {|t| + |x| < 2}`, `O = L ∩ {t < 1}`,
`p = (1, 0)`. Two solutions, on `ℝ × X` and on `L`, equal on `O`, are equal on a strictly larger development in `L`. -/
theorem wave_restart_coneTwo [Nontrivial X] (hU : UniqueNear (waveG X) (fun _ _ ↦ 0)) {u₁ u₂ : ℝ × X → ℝ}
    (h₁ : IsSolution (waveG X) (fun _ _ ↦ 0) ⊤ u₁) (h₂ : IsSolution (waveG X) (fun _ _ ↦ 0) (coneTwo X) u₂)
    (he : EqOn u₁ u₂ (coneTwo X ⊓ band X (-2) 1 : Opens (ℝ × X))) :
    ¬ ({z | z.1 = 0} : Set (ℝ × X)) ⊆ coneTwo X ∧
      (minkowskiTime X).causality.IsDevelopmentIn {z | z.1 = 0} (coneTwo X) (fun O : Opens (ℝ × X) ↦ EqOn u₁ u₂ O)
        (coneTwo X ⊓ band X (-2) 1) ∧
      ∃ O', (minkowskiTime X).causality.IsDevelopmentIn {z | z.1 = 0} (coneTwo X) (fun O : Opens (ℝ × X) ↦ EqOn u₁ u₂ O) O' ∧
        coneTwo X ⊓ band X (-2) 1 < O' := by
  haveI := FiniteDimensional.proper ℝ X
  set O : Opens (ℝ × X) := coneTwo X ⊓ band X (-2) 1 with hOdef
  have hle : ∀ {p q : ℝ × X}, (minkowskiTime X).causality.le ⊤ p q → ‖q.2 - p.2‖ ≤ q.1 - p.1 := minkowskiTime_le_iff.1
  have hconv : (minkowskiTime X).causality.CausallyConvexIn (O : Set (ℝ × X)) ⊤ :=
    ⟨subset_univ _, fun p hp q hq z hz ↦ by
      obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
      have h1 := hle h1
      have h2 := hle h2
      have a1 : ‖z.2‖ ≤ ‖p.2‖ + (z.1 - p.1) := by have := norm_sub_norm_le z.2 p.2; linarith
      have a2 : ‖z.2‖ ≤ ‖q.2‖ + (q.1 - z.1) := by have := norm_sub_norm_le z.2 q.2; rw [norm_sub_rev] at this; linarith
      have b1 : |p.1| + ‖p.2‖ < 2 := hp.1
      have b2 : |q.1| + ‖q.2‖ < 2 := hq.1
      have c1 := norm_nonneg (z.2 - p.2)
      have c2 := norm_nonneg (q.2 - z.2)
      refine ⟨?_, by linarith [hp.2.1], by linarith [hq.2.2]⟩
      change |z.1| + ‖z.2‖ < 2
      rcases abs_cases z.1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · linarith [le_abs_self q.1]
      · linarith [neg_abs_le p.1]⟩
  have hSO : ({z | z.1 = 0} : Set (ℝ × X)) ∩ coneTwo X ⊆ O := fun z hz ↦ ⟨hz.2, by
    rw [show z.1 = 0 from hz.1]; norm_num, by rw [show z.1 = 0 from hz.1]; norm_num⟩
  -- the points of `S` related to a point of `O` are in `O`
  have hC : (minkowskiTime X).causality.IsCauchySurfaceOn O {z | z.1 = 0} := by
    refine Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn_of_related (B := ⊤) minkowskiTime_isCauchySurface hconv
      fun s hs x hx h ↦ hSO ⟨hs, ?_⟩
    have hs0 : s.1 = 0 := hs
    have b : |x.1| + ‖x.2‖ < 2 := hx.1
    change |s.1| + ‖s.2‖ < 2
    rw [hs0, abs_zero, zero_add]
    have c := norm_sub_norm_le s.2 x.2
    rcases h with h | h
    · have h := hle h
      rw [hs0, norm_sub_rev] at h
      linarith [le_abs_self x.1]
    · have h := hle h
      rw [hs0] at h
      linarith [neg_abs_le x.1]
  have hD : (minkowskiTime X).causality.IsDevelopmentIn {z | z.1 = 0} (coneTwo X) (fun O : Opens (ℝ × X) ↦ EqOn u₁ u₂ O) O :=
    ⟨inf_le_left, hSO, he, hC⟩
  refine ⟨fun h ↦ ?_, hD, ?_⟩
  · obtain ⟨v, hv⟩ := exists_norm_eq X (zero_le_two (α := ℝ))
    have : |(0 : ℝ)| + ‖v‖ < 2 := h (show ((0, v) : ℝ × X) ∈ {z : ℝ × X | z.1 = 0} from rfl)
    rw [hv] at this
    simp at this
  -- the metric on `⊤`
  have hh : IsHyperbolicOn (waveG X) u₁ ⊤ := h₁.isHyperbolicOn (contDiff_waveG X ∞).continuous
  let σ : TimeOrientation (metric hh) := (minkowskiTime X).restrict ⊤
  have hag : ∀ N : Opens (ℝ × X), ∀ x y, σ.ambientCausality.le N x y ↔ (minkowskiTime X).causality.le N x y := fun N x y ↦
    ((minkowskiTime X).restrict_ambientCausality_iff (le_top : N ≤ ⊤) ⟨x, trivial⟩ ⟨y, trivial⟩).1
  have hc : ∀ N : Opens (ℝ × X), σ.ambientCausality.IsCauchySurfaceOn N {z | z.1 = 0} ↔
      (minkowskiTime X).causality.IsCauchySurfaceOn N {z | z.1 = 0} := fun N ↦
    ⟨Causal.Causality.isCauchySurfaceOn_of_agree fun N' _ ↦ hag N', Causal.Causality.isCauchySurfaceOn_of_agree fun N' _ x y ↦ (hag N' x y).symm⟩
  have hG : σ.causality.GloballyHyperbolic := σ.ambientCausality_globallyHyperbolicOn_iff.1
    (Causal.Causality.globallyHyperbolicOn_of_agree (fun x y ↦ (hag ⊤ x y).symm)
      (Causal.Causality.globallyHyperbolicOn_top.2 minkowskiTime_globallyHyperbolic))
  have hpO : ((1, 0) : ℝ × X) ∈ frontier (O : Set (ℝ × X)) := by
    rw [O.isOpen.frontier_eq]
    refine ⟨?_, fun h ↦ absurd h.2.2 (lt_irrefl _)⟩
    have ht : Tendsto (fun s : ℝ ↦ ((s, 0) : ℝ × X)) (𝓝[<] 1) (𝓝 (1, 0)) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ ((s, 0) : ℝ × X)).tendsto 1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with s hs
    refine ⟨?_, by change -2 < s; linarith [hs.1], hs.2⟩
    change |s| + ‖(0 : X)‖ < 2
    rw [abs_of_pos hs.1, norm_zero]; linarith [hs.2]
  obtain ⟨O', h3, h4⟩ := sliceRestart_isDevelopmentIn (S := {z : ℝ × X | z.1 = 0}) hU (contDiff_waveG X ∞) h₁ h₂ σ hG
    (σ.ambientCausality_isCauchySurfaceOn_iff.1 ((hc ⊤).2 minkowskiTime_isCauchySurface)) le_top
    ⟨hD.le, hD.subset, hD.agree, (hc O).2 hD.cauchy⟩ (1, 0) ⟨hpO, by
      change |(1 : ℝ)| + ‖(0 : X)‖ < 2; norm_num⟩ (.inl (Subset.antisymm (by
        rintro z ⟨⟨⟨_, rfl, h1⟩, h2⟩, s, hs, h3⟩
        have h1 := hle ((hag ⊤ _ _).1 h1)
        have h3 := (norm_nonneg _).trans (hle ((hag ⊤ _ _).1 h3))
        rw [show s.1 = 0 from hs, sub_zero] at h3
        rw [zero_sub, norm_neg] at h1
        have h1 : ‖z.2‖ ≤ 1 - z.1 := h1
        by_contra hz
        refine (O.isOpen.frontier_eq ▸ h2).2 ⟨?_, by linarith, lt_of_le_of_ne (by linarith [norm_nonneg z.2]) fun h ↦ hz ?_⟩
        · change |z.1| + ‖z.2‖ < 2
          rw [abs_of_nonneg h3]; linarith
        · rw [h, sub_self, norm_le_zero_iff] at h1
          exact Prod.ext h h1) (by
        rintro _ rfl
        exact ⟨⟨⟨_, rfl, σ.ambientCausality.le_refl trivial⟩, hpO⟩, (0, 0), rfl, (hag ⊤ _ _).2 (minkowskiTime_le_iff.2 (by simp))⟩)))
  exact ⟨O', ⟨h3.le, h3.subset, h3.agree, (hc O').1 h3.cauchy⟩, h4⟩

end Wave

/-- **Dimension `1 + 1`, no hypothesis left**: Theorem 4.64 for the wave equation. -/
theorem wave_real_eq_of_eqOn_band {u₁ u₂ : ℝ × ℝ → ℝ} (h₁ : IsSolution (waveG ℝ) (fun _ _ ↦ 0) ⊤ u₁)
    (h₂ : IsSolution (waveG ℝ) (fun _ _ ↦ 0) ⊤ u₂) {a b : ℝ} (ha : a < 0) (hb : 0 < b) (he : EqOn u₁ u₂ (band ℝ a b)) : u₁ = u₂ :=
  wave_eq_of_eqOn_band ℝ uniqueNear_waveG_real h₁ h₂ ha hb he

end Quasilinear

end Lorentz
