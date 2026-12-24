import Lorentz.FlrwHyperbolicDistance.Distance

/-!
# Two curves with opposite angles for `a(t) = t²` (Sbierski 2312.07443, Proposition 3.13)

Programme target T-loc-flrw-hyperbolic-distance (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked**: the paper has no ledger.

`a(t) = t²`, `d = 2`: `r = 1/t + t`, `ω = ±e₀` are two future time-like curves over `]0, 1]`, off the past of `(1, 0)`. For every `t` they are joined in `{t} × ℍ² ∖ J⁻((1, 0))` by an arc of circle, so their distance there is
finite; it tends to `∞` for `t → 0` (**`sq_instance`**).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem sq_pos_of_mem : ∀ t ∈ posLine, 0 < (fun t : ℝ ↦ t ^ 2) t := fun t ht ↦ pow_pos (show (0 : ℝ) < t from ht) 2

variable (V) in
/-- `]0, ∞[ × ℍ` with `-dt² + t⁴ g_ℍ`. -/
abbrev flrwSq : TimeOrientation (flrwMetric posLine (hypMetric V) (a := fun t ↦ t ^ 2) (continuous_pow 2).continuousOn sq_pos_of_mem) := flrwHyp V (continuous_pow 2).continuousOn sq_pos_of_mem

/-- The time `s`, for `s > 0`. -/
def clock (s : ℝ) : posLine := if h : 0 < s then ⟨s, h⟩ else ⟨1, one_mem_posLine⟩

theorem clock_val {s : ℝ} (hs : 0 < s) : (clock s).1 = s := by rw [clock, dif_pos hs]

theorem one_add_norm_sinh_smul {e : V} (he : ‖e‖ = 1) (ρ : ℝ) : 1 + ‖Real.sinh ρ • e‖ ^ 2 = Real.cosh ρ ^ 2 := by
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, Real.cosh_sq]; ring

/-- A radial vector has the length `|dr|`. -/
theorem hypForm_radial {e : V} (he : ‖e‖ = 1) (ρ k : ℝ) : hypForm (Real.sinh ρ • e) ((Real.cosh ρ * k) • e) ((Real.cosh ρ * k) • e) = k ^ 2 := by
  have h := (Real.cosh_pos ρ).ne'
  rw [hypForm_apply, one_add_norm_sinh_smul he]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, he]
  field_simp
  linear_combination k ^ 2 * Real.cosh_sq ρ

/-- The curve `t ↦ (t, r = 1/t + t, ω = e)`. -/
def ray (e : V) (s : ℝ) : posLine × V := (clock s, Real.sinh (s⁻¹ + s) • e)

theorem ray_isPiecewiseTimelike {e : V} (he : ‖e‖ = 1) : (flrwSq V).IsPiecewiseTimelike ∞ (Ioc 0 1) (ray e) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hseg : ∀ x y : ℝ, 0 < x → x < y → y ≤ 1 → (flrwSq V).IsTimelikeSegment ∞ (ray e) x y := fun x y hx hxy hy ↦ by
    have hpos : ∀ s ∈ Icc x y, 0 < s := fun s hs ↦ hx.trans_le hs.1
    have hcl : EqOn (fun s ↦ (clock s).1) id (Icc x y) := fun s hs ↦ clock_val (hpos s hs)
    have hv : ∀ s ∈ Icc x y, (Metric.velocityOn (E := ℝ) clock (Icc x y) s : ℝ) = (1 : ℝ) := fun s hs ↦ by
      refine (Metric.velocityOn_opens (E := ℝ) (c := clock) (J := Icc x y) (t := s)).symm.trans ((velocityOn_eq_derivWithin _ _ _).trans ?_)
      rw [derivWithin_congr hcl (hcl hs)]; exact (hasDerivAt_id s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hxy s hs)
    have hρ : ∀ s ∈ Icc x y, HasDerivAt (fun s : ℝ ↦ Real.sinh (s⁻¹ + s) • e) ((Real.cosh (s⁻¹ + s) * (-(s ^ 2)⁻¹ + 1)) • e) s := fun s hs ↦
      (((hasDerivAt_inv (hpos s hs).ne').add (hasDerivAt_id s)).sinh).smul_const e
    refine (isTimelikeSegment_hyp_iff hn hxy).2 ⟨⟨?_, fun s hs ↦ ?_⟩, ?_, fun s hs ↦ ?_⟩
    · exact contMDiffOn_curve_opens_iff.1 (contMDiffOn_iff_contDiffOn.2 (contDiffOn_id.congr hcl))
    · refine (iff_of_eq (congrArg (fun v : ℝ ↦ (lineTime.restrict posLine).IsFutureTimelike (x := clock s) v) (hv s hs))).2 ?_
      exact (lineTime_isFutureTimelike_iff (t := (clock s).1) (a := (1 : ℝ))).2 one_pos
    · have h1 : ContDiffOn ℝ ∞ (fun s : ℝ ↦ s⁻¹) (Icc x y) := contDiffOn_id.inv fun s hs ↦ (hpos s hs).ne'
      exact (Real.contDiff_sinh.comp_contDiffOn (h1.add contDiffOn_id)).smul contDiffOn_const
    · rw [(hρ s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hxy s hs), hv s hs, norm_hypRoot_sq]
      have h0 := hpos s hs
      change ((clock s).1 ^ 2) ^ 2 * hypForm (Real.sinh (s⁻¹ + s) • e) _ _ < -(-((1 : ℝ) * 1))
      rw [hypForm_radial he, clock_val h0]
      have h1 : (s ^ 2) ^ 2 * (-(s ^ 2)⁻¹ + 1) ^ 2 = (1 - s ^ 2) ^ 2 := by field_simp; ring
      have h2 : s ≤ 1 := hs.2.trans hy
      rw [h1]; nlinarith [pow_pos h0 2, pow_le_one₀ (n := 2) h0.le h2]
  exact ⟨ordConnected_Ioc, fun t ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r t hr.1 hrt ht.2⟩, fun t ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t r ht.1 hrt hr.2⟩⟩

/-- It has no past end point: `t → 0`. -/
theorem ray_not_isPastEnd (e : V) (x : posLine × V) : ¬ IsPastEnd (Ioc 0 1) (ray e) x := fun h ↦ by
  have hx : 0 < x.1.1 := x.1.2
  obtain ⟨t, ht, H⟩ := h {y | x.1.1 / 2 < y.1.1} ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (half_lt_self hx))
  have h1 : 0 < min t (x.1.1 / 2) := lt_min ht.1 (half_pos hx)
  have h2 : x.1.1 / 2 < (clock (min t (x.1.1 / 2))).1 := H _ ⟨h1, (min_le_left _ _).trans ht.2⟩ (min_le_left _ _)
  rw [clock_val h1] at h2
  exact (min_le_right _ _).not_gt h2

theorem ray_dir {e : V} (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) : ‖(ray e s).2‖⁻¹ • (ray e s).2 = e := by
  have h1 : 0 < Real.sinh (s⁻¹ + s) := Real.sinh_pos_iff.2 (by positivity)
  change ‖Real.sinh (s⁻¹ + s) • e‖⁻¹ • Real.sinh (s⁻¹ + s) • e = e
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg h1.le, inv_smul_smul₀ h1.ne']

/-- The points `(t, r = 1/t + t, ω)`, `t ≤ 1`, are off the past of `(1, 0)`. -/
theorem notMem_Jminus_sq {e : V} (he : ‖e‖ = 1) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (clock t, Real.sinh (t⁻¹ + t) • e) ∉ (flrwSq V).causality.Jminus ⊤ {(⟨1, one_mem_posLine⟩, 0)} := fun h ↦ by
  have h1 := ((flrw_hyp_le_iff ordConnected_posLine _ _).1 (Causal.Precausality.mem_Jminus_singleton.1 h)).2
  have h2 : hypCosh (Real.sinh (t⁻¹ + t) • e) (0 : V) = Real.cosh (t⁻¹ + t) := by
    rw [hypCosh_comm, hypCosh_zero_left, hypW, one_add_norm_sinh_smul he, Real.sqrt_sq (Real.cosh_pos _).le]
  have h3 : flrwConformalTime (fun t ↦ t ^ 2) (clock t).1 1 = t⁻¹ - 1 := by rw [clock_val ht.1, conformalTime_sq ht.1 one_pos, inv_one]
  change hypCosh (Real.sinh (t⁻¹ + t) • e) (0 : V) ≤ Real.cosh (flrwConformalTime (fun t ↦ t ^ 2) (clock t).1 1) at h1
  rw [h2, h3, Real.cosh_le_cosh] at h1
  have h4 : 0 ≤ t⁻¹ - 1 := sub_nonneg.2 (one_le_inv₀ ht.1 |>.2 ht.2)
  have h5 : 0 < t⁻¹ + t := add_pos (inv_pos.2 ht.1) ht.1
  rw [abs_of_nonneg h4, abs_of_pos h5] at h1
  linarith [ht.1]

/-- The arc of circle in `{t} × ℍ`, radius `r = 1/t + t`, from the angle `e` to `-e`. -/
def arc (e e' : V) (t v : ℝ) : posLine × V := (clock t, Real.sinh (t⁻¹ + t) • (Real.cos (Real.pi * v) • e + Real.sin (Real.pi * v) • e'))

/-- The arc is a smooth curve of the slice off `J⁻((1, 0))`, so its ends are at a finite distance there. -/
theorem pathEDist_ray_lt_top {e e' : V} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (h0 : inner ℝ e e' = 0) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    pathEDist (E := ℝ × V) (flrwMetric posLine (hypMetric V) (a := fun t ↦ t ^ 2) (continuous_pow 2).continuousOn sq_pos_of_mem).spaceSpeed
      ({x | x.1.1 = t} \ (flrwSq V).causality.Jminus ⊤ {(⟨1, one_mem_posLine⟩, 0)}) (ray e t) (ray (-e) t) < ⊤ := by
  have hcirc : ∀ v : ℝ, ‖Real.cos (Real.pi * v) • e + Real.sin (Real.pi * v) • e'‖ = 1 := fun v ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_add_sq_real, norm_smul, norm_smul, he, he', inner_smul_left, inner_smul_right, h0]
    simp only [mul_one, mul_zero, add_zero, Real.norm_eq_abs, sq_abs, one_pow]
    exact Real.cos_sq_add_sin_sq _
  have hsm2 : ContDiff ℝ ∞ fun v : ℝ ↦ Real.sinh (t⁻¹ + t) • (Real.cos (Real.pi * v) • e + Real.sin (Real.pi * v) • e') := by
    have h1 : ContDiff ℝ ∞ fun v : ℝ ↦ Real.cos (Real.pi * v) := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ ∞ fun v : ℝ ↦ Real.sin (Real.pi * v) := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    fun_prop
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × V) ∞ (arc e e' t) := contMDiff_prodMk contMDiff_const (contMDiff_iff_contDiff.2 hsm2)
  have hpw : IsPiecewiseContMDiff (ℝ × V) ∞ (Icc 0 1) (arc e e' t) := isPiecewiseContMDiff_of_contMDiffOn ordConnected_Icc hsm.contMDiffOn
  have hin : IsPathIn (ℝ × V) ({x : posLine × V | x.1.1 = t} \ (flrwSq V).causality.Jminus ⊤ {(⟨1, one_mem_posLine⟩, 0)}) (ray e t) (ray (-e) t) (arc e e' t) :=
    ⟨hpw, fun v _ ↦ ⟨clock_val ht.1, notMem_Jminus_sq (hcirc v) ht⟩, by simp [arc, ray], by simp [arc, ray]⟩
  refine (pathEDist_le hin).trans_lt ?_
  rw [Metric.arcLength_spaceSpeed_eq _ hpw]; exact ENNReal.ofReal_lt_top

/-- **An instance of Proposition 3.13**, `d = 2`, `a(t) = t²`, `q = (1, 0)`, `ω₁ = e₀`, `ω₂ = -e₀`. The two curves are future time-like, without past end point, off `J⁻(q)`, of directions `ω₁` and `ω₂`; for every `t` the arc of
circle joins them in the slice off `J⁻(q)`, so the distance there is finite; and it tends to `∞` for `t → 0`. -/
theorem sq_instance : let V := EuclideanSpace ℝ (Fin 2); let e : V := EuclideanSpace.single 0 1; let q : posLine × V := (⟨1, one_mem_posLine⟩, 0)
    (∀ w : V, w = e ∨ w = -e → (flrwSq V).IsPiecewiseTimelike ∞ (Ioc 0 1) (ray w) ∧ (∀ x, ¬ IsPastEnd (Ioc 0 1) (ray w) x) ∧ (∀ s ∈ Ioc (0 : ℝ) 1, ray w s ∉ (flrwSq V).causality.Jminus ⊤ {q}) ∧
      Tendsto (fun s ↦ ‖(ray w s).2‖⁻¹ • (ray w s).2) (𝓝[>] 0) (𝓝 w)) ∧ e ≠ -e ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, pathEDist (E := ℝ × V) (flrwMetric posLine (hypMetric V) (a := fun t ↦ t ^ 2) (continuous_pow 2).continuousOn sq_pos_of_mem).spaceSpeed
      ({x | x.1.1 = t} \ (flrwSq V).causality.Jminus ⊤ {q}) (ray e t) (ray (-e) t) < ⊤) ∧
    Tendsto (fun t ↦ pathEDist (E := ℝ × V) (flrwMetric posLine (hypMetric V) (a := fun t ↦ t ^ 2) (continuous_pow 2).continuousOn sq_pos_of_mem).spaceSpeed
      ({x | x.1.1 = t} \ (flrwSq V).causality.Jminus ⊤ {q}) (ray e t) (ray (-e) t)) (𝓝[>] 0) (𝓝 ⊤) := by
  intro V e q
  have he : ‖e‖ = 1 := (PiLp.norm_single (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ)).trans norm_one
  have hunit : ∀ w : V, w = e ∨ w = -e → ‖w‖ = 1 := by rintro w (rfl | rfl) <;> simp [he]
  have hdir : ∀ w : V, ‖w‖ = 1 → Tendsto (fun s ↦ ‖(ray w s).2‖⁻¹ • (ray w s).2) (𝓝[>] 0) (𝓝 w) := fun w hw ↦
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (ray_dir hw hs).symm)
  have hne : e ≠ -e := fun h ↦ by
    have h1 : (2 : ℝ) • e = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h
    rw [(smul_eq_zero.1 h1).resolve_left two_ne_zero, norm_zero] at he; exact zero_ne_one he
  have hne' : ‖-e‖ = 1 := by rw [norm_neg, he]
  refine ⟨fun w hw ↦ ⟨ray_isPiecewiseTimelike (hunit w hw), ray_not_isPastEnd w, fun s hs ↦ notMem_Jminus_sq (hunit w hw) hs, hdir w (hunit w hw)⟩, hne, fun t ht ↦ ?_, ?_⟩
  · refine pathEDist_ray_lt_top (e' := (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))) he ((PiLp.norm_single (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1 (1 : ℝ)).trans norm_one) ?_ ht
    change inner ℝ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 1) = 0
    simp [EuclideanSpace.inner_single_left]
  · obtain ⟨-, -, -, h1, h2⟩ := sq_hypotheses
    exact sbierski_prop_3_13 (ha := (continuous_pow 2).continuousOn) (ha0 := sq_pos_of_mem) h1 h2 0 (fun t ht ↦ clock_val ht.1) (fun t ht ↦ clock_val ht.1) (by simpa using hdir e he) (by simpa using hdir (-e) hne') hne q

end WarpedProduct

end Lorentz
