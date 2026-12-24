import Lorentz.FlrwHyperbolicModel
import Lorentz.SpacelikeDiameter

/-!
# The angular part of the length of a curve of a slice, `K = -1` (Sbierski 2312.07443, Proposition 3.13)

Programme target T-loc-flrw-hyperbolic-distance (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, `:959–1035` of
`references/sbierski/text/sbierski2023c.txt`, a text extraction.

* `hypDir p x`: the angular coordinate `ω` of `x` in the polar normal coordinates of `ℍ` centred at `p`, a unit vector of `V` (`hypDir_hypPolarMap`); `hypDir 0 x = ‖x‖⁻¹ • x`.
* `sq_norm_fderiv_dir_le`: `|x|² |dω(b)|² ≤ h_x(b, b)`, (3.15) without the `dr²` part.
* **`ofReal_mul_enorm_hypDir_le_arcLength`**: a piecewise smooth curve of the slice `{t} × ℍ` that stays at `sinh r > R` from `p` has length at least `a(t) R |ω(end) - ω(start)|`, for the chord of the unit sphere.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

/-- The speed `√g(v, v)` of a tangent vector. On the vectors tangent to a space-like hypersurface it is the norm of the induced Riemannian metric. -/
def Metric.spaceSpeed {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M) :
    ∀ x : M, TangentSpace 𝓘(ℝ, E) x → ℝ := fun x v ↦ √(g.val x v v)

/-- The length for `spaceSpeed`, as the integral `∫₀¹ √g(ċ, ċ)` with the one-sided derivatives at the ends. -/
theorem Metric.arcLength_spaceSpeed_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M)
    {c : ℝ → M} (hc : IsPiecewiseContMDiff E ∞ (Icc 0 1) c) :
    arcLength g.spaceSpeed c 0 1 = ENNReal.ofReal (∫ s in (0 : ℝ)..1, √(g.val (c s) (velocityOn (E := E) c (Icc 0 1) s) (velocityOn (E := E) c (Icc 0 1) s))) := by
  refine Eq.trans ?_ (arcLength_inducedSpeed_eq (g := g) (F := E) (ι := id) contMDiff_id hc)
  refine lintegral_congr fun t ↦ ?_
  have h : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), g.inducedSpeed (F := E) id x v = g.spaceSpeed x v := fun x v ↦ by
    unfold Metric.inducedSpeed Metric.spaceSpeed
    rw [mfderiv_id]; rfl
  rw [h]

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The angular coordinate -/

/-- **The angle `ω` of `x` around `p`**: `x = T_p(sinh(r) ω)`, `T_p = hypTrans p`. It is `0` for `x = p`. -/
def hypDir (p x : V) : V := ‖hypTrans (-p) x‖⁻¹ • hypTrans (-p) x

@[simp] theorem hypTrans_zero_left (x : V) : hypTrans 0 x = x := by simp [hypTrans, boost_apply, hypPoint]

@[simp] theorem hypDir_zero (x : V) : hypDir 0 x = ‖x‖⁻¹ • x := by rw [hypDir, neg_zero, hypTrans_zero_left]

/-- It is the coordinate `ω` of `hypPolarMap` around `p`. -/
theorem hypDir_hypPolarMap (p : V) (z : posLine × Metric.sphere (0 : V) 1) : hypDir p (hypTrans p (hypPolarMap z)) = z.2 := by
  have h1 : 0 < Real.sinh z.1 := Real.sinh_pos_iff.2 z.1.2
  rw [hypDir, hypTrans_neg_hypTrans, hypPolarMap, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h1.le, inv_smul_smul₀ h1.ne']

/-- `cosh r = √(1 + |T_p⁻¹ x|²)`, `r` the distance from `p`. -/
theorem hypCosh_eq_hypW (p x : V) : hypCosh p x = hypW (hypTrans (-p) x) := by
  have h := hypCosh_hypTrans (-p) p x
  have h1 : hypTrans (-p) p = 0 := by simpa using hypTrans_neg_hypTrans p (0 : V)
  rw [h1, hypCosh_zero_left] at h
  exact h.symm

/-- The triangle inequality, in a weak form: `cosh d(x, y) ≤ 2 cosh d(p, x) cosh d(p, y)`. -/
theorem hypCosh_le (p x y : V) : hypCosh x y ≤ 2 * hypCosh p x * hypCosh p y := by
  rw [← hypCosh_hypTrans (-p) x y, hypCosh_eq_hypW p x, hypCosh_eq_hypW p y, hypCosh]
  set X := hypTrans (-p) x; set Y := hypTrans (-p) y
  have h1 := (abs_le.1 (abs_real_inner_le_norm X Y)).1
  have h2 := mul_lt_mul'' (norm_lt_hypW X) (norm_lt_hypW Y) (norm_nonneg _) (norm_nonneg _)
  nlinarith

theorem hasFDerivAt_dir {x : V} (hx : x ≠ 0) : HasFDerivAt (fun x : V ↦ ‖x‖⁻¹ • x)
    (‖x‖⁻¹ • ContinuousLinearMap.id ℝ V - (‖x‖⁻¹ ^ 3 • innerSL ℝ x).smulRight x) x := by
  have h0 := norm_ne_zero_iff.2 hx
  have h1 : HasFDerivAt (fun x : V ↦ ‖x‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h2 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt (pow_ne_zero 2 h0)
    refine (h2.congr_of_eventuallyEq (.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)).congr_fderiv ?_
    ext v
    simp only [Real.sqrt_sq (norm_nonneg x), smul_apply, innerSL_apply_apply, smul_eq_mul]
    simp; field_simp
  refine (((hasDerivAt_inv h0).comp_hasFDerivAt x h1).fun_smul (hasFDerivAt_id x)).congr_fderiv ?_
  ext v
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- **`sinh²(r) |dω(b)|² ≤ h(b, b)`** at `x = sinh(r) ω`, (3.15) without `dr²`. -/
theorem sq_norm_fderiv_dir_le {x : V} (hx : x ≠ 0) (b : V) : ‖x‖ ^ 2 * ‖fderiv ℝ (fun x : V ↦ ‖x‖⁻¹ • x) x b‖ ^ 2 ≤ hypForm x b b := by
  have h0 := norm_ne_zero_iff.2 hx
  have h2 : 0 < ‖x‖ ^ 2 := by positivity
  have hL : ∀ k : ℝ, ‖‖x‖⁻¹ • b - k • x‖ ^ 2 = ‖x‖⁻¹ ^ 2 * ‖b‖ ^ 2 - 2 * (‖x‖⁻¹ * k) * inner ℝ x b + k ^ 2 * ‖x‖ ^ 2 := fun k ↦ by
    rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, inner_smul_left, inner_smul_right, real_inner_comm x b, norm_inv, norm_norm, Real.norm_eq_abs, sq_abs]
    simp only [conj_trivial]; ring
  have e1 : fderiv ℝ (fun x : V ↦ ‖x‖⁻¹ • x) x b = ‖x‖⁻¹ • b - (‖x‖⁻¹ ^ 3 * inner ℝ x b) • x := by rw [(hasFDerivAt_dir hx).fderiv]; rfl
  rw [e1, hL, hypForm_apply, real_inner_self_eq_norm_sq]
  have e : ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * ‖b‖ ^ 2 - 2 * (‖x‖⁻¹ * (‖x‖⁻¹ ^ 3 * inner ℝ x b)) * inner ℝ x b + (‖x‖⁻¹ ^ 3 * inner ℝ x b) ^ 2 * ‖x‖ ^ 2) =
      ‖b‖ ^ 2 - inner ℝ x b * inner ℝ x b / ‖x‖ ^ 2 := by field_simp; ring
  have h3 : inner ℝ x b * inner ℝ x b / (1 + ‖x‖ ^ 2) ≤ inner ℝ x b * inner ℝ x b / ‖x‖ ^ 2 := div_le_div_of_nonneg_left (mul_self_nonneg _) h2 (by linarith)
  rw [e]; exact sub_le_sub_left h3 _

/-! ### Lengths in a slice -/

variable (V) in
/-- The speed of `ℍ`. -/
def hypSpeed : ∀ x : V, TangentSpace 𝓘(ℝ, V) x → ℝ := fun x b ↦ √(hypForm x (b : V) (b : V))

variable {J : Opens ℝ} {a : ℝ → ℝ} {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t}

/-- **The length of a curve of the slice `{t} × ℍ` is `a(t)` times its length in `ℍ`.** -/
theorem arcLength_slice {c : ℝ → J × V} (hc : IsPiecewiseContMDiff (ℝ × V) ∞ (Icc 0 1) c) {t : ℝ} (ht : ∀ v ∈ Icc (0 : ℝ) 1, (c v).1.1 = t) :
    arcLength (flrwMetric J (hypMetric V) ha ha0).spaceSpeed c 0 1 = ENNReal.ofReal (a t) * arcLength (hypSpeed V) (fun v ↦ (c v).2) 0 1 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hat : 0 ≤ a t := by rw [← ht 0 (by simp)]; exact (ha0 _ (c 0).1.2).le
  obtain ⟨D, hD, h1⟩ := hc.exists_finite hn zero_lt_one
  unfold arcLength
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  have h2 : ∀ᵐ s : ℝ, s ∉ D := hD.countable.ae_notMem volume
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h2] with s hs hsD
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × V) c univ s := (h1 s hs hsD).mdifferentiableWithinAt
  have hu : UniqueDiffWithinAt ℝ univ s := uniqueDiffWithinAt_univ
  have e2 := velocityOn_map (c := c) (J := univ) (ι := (Prod.snd : J × V → V)) ((contMDiff_snd (n := 1)).mdifferentiable one_ne_zero (c s)) hd hu
  have e1 := velocityOn_map (c := c) (J := univ) (ι := (Prod.fst : J × V → J)) ((contMDiff_fst (n := 1)).mdifferentiable one_ne_zero (c s)) hd hu
  have e3 : (Metric.velocityOn (E := ℝ) (fun v ↦ (c v).1) univ s : ℝ) = 0 := by
    have h3 : (fun v ↦ (c v).1) =ᶠ[𝓝 s] fun _ ↦ (c s).1 := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with v hv
      exact Subtype.ext ((ht v (Ioo_subset_Icc_self hv)).trans (ht s (Ioo_subset_Icc_self hs)).symm)
    unfold Metric.velocityOn
    rw [mfderivWithin_univ]
    refine (congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h3.mfderiv_eq).trans ?_
    rw [mfderiv_const]; rfl
  have e4 : ((Metric.velocityOn (E := ℝ × V) c univ s : ℝ × V).1 : ℝ) = 0 := (mfderiv_fst (c s) _).symm.trans (e1.symm.trans e3)
  have e5 : ((Metric.velocityOn (E := ℝ × V) c univ s : ℝ × V).2 : V) = Metric.velocityOn (E := V) (fun v ↦ (c v).2) univ s := (mfderiv_snd (c s) _).symm.trans e2.symm
  rw [← ENNReal.ofReal_mul hat]
  congr 1
  have key : ∀ (z : J × V) (w : ℝ × V) (b : V), z.1.1 = t → w.1 = 0 → w.2 = b → (flrwMetric J (hypMetric V) ha ha0).spaceSpeed z w = a t * hypSpeed V z.2 b := by
    rintro z ⟨w1, w2⟩ b h3 h4 h5
    have h4 : w1 = 0 := h4
    have h5 : w2 = b := h5
    subst h4 h5
    have h6 : (flrwMetric J (hypMetric V) ha ha0).spaceSpeed z ((0, w2) : ℝ × V) = √(-((0 : ℝ) * 0) + a z.1 ^ 2 * hypForm z.2 w2 w2) := rfl
    rw [h6, h3, mul_zero, neg_zero, zero_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hat]; rfl
  exact key _ _ _ (ht s (Ioo_subset_Icc_self hs)) e4 e5

/-- **The angular part of the length in `ℍ`**: a curve with `sinh r > R` from `p` has length at least `R |ω(end) - ω(start)|`. -/
theorem enorm_hypDir_sub_le [FiniteDimensional ℝ V] (p : V) {R : ℝ} (hR : 0 < R) {x : ℝ → V} (hx : IsPiecewiseContMDiff V ∞ (Icc 0 1) x) (hxR : ∀ v ∈ Icc (0 : ℝ) 1, R < ‖hypTrans (-p) (x v)‖) :
    ENNReal.ofReal R * ‖hypDir p (x 1) - hypDir p (x 0)‖ₑ ≤ arcLength (hypSpeed V) x 0 1 := by
  set O : Set V := {x | R < ‖hypTrans (-p) x‖} with hO
  have hOo : IsOpen O := isOpen_lt continuous_const (contDiff_hypTrans (n := 0) (-p)).continuous.norm
  have hne : ∀ x ∈ O, hypTrans (-p) x ≠ 0 := fun x hx ↦ norm_pos_iff.1 (hR.trans hx)
  have hsm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (hypDir p) O := contMDiffOn_iff_contDiffOn.2 fun x hx ↦ by
    have h1 : ContDiffAt ℝ ∞ (hypTrans (-p)) x := (contDiff_hypTrans (-p)).contDiffAt
    exact (((h1.norm ℝ (hne x hx)).inv (norm_ne_zero_iff.2 (hne x hx))).smul h1).contDiffWithinAt
  have hbound : ∀ x ∈ O, ∀ b : V, normSpeed V (hypDir p x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (hypDir p) x b) ≤ (Real.toNNReal R⁻¹ : ℝ) * hypSpeed V x b := fun x hx b ↦ by
    have hx' := hne x hx
    have h1 : HasFDerivAt (hypDir p) ((fderiv ℝ (fun x : V ↦ ‖x‖⁻¹ • x) (hypTrans (-p) x)).comp (fderiv ℝ (hypTrans (-p)) x)) x :=
      HasFDerivAt.comp (g := fun x : V ↦ ‖x‖⁻¹ • x) x (hasFDerivAt_dir hx').differentiableAt.hasFDerivAt ((contDiff_hypTrans (n := 1) (-p)).differentiable one_ne_zero x).hasFDerivAt
    have h2 := sq_norm_fderiv_dir_le hx' (fderiv ℝ (hypTrans (-p)) x b)
    rw [hypForm_hypTrans] at h2
    have h3 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (hypDir p) x b : V) = fderiv ℝ (fun x : V ↦ ‖x‖⁻¹ • x) (hypTrans (-p) x) (fderiv ℝ (hypTrans (-p)) x b) := by
      rw [mfderiv_eq_fderiv, h1.fderiv]; rfl
    refine (congrArg (fun v : V ↦ ‖v‖) h3).trans_le ?_
    set y : V := fderiv ℝ (fun x : V ↦ ‖x‖⁻¹ • x) (hypTrans (-p) x) (fderiv ℝ (hypTrans (-p)) x b)
    rw [Real.coe_toNNReal _ (inv_pos.2 hR).le, ← div_eq_inv_mul, le_div_iff₀ hR]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ h2)
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (le_of_lt hx) 2) (sq_nonneg _)
  have h1 := arcLength_comp_le (ℓ' := normSpeed V) hOo hsm hbound zero_lt_one hx hxR
  have h2 := enorm_sub_le_arcLength zero_lt_one (hx.comp_contMDiffOn ordConnected_Icc hsm hxR)
  refine (mul_le_mul_right (h2.trans h1) (ENNReal.ofReal R)).trans (le_of_eq ?_)
  rw [← mul_assoc]
  change ENNReal.ofReal R * ENNReal.ofReal R⁻¹ * _ = _
  rw [← ENNReal.ofReal_mul hR.le, mul_inv_cancel₀ hR.ne', ENNReal.ofReal_one, one_mul]

/-- **The bound for a curve of the slice `{t} × ℍ`** with `sinh r > R` from `p`: its length is at least `a(t) R |ω(end) - ω(start)|`. -/
theorem ofReal_mul_enorm_hypDir_le_arcLength [FiniteDimensional ℝ V] (p : V) {R : ℝ} (hR : 0 < R) {c : ℝ → J × V} (hc : IsPiecewiseContMDiff (ℝ × V) ∞ (Icc 0 1) c) {t : ℝ}
    (ht : ∀ v ∈ Icc (0 : ℝ) 1, (c v).1.1 = t) (hcR : ∀ v ∈ Icc (0 : ℝ) 1, R < ‖hypTrans (-p) (c v).2‖) :
    ENNReal.ofReal (a t * R * ‖hypDir p (c 1).2 - hypDir p (c 0).2‖) ≤ arcLength (flrwMetric J (hypMetric V) ha ha0).spaceSpeed c 0 1 := by
  have hat : 0 ≤ a t := by rw [← ht 0 (by simp)]; exact (ha0 _ (c 0).1.2).le
  rw [arcLength_slice hc ht, mul_assoc, ENNReal.ofReal_mul hat, ENNReal.ofReal_mul hR.le, ofReal_norm]
  exact mul_le_mul_right (enorm_hypDir_sub_le p hR (hc.comp_contMDiffOn ordConnected_Icc (O := univ) contMDiff_snd.contMDiffOn (mapsTo_univ _ _)) hcR) _

end WarpedProduct

end Lorentz
