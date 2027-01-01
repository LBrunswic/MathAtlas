import Lorentz.Osgood.Modulus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Coordinates for a space-like hypersurface and a time-like direction `T`

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`), step 0. **No label is marked.** Linear algebra and calculus on a vector space `E` of finite dimension: no metric, no measure.

`l` is a linear form with `l T = 1`, and `φ` has the differential `l` at `p`. `Frame T l L P`: `L : ℝⁿ → E` is an isomorphism onto `ker l`, and `P` is the projection on `ℝⁿ` along `T`.

* `lens p T L η (s, x) = p + (s - η |x|²) T + L x`: a diffeomorphism of `ℝ × ℝⁿ` onto `E` (`lensInv`, `contDiff_lens`, `hasFDerivAt_lens`). **Its lines `x = const` are lines of `T`, run with speed one**
  (`lens_add`), and **its differential `dlens T L η x` does not depend on `s`.**
* `lensCoef A`: the coefficients `dΦ⁻¹ A(Φ) dΦ⁻ᵀ` in these coordinates, for a field `A` of linear maps from the covectors to the vectors. **`norm_lensCoef_sub_le`**: if `A` has the modulus `C ω` along `T`, and nothing is
  known across `T`, they have the modulus `B² C ω` in `s`, `B` a bound of `dΦ⁻¹`. There is no additional term `|s - s'|`.
* **`exists_lens`**: if `l` is time-like for `A p`, and `A p` is positive on the covectors which vanish on `T`, there is such a chart on a box `|s| ≤ X`, `|x| ≤ X` in a given neighbourhood of `p`, with uniform bounds of Lorentzian
  type, and with `φ < φ(p)` on the part of the box where `s ≤ -X/2`, and where `s ≤ s₀`, `X/2 ≤ |x|`, for some `s₀ > 0`. So the support of a function which is `0` where `φ < φ(p)` is, for `s ≤ s₀`, in the interior of the box.

## SCOPE (disclosed)

* `φ` is differentiable at `p`, and no more. The parabola `η |x|²` has `η = c/X`: the error `o(|y - p|)` is of the first order, and the slope `c` of the hypersurfaces `s = const` in the box is fixed before its size `X`. The function
  `φ - φ(p) + η |y - p|²` is not used: for `φ` of class `C¹` its differential is not better than continuous along `T`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodWavesN

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The space coordinates `x ∈ ℝⁿ`. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- **A frame**: `E = ℝ T ⊕ ker l`, `l T = 1`, with the isomorphism `L : ℝⁿ → ker l`, and `P` the projection on `ℝⁿ` along `T`. -/
structure Frame (T : E) (l : E →L[ℝ] ℝ) (L : Space n →L[ℝ] E) (P : E →L[ℝ] Space n) : Prop where
  l_T : l T = 1
  l_L : ∀ x, l (L x) = 0
  P_T : P T = 0
  P_L : ∀ x, P (L x) = x
  decomp : ∀ y, l y • T + L (P y) = y

theorem exists_frame [FiniteDimensional ℝ E] {T : E} {l : E →L[ℝ] ℝ} (h : l T = 1) :
    ∃ (L : Space (Module.finrank ℝ l.ker) →L[ℝ] E) (P : E →L[ℝ] Space (Module.finrank ℝ l.ker)), Frame T l L P := by
  let e : l.ker ≃L[ℝ] Space (Module.finrank ℝ l.ker) := toEuclidean
  let Q : E →L[ℝ] l.ker := (ContinuousLinearMap.id ℝ E - l.smulRight T).codRestrict l.ker fun y ↦ by simp [h]
  have hQ : ∀ y, (Q y : E) = y - l y • T := fun y ↦ rfl
  refine ⟨l.ker.subtypeL ∘L e.symm, e ∘L Q, h, fun x ↦ (e.symm x).2, ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · have : Q T = 0 := Subtype.ext (by rw [hQ, h]; simp)
    simp [this]
  · have h1 : Q (e.symm x : E) = e.symm x := Subtype.ext (by
      have h0 : l (e.symm x : E) = 0 := (e.symm x).2
      rw [hQ, h0]; simp)
    change e (Q (e.symm x : E)) = x
    rw [h1, e.apply_symm_apply]
  · change l y • T + ((e.symm (e (Q y)) : l.ker) : E) = y
    rw [e.symm_apply_apply, hQ]; abel

/-! ### The chart -/

/-- **The chart** `(s, x) ↦ p + (s - η |x|²) T + L x`. -/
def lens (p T : E) (L : Space n →L[ℝ] E) (η : ℝ) (z : ℝ × Space n) : E := p + ((z.1 - η * ‖z.2‖ ^ 2) • T + L z.2)

/-- Its inverse `y ↦ (l(y - p) + η |P(y - p)|², P(y - p))`. -/
def lensInv (p : E) (l : E →L[ℝ] ℝ) (P : E →L[ℝ] Space n) (η : ℝ) (y : E) : ℝ × Space n := (l (y - p) + η * ‖P (y - p)‖ ^ 2, P (y - p))

/-- The differential of the chart at `(s, x)`. It does not depend on `s`. -/
def dlens (T : E) (L : Space n →L[ℝ] E) (η : ℝ) (x : Space n) : ℝ × Space n →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ (Space n) - (2 * η) • (innerSL ℝ x ∘L ContinuousLinearMap.snd ℝ ℝ (Space n))).smulRight T + L ∘L ContinuousLinearMap.snd ℝ ℝ (Space n)

/-- The inverse of the differential. -/
def dlensInv (l : E →L[ℝ] ℝ) (P : E →L[ℝ] Space n) (η : ℝ) (x : Space n) : E →L[ℝ] ℝ × Space n :=
  (l + (2 * η) • (innerSL ℝ x ∘L P)).prod P

section Chart

variable {p T : E} {l : E →L[ℝ] ℝ} {L : Space n →L[ℝ] E} {P : E →L[ℝ] Space n} {η : ℝ}

theorem dlens_apply (x : Space n) (z : ℝ × Space n) : dlens T L η x z = (z.1 - 2 * η * ⟪x, z.2⟫) • T + L z.2 := by
  simp [dlens]

theorem dlensInv_apply (x : Space n) (y : E) : dlensInv l P η x y = (l y + 2 * η * ⟪x, P y⟫, P y) := by
  simp [dlensInv]

theorem contDiff_lens : ContDiff ℝ ∞ (lens p T L η) := by
  unfold lens
  exact contDiff_const.add (((contDiff_fst.sub (contDiff_const.mul (contDiff_snd.norm_sq ℝ))).smul contDiff_const).add (L.contDiff.comp contDiff_snd))

theorem contDiff_lensInv : ContDiff ℝ ∞ (lensInv p l P η) := by
  unfold lensInv
  have h1 : ContDiff ℝ ∞ fun y : E ↦ y - p := contDiff_id.sub contDiff_const
  exact ((l.contDiff.comp h1).add (contDiff_const.mul ((P.contDiff.comp h1).norm_sq ℝ))).prodMk (P.contDiff.comp h1)

theorem hasFDerivAt_lens (z : ℝ × Space n) : HasFDerivAt (lens p T L η) (dlens T L η z.2) z := by
  have h1 : HasFDerivAt (fun z : ℝ × Space n ↦ ‖z.2‖ ^ 2) (2 • (innerSL ℝ z.2 ∘L ContinuousLinearMap.snd ℝ ℝ (Space n))) z := (hasFDerivAt_snd (p := z)).norm_sq
  have h2 := (((hasFDerivAt_fst (p := z)).sub (h1.const_mul η)).smul_const T).add (L.hasFDerivAt.comp z (hasFDerivAt_snd (p := z)))
  refine (h2.const_add p).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [dlens_apply]
  simp; ring_nf

/-- **The lines `x = const` are lines of `T`, run with speed one.** -/
theorem lens_add (s r : ℝ) (x : Space n) : lens p T L η (s + r, x) = lens p T L η (s, x) + r • T := by
  simp only [lens]; rw [show s + r - η * ‖x‖ ^ 2 = (s - η * ‖x‖ ^ 2) + r by ring, add_smul]; abel

theorem lens_zero : lens p T L η 0 = p := by simp [lens]

variable (hF : Frame T l L P)
include hF

theorem lensInv_lens (z : ℝ × Space n) : lensInv p l P η (lens p T L η z) = z := by
  have h1 : lens p T L η z - p = (z.1 - η * ‖z.2‖ ^ 2) • T + L z.2 := by rw [lens, add_sub_cancel_left]
  have h2 : P (lens p T L η z - p) = z.2 := by rw [h1]; simp [hF.P_T, hF.P_L]
  have h3 : l (lens p T L η z - p) = z.1 - η * ‖z.2‖ ^ 2 := by rw [h1]; simp [hF.l_T, hF.l_L]
  rw [lensInv, h2, h3]; simp

theorem lens_lensInv (y : E) : lens p T L η (lensInv p l P η y) = y := by
  have h := hF.decomp (y - p)
  simp only [lens, lensInv, add_sub_cancel_right]
  rw [h]; abel

theorem dlensInv_dlens (x : Space n) (z : ℝ × Space n) : dlensInv l P η x (dlens T L η x z) = z := by
  have h1 : P (dlens T L η x z) = z.2 := by rw [dlens_apply]; simp [hF.P_T, hF.P_L]
  have h2 : l (dlens T L η x z) = z.1 - 2 * η * ⟪x, z.2⟫ := by rw [dlens_apply]; simp [hF.l_T, hF.l_L]
  rw [dlensInv_apply, h1, h2]; simp

theorem dlens_dlensInv (x : Space n) (y : E) : dlens T L η x (dlensInv l P η x y) = y := by
  rw [dlensInv_apply, dlens_apply]
  simpa using hF.decomp y

/-- The chart as a homeomorphism. -/
def lensHomeo (p : E) (η : ℝ) : ℝ × Space n ≃ₜ E where
  toFun := lens p T L η
  invFun := lensInv p l P η
  left_inv := lensInv_lens hF
  right_inv := lens_lensInv hF
  continuous_toFun := contDiff_lens.continuous
  continuous_invFun := contDiff_lensInv.continuous

end Chart

/-! ### The coefficients -/

/-- **The coefficients in the chart**: `dΦ⁻¹ A(Φ) dΦ⁻ᵀ`, from the covectors of `ℝ × ℝⁿ` to its vectors. -/
def lensCoef (p T : E) (l : E →L[ℝ] ℝ) (L : Space n →L[ℝ] E) (P : E →L[ℝ] Space n) (η : ℝ) (A : E → (E →L[ℝ] ℝ) →L[ℝ] E) (z : ℝ × Space n) :
    (ℝ × Space n →L[ℝ] ℝ) →L[ℝ] ℝ × Space n :=
  dlensInv l P η z.2 ∘L A (lens p T L η z) ∘L (ContinuousLinearMap.compL ℝ E (ℝ × Space n) ℝ).flip (dlensInv l P η z.2)

section Coef

variable {p T : E} {l : E →L[ℝ] ℝ} {L : Space n →L[ℝ] E} {P : E →L[ℝ] Space n} {η : ℝ} {A : E → (E →L[ℝ] ℝ) →L[ℝ] E}

theorem lensCoef_apply (z : ℝ × Space n) (β : ℝ × Space n →L[ℝ] ℝ) :
    lensCoef p T l L P η A z β = dlensInv l P η z.2 (A (lens p T L η z) (β ∘L dlensInv l P η z.2)) := rfl

theorem apply_lensCoef (z : ℝ × Space n) (α β : ℝ × Space n →L[ℝ] ℝ) :
    α (lensCoef p T l L P η A z β) = (α ∘L dlensInv l P η z.2) (A (lens p T L η z) (β ∘L dlensInv l P η z.2)) := rfl

theorem norm_dlensInv_le {x : Space n} {X : ℝ} (hη : 0 ≤ η) (hx : ‖x‖ ≤ X) (h : η * X ≤ 1) : ‖dlensInv l P η x‖ ≤ ‖l‖ + 3 * ‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [dlensInv_apply]
  have h1 := l.le_opNorm y
  have h2 := P.le_opNorm y
  have h3 : |⟪x, P y⟫| ≤ X * (‖P‖ * ‖y‖) := (abs_real_inner_le_norm _ _).trans (mul_le_mul hx h2 (norm_nonneg _) ((norm_nonneg _).trans hx))
  have h4 : 0 ≤ ‖P‖ * ‖y‖ := by positivity
  have h5 : |2 * η * ⟪x, P y⟫| ≤ 2 * (‖P‖ * ‖y‖) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * η)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * η), mul_le_mul_of_nonneg_right h h4]
  have h6 : 0 ≤ ‖l‖ * ‖y‖ := by positivity
  rw [Real.norm_eq_abs] at h1
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    linarith
  · change ‖P y‖ ≤ _
    linarith

/-- **The modulus along `T` is the modulus in `s`**, with the constant multiplied by `B²`, `B` a bound of the inverse differential. -/
theorem norm_lensCoef_sub_le {s r : ℝ} {x : Space n} {B : ℝ} (hB : ‖dlensInv l P η x‖ ≤ B) :
    ‖lensCoef p T l L P η A (s + r, x) - lensCoef p T l L P η A (s, x)‖ ≤ B ^ 2 * ‖A (lens p T L η (s, x) + r • T) - A (lens p T L η (s, x))‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β ↦ ?_
  rw [sub_apply, lensCoef_apply, lensCoef_apply, lens_add, ← map_sub, ← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h1 := ContinuousLinearMap.le_opNorm (A (lens p T L η (s, x) + r • T) - A (lens p T L η (s, x))) (β ∘L dlensInv l P η x)
  have h2 : ‖β ∘L dlensInv l P η x‖ ≤ ‖β‖ * B := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  refine (mul_le_mul hB h3 (norm_nonneg _) hB0).trans_eq ?_
  ring

theorem continuousOn_lensCoef [FiniteDimensional ℝ E] {N : Set E} (hA : ContinuousOn A N) : ContinuousOn (lensCoef p T l L P η A) (lens p T L η ⁻¹' N) := by
  have h1 : Continuous fun z : ℝ × Space n ↦ dlensInv l P η z.2 := by
    refine continuous_clm_apply.2 fun y ↦ ?_
    simp only [dlensInv_apply]
    fun_prop
  refine h1.continuousOn.clm_comp ((hA.comp contDiff_lens.continuous.continuousOn fun z hz ↦ hz).clm_comp ?_)
  exact ((ContinuousLinearMap.compL ℝ E (ℝ × Space n) ℝ).flip.continuous.comp h1).continuousOn

end Coef

/-! ### The box -/

/-- A quadratic form which is positive on a space of finite dimension is bounded below by a multiple of the square of the norm. -/
theorem exists_coercive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {q : V → ℝ} (hq : Continuous q) (h2 : ∀ (c : ℝ) v, q (c • v) = c ^ 2 * q v)
    (hpos : ∀ v, v ≠ 0 → 0 < q v) : ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ q v := by
  have hq0 : q 0 = 0 := by simpa using h2 0 0
  rcases (Metric.sphere (0 : V) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    have : v = 0 := by
      by_contra hv
      have : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      rw [he] at this; exact this
    simp [this, hq0]
  · obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne hq.continuousOn
    have hv₀' : v₀ ≠ 0 := by rintro rfl; simp at hv₀
    refine ⟨q v₀, hpos _ hv₀', fun v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp [hq0]
    have h3 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    have h4 : q v₀ ≤ q (‖v‖⁻¹ • v) := hmin h3
    have h5 : q v = ‖v‖ ^ 2 * q (‖v‖⁻¹ • v) := by
      rw [← h2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
    rw [h5, mul_comm]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The closed box `|s| ≤ X`, `|x| ≤ X`. -/
def box (n : ℕ) (X : ℝ) : Set (ℝ × Space n) := {z | |z.1| ≤ X ∧ ‖z.2‖ ≤ X}

/-- **The chart of the hypersurface.** `φ` has at `p` the differential `l`, `l T = 1`. `A` is continuous on a neighbourhood `N` of `p`, `l` is time-like for `A p`, and `A p` is positive on the covectors which vanish on `T`. Then
for some `η > 0` and some `X > 0`, on the box `|s| ≤ X`, `|x| ≤ X`, which the chart sends into `N`:
the coefficients `A'` are bounded, `A'(ds, ds) ≤ -c`, `A'(b, b) ≥ c |b|²` for the covectors `b` of the space; and `φ < φ(p)` where `s ≤ -X/2`, and where `X/2 ≤ |x|` and `s ≤ s₀`. -/
theorem exists_lens {A : E → (E →L[ℝ] ℝ) →L[ℝ] E} {p T : E} {l : E →L[ℝ] ℝ} {L : Space n →L[ℝ] E} {P : E →L[ℝ] Space n} (hF : Frame T l L P) {N : Set E} (hN : N ∈ 𝓝 p)
    (hA : ContinuousAt A p) (h00 : l (A p l) < 0) (hsp : ∀ b : E →L[ℝ] ℝ, b T = 0 → b ≠ 0 → 0 < b (A p b)) {φ : E → ℝ} (hφ : HasFDerivAt φ l p) :
    ∃ η c X s₀ B M : ℝ, 0 < η ∧ 0 < c ∧ 0 < X ∧ 0 < s₀ ∧ s₀ < X ∧ (∀ z ∈ box n X, lens p T L η z ∈ N) ∧
      (∀ z ∈ box n X, ‖dlensInv l P η z.2‖ ≤ B) ∧ (∀ z ∈ box n X, ‖lensCoef p T l L P η A z‖ ≤ M) ∧
      (∀ z ∈ box n X, ContinuousLinearMap.fst ℝ ℝ (Space n) (lensCoef p T l L P η A z (ContinuousLinearMap.fst ℝ ℝ (Space n))) ≤ -c) ∧
      (∀ z ∈ box n X, ∀ b : Space n →L[ℝ] ℝ, c * ‖b‖ ^ 2 ≤
        (b ∘L ContinuousLinearMap.snd ℝ ℝ (Space n)) (lensCoef p T l L P η A z (b ∘L ContinuousLinearMap.snd ℝ ℝ (Space n)))) ∧
      (∀ z ∈ box n X, z.1 ≤ -(X / 2) → φ (lens p T L η z) < φ p) ∧ (∀ z ∈ box n X, X / 2 ≤ ‖z.2‖ → z.1 ≤ s₀ → φ (lens p T L η z) < φ p) := by
  -- the time
  have ht : ∀ᶠ q : (E →L[ℝ] ℝ) × ((E →L[ℝ] ℝ) →L[ℝ] E) in 𝓝 (l, A p), q.1 (q.2 q.1) < l (A p l) / 2 := by
    have h1 : Continuous fun q : (E →L[ℝ] ℝ) × ((E →L[ℝ] ℝ) →L[ℝ] E) ↦ q.1 (q.2 q.1) := continuous_fst.clm_apply (continuous_snd.clm_apply continuous_fst)
    exact h1.continuousAt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1 ht
  -- the space
  obtain ⟨a, ha, hab⟩ : ∃ a > 0, ∀ b : Space n →L[ℝ] ℝ, a * ‖b‖ ^ 2 ≤ (b ∘L P) (A p (b ∘L P)) := by
    refine exists_coercive ?_ (fun c b ↦ ?_) fun b hb ↦ hsp _ (by simp [hF.P_T]) fun h ↦ hb ?_
    · have h1 : Continuous fun b : Space n →L[ℝ] ℝ ↦ b ∘L P := continuous_id.clm_comp continuous_const
      exact h1.clm_apply (continuous_const.clm_apply h1)
    · have : (c • b) ∘L P = c • (b ∘L P) := rfl
      rw [this, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring
    · ext x
      have := congrArg (fun f : E →L[ℝ] ℝ ↦ f (L x)) h
      simpa [hF.P_L] using this
  -- the slope
  set c₁ : ℝ := min 1 (δ / (4 * (‖P‖ + 1))) with hc₁
  have hP0 := norm_nonneg P
  have hc₁0 : 0 < c₁ := lt_min one_pos (by positivity)
  have hc₁1 : c₁ ≤ 1 := min_le_left _ _
  have hc₁δ : 2 * c₁ * ‖P‖ < δ := by
    have h1 : c₁ * (4 * (‖P‖ + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  -- the error of `φ`
  set K : ℝ := ‖T‖ + ‖L‖ + 1 with hK
  have hK0 : 0 < K := by have := norm_nonneg T; have := norm_nonneg L; linarith
  set κ : ℝ := c₁ / 32 with hκ
  have hκ0 : 0 < κ := by positivity
  have hφ' := (hasFDerivAt_iff_isLittleO.1 hφ).def (show 0 < κ / K by positivity)
  -- the neighbourhood
  set ε : ℝ := min δ (a / (2 * (‖P‖ ^ 2 + 1))) with hε
  have hε0 : 0 < ε := lt_min hδ (by positivity)
  have hAε : ∀ᶠ y in 𝓝 p, ‖A y - A p‖ < ε := by
    have := Metric.continuousAt_iff'.1 hA ε hε0
    simpa only [dist_eq_norm] using this
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((hφ'.and hAε).and (show ∀ᶠ y in 𝓝 p, y ∈ N from hN))
  set X : ℝ := R / (3 * K) with hX
  have hX0 : 0 < X := by positivity
  set η : ℝ := c₁ / X with hη
  have hη0 : 0 < η := by positivity
  have hηX : η * X = c₁ := by rw [hη]; field_simp
  -- the chart on the box
  have hr : ∀ z ∈ box n X, |z.1 - η * ‖z.2‖ ^ 2| ≤ 2 * X := fun z hz ↦ by
    have h1 : 0 ≤ η * ‖z.2‖ ^ 2 := by positivity
    have h2 : η * ‖z.2‖ ^ 2 ≤ X := by
      have : ‖z.2‖ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz.2 2
      calc η * ‖z.2‖ ^ 2 ≤ η * X ^ 2 := mul_le_mul_of_nonneg_left this hη0.le
        _ = c₁ * X := by rw [← hηX]; ring
        _ ≤ X := mul_le_of_le_one_left hX0.le hc₁1
    have h3 := abs_le.1 hz.1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hdist : ∀ z ∈ box n X, ‖lens p T L η z - p‖ ≤ K * (|z.1 - η * ‖z.2‖ ^ 2| + ‖z.2‖) := fun z hz ↦ by
    rw [lens, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := L.le_opNorm z.2
    have h2 := abs_nonneg (z.1 - η * ‖z.2‖ ^ 2)
    have h3 := norm_nonneg z.2
    have h4 := norm_nonneg T
    have h5 := norm_nonneg L
    rw [hK]; nlinarith [mul_nonneg h2 h5, mul_nonneg h3 h4]
  have hnear : ∀ z ∈ box n X, lens p T L η z ∈ Metric.closedBall p R := fun z hz ↦ by
    rw [mem_closedBall_iff_norm]
    refine (hdist z hz).trans ?_
    have h1 : |z.1 - η * ‖z.2‖ ^ 2| + ‖z.2‖ ≤ 3 * X := by linarith [hr z hz, hz.2]
    refine (mul_le_mul_of_nonneg_left h1 hK0.le).trans_eq ?_
    rw [hX]; field_simp
  have hB : ∀ z ∈ box n X, ‖dlensInv l P η z.2‖ ≤ ‖l‖ + 3 * ‖P‖ := fun z hz ↦ norm_dlensInv_le hη0.le hz.2 (hηX.trans_le hc₁1)
  -- the sign of `φ - φ(p)`
  have hsign : ∀ z ∈ box n X, z.1 - η * ‖z.2‖ ^ 2 < -(3 * κ * X) → φ (lens p T L η z) < φ p := fun z hz h ↦ by
    have h1 := (hball (hnear z hz)).1.1
    have h2 : l (lens p T L η z - p) = z.1 - η * ‖z.2‖ ^ 2 := by
      rw [lens, add_sub_cancel_left]; simp [hF.l_T, hF.l_L]
    rw [h2, Real.norm_eq_abs] at h1
    have h3 : κ / K * ‖lens p T L η z - p‖ ≤ κ * (3 * X) := by
      have h4 : |z.1 - η * ‖z.2‖ ^ 2| + ‖z.2‖ ≤ 3 * X := by linarith [hr z hz, hz.2]
      have h5 := (hdist z hz).trans (mul_le_mul_of_nonneg_left h4 hK0.le)
      refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
      field_simp
    have h4 := (abs_le.1 (h1.trans h3)).2
    linarith
  refine ⟨η, min (-(l (A p l)) / 2) (a / 2), X, c₁ * X / 16, ‖l‖ + 3 * ‖P‖, (‖l‖ + 3 * ‖P‖) * ((‖A p‖ + ε) * (‖l‖ + 3 * ‖P‖)), hη0, lt_min (by linarith) (by linarith), hX0, by positivity, ?_,
    fun z hz ↦ (hball (hnear z hz)).2, hB, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz b ↦ ?_, fun z hz h ↦ ?_, fun z hz h h' ↦ ?_⟩
  · nlinarith
  · have h1 : ‖A (lens p T L η z)‖ ≤ ‖A p‖ + ε := by
      have := norm_le_norm_add_norm_sub' (A (lens p T L η z)) (A p)
      linarith [(hball (hnear z hz)).1.2]
    have hb := hB z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β ↦ ?_
    rw [lensCoef_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h2 := ContinuousLinearMap.le_opNorm (A (lens p T L η z)) (β ∘L dlensInv l P η z.2)
    have h3 : ‖β ∘L dlensInv l P η z.2‖ ≤ ‖β‖ * (‖l‖ + 3 * ‖P‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    have h4 := h2.trans (mul_le_mul h1 h3 (norm_nonneg _) (by positivity))
    refine (mul_le_mul hb h4 (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · rw [apply_lensCoef]
    set l' := ContinuousLinearMap.fst ℝ ℝ (Space n) ∘L dlensInv l P η z.2 with hl'
    have h1 : ‖l' - l‖ ≤ 2 * c₁ * ‖P‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      have h2 : (l' - l) y = 2 * η * ⟪z.2, P y⟫ := by
        rw [sub_apply, hl', ContinuousLinearMap.comp_apply, dlensInv_apply]; simp
      rw [h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * η)]
      have h3 : |⟪z.2, P y⟫| ≤ X * (‖P‖ * ‖y‖) := (abs_real_inner_le_norm _ _).trans (mul_le_mul hz.2 (P.le_opNorm y) (norm_nonneg _) hX0.le)
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      rw [← hηX]; ring
    have h2 := hδt (y := (l', A (lens p T L η z))) (by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt (h1.trans_lt hc₁δ) ((hball (hnear z hz)).1.2.trans_le (min_le_left _ _)))
    have h3 := min_le_left (-(l (A p l)) / 2) (a / 2)
    change l' (A (lens p T L η z) l') ≤ _
    linarith
  · rw [apply_lensCoef]
    have h1 : (b ∘L ContinuousLinearMap.snd ℝ ℝ (Space n)) ∘L dlensInv l P η z.2 = b ∘L P := by
      ext y; simp [dlensInv_apply]
    rw [h1]
    have h2 : |(b ∘L P) ((A (lens p T L η z) - A p) (b ∘L P))| ≤ a / 2 * ‖b‖ ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h3 := ContinuousLinearMap.le_opNorm (A (lens p T L η z) - A p) (b ∘L P)
      have h4 : ‖b ∘L P‖ ≤ ‖b‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      have h5 : ‖A (lens p T L η z) - A p‖ ≤ ε := (hball (hnear z hz)).1.2.le
      have h6 : ε * ‖P‖ ^ 2 ≤ a / 2 := by
        have h7 : ε * (2 * (‖P‖ ^ 2 + 1)) ≤ a := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
        nlinarith
      calc ‖b ∘L P‖ * ‖(A (lens p T L η z) - A p) (b ∘L P)‖ ≤ (‖b‖ * ‖P‖) * (ε * (‖b‖ * ‖P‖)) :=
            mul_le_mul h4 (h3.trans (mul_le_mul h5 h4 (norm_nonneg _) hε0.le)) (norm_nonneg _) (by positivity)
        _ = (ε * ‖P‖ ^ 2) * ‖b‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by positivity)
    rw [sub_apply, map_sub] at h2
    have h3 := hab b
    have h4 := mul_le_mul_of_nonneg_right (min_le_right (-(l (A p l)) / 2) (a / 2)) (sq_nonneg ‖b‖)
    linarith [(abs_le.1 h2).1]
  · refine hsign z hz ?_
    have h1 : 0 ≤ η * ‖z.2‖ ^ 2 := by positivity
    have h2 : 3 * κ * X < X / 2 := by rw [hκ]; nlinarith
    linarith
  · refine hsign z hz ?_
    have h1 : c₁ * X / 4 ≤ η * ‖z.2‖ ^ 2 := by
      have h2 : (X / 2) ^ 2 ≤ ‖z.2‖ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      have h3 := mul_le_mul_of_nonneg_left h2 hη0.le
      have h4 : η * (X / 2) ^ 2 = c₁ * X / 4 := by rw [← hηX]; ring
      linarith
    have h2 : 0 < c₁ * X := by positivity
    have h3 : 3 * κ * X = 3 * (c₁ * X) / 32 := by rw [hκ]; ring
    linarith

end Lorentz.OsgoodWavesN
