import Lorentz.MinkowskiInextendible.Curves
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Great circles, and the point at a fraction of the shortest arc

Programme target T-lor-warped-sphere-homotopy (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), part 1: linear algebra in a real inner product space `V`.
**No label is marked.**

* `greatCircle p e θ = cos θ p + sin θ e`, for unit vectors `p ⊥ e`: of norm 1, analytic in `θ`, `|greatCircle p e θ - greatCircle p e θ'| ≤ |θ - θ'|`;
  `exists_eq_greatCircle`: every unit `q` is `greatCircle p e (angle p q)` for some such `e`, in dimension `≥ 2`.
* `slerp p q s`: the point at the fraction `s` of the shortest arc from `p` to `q`, `exp_p(s exp_p⁻¹(q))` in Sbierski 1507.00601, Steps 2.3 and 2.4 of the proof of
  Proposition 4.12. It is continuous in `(q, s)` where `q ≠ -p`, `q = p` included (`continuousAt_slerp`), and `slerp p (greatCircle p e φ) s = greatCircle p e (s φ)`, `0 ≤ φ < π`.
* `interval_induction`: a property of intervals that passes to two adjacent ones, and holds on each side of each point, holds for `[a, b]`; the operations on
  `IsPiecewiseContMDiff` that follow.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module InnerProductGeometry
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

/-! ### Properties of intervals -/

/-- A property of intervals that passes to the union of two adjacent ones, and that holds for the small intervals on each side of each point of `[a, b]`, holds for `[a, b]`. -/
theorem interval_induction {Q : ℝ → ℝ → Prop} {a b : ℝ} (hab : a < b) (hglue : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b → Q x y → Q y z → Q x z)
    (hl : ∀ t ∈ Ioc a b, ∃ x ∈ Ico a t, ∀ y ∈ Ico x t, Q y t) (hr : ∀ t ∈ Ico a b, ∃ x ∈ Ioc t b, ∀ y ∈ Ioc t x, Q t y) : Q a b := by
  set A : Set ℝ := {x ∈ Icc a b | x = a ∨ Q a x} with hA
  have haA : a ∈ A := ⟨left_mem_Icc.2 hab.le, .inl rfl⟩
  have hbdd : BddAbove A := ⟨b, fun x hx ↦ hx.1.2⟩
  set s := sSup A with hs
  have has : a ≤ s := le_csSup hbdd haA
  have hsb : s ≤ b := csSup_le ⟨a, haA⟩ fun x hx ↦ hx.1.2
  have hsA : s ∈ A := by
    rcases has.eq_or_lt with h1 | h1
    · rw [← h1]; exact haA
    obtain ⟨x, hx, hQ⟩ := hl s ⟨h1, hsb⟩
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨a, haA⟩ (show x < sSup A from hx.2)
    rcases (le_csSup hbdd hy).eq_or_lt with h2 | h2
    · have h3 : y = s := h2
      exact h3 ▸ hy
    · refine ⟨⟨has, hsb⟩, .inr ?_⟩
      rcases hy.2 with h3 | h3
      · exact h3 ▸ hQ y ⟨hxy.le, h2⟩
      · rcases hy.1.1.eq_or_lt with h4 | h4
        · exact h4 ▸ hQ y ⟨hxy.le, h2⟩
        · exact hglue a y s le_rfl h4 h2 hsb h3 (hQ y ⟨hxy.le, h2⟩)
  rcases hsb.eq_or_lt with h1 | h1
  · rcases hsA.2 with h2 | h2
    · exact absurd (h2.symm.trans h1) hab.ne
    · exact h1 ▸ h2
  · obtain ⟨x, hx, hQ⟩ := hr s ⟨has, h1⟩
    have h2 : x ∈ A := by
      refine ⟨⟨has.trans hx.1.le, hx.2⟩, .inr ?_⟩
      have h3 := hQ x ⟨hx.1, le_rfl⟩
      rcases has.eq_or_lt with h4 | h4
      · rwa [← h4] at h3
      · exact hglue a s x le_rfl h4 hx.1 hx.2 (hsA.2.resolve_left h4.ne') h3
    exact absurd (le_csSup hbdd h2) (not_le.2 hx.1)

section Piecewise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {n : ℕ∞ω} {c c' : ℝ → M} {a b d : ℝ}

theorem isPiecewiseContMDiff_Icc_of_contMDiffOn (h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc a b)) : IsPiecewiseContMDiff E n (Icc a b) c :=
  ⟨fun _ ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, h.mono (Icc_subset_Icc hr.1 ht.2)⟩, fun _ ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, h.mono (Icc_subset_Icc ht.1 hr.2)⟩⟩

theorem IsPiecewiseContMDiff.congr_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) (h : IsPiecewiseContMDiff E n I c) (heq : EqOn c' c I) : IsPiecewiseContMDiff E n I c' :=
  ⟨fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ h1 ↦ ⟨h1.1, h1.2.congr fun _ hx ↦ heq (hI.out hr ht ⟨h1.1.1.trans hx.1, hx.2⟩)⟩,
    fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ h1 ↦ ⟨h1.1, h1.2.congr fun _ hx ↦ heq (hI.out ht hr ⟨hx.1, hx.2.trans h1.1.2⟩)⟩⟩

/-- Two pieces side by side. -/
theorem IsPiecewiseContMDiff.union (h : IsPiecewiseContMDiff E n (Icc a b) c) (h' : IsPiecewiseContMDiff E n (Icc b d) c) (hab : a ≤ b) (hbd : b ≤ d) :
    IsPiecewiseContMDiff E n (Icc a d) c := by
  constructor
  · intro t ht r hr hrt
    rcases le_or_gt t b with h1 | h1
    · exact h.left t ⟨ht.1, h1⟩ r ⟨hr.1, hrt.le.trans h1⟩ hrt
    · obtain ⟨x, hx, h2⟩ := h'.left t ⟨h1.le, ht.2⟩ (max r b) ⟨le_max_right _ _, max_le hr.2 hbd⟩ (max_lt hrt h1)
      exact ⟨x, ⟨(le_max_left _ _).trans hx.1, hx.2⟩, h2⟩
  · intro t ht r hr hrt
    rcases lt_or_ge t b with h1 | h1
    · obtain ⟨x, hx, h2⟩ := h.right t ⟨ht.1, h1.le⟩ (min r b) ⟨le_min hr.1 hab, min_le_right _ _⟩ (lt_min hrt h1)
      exact ⟨x, ⟨hx.1, hx.2.trans (min_le_left _ _)⟩, h2⟩
    · exact h'.right t ⟨h1, ht.2⟩ r ⟨h1.trans hrt.le, hr.2⟩ hrt

/-- The image by a map of class C^n on a set that contains the values. -/
theorem IsPiecewiseContMDiff.map_contMDiffOn {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M']
    {ψ : M → M'} {U : Set M} (h : IsPiecewiseContMDiff E n (Icc a b) c) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') n ψ U) (hU : MapsTo c (Icc a b) U) :
    IsPiecewiseContMDiff E' n (Icc a b) fun t ↦ ψ (c t) :=
  ⟨fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ h1 ↦ ⟨h1.1, hψ.comp h1.2 fun _ hx ↦ hU ⟨hr.1.trans (h1.1.1.trans hx.1), hx.2.trans ht.2⟩⟩,
    fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ h1 ↦ ⟨h1.1, hψ.comp h1.2 fun _ hx ↦ hU ⟨ht.1.trans hx.1, hx.2.trans (h1.1.2.trans hr.2)⟩⟩⟩

/-- Two curves with values in vector spaces, piecewise of class C^n, side by side. -/
theorem IsPiecewiseContMDiff.prodMk {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : ℝ → E} {k : ℝ → E'}
    (h : IsPiecewiseContMDiff E n (Icc a b) f) (h' : IsPiecewiseContMDiff E' n (Icc a b) k) : IsPiecewiseContMDiff (E × E') n (Icc a b) fun t ↦ (f t, k t) := by
  constructor
  · intro t ht r hr hrt
    obtain ⟨x, hx, h1⟩ := h.left t ht r hr hrt
    obtain ⟨y, hy, h2⟩ := h'.left t ht r hr hrt
    refine ⟨max x y, ⟨hx.1.trans (le_max_left _ _), max_lt hx.2 hy.2⟩, contMDiffOn_iff_contDiffOn.2 ?_⟩
    exact ((contMDiffOn_iff_contDiffOn.1 h1).mono (Icc_subset_Icc (le_max_left _ _) le_rfl)).prodMk
      ((contMDiffOn_iff_contDiffOn.1 h2).mono (Icc_subset_Icc (le_max_right _ _) le_rfl))
  · intro t ht r hr hrt
    obtain ⟨x, hx, h1⟩ := h.right t ht r hr hrt
    obtain ⟨y, hy, h2⟩ := h'.right t ht r hr hrt
    refine ⟨min x y, ⟨lt_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩, contMDiffOn_iff_contDiffOn.2 ?_⟩
    exact ((contMDiffOn_iff_contDiffOn.1 h1).mono (Icc_subset_Icc le_rfl (min_le_left _ _))).prodMk
      ((contMDiffOn_iff_contDiffOn.1 h2).mono (Icc_subset_Icc le_rfl (min_le_right _ _)))

end Piecewise

/-! ### Great circles -/

section Circle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The great circle through `p` with initial direction `e`**: `θ ↦ cos θ p + sin θ e`. -/
def greatCircle (p e : V) (θ : ℝ) : V := Real.cos θ • p + Real.sin θ • e

variable {p e q : V}

@[simp] theorem greatCircle_zero : greatCircle p e 0 = p := by simp [greatCircle]

@[simp] theorem greatCircle_pi : greatCircle p e Real.pi = -p := by simp [greatCircle]

theorem contDiff_greatCircle {n : ℕ∞ω} : ContDiff ℝ n (greatCircle p e) :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem hasDerivAt_greatCircle (θ : ℝ) : HasDerivAt (greatCircle p e) (-Real.sin θ • p + Real.cos θ • e) θ :=
  ((Real.hasDerivAt_cos θ).smul_const p).add ((Real.hasDerivAt_sin θ).smul_const e)

theorem inner_greatCircle (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hpe : inner ℝ p e = 0) (θ θ' : ℝ) :
    inner ℝ (greatCircle p e θ) (greatCircle p e θ') = Real.cos (θ - θ') := by
  have hep : inner ℝ e p = 0 := by rw [real_inner_comm, hpe]
  simp only [greatCircle, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hp, he, hpe, hep, Real.cos_sub]
  ring

theorem norm_greatCircle (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hpe : inner ℝ p e = 0) (θ : ℝ) : ‖greatCircle p e θ‖ = 1 := by
  have h1 := inner_greatCircle hp he hpe θ θ
  rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- The derivative of a great circle is a unit vector. -/
theorem norm_deriv_greatCircle (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hpe : inner ℝ p e = 0) (θ : ℝ) : ‖-Real.sin θ • p + Real.cos θ • e‖ = 1 := by
  have h1 := norm_greatCircle hp he hpe (θ + Real.pi / 2)
  rwa [greatCircle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h1

theorem norm_sub_sq_of_unit (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : ‖p - q‖ ^ 2 = 2 - 2 * inner ℝ p q := by
  rw [norm_sub_sq_real, hp, hq]; ring

/-- The chord is at most the arc. -/
theorem norm_greatCircle_sub_le (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hpe : inner ℝ p e = 0) (θ θ' : ℝ) :
    ‖greatCircle p e θ - greatCircle p e θ'‖ ≤ |θ - θ'| := by
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [norm_sub_sq_of_unit (norm_greatCircle hp he hpe θ) (norm_greatCircle hp he hpe θ'), inner_greatCircle hp he hpe, sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ - θ')]

theorem angle_greatCircle (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hpe : inner ℝ p e = 0) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) : angle p (greatCircle p e θ) = θ := by
  have h2 := inner_greatCircle hp he hpe 0 θ
  rw [greatCircle_zero, zero_sub, Real.cos_neg] at h2
  rw [angle, h2, hp, norm_greatCircle hp he hpe, mul_one, div_one, Real.arccos_cos h0 h1]

theorem cos_angle_of_unit (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : Real.cos (angle p q) = inner ℝ p q := by
  rw [cos_angle, hp, hq, mul_one, div_one]

/-- In dimension `≥ 2` a vector has a unit vector orthogonal to it. -/
theorem exists_unit_orthogonal [FiniteDimensional ℝ V] (hV : 2 ≤ finrank ℝ V) (p : V) : ∃ e : V, ‖e‖ = 1 ∧ inner ℝ p e = 0 := by
  have h1 : (ℝ ∙ p)ᗮ ≠ ⊥ := by
    intro h
    have h2 := (ℝ ∙ p).finrank_add_finrank_orthogonal
    rw [h, finrank_bot] at h2
    have h3 := finrank_span_le_card (R := ℝ) ({p} : Set V)
    simp only [toFinset_singleton, Finset.card_singleton] at h3
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm (𝕜 := ℝ) hx0, ?_⟩
  rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hx, mul_zero]

/-- **Every unit vector `q` is on a great circle through `p`, at the angle of `p` and `q`.** The direction `e` is unique when `q ≠ ±p`; it is any one when `q = ±p`. -/
theorem exists_eq_greatCircle [FiniteDimensional ℝ V] (hV : 2 ≤ finrank ℝ V) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ∃ e : V, ‖e‖ = 1 ∧ inner ℝ p e = 0 ∧ q = greatCircle p e (angle p q) := by
  set x := q - (inner ℝ p q : ℝ) • p with hx
  have hpx : inner ℝ p x = 0 := by
    rw [hx, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]; ring
  have hq' : q = Real.cos (angle p q) • p + x := by rw [cos_angle_of_unit hp hq, hx]; abel
  have hxn : ‖x‖ = Real.sin (angle p q) := by
    have h1 : ‖x‖ ^ 2 = Real.sin (angle p q) ^ 2 := by
      rw [Real.sin_sq, cos_angle_of_unit hp hq, hx, norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, hp, hq, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (sin_angle_nonneg _ _)).1 h1
  by_cases h0 : x = 0
  · obtain ⟨e, he, hpe⟩ := exists_unit_orthogonal hV p
    refine ⟨e, he, hpe, ?_⟩
    rw [greatCircle, ← hxn, h0, norm_zero, zero_smul, add_zero]
    rwa [h0, add_zero] at hq'
  · refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm (𝕜 := ℝ) h0, by rw [real_inner_smul_right, hpx, mul_zero], ?_⟩
    rw [greatCircle, ← hxn, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
    exact hq'

/-! ### The point at a fraction of the arc -/

/-- **The point at the fraction `s` of the shortest arc from `p` to `q`**, for unit vectors `q ≠ -p`: `exp_p(s exp_p⁻¹(q))` on the unit sphere. The formula
`(sin((1 - s) φ) p + sin(s φ) q) / sin φ`, `φ` the angle of `p` and `q`, is written with `sinc`, to be continuous at `q = p`. -/
def slerp (p q : V) (s : ℝ) : V :=
  ((1 - s) * Real.sinc ((1 - s) * angle p q) / Real.sinc (angle p q)) • p + (s * Real.sinc (s * angle p q) / Real.sinc (angle p q)) • q

theorem sinc_mul_self (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases h : x = 0
  · simp [h]
  · rw [Real.sinc_of_ne_zero h, mul_div_cancel₀ _ h]

theorem sinc_pos_of_lt_pi {x : ℝ} (h0 : 0 ≤ x) (h1 : x < Real.pi) : 0 < Real.sinc x := by
  rcases h0.eq_or_lt with h | h
  · simp [← h]
  · rw [Real.sinc_of_ne_zero h.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h h1) h

/-- `slerp` runs along the great circle at constant speed. -/
theorem slerp_greatCircle (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hpe : inner ℝ p e = 0) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < Real.pi) (s : ℝ) :
    slerp p (greatCircle p e φ) s = greatCircle p e (s * φ) := by
  rw [slerp, angle_greatCircle hp he hpe h0 h1.le]
  rcases h0.eq_or_lt with h | h
  · simp only [← h, mul_zero, Real.sinc_zero, greatCircle_zero, mul_one, div_one, ← add_smul]
    simp
  · have h2 := Real.sin_pos_of_pos_of_lt_pi h h1
    have h3 : ∀ x : ℝ, x * Real.sinc (x * φ) / Real.sinc φ = Real.sin (x * φ) / Real.sin φ := fun x ↦ by
      have h4 := sinc_mul_self (x * φ)
      have h5 := sinc_mul_self φ
      have h6 := (sinc_pos_of_lt_pi h0 h1).ne'
      rw [← h4, ← h5]
      field_simp
    rw [h3, h3, greatCircle, greatCircle, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    congr 2
    · rw [show (1 - s) * φ = φ - s * φ by ring, Real.sin_sub]
      field_simp
      ring
    · field_simp

theorem angle_lt_pi (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : q ≠ -p) : angle p q < Real.pi := by
  refine lt_of_le_of_ne (angle_le_pi p q) fun h1 ↦ h ?_
  have h2 := cos_angle_of_unit hp hq
  rw [h1, Real.cos_pi] at h2
  rw [(inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ) hp hq).1 h2.symm, neg_neg]

/-- `slerp` is continuous in the end point and the fraction, away from `-p`. -/
theorem continuousAt_slerp (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : q ≠ -p) (s : ℝ) : ContinuousAt (fun z : V × ℝ ↦ slerp p z.1 z.2) (q, s) := by
  have h1 : ContinuousAt (fun z : V × ℝ ↦ angle p z.1) (q, s) := by
    have h2 : ContinuousAt (fun y : V × V ↦ angle y.1 y.2) (p, q) :=
      continuousAt_angle (by rintro rfl; simp at hp) (by rintro rfl; simp at hq)
    exact h2.comp_of_eq (f := fun z : V × ℝ ↦ (p, z.1)) (by fun_prop) rfl
  have h3 : Real.sinc (angle p q) ≠ 0 := (sinc_pos_of_lt_pi (angle_nonneg _ _) (angle_lt_pi hp hq h)).ne'
  have h4 : ContinuousAt (fun z : V × ℝ ↦ z.2) (q, s) := continuousAt_snd
  have hsc := Real.continuous_sinc
  have h5 : ContinuousAt (fun z : V × ℝ ↦ Real.sinc (angle p z.1)) (q, s) := hsc.continuousAt.comp h1
  have h6 : ContinuousAt (fun z : V × ℝ ↦ Real.sinc ((1 - z.2) * angle p z.1)) (q, s) :=
    hsc.continuousAt.comp (f := fun z : V × ℝ ↦ (1 - z.2) * angle p z.1) ((continuousAt_const.sub h4).mul h1)
  have h7 : ContinuousAt (fun z : V × ℝ ↦ Real.sinc (z.2 * angle p z.1)) (q, s) :=
    hsc.continuousAt.comp (f := fun z : V × ℝ ↦ z.2 * angle p z.1) (h4.mul h1)
  exact ((((continuousAt_const.sub h4).mul h6).div h5 h3).smul continuousAt_const).add (((h4.mul h7).div h5 h3).smul continuousAt_fst)

theorem slerp_self (hp : ‖p‖ = 1) (s : ℝ) : slerp p p s = p := by
  rw [slerp, angle_self (by rintro rfl; simp at hp)]
  simp only [mul_zero, Real.sinc_zero, mul_one, div_one, ← add_smul]
  simp

theorem slerp_one (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : q ≠ -p) : slerp p q 1 = q := by
  have h3 : Real.sinc (angle p q) ≠ 0 := (sinc_pos_of_lt_pi (angle_nonneg _ _) (angle_lt_pi hp hq h)).ne'
  simp [slerp, h3]

theorem slerp_zero (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : q ≠ -p) : slerp p q 0 = p := by
  have h3 : Real.sinc (angle p q) ≠ 0 := (sinc_pos_of_lt_pi (angle_nonneg _ _) (angle_lt_pi hp hq h)).ne'
  simp [slerp, h3]

end Circle

end Lorentz
