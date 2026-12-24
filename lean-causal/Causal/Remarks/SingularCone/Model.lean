import Causal.Remarks.SingularFlow
import Causal.Model.ConeFieldConstant

/-!
# The causal cones of the models of `E_{≥0}` in `(t, z)`, and their closed hull on the singular line

Target `T-loc-singular-cone-hull`, part (1). No label of ETT is certified; cited: `defi:causal_Ealpha`, `defi:causal_E0` —
`ETT.tex:1336–1347`.

The models are read in `ℝ × ℂ` by `SingularSmooth.modelCoord`: `(t, r e^{2πiθ/κ})` on `E_κ`, `(τ, r e^{iθ})` on `E₀`. For a vector
`(dt, w)` at `(t, z)`, `z ≠ 0`, put `w = (z/|z|)(dr + i r dφ)`.

* `modelCone o z`: the causal vectors. On `E_κ`: `dr² + (κ/2π)² r²dφ² ≤ dt²`, `dt ≥ 0` (`mem_modelCone_massive_iff`). On `E₀`, where the
  metric is `-2dτdr + dr² + r²dθ²`: `dr² + r²dθ² ≤ 2 dτ dr`, `dτ ≥ 0`, `dr ≥ 0` (`mem_modelCone_e0_iff`).
* `modelField o`: the closed cone field with these cones off the line, and `|w| ≤ Λ dt` on it, `Λ = max(1, 2π/κ)` on `E_κ`, `Λ = 2` on
  `E₀` (`slopeOf`).
* **`hull_modelVec`**: `modelField o` is the closed hull, in the sense of Bernard–Suhr, of the causal cones over `{z ≠ 0}`.
  `modelField_isRegular`: it is regular at every point, the line included.

At a point of the line the hull is the union of the limits of the cones in all directions `z/|z| = e`: no convex envelope is needed. On `E₀` the cone
in the direction `e` is the disc of centre `dτ e` and radius `dτ`.

## SCOPE (disclosed)

* The metric of `E₀` is the flat one of DEC-150, not the one printed at `ETT.tex:1330`.
* The hull on the line is computed in the coordinates `(t, z)`. It depends on them, that is on the smooth structure at the line, which the
  regular part does not determine (`Causal.Remarks.SingularCone`, SCOPE).
* The formulas are the definition of `modelCone`; that they are the cones of the flat charts of the models is
  `Causal.Remarks.SingularCone.Flat`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Complex
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Causal

namespace SingularCone

/-- The coordinates `(t, z)`. -/
abbrev V : Type := ℝ × ℂ

/-- The slope of the hull on the singular line: `2` on `E₀`, `max(1, 2π/κ)` on `E_κ`. -/
def slopeOf : Option {κ : ℝ // 0 < κ} → ℝ
  | none => 2
  | some κ => max 1 (2 * Real.pi / κ.1)

theorem slopeOf_pos : ∀ o, 0 < slopeOf o
  | none => two_pos
  | some _ => lt_max_of_lt_left one_pos

/-- `u ↦ Re u + iλ Im u`. -/
def stretch (l : ℝ) (u : ℂ) : ℂ := ⟨u.re, l * u.im⟩

theorem stretch_add (l : ℝ) (u v : ℂ) : stretch l (u + v) = stretch l u + stretch l v :=
  Complex.ext rfl (by simp [stretch, mul_add])

theorem stretch_smul (l k : ℝ) (u : ℂ) : stretch l (k • u) = k • stretch l u :=
  Complex.ext (by simp [stretch]) (by simp [stretch]; ring)

theorem continuous_stretch (l : ℝ) : Continuous (stretch l) := by
  have : stretch l = fun u : ℂ ↦ (u.re : ℂ) + ((l * u.im : ℝ) : ℂ) * I := by
    funext u; apply Complex.ext <;> simp [stretch]
  rw [this]; fun_prop

/-- The linear map whose norm is compared with `dt |z|`. On `E_κ`, `|z| (dr + i (κ/2π) r dφ)`; on `E₀`, `|z| w - dτ z`. -/
def coneForm : Option {κ : ℝ // 0 < κ} → ℂ → V → ℂ
  | none, z, v => (‖z‖ : ℝ) • v.2 - v.1 • z
  | some κ, z, v => stretch (κ.1 / (2 * Real.pi)) (v.2 * conj z)

theorem coneForm_add (o : Option {κ : ℝ // 0 < κ}) (z : ℂ) (v w : V) :
    coneForm o z (v + w) = coneForm o z v + coneForm o z w := by
  rcases o with _ | κ
  · simp only [coneForm, Prod.snd_add, Prod.fst_add, smul_add, add_smul]; abel
  · simp only [coneForm, Prod.snd_add, add_mul, stretch_add]

theorem coneForm_smul (o : Option {κ : ℝ // 0 < κ}) (z : ℂ) (k : ℝ) (v : V) :
    coneForm o z (k • v) = k • coneForm o z v := by
  rcases o with _ | κ
  · simp only [coneForm, Prod.smul_snd, Prod.smul_fst, smul_sub, smul_smul, smul_eq_mul, mul_comm]
  · simp only [coneForm, Prod.smul_snd, smul_mul_assoc, stretch_smul]

@[simp] theorem coneForm_zero_left (o : Option {κ : ℝ // 0 < κ}) (v : V) : coneForm o 0 v = 0 := by
  rcases o with _ | κ
  · simp [coneForm]
  · apply Complex.ext <;> simp [coneForm, stretch]

theorem continuous_coneForm (o : Option {κ : ℝ // 0 < κ}) : Continuous fun q : ℂ × V ↦ coneForm o q.1 q.2 := by
  rcases o with _ | κ
  · simp only [coneForm]; fun_prop
  · simp only [coneForm]
    exact (continuous_stretch _).comp (by fun_prop)

/-- **The causal vectors `(dt, w)` at `(t, z)`**, of the model off the line and of the hull on it. -/
def modelCone (o : Option {κ : ℝ // 0 < κ}) (z : ℂ) : Set V :=
  {v | v ≠ 0 ∧ ‖v.2‖ ≤ slopeOf o * v.1 ∧ ‖coneForm o z v‖ ≤ v.1 * ‖z‖}

variable {o : Option {κ : ℝ // 0 < κ}} {z : ℂ} {v : V}

theorem fst_nonneg_of_slope (h : ‖v.2‖ ≤ slopeOf o * v.1) : 0 ≤ v.1 :=
  nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) (slopeOf_pos o)

theorem fst_pos_of_mem_modelCone (h : v ∈ modelCone o z) : 0 < v.1 := fst_pos_of_slopeClosed (slopeOf_pos o) ⟨h.1, h.2.1⟩

/-- On the line: `|w| ≤ Λ dt`. -/
theorem mem_modelCone_zero_iff : v ∈ modelCone o 0 ↔ v ≠ 0 ∧ ‖v.2‖ ≤ slopeOf o * v.1 := by
  simp [modelCone]

theorem modelCone_isCone (o : Option {κ : ℝ // 0 < κ}) (z : ℂ) : IsCone (modelCone o z) where
  smul k v hk hv := by
    have h1 := (slopeClosed_isCone (F := ℂ) (slopeOf_pos o)).smul hk ⟨hv.1, hv.2.1⟩
    refine ⟨h1.1, h1.2, ?_⟩
    rw [coneForm_smul, norm_smul, Real.norm_of_nonneg hk.le, Prod.smul_fst, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hv.2.2 hk.le
  add v w hv hw := by
    have h1 := (slopeClosed_isCone (F := ℂ) (slopeOf_pos o)).add ⟨hv.1, hv.2.1⟩ ⟨hw.1, hw.2.1⟩
    refine ⟨h1.1, h1.2, ?_⟩
    rw [coneForm_add, Prod.fst_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hv.2.2 hw.2.2)

/-- **The closed cone field of the model `o` in `(t, z)`.** -/
def modelField (o : Option {κ : ℝ // 0 < κ}) : ClosedConeField V V where
  carrier := {p | (p.2 : V) ∈ modelCone o (p.1 : V).2}
  isCone x := modelCone_isCone o x.2
  full_or_regular x := Or.inr ⟨ContinuousLinearMap.fst ℝ ℝ ℂ, fun _ hv ↦ fst_pos_of_mem_modelCone hv⟩
  isClosed := by
    have h1 : Continuous fun p : TangentBundle 𝓘(ℝ, V) V ↦ (p.1 : V) := FiberBundle.continuous_proj _ _
    have h2 := continuous_snd_tangent (V := V)
    have : {p : TangentBundle 𝓘(ℝ, V) V | (p.2 : V) ∈ modelCone o (p.1 : V).2} ∪ zeroVec V V =
        {p | ‖(p.2 : V).2‖ ≤ slopeOf o * (p.2 : V).1} ∩
          {p | ‖coneForm o (p.1 : V).2 (p.2 : V)‖ ≤ (p.2 : V).1 * ‖(p.1 : V).2‖} := by
      ext p
      constructor
      · rintro (h | h)
        · exact h.2
        · have h' : (p.2 : V) = 0 := h
          have h3 := coneForm_smul o (p.1 : V).2 0 0
          rw [zero_smul, zero_smul] at h3
          have h4 : ∀ u : V, u = 0 → ‖u.2‖ ≤ slopeOf o * u.1 ∧ ‖coneForm o (p.1 : V).2 u‖ ≤ u.1 * ‖(p.1 : V).2‖ := by
            rintro _ rfl
            rw [h3]; simp
          exact h4 _ h'
      · intro h
        by_cases h0 : (p.2 : V) = 0
        · exact Or.inr h0
        · exact Or.inl ⟨h0, h⟩
    rw [this]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le ((continuous_coneForm o).comp ((continuous_snd.comp h1).prodMk h2)).norm (by fun_prop))

theorem mem_modelField {p : TangentBundle 𝓘(ℝ, V) V} :
    p ∈ (modelField o).carrier ↔ (p.2 : V) ∈ modelCone o (p.1 : V).2 := Iff.rfl

/-- **The cones are regular at every point**, the singular line included. -/
theorem modelField_isRegular (o : Option {κ : ℝ // 0 < κ}) (x : V) : IsRegularCone (coneAt (modelField o).carrier x) :=
  ⟨ContinuousLinearMap.fst ℝ ℝ ℂ, fun _ hv ↦ fst_pos_of_mem_modelCone hv⟩

variable (o) in
/-- The causal vectors over the complement `{z ≠ 0}` of the singular line. -/
def modelVec : Set (TangentBundle 𝓘(ℝ, V) V) := {p | (p.1 : V).2 ≠ 0 ∧ (p.2 : V) ∈ modelCone o (p.1 : V).2}

/-- The norm of a vector with direction. -/
theorem exists_unit (w : ℂ) : ∃ e : ℂ, ‖e‖ = 1 ∧ w = (‖w‖ : ℝ) • e := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨1, norm_one, by simp⟩
  · refine ⟨(‖w‖)⁻¹ • w, ?_, by rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hw)]⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

/-- **A vector of the hull on the line is causal in some direction `e`**, at every distance from the line. -/
theorem exists_direction (hv : v ∈ modelCone o 0) : ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ s : ℝ, 0 < s → v ∈ modelCone o (s • e) := by
  obtain ⟨h0, h1⟩ := mem_modelCone_zero_iff.1 hv
  obtain ⟨e, he, hw⟩ := exists_unit v.2
  have hdt : 0 ≤ v.1 := fst_nonneg_of_slope h1
  have hee : e * conj e = 1 := by rw [mul_conj, normSq_eq_norm_sq, he]; simp
  rcases o with _ | κ
  · refine ⟨e, he, fun s hs ↦ ⟨h0, h1, ?_⟩⟩
    have h2 : coneForm none (s • e) v = (s * (‖v.2‖ - v.1)) • e := by
      simp only [coneForm, norm_smul, he, Real.norm_of_nonneg hs.le, mul_one]
      conv_lhs => rw [hw]
      rw [smul_smul, smul_smul, ← sub_smul]; ring_nf
    have h3 : ‖v.2‖ ≤ 2 * v.1 := h1
    rw [h2, norm_smul, he, norm_smul, he, mul_one, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg hs.le, abs_mul,
      abs_of_pos hs, mul_comm]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [norm_nonneg v.2], by linarith⟩) hs.le
  · have hκ := κ.2
    have hπ := Real.pi_pos
    set l := κ.1 / (2 * Real.pi) with hl
    have hl0 : 0 < l := by positivity
    have h3 : ‖v.2‖ ≤ max 1 (2 * Real.pi / κ.1) * v.1 := h1
    have hinv : 2 * Real.pi / κ.1 = l⁻¹ := by rw [hl, inv_div]
    rw [hinv] at h3
    rcases le_total 1 l with h4 | h4
    · -- radial
      rw [max_eq_left (inv_le_one_of_one_le₀ h4), one_mul] at h3
      refine ⟨e, he, fun s hs ↦ ⟨h0, h1, ?_⟩⟩
      have h5 : v.2 * conj (s • e) = ((s * ‖v.2‖ : ℝ) : ℂ) := by
        conv_lhs => rw [hw]
        simp only [real_smul, map_mul, conj_ofReal]
        calc (‖v.2‖ : ℂ) * e * ((s : ℂ) * conj e) = (s : ℂ) * ‖v.2‖ * (e * conj e) := by ring
          _ = _ := by rw [hee]; push_cast; ring
      have h6 : coneForm (some κ) (s • e) v = ((s * ‖v.2‖ : ℝ) : ℂ) := by
        simp only [coneForm, h5]
        apply Complex.ext <;> simp [stretch]
      rw [h6, norm_real, Real.norm_of_nonneg (by positivity), norm_smul, he, mul_one, Real.norm_of_nonneg hs.le, mul_comm]
      exact mul_le_mul_of_nonneg_right h3 hs.le
    · -- orthoradial
      rw [max_eq_right ((one_le_inv₀ hl0).2 h4)] at h3
      refine ⟨-I * e, by simp [he], fun s hs ↦ ⟨h0, h1, ?_⟩⟩
      have h5 : v.2 * conj (s • (-I * e)) = ((s * ‖v.2‖ : ℝ) : ℂ) * I := by
        conv_lhs => rw [hw]
        simp only [real_smul, map_mul, map_neg, conj_ofReal, conj_I, neg_neg]
        calc (‖v.2‖ : ℂ) * e * ((s : ℂ) * (I * conj e)) = (s : ℂ) * ‖v.2‖ * I * (e * conj e) := by ring
          _ = _ := by rw [hee]; push_cast; ring
      have h6 : coneForm (some κ) (s • (-I * e)) v = ((l * (s * ‖v.2‖) : ℝ) : ℂ) * I := by
        change stretch l (v.2 * conj (s • (-I * e))) = _
        rw [h5]
        apply Complex.ext <;> simp [stretch]
      have h7 : l * ‖v.2‖ ≤ v.1 := by
        have := mul_le_mul_of_nonneg_left h3 hl0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul] at this
      rw [h6, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity), norm_smul, norm_mul, norm_neg,
        norm_I, he, mul_one, mul_one, Real.norm_of_nonneg hs.le]
      nlinarith

/-- **The closed hull of the causal cones of the regular part.** On the singular line of `E_κ` it is `|w| ≤ max(1, 2π/κ) dt`, on that of
`E₀` it is `|w| ≤ 2 dτ`; elsewhere it is the cone of the model. -/
theorem hull_modelVec (o : Option {κ : ℝ // 0 < κ}) : ClosedConeField.hull (modelVec o) = modelField o := by
  refine ClosedConeField.ext (Subset.antisymm (ClosedConeField.hull_subset fun p hp ↦ hp.2) ?_)
  rintro ⟨⟨t, z⟩, (v : V)⟩ hv
  have hv' : v ∈ modelCone o z := hv
  by_cases hz : z = 0
  · subst hz
    obtain ⟨e, he, hev⟩ := exists_direction hv'
    have he0 : e ≠ 0 := by rintro rfl; simp at he
    -- the same vector, at `(t, s e)`
    have hc : Continuous fun s : ℝ ↦ (⟨((t, s • e) : V), v⟩ : TangentBundle 𝓘(ℝ, V) V) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp
        (by fun_prop : Continuous fun s : ℝ ↦ (((t, s • e) : V), v))
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h1 := (ClosedConeField.hull (modelVec o)).isClosed.mem_of_tendsto ht (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact Or.inl (ClosedConeField.subset_hull _ ⟨smul_ne_zero (ne_of_gt hs) he0, hev s hs⟩))
    rw [zero_smul] at h1
    exact h1.resolve_right hv'.1
  · exact ClosedConeField.subset_hull _ ⟨hz, hv'⟩

/-! ### The cones off the line, written with `dr` and `r dφ` -/

/-- `dr` and `r dφ` for the vector `w` at `z ≠ 0`. -/
theorem re_im_sq (z w : ℂ) : (w * conj z).re ^ 2 + (w * conj z).im ^ 2 = ‖w‖ ^ 2 * ‖z‖ ^ 2 := by
  have h : normSq (w * conj z) = ‖w‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [map_mul, normSq_conj, normSq_eq_norm_sq, normSq_eq_norm_sq]
  rw [← h, normSq_apply]; ring

theorem norm_sq_stretch (l : ℝ) (u : ℂ) : ‖stretch l u‖ ^ 2 = u.re ^ 2 + (l * u.im) ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; simp only [stretch]; ring

theorem norm_coneForm_some_le_iff {κ : {κ : ℝ // 0 < κ}} (hz : z ≠ 0) (h0 : 0 ≤ v.1) : ‖coneForm (some κ) z v‖ ≤ v.1 * ‖z‖ ↔
    ((v.2 * conj z).re / ‖z‖) ^ 2 + (κ.1 / (2 * Real.pi)) ^ 2 * ((v.2 * conj z).im / ‖z‖) ^ 2 ≤ v.1 ^ 2 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  set l := κ.1 / (2 * Real.pi) with hl
  rw [← abs_of_nonneg (norm_nonneg (coneForm (some κ) z v)), ← abs_of_nonneg (mul_nonneg h0 hn.le), ← sq_le_sq]
  change ‖stretch l (v.2 * conj z)‖ ^ 2 ≤ _ ↔ _
  have e : ((v.2 * conj z).re / ‖z‖) ^ 2 + l ^ 2 * ((v.2 * conj z).im / ‖z‖) ^ 2 =
      ((v.2 * conj z).re ^ 2 + (l * (v.2 * conj z).im) ^ 2) / ‖z‖ ^ 2 := by
    rw [div_pow, div_pow]; ring
  rw [norm_sq_stretch, e, div_le_iff₀ (by positivity), mul_pow v.1]

/-- **On `E_κ`**: `dr² + (κ/2π)² (r dφ)² ≤ dt²`, `dt ≥ 0`, where `dr + i r dφ = w z̄/|z|`. -/
theorem mem_modelCone_massive_iff {κ : {κ : ℝ // 0 < κ}} (hz : z ≠ 0) : v ∈ modelCone (some κ) z ↔
    v ≠ 0 ∧ 0 ≤ v.1 ∧ ((v.2 * conj z).re / ‖z‖) ^ 2 + (κ.1 / (2 * Real.pi)) ^ 2 * ((v.2 * conj z).im / ‖z‖) ^ 2 ≤ v.1 ^ 2 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  set l := κ.1 / (2 * Real.pi) with hl
  have hl0 : 0 < l := div_pos κ.2 (by positivity)
  have hinv : 2 * Real.pi / κ.1 = l⁻¹ := by rw [hl, inv_div]
  have key : 0 ≤ v.1 → _ := fun h0 ↦ norm_coneForm_some_le_iff (κ := κ) hz h0
  constructor
  · rintro ⟨h0, h1, h2⟩
    have h3 := fst_nonneg_of_slope h1
    exact ⟨h0, h3, (key h3).1 h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, ?_, (key h1).2 h2⟩
    change ‖v.2‖ ≤ max 1 (2 * Real.pi / κ.1) * v.1
    rw [hinv]
    set μ := max 1 l⁻¹ with hμ
    have h4 : 1 ≤ μ := le_max_left _ _
    have h5 : 1 ≤ μ * l := by
      calc 1 = l⁻¹ * l := (inv_mul_cancel₀ hl0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hl0.le
    have h6 := re_im_sq z v.2
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by linarith) h1) |>.2
    set A := ((v.2 * conj z).re / ‖z‖) ^ 2 with hA
    set B := ((v.2 * conj z).im / ‖z‖) ^ 2 with hB
    have h7 : ‖v.2‖ ^ 2 = A + B := by
      rw [hA, hB, div_pow, div_pow, ← add_div, h6, mul_div_assoc, div_self (by positivity), mul_one]
    have hA0 : 0 ≤ A := sq_nonneg _
    have hB0 : 0 ≤ B := sq_nonneg _
    rw [h7, mul_pow]
    have h8 : A ≤ μ ^ 2 * A := le_mul_of_one_le_left hA0 (one_le_pow₀ h4)
    have h9 : B ≤ μ ^ 2 * (l ^ 2 * B) := by
      rw [← mul_assoc, ← mul_pow]
      exact le_mul_of_one_le_left hB0 (one_le_pow₀ h5)
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg μ)]

theorem norm_sq_coneForm_none (hz : z ≠ 0) : ‖coneForm none z v‖ ^ 2 =
    ‖z‖ ^ 2 * (‖v.2‖ ^ 2 - 2 * v.1 * ((v.2 * conj z).re / ‖z‖)) + (v.1 * ‖z‖) ^ 2 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : ‖z‖ * ((v.2 * conj z).re / ‖z‖) = (v.2 * conj z).re := mul_div_cancel₀ _ hn.ne'
  have h2 : (v.2 * conj z).re = v.2.re * z.re + v.2.im * z.im := by simp
  have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have h4 : ‖v.2‖ ^ 2 = v.2.re ^ 2 + v.2.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have h5 : ‖coneForm none z v‖ ^ 2 = (‖z‖ * v.2.re - v.1 * z.re) ^ 2 + (‖z‖ * v.2.im - v.1 * z.im) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [coneForm, sub_re, sub_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  calc _ = ‖z‖ ^ 2 * (v.2.re ^ 2 + v.2.im ^ 2) - 2 * v.1 * ‖z‖ * (v.2.re * z.re + v.2.im * z.im) +
        v.1 ^ 2 * (z.re ^ 2 + z.im ^ 2) := by rw [h5]; ring
    _ = _ := by rw [← h2, ← h3, ← h4]; linear_combination (2 * v.1 * ‖z‖) * h1

theorem norm_coneForm_none_le_iff (hz : z ≠ 0) (h0 : 0 ≤ v.1) :
    ‖coneForm none z v‖ ≤ v.1 * ‖z‖ ↔ ‖v.2‖ ^ 2 ≤ 2 * v.1 * ((v.2 * conj z).re / ‖z‖) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hsq := norm_sq_coneForm_none (v := v) hz
  rw [← abs_of_nonneg (norm_nonneg (coneForm none z v)), ← abs_of_nonneg (mul_nonneg h0 hn.le), ← sq_le_sq, hsq]
  constructor
  · intro h
    have : ‖z‖ ^ 2 * (‖v.2‖ ^ 2 - 2 * v.1 * ((v.2 * conj z).re / ‖z‖)) ≤ 0 := by linarith
    linarith [nonpos_of_mul_nonpos_right this (by positivity)]
  · intro h
    have : ‖z‖ ^ 2 * (‖v.2‖ ^ 2 - 2 * v.1 * ((v.2 * conj z).re / ‖z‖)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith

/-- **On `E₀`**: `dr² + r²dθ² ≤ 2 dτ dr`, `dτ ≥ 0`, where `dr = Re (w z̄)/|z|` and `dr² + r²dθ² = |w|²`. So `dr ≥ 0`. -/
theorem mem_modelCone_e0_iff (hz : z ≠ 0) : v ∈ modelCone none z ↔
    v ≠ 0 ∧ 0 ≤ v.1 ∧ ‖v.2‖ ^ 2 ≤ 2 * v.1 * ((v.2 * conj z).re / ‖z‖) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have key : 0 ≤ v.1 → _ := fun h0 ↦ norm_coneForm_none_le_iff hz h0
  constructor
  · rintro ⟨h0, h1, h2⟩
    have h3 := fst_nonneg_of_slope h1
    exact ⟨h0, h3, (key h3).1 h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, ?_, (key h1).2 h2⟩
    change ‖v.2‖ ≤ 2 * v.1
    have h4 : (v.2 * conj z).re / ‖z‖ ≤ ‖v.2‖ := by
      rw [div_le_iff₀ hn]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
    rcases (norm_nonneg v.2).eq_or_lt with h5 | h5
    · rw [← h5]; linarith
    · have h6 : ‖v.2‖ * ‖v.2‖ ≤ 2 * v.1 * ‖v.2‖ := by
        have := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ 2 * v.1)
        nlinarith
      exact le_of_mul_le_mul_right h6 h5

/-- Off the line the bound by the slope of the hull is automatic. -/
theorem mem_modelCone_iff_of_ne (hz : z ≠ 0) :
    v ∈ modelCone o z ↔ v ≠ 0 ∧ 0 ≤ v.1 ∧ ‖coneForm o z v‖ ≤ v.1 * ‖z‖ := by
  refine ⟨fun h ↦ ⟨h.1, (fst_pos_of_mem_modelCone h).le, h.2.2⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  rcases o with _ | κ
  · refine (mem_modelCone_e0_iff hz).2 ⟨h0, h1, (norm_coneForm_none_le_iff hz h1).1 h2⟩
  · exact (mem_modelCone_massive_iff hz).2 ⟨h0, h1, (norm_coneForm_some_le_iff hz h1).1 h2⟩

end SingularCone

end Causal
