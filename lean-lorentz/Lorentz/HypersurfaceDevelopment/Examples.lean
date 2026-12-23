import Lorentz.HypersurfaceDevelopment.Theorems

/-!
# Instances: a curved bounded cap, a surface with a null tangent vector, a segment with its end points

Programme target T-loc-minkowski-hypersurface-development (`programme/roadmap.toml`; layer 3, model `minkowski`). **No label is marked.**

* `openGraph P f`: the map `x ↦ (f(x), x)` on an open `P ⊆ F`; for `f` smooth, a smooth embedding with injective differential.
* **The cap** `t = ‖x‖²/2`, `‖x‖ < 1`, for every finite-dimensional `F`: `cap_isDevelopmentIn`. It is bounded; for `F ≠ 0` it is not closed
  (`cap_not_isClosed`) and lies in no graph of an affine function (`cap_not_affine`); it is a spacelike hypersurface
  (`cap_isSpacelikeHypersurface`).
* **A null tangent vector**: the curve `t = x - x³/3`, `|x| < 1`, of the plane: `nullTangent_isDevelopmentIn`. It is acausal, and its tangent vector
  at `0` is `(1, 1)`, so it is not spacelike (`nullTangent_not_isSpacelikeHypersurface`).
* **An edge**: `{0} × [0, 1]` in the plane is acausal and is a Cauchy surface of no open set (`segment_not_isDevelopmentIn`).

## Hypothesis checklist

| theorem | here |
|---|---|
| `exists_isDevelopmentIn_of_immersion`: a C¹ immersion, dimensions, acausal, contained in `U` | ✓ all proved for the cap and for the curve; `U` any open set that contains them |
| `isOpen_snd_image_of_isTimelikeCauchyOn` | ✓ used for the segment, by contraposition |

## SCOPE (disclosed)

* The null tangent vector is at one point. An acausal curve contains no null segment, so such points cannot fill an interval of it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Graphs over an open set -/

/-- The graph map `x ↦ (f(x), x)` over the open set `P`. -/
def openGraph (P : Opens F) (f : F → ℝ) (x : P) : ℝ × F := (f x, x)

variable {P : Opens F} {f : F → ℝ}

omit [InnerProductSpace ℝ F] in
theorem range_openGraph : range (openGraph P f) = {z | z.2 ∈ (P : Set F) ∧ z.1 = f z.2} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x.2, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨z.2, h1⟩, Prod.ext h2.symm rfl⟩

theorem contMDiff_openGraph (hf : ContDiff ℝ ∞ f) : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) ∞ (openGraph P f) :=
  (contMDiff_iff_contDiff.2 (hf.prodMk contDiff_id)).comp contMDiff_subtype_val

omit [InnerProductSpace ℝ F] in
theorem isEmbedding_openGraph (hf : Continuous f) : IsEmbedding (openGraph P f) := by
  have h : Continuous fun x : F ↦ (f x, x) := hf.prodMk continuous_id
  exact (IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd h).comp .subtypeVal

/-- The differential of the graph map is `v ↦ (df(v), v)`. -/
theorem mfderiv_openGraph {x : P} {L : F →L[ℝ] ℝ} (hf : HasFDerivAt f L x) (v : F) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (openGraph P f) x v : ℝ × F) = (L v, v) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun y : F ↦ (f y, y)) x (L.prod (.id ℝ F)) :=
    (hf.prodMk (hasFDerivAt_id (x : F))).hasMFDerivAt
  have h2 := (h1.comp x ((contMDiff_subtype_val (I := 𝓘(ℝ, F)) (n := 1) (U := P)).mdifferentiable one_ne_zero x).hasMFDerivAt).mfderiv
  have h3 : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : P → F) x v : F) = v := mfderiv_opens_val P x v
  change (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) ((fun y : F ↦ (f y, y)) ∘ Subtype.val) x v : ℝ × F) = _
  rw [h2]
  change (L.prod (.id ℝ F)) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : P → F) x v : F) = _
  rw [h3]; rfl

theorem mfderiv_openGraph_injective (hf : Differentiable ℝ f) (x : P) :
    Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (openGraph P f) x) := fun v w h ↦ by
  have h1 := mfderiv_openGraph (hf x).hasFDerivAt v
  have h2 := mfderiv_openGraph (hf x).hasFDerivAt w
  exact congrArg Prod.snd (h1.symm.trans (h.trans h2))

/-- **The graph over an open set of a smooth function with `|f(x) - f(y)| < ‖x - y‖`** has a development in every open `U` that contains it. -/
theorem openGraph_isDevelopmentIn [FiniteDimensional ℝ F] (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∈ (P : Set F), ∀ y ∈ (P : Set F), x ≠ y → |f x - f y| < ‖x - y‖) {U : Opens (ℝ × F)} (hU : range (openGraph P f) ⊆ U) :
    ∃ W, Minkowski.IsDevelopmentIn (range (openGraph P f)) U W :=
  exists_isDevelopmentIn_of_immersion ((contMDiff_openGraph hf).of_le (by exact_mod_cast le_top))
    (mfderiv_openGraph_injective (hf.differentiable (by simp))) (by rw [finrank_prod, finrank_self, add_comm])
    (by rw [range_openGraph]; exact isAcausal_graph_of_strict hs) hU

/-! ### The cap -/

variable (F) in
/-- The open unit ball of `F`. -/
def openUnitBall : Opens F := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

variable (F) in
/-- The cap `t = ‖x‖²/2`, `‖x‖ < 1`. -/
def cap : Set (ℝ × F) := range (openGraph (openUnitBall F) fun x ↦ ‖x‖ ^ 2 / 2)

omit [InnerProductSpace ℝ F] in
theorem mem_cap {z : ℝ × F} : z ∈ cap F ↔ ‖z.2‖ < 1 ∧ z.1 = ‖z.2‖ ^ 2 / 2 := by
  rw [cap, range_openGraph]
  exact and_congr_left fun _ ↦ mem_ball_zero_iff

theorem contDiff_cap : ContDiff ℝ ∞ fun x : F ↦ ‖x‖ ^ 2 / 2 := (contDiff_norm_sq ℝ).div_const 2

omit [InnerProductSpace ℝ F] in
theorem cap_strict : ∀ x ∈ (openUnitBall F : Set F), ∀ y ∈ (openUnitBall F : Set F), x ≠ y → |‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2| < ‖x - y‖ := by
  intro x hx y hy hne
  have hx : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  have hy : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
  have h1 := abs_norm_sub_norm_le x y
  have h2 : |‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2| = |‖x‖ - ‖y‖| * ((‖x‖ + ‖y‖) / 2) := by
    rw [← abs_of_nonneg (show 0 ≤ (‖x‖ + ‖y‖) / 2 by positivity), ← abs_mul]
    congr 1; ring
  have h3 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [h2]
  calc _ ≤ ‖x - y‖ * ((‖x‖ + ‖y‖) / 2) := by gcongr
    _ < ‖x - y‖ * 1 := by gcongr; linarith
    _ = _ := mul_one _

/-- **The cap has a development in every open set that contains it.** -/
theorem cap_isDevelopmentIn [FiniteDimensional ℝ F] {U : Opens (ℝ × F)} (hU : cap F ⊆ U) : ∃ W, Minkowski.IsDevelopmentIn (cap F) U W :=
  openGraph_isDevelopmentIn contDiff_cap cap_strict hU

/-- In particular in its neighbourhood `|t - ‖x‖²/2| < ε`. -/
theorem cap_isDevelopmentIn_thin [FiniteDimensional ℝ F] {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Opens (ℝ × F), Minkowski.IsDevelopmentIn (cap F) ⟨{z | |z.1 - ‖z.2‖ ^ 2 / 2| < ε}, isOpen_lt (by fun_prop) continuous_const⟩ W :=
  cap_isDevelopmentIn fun z hz ↦ by
    change |z.1 - ‖z.2‖ ^ 2 / 2| < ε
    rw [(mem_cap.1 hz).2, sub_self, abs_zero]; exact hε

omit [InnerProductSpace ℝ F] in
theorem cap_isBounded : Bornology.IsBounded (cap F) := by
  refine (Metric.isBounded_ball (x := (0 : ℝ × F)) (r := 1)).subset fun z hz ↦ ?_
  obtain ⟨h1, h2⟩ := mem_cap.1 hz
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, h2, Real.norm_of_nonneg (by positivity)]
  exact ⟨by nlinarith [norm_nonneg z.2], h1⟩

theorem cap_not_isClosed [Nontrivial F] : ¬ IsClosed (cap F) := fun h ↦ by
  obtain ⟨e, he⟩ := exists_norm_eq F zero_le_one
  have h1 : Tendsto (fun s : ℝ ↦ (‖s • e‖ ^ 2 / 2, s • e)) (𝓝[<] 1) (𝓝 (‖(1 : ℝ) • e‖ ^ 2 / 2, (1 : ℝ) • e)) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ s : ℝ in 𝓝[<] 1, (‖s • e‖ ^ 2 / 2, s • e) ∈ cap F := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs hs0
    refine mem_cap.2 ⟨?_, rfl⟩
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (le_of_lt hs0)]; exact hs
  have h3 := (mem_cap.1 (h.mem_of_tendsto h1 h2)).1
  rw [one_smul, he] at h3
  exact lt_irrefl _ h3

/-- The cap is curved: it lies in the graph of no affine function. -/
theorem cap_not_affine [Nontrivial F] (L : F →ₗ[ℝ] ℝ) (b : ℝ) : ¬ cap F ⊆ {z | z.1 = L z.2 + b} := fun h ↦ by
  obtain ⟨e, he⟩ := exists_norm_eq F (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h0 := h (mem_cap.2 ⟨by simp, rfl⟩ : (‖(0 : F)‖ ^ 2 / 2, (0 : F)) ∈ cap F)
  have h1 := h (mem_cap.2 ⟨by rw [he]; norm_num, rfl⟩ : (‖e‖ ^ 2 / 2, e) ∈ cap F)
  have h2 := h (mem_cap.2 ⟨by rw [norm_neg, he]; norm_num, rfl⟩ : (‖-e‖ ^ 2 / 2, -e) ∈ cap F)
  simp only [mem_setOf_eq, map_neg, norm_neg, he, map_zero, norm_zero] at h0 h1 h2
  linarith

/-- The cap is a spacelike hypersurface. -/
theorem cap_isSpacelikeHypersurface [FiniteDimensional ℝ F] : (minkowski F).IsSpacelikeHypersurface F (openGraph (openUnitBall F) fun x ↦ ‖x‖ ^ 2 / 2) where
  contMDiff := (contMDiff_openGraph contDiff_cap).of_le (by exact_mod_cast le_top)
  injective := (isEmbedding_openGraph (by fun_prop)).injective
  finrank_add_one := by rw [finrank_prod, finrank_self, add_comm]
  val_pos x v hv := by
    obtain ⟨w, hw⟩ : ∃ w : F, w = v := ⟨v, rfl⟩
    have hd : HasFDerivAt (fun x : F ↦ ‖x‖ ^ 2 / 2) (innerSL ℝ (x : F)) x := by
      have := ((hasStrictFDerivAt_norm_sq (x : F)).hasFDerivAt).const_smul (1 / 2 : ℝ)
      refine (this.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
      · ext y; simp
      · simp; ring
    have h1 := mfderiv_openGraph (P := openUnitBall F) hd w
    have hx : ‖(x : F)‖ < 1 := mem_ball_zero_iff.1 x.2
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (hw ▸ hv)
    have key : 0 < minkowskiForm F (innerSL ℝ (x : F) w, w) (innerSL ℝ (x : F) w, w) := by
      have h2 := abs_real_inner_le_norm (x : F) w
      have h3 : |inner ℝ (x : F) w| < ‖w‖ := h2.trans_lt (by nlinarith)
      have h4 := sq_lt_sq' (abs_lt.1 h3).1 (abs_lt.1 h3).2
      simp only [minkowskiForm_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
      linarith
    subst hw
    rw [← h1] at key
    exact key

/-! ### A null tangent vector -/

/-- The curve `t = x - x³/3`, `|x| < 1`, of the Minkowski plane. -/
def nullTangent : openUnitBall ℝ → ℝ × ℝ := openGraph (openUnitBall ℝ) fun x ↦ x - x ^ 3 / 3

theorem nullTangent_strict : ∀ x ∈ (openUnitBall ℝ : Set ℝ), ∀ y ∈ (openUnitBall ℝ : Set ℝ), x ≠ y →
    |x - x ^ 3 / 3 - (y - y ^ 3 / 3)| < ‖x - y‖ := by
  intro x hx y hy hne
  have hx : |x| < 1 := mem_ball_zero_iff.1 hx
  have hy : |y| < 1 := mem_ball_zero_iff.1 hy
  have hx2 : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 hx
  have hy2 : y ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one y).2 hy
  have h1 : x - x ^ 3 / 3 - (y - y ^ 3 / 3) = (x - y) * (1 - (x ^ 2 + x * y + y ^ 2) / 3) := by ring
  have h2 : 0 < x ^ 2 + x * y + y ^ 2 := by
    have h3 : 0 < (x - y) ^ 2 := by positivity [sub_ne_zero.2 hne]
    nlinarith [sq_nonneg (x + y)]
  have h4 : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hne)
  rw [h1, abs_mul, Real.norm_eq_abs]
  refine mul_lt_of_lt_one_right h4 (abs_lt.2 ⟨by nlinarith [sq_nonneg (x - y)], by linarith⟩)

theorem nullTangent_isAcausal : (minkowskiTime ℝ).causality.IsAcausal (range nullTangent) := by
  rw [nullTangent, range_openGraph]; exact isAcausal_graph_of_strict nullTangent_strict

/-- **An acausal curve with a null tangent vector has a development in every open set that contains it.** -/
theorem nullTangent_isDevelopmentIn {U : Opens (ℝ × ℝ)} (hU : range nullTangent ⊆ U) :
    ∃ W, Minkowski.IsDevelopmentIn (range nullTangent) U W :=
  openGraph_isDevelopmentIn (by fun_prop) nullTangent_strict hU

/-- The tangent vector of `nullTangent` at `0` is the null vector `(1, 1)`. -/
theorem nullTangent_mfderiv :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) nullTangent ⟨0, Metric.mem_ball_self one_pos⟩ (1 : ℝ) : ℝ × ℝ) = (1, 1) := by
  have h : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3) 1 0 := by
    have := (hasDerivAt_id (0 : ℝ)).sub ((hasDerivAt_pow 3 (0 : ℝ)).div_const 3)
    refine (this.congr_deriv ?_)
    norm_num
  have := mfderiv_openGraph (P := openUnitBall ℝ) (x := ⟨0, Metric.mem_ball_self one_pos⟩) h.hasFDerivAt 1
  refine this.trans ?_
  simp

theorem nullTangent_not_isSpacelikeHypersurface : ¬ (minkowski ℝ).IsSpacelikeHypersurface ℝ nullTangent := fun h ↦ by
  have h1 : 0 < minkowskiForm ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) nullTangent ⟨0, Metric.mem_ball_self one_pos⟩ (1 : ℝ) : ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) nullTangent ⟨0, Metric.mem_ball_self one_pos⟩ (1 : ℝ) : ℝ × ℝ) :=
    h.val_pos ⟨0, Metric.mem_ball_self one_pos⟩ (1 : ℝ) (one_ne_zero (α := ℝ))
  rw [nullTangent_mfderiv] at h1
  simp at h1

/-! ### An edge -/

/-- **The segment `{0} × [0, 1]` is acausal and is a Cauchy surface of no open set**, not even for the timelike curves: it has an edge. -/
theorem segment_not_isDevelopmentIn : (minkowskiTime ℝ).causality.IsAcausal {z : ℝ × ℝ | z.2 ∈ Icc (0 : ℝ) 1 ∧ z.1 = 0} ∧
    (∀ (n : ℕ∞ω) (W : Opens (ℝ × ℝ)), n ≠ 0 → {z : ℝ × ℝ | z.2 ∈ Icc (0 : ℝ) 1 ∧ z.1 = 0} ⊆ W →
      ¬ (minkowskiTime ℝ).IsTimelikeCauchyOn n W {z : ℝ × ℝ | z.2 ∈ Icc (0 : ℝ) 1 ∧ z.1 = 0}) ∧
    ∀ U W, ¬ Minkowski.IsDevelopmentIn {z : ℝ × ℝ | z.2 ∈ Icc (0 : ℝ) 1 ∧ z.1 = 0} U W := by
  have key : ∀ (n : ℕ∞ω) (W : Opens (ℝ × ℝ)), n ≠ 0 → {z : ℝ × ℝ | z.2 ∈ Icc (0 : ℝ) 1 ∧ z.1 = 0} ⊆ W →
      ¬ (minkowskiTime ℝ).IsTimelikeCauchyOn n W {z : ℝ × ℝ | z.2 ∈ Icc (0 : ℝ) 1 ∧ z.1 = 0} := fun n W hn hW h ↦ by
    have h1 := isOpen_snd_image_of_isTimelikeCauchyOn hn hW h
    have h2 : Prod.snd '' {z : ℝ × ℝ | z.2 ∈ Icc (0 : ℝ) 1 ∧ z.1 = 0} = Icc (0 : ℝ) 1 := by
      ext x
      exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz.1, fun hx ↦ ⟨(0, x), ⟨hx, rfl⟩, rfl⟩⟩
    rw [h2] at h1
    have h3 := h1.interior_eq
    rw [interior_Icc] at h3
    exact lt_irrefl (0 : ℝ) (h3.symm ▸ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1) : (0 : ℝ) ∈ Ioo (0 : ℝ) 1).1
  exact ⟨isAcausal_graph_of_strict (f := fun _ ↦ 0) fun x _ y _ h ↦ by
    simpa using sub_ne_zero.2 h, key, fun U W h ↦ key 1 W one_ne_zero h.subset (h.isTimelikeCauchyOn 1 one_ne_zero)⟩

end Lorentz
