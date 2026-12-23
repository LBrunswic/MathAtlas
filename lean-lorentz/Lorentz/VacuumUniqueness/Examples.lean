import Lorentz.VacuumUniqueness.Theorems
import Lorentz.PrintedDefinitions.Examples
import Lorentz.VacuumReduced.Examples

/-!
# Instances of local and global uniqueness: Kasner's metrics and Minkowski space

Target T-loc-vacuum-local-uniqueness (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 4: tests. No label is marked.

`kasner p q r` is `-e^{2s} ds² + e^{2ps} dx² + e^{2qs} dy² + e^{2rs} dz²`, that is `-dt² + t^{2p} dx² + t^{2q} dy² + t^{2r} dz²` with `t = e^s`.

* `Kasner.slice_secondFundamentalForm`: `k̄ = p dx² + q dy² + r dz²` on the slice `s = 0`; there `ḡ = dx² + dy² + dz²` (`Kasner.form_sliceMap`).
  `Kasner.ballData`: these data on a ball, for the exponents of the Ricci-flat metrics.
* **`Kasner.exists_two_developments`**: two GHDs of these data, neither an extension of the other: the double cones `{Λ |s| + ‖y‖ < ρ}` and
  `{Λ |t - 1| + ‖y‖ < ρ}`, one for each time. **`Kasner.instance_two_thirds`**: for the exponents `(2/3, 2/3, -1/3)` both are curved at every point, and Theorem 2.7
  gives a common extension, isometric to neither as a development of the data.
* `Kasner.not_exists_isometry_of_ne`: the same `ḡ` with another `k̄` gives no isometry.
* `minkowskiGHD_isMGHD_of_uniqueness`: **Minkowski space is the maximal GHD of the flat data**, with nothing cited, and
  `minkowski_vacuum_isUniversal_of_uniqueness`. `minkowskiGHD_halfSpace_exists_larger`: Theorem 3.6 on the half-space `{t < a}`.
* General: `TimeOrientation.IsDevelopmentOf.le_of_isMorOn`; `Metric.IsSpacelikeHypersurface.secondFundamentalForm_comp_opens_val`: the second fundamental form
  of an open piece of a hypersurface.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| none printed: these are instances | `p + q + r = 1`, `p² + q² + r² = 1` where `Ric = 0` is used; `F` Euclidean of finite dimension |

## SCOPE (disclosed)

* The two Kasner developments are open subsets of one spacetime, so that they have the same data is by construction; that both are Cauchy developments of the
  ball, and that neither embeds in the other over the data, is proved.
* `Λ` and `ρ` are not computed. That the whole of Kasner's spacetime is globally hyperbolic is not proved here.
* The slices are homogeneous: `ḡ` and `k̄` are constant in these coordinates.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

open Causal.CBG

universe u v w

/-! ### General lemmas -/

section Restrict

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Type*} [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℝ, F) 1 S]
  {g : Metric E M} {ι : S → M}

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The derivative of a map restricted to an open subset. -/
theorem diffAt_comp_opens_val (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 1 ι) (W : Opens S) (x : W) (v : F) :
    diffAt E F (fun y : W ↦ ι y) x v = diffAt E F ι x v := by
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, F)) x (hι.mdifferentiable one_ne_zero x.1) (mdifferentiableAt_opens_val W x)
  exact (congrArg (fun L : F →L[ℝ] E ↦ L v) h1).trans (congrArg (diffAt E F ι x.1) (mfderiv_opens_val W x v))

/-- An open piece of a spacelike hypersurface is a spacelike hypersurface. -/
theorem Metric.IsSpacelikeHypersurface.comp_opens_val (h : g.IsSpacelikeHypersurface F ι) (W : Opens S) :
    g.IsSpacelikeHypersurface F fun y : W ↦ ι y where
  contMDiff := h.contMDiff.comp contMDiff_subtype_val
  injective _ _ hxy := Subtype.ext (h.injective hxy)
  finrank_add_one := h.finrank_add_one
  val_pos x v hv := by
    have h1 := diffAt_comp_opens_val h.contMDiff W x v
    exact (congrArg (fun a : E ↦ g.form (ι x) a a) h1).symm ▸ h.val_pos x.1 v hv

/-- An open piece of a hypersurface has the same second fundamental form. -/
theorem Metric.IsSpacelikeHypersurface.secondFundamentalForm_comp_opens_val [FiniteDimensional ℝ E] (h : g.IsSpacelikeHypersurface F ι)
    (τ : TimeOrientation g) (W : Opens S) (x : W) (v w : F) :
    (h.comp_opens_val W).secondFundamentalForm τ x v w = h.secondFundamentalForm τ x.1 v w := by
  have hn : h.unitNormal τ x.1 = (h.comp_opens_val W).unitNormal τ x := by
    obtain ⟨h1, h2, h3⟩ := h.unitNormal_spec τ x.1
    refine (h.comp_opens_val W).eq_unitNormal τ (fun u ↦ ?_) h2 h3.2
    exact (congrArg (fun a : E ↦ g.form (ι x) (h.unitNormal τ x.1) a) (diffAt_comp_opens_val h.contMDiff W x u)).trans (h1 u)
  have hh : hessIn g (fun y : W ↦ ι y) (chartAt F x) (chartAt E (ι x)) x = hessIn g ι (chartAt F x.1) (chartAt E (ι x)) x.1 := by
    haveI : Nonempty W := ⟨x⟩
    refine covHess_congr ?_
    filter_upwards [(chartAt F x).open_target.mem_nhds (mem_chart_target F x)] with z hz
    have h1 := (chartAt F x.1).subtypeRestr_symm_eqOn (U := W) ⟨x⟩ hz
    exact congrArg (fun y ↦ chartAt E (ι x) (ι y)) h1.symm
  rw [Metric.IsSpacelikeHypersurface.secondFundamentalForm_apply, Metric.IsSpacelikeHypersurface.secondFundamentalForm_apply, hh, ← hn]

end Restrict

section Compare

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {S : Type*} [TopologicalSpace S] [ChartedSpace K S] {g : Metric E M} {ι : S → M}

/-- `A` and `A'` are open developments, in one spacetime, of the same hypersurface. An isometric map `A → A'` that preserves the time orientation and fixes the
hypersurface is the inclusion, so `A ⊆ A'`. -/
theorem TimeOrientation.IsDevelopmentOf.le_of_isMorOn (hg : g.IsCkMetric ∞) {τ : TimeOrientation g} {A A' : Opens M} (h : τ.IsDevelopmentOf K A ι)
    {f : A → A'} (hf : (τ.restrict A).IsMorOn (τ.restrict A') ∞ ⊤ f) (hfι : ∀ x (hx : ι x ∈ A), (f ⟨ι x, hx⟩ : M) = ι x) : A ≤ A' := by
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (n := ∞) (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have h1 : (τ.restrict A).IsMorOn τ ∞ ⊤ (Subtype.val ∘ f) := (TimeOrientation.IsMorOn.corestrict_iff (by simp)).1 hf
  have hC : (τ.restrict A).IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' range ι) := h.isTimelikeCauchyOn.restrict (by simp)
  have hG : (τ.restrict A).causality.GloballyHyperbolic := by
    rw [TimeOrientation.restrict_causality]; exact Causal.Causality.globallyHyperbolic_toSubtype h.globallyHyperbolicOn
  have h2 := TimeOrientation.eqOn_inf_of_eqOn_isTimelikeCauchyOn rfl (m := ⊤) (by simp) (n := ∞) (k := ∞) (by rfl) (by rfl) (hg.restrict A) (hg.of_le h2i)
    h2i hG.1 hC hC hC h1 (TimeOrientation.IsMorOn.val τ ∞ (by simp) A ⊤) (by rintro ⟨_, hy⟩ ⟨x, rfl⟩; exact hfι x hy)
  intro y hy
  have h3 : (f ⟨y, hy⟩ : M) = y := h2 (x := ⟨y, hy⟩) ⟨trivial, trivial⟩
  rw [← h3]; exact (f ⟨y, hy⟩).2

end Compare

/-! ### Kasner's metrics -/

namespace Kasner

/-- The coordinates `(x, y, z)`. -/
abbrev Slice := ℝ × ℝ × ℝ

section Metric

variable (p q r : ℝ)

/-- The time orientation of `kasner p q r` by `∂_s`. -/
def time : TimeOrientation (kasner p q r) := .ofFieldSpace (fun _ ↦ ((1, 0) : Space)) continuous_const fun a ↦ by
  change Kasner.form p q r a (1, 0) (1, 0) < 0
  rw [form_apply]; simp [Real.exp_pos]

/-- `y ↦ (0, y)`. -/
def sliceMap : Slice →L[ℝ] Space := ContinuousLinearMap.inr ℝ ℝ Slice

theorem sliceMap_apply (y : Slice) : sliceMap y = (0, y) := rfl

theorem diffAt_sliceMap (x v : Slice) : diffAt Space Slice sliceMap x v = (0, v) := by
  have h : mfderiv 𝓘(ℝ, Slice) 𝓘(ℝ, Space) sliceMap x = sliceMap := by rw [mfderiv_eq_fderiv]; exact sliceMap.fderiv
  exact congrArg (fun L : Slice →L[ℝ] Space ↦ L v) h

theorem form_sliceMap (x v w : Slice) : (kasner p q r).form (sliceMap x) (diffAt Space Slice sliceMap x v) (diffAt Space Slice sliceMap x w) =
    v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2 := by
  rw [diffAt_sliceMap, diffAt_sliceMap]
  change Kasner.form p q r (0, x) (0, v) (0, w) = _
  rw [form_apply]; simp

theorem slice_isSpacelikeHypersurface : (kasner p q r).IsSpacelikeHypersurface Slice sliceMap where
  contMDiff := sliceMap.contDiff.contMDiff
  injective _ _ h := congrArg Prod.snd h
  finrank_add_one := by simp [finrank_prod]
  val_pos x v hv := by
    refine lt_of_lt_of_eq ?_ (form_sliceMap p q r x v v).symm
    by_contra h
    have h1 : v.1 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2.1, mul_self_nonneg v.2.2]
    have h2 : v.2.1 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2.1, mul_self_nonneg v.2.2]
    have h3 : v.2.2 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2.1, mul_self_nonneg v.2.2]
    exact hv (Prod.ext h1 (Prod.ext h2 h3))

/-- **`k = p dx² + q dy² + r dz²` on the slice `t = 1` (`s = 0`) of Kasner's metric.** -/
theorem slice_secondFundamentalForm (x v w : Slice) : (slice_isSpacelikeHypersurface p q r).secondFundamentalForm (time p q r) x v w =
    p * (v.1 * w.1) + q * (v.2.1 * w.2.1) + r * (v.2.2 * w.2.2) := by
  have hn : (slice_isSpacelikeHypersurface p q r).unitNormal (time p q r) x = ((1, 0) : Space) := by
    refine ((slice_isSpacelikeHypersurface p q r).eq_unitNormal _ (fun u ↦ ?_) ?_ ?_).symm
    · refine (congrArg (fun a : Space ↦ (kasner p q r).form (sliceMap x) (1, 0) a) (diffAt_sliceMap x u)).trans ?_
      change Kasner.form p q r (0, x) (1, 0) (0, u) = 0
      rw [form_apply]; simp
    · change Kasner.form p q r (0, x) (1, 0) (1, 0) = -1
      rw [form_apply]; simp
    · change Kasner.form p q r (0, x) (1, 0) (1, 0) < 0
      rw [form_apply]; simp
  refine (secondFundamentalForm_linear sliceMap _ _ (kasner_coordIn p q r) hn v w).trans ?_
  have hB : HasFDerivAt (Kasner.form p q r) _ (sliceMap x) :=
    (((((hasFDerivAt_exp 2 _).neg.smul_const (tensor ds ds)).add ((hasFDerivAt_exp (2 * p) _).smul_const (tensor dx dx))).add
      ((hasFDerivAt_exp (2 * q) _).smul_const (tensor dy dy))).add ((hasFDerivAt_exp (2 * r) _).smul_const (tensor dz dz)))
  rw [hB.fderiv]
  simp [sliceMap_apply, tensor_apply, ds_apply, dx_apply, dy_apply, dz_apply]
  ring

end Metric

/-! ### Two double cones over the same ball -/

/-- The ball of radius `ρ` of the slice, for the sup norm: a cube. -/
def ball (ρ : ℝ) : Opens Slice := ⟨_root_.Metric.ball 0 ρ, _root_.Metric.isOpen_ball⟩

/-- `y ↦ (0, y)` on the ball. -/
def ballMap (ρ : ℝ) (y : ball ρ) : Space := sliceMap y

/-- The chart `(s, y)`, all of `ℝ × ℝ³`. -/
def logChart : OpenPartialHomeomorph Space (ℝ × Slice) := .refl Space

/-- The chart `(t - 1, y)`, `t = e^s` the proper time. -/
def properChart : OpenPartialHomeomorph Space (ℝ × Slice) where
  toFun a := (Real.exp a.1 - 1, a.2)
  invFun b := (Real.log (1 + b.1), b.2)
  source := univ
  target := {b | -1 < b.1}
  map_source' a _ := by change -1 < Real.exp a.1 - 1; linarith [Real.exp_pos a.1]
  map_target' _ _ := trivial
  left_inv' a _ := Prod.ext (by simp) rfl
  right_inv' b hb := Prod.ext (by change Real.exp (Real.log (1 + b.1)) - 1 = b.1; rw [Real.exp_log (by linarith [show -1 < b.1 from hb])]; ring) rfl
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const continuous_fst
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := (ContinuousOn.log (by fun_prop) fun b hb ↦ by have : -1 < b.1 := hb; linarith).prodMk continuousOn_snd

theorem properChart_apply (a : Space) : properChart a = (Real.exp a.1 - 1, a.2) := rfl

theorem mem_logCone {Λ ρ : ℝ} {a : Space} : a ∈ doubleCone logChart Λ ρ ↔ Λ * |a.1| + ‖a.2‖ < ρ := ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

theorem mem_properCone {Λ ρ : ℝ} {a : Space} : a ∈ doubleCone properChart Λ ρ ↔ Λ * |Real.exp a.1 - 1| + ‖a.2‖ < ρ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

/-- **Neither double cone contains the other**: `t - 1 = e^s - 1` is larger than `s` for all `s ≠ 0`. -/
theorem cones_not_le {Λ ρ : ℝ} (hΛ : 0 < Λ) (hρ : 0 < ρ) :
    ¬ doubleCone logChart Λ ρ ≤ doubleCone properChart Λ ρ ∧ ¬ doubleCone properChart Λ ρ ≤ doubleCone logChart Λ ρ := by
  have hu : 0 < ρ / Λ := div_pos hρ hΛ
  have hΛu : Λ * (ρ / Λ) = ρ := mul_div_cancel₀ _ hΛ.ne'
  constructor
  · intro h
    have h1 : ((Real.log (1 + ρ / Λ), 0) : Space) ∈ doubleCone logChart Λ ρ := by
      refine mem_logCone.2 ?_
      have h2 : Real.log (1 + ρ / Λ) < ρ / Λ := by
        have := Real.log_lt_sub_one_of_pos (x := 1 + ρ / Λ) (by linarith) (by linarith); linarith
      have h3 : 0 < Real.log (1 + ρ / Λ) := Real.log_pos (by linarith)
      simp only [norm_zero, add_zero, abs_of_pos h3]
      calc _ < Λ * (ρ / Λ) := mul_lt_mul_of_pos_left h2 hΛ
        _ = ρ := hΛu
    have h2 := mem_properCone.1 (h h1)
    simp only [norm_zero, add_zero, Real.exp_log (show 0 < 1 + ρ / Λ by linarith), add_sub_cancel_left, abs_of_pos hu, hΛu] at h2
    exact lt_irrefl _ h2
  · intro h
    have h1 : ((-(ρ / Λ), 0) : Space) ∈ doubleCone properChart Λ ρ := by
      refine mem_properCone.2 ?_
      have h2 := Real.add_one_lt_exp (x := -(ρ / Λ)) (by linarith)
      have h3 : Real.exp (-(ρ / Λ)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      simp only [norm_zero, add_zero, abs_of_neg (show Real.exp (-(ρ / Λ)) - 1 < 0 by linarith)]
      calc _ < Λ * (ρ / Λ) := mul_lt_mul_of_pos_left (by linarith) hΛ
        _ = ρ := hΛu
    have h2 := mem_logCone.1 (h h1)
    simp only [norm_zero, add_zero, abs_neg, abs_of_pos hu, hΛu] at h2
    exact lt_irrefl _ h2

theorem range_ballMap (ρ Λ : ℝ) : range (ballMap ρ) = {a | a ∈ doubleCone logChart Λ ρ ∧ (logChart a).1 = 0} ∧
    range (ballMap ρ) = {a | a ∈ doubleCone properChart Λ ρ ∧ (properChart a).1 = 0} := by
  have h1 : ∀ a : Space, a ∈ range (ballMap ρ) ↔ a.1 = 0 ∧ ‖a.2‖ < ρ := fun a ↦ by
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨rfl, mem_ball_zero_iff.1 y.2⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨a.2, mem_ball_zero_iff.2 h'⟩, Prod.ext h.symm rfl⟩
  constructor
  · ext a
    rw [h1, mem_setOf_eq, mem_logCone, and_comm]
    change _ ↔ _ ∧ a.1 = 0
    exact and_congr_left fun h ↦ by rw [h]; simp
  · ext a
    rw [h1, mem_setOf_eq, mem_properCone, and_comm]
    change _ ↔ _ ∧ Real.exp a.1 - 1 = 0
    rw [sub_eq_zero, Real.exp_eq_one_iff]
    exact and_congr_left fun h ↦ by rw [h]; simp

variable (p q r : ℝ)

theorem ball_isSpacelikeHypersurface (ρ : ℝ) : (kasner p q r).IsSpacelikeHypersurface Slice (ballMap ρ) :=
  (slice_isSpacelikeHypersurface p q r).comp_opens_val (ball ρ)

theorem contMDiff_ballMap (ρ : ℝ) : ContMDiff 𝓘(ℝ, Slice) 𝓘(ℝ, Space) ∞ (ballMap ρ) :=
  sliceMap.contDiff.contMDiff.comp contMDiff_subtype_val

theorem isEmbedding_ballMap (ρ : ℝ) : IsEmbedding (ballMap ρ) :=
  (IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd sliceMap.continuous).comp .subtypeVal

/-- **Both double cones over a small ball are developments of it**, for one slope `Λ`: `exists_doubleCone` in the two charts. -/
theorem exists_isDevelopmentOf : ∃ Λ > 0, ∃ ρ > 0, (time p q r).IsDevelopmentOf Slice (doubleCone logChart Λ ρ) (ballMap ρ) ∧
    (time p q r).IsDevelopmentOf Slice (doubleCone properChart Λ ρ) (ballMap ρ) := by
  have hg := kasner_isCkMetric p q r 2
  have hpos : ∀ v : Space, (time p q r).IsFutureCausal (x := (0 : Space)) v → 0 < v.1 := fun v hv ↦ by
    have h1 : Kasner.form p q r 0 (1, 0) v < 0 := hv.2
    rw [form_apply] at h1
    simpa using h1
  have d₁ : ∀ v : Space, chartDeriv Space logChart 0 v = v := fun v ↦ by
    have h : mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, ℝ × Slice) logChart 0 = .id ℝ Space := mfderiv_id
    exact congrArg (fun L : Space →L[ℝ] Space ↦ L v) h
  have d₂ : ∀ v : Space, (chartDeriv Space properChart 0 v).1 = v.1 := fun v ↦ by
    have h : HasFDerivAt (fun a : Space ↦ ((Real.exp a.1 - 1, a.2) : ℝ × Slice)) _ 0 :=
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Space))).exp).sub_const 1).prodMk hasFDerivAt_snd
    have h1 : mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, ℝ × Slice) properChart 0 = _ := (mfderiv_eq_fderiv).trans h.fderiv
    refine (congrArg (fun L : Space →L[ℝ] ℝ × Slice ↦ (L v).1) h1).trans ?_
    simp
  have c₂ : ContDiff ℝ 1 fun a : Space ↦ ((Real.exp a.1 - 1, a.2) : ℝ × Slice) := by fun_prop
  obtain ⟨Λ₁, hΛ₁, h1⟩ := exists_doubleCone (time p q r) hg (Θ := logChart) (x₀ := 0) trivial rfl contMDiff_id.contMDiffOn
    (fun v hv ↦ by rw [d₁]; exact hpos v hv) univ_mem
  obtain ⟨Λ₂, hΛ₂, h2⟩ := exists_doubleCone (time p q r) hg (Θ := properChart) (x₀ := 0) trivial (by rw [properChart_apply]; simp)
    c₂.contMDiff.contMDiffOn (fun v hv ↦ by rw [d₂]; exact hpos v hv) univ_mem
  obtain ⟨ρ₁, hρ₁, h1⟩ := h1 (max Λ₁ Λ₂) (le_max_left _ _)
  obtain ⟨ρ₂, hρ₂, h2⟩ := h2 (max Λ₁ Λ₂) (le_max_right _ _)
  obtain ⟨-, -, a1, a2⟩ := h1 (min ρ₁ ρ₂) (lt_min hρ₁ hρ₂) (min_le_left _ _)
  obtain ⟨-, -, b1, b2⟩ := h2 (min ρ₁ ρ₂) (lt_min hρ₁ hρ₂) (min_le_right _ _)
  obtain ⟨r1, r2⟩ := range_ballMap (min ρ₁ ρ₂) (max Λ₁ Λ₂)
  refine ⟨_, lt_max_of_lt_left hΛ₁, _, lt_min hρ₁ hρ₂, ⟨contMDiff_ballMap _, isEmbedding_ballMap _, ball_isSpacelikeHypersurface p q r _, ?_, a1, ?_⟩,
    ⟨contMDiff_ballMap _, isEmbedding_ballMap _, ball_isSpacelikeHypersurface p q r _, ?_, b1, ?_⟩⟩
  · rw [r1]; exact fun a ha ↦ ha.1
  · rw [r1]; exact a2 ∞ (by simp)
  · rw [r2]; exact fun a ha ↦ ha.1
  · rw [r2]; exact b2 ∞ (by simp)

/-! ### The data and the two developments -/

section Developments

variable {p q r}

/-- **Kasner's data on the ball**: `ḡ = dx² + dy² + dz²`, `k̄ = p dx² + q dy² + r dz²` (`ballData_metric`, `ballData_second`), for the exponents of the
Ricci-flat metrics. -/
def ballData (h1 : p + q + r = 1) (h2 : p ^ 2 + q ^ 2 + r ^ 2 = 1) {ρ : ℝ} (hρ : 0 < ρ) : VacuumData.{0} Slice where
  carrier := ball ρ
  conn := isConnected_iff_connectedSpace.1 ((convex_ball (0 : Slice) ρ).isConnected ⟨0, _root_.Metric.mem_ball_self hρ⟩)
  data := (ball_isSpacelikeHypersurface p q r ρ).initialData (time p q r) (kasner_isCkMetric p q r ∞) (contMDiff_ballMap ρ)
  constraints := (ball_isSpacelikeHypersurface p q r ρ).satisfiesVacuumConstraints_initialData (time p q r) (kasner_isCkMetric p q r ∞) (contMDiff_ballMap ρ)
    (isRicciFlat_kasner h1 h2)
  one_le_finrank := by simp [finrank_prod]

variable (h1 : p + q + r = 1) (h2 : p ^ 2 + q ^ 2 + r ^ 2 = 1) {ρ : ℝ} (hρ : 0 < ρ)

theorem ballData_metric (x : ball ρ) (v w : Slice) : (ballData h1 h2 hρ).data.metric.inner x v w = v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2 := by
  have e := diffAt_comp_opens_val (slice_isSpacelikeHypersurface p q r).contMDiff (ball ρ) x
  exact (congrArg₂ (fun a b : Space ↦ (kasner p q r).form (sliceMap x) a b) (e v) (e w)).trans (form_sliceMap p q r x v w)

theorem ballData_second (x : ball ρ) (v w : Slice) : (ballData h1 h2 hρ).data.second x v w =
    p * (v.1 * w.1) + q * (v.2.1 * w.2.1) + r * (v.2.2 * w.2.2) :=
  ((slice_isSpacelikeHypersurface p q r).secondFundamentalForm_comp_opens_val (time p q r) (ball ρ) x v w).trans
    (slice_secondFundamentalForm p q r x v w)

/-- An open development `A` of the ball in Kasner's spacetime, as a GHD of `ballData`. -/
def ghd {A : Opens Space} (hA : (time p q r).IsDevelopmentOf Slice A (ballMap ρ)) : GHD Space (ballData h1 h2 hρ) :=
  have a := isGHD_restrict (D := (ballData h1 h2 hρ).data) (P := fun M _ _ _ g ↦ IsRicciFlat M g)
    (passesToOpens_isRicciFlat (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)) (kasner_isCkMetric p q r ∞) (isRicciFlat_kasner h1 h2) hA
    (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  haveI : ConnectedSpace A := TimeOrientation.IsTimelikeCauchyOn.connectedSpace (τ := (time p q r).restrict A) ((kasner_isCkMetric p q r ∞).restrict A)
    (TimeOrientation.IsDevelopmentOf.isTimelikeCauchyOn (τ := (time p q r).restrict A) a.isPaperDev)
    (isConnected_range (TimeOrientation.IsDevelopmentOf.isEmbedding (τ := (time p q r).restrict A) a.isPaperDev).continuous)
  { carrier := A
    str := _
    emb := _
    isGHD := a }

theorem le_of_ghd_isExtension {A A' : Opens Space} (hA : (time p q r).IsDevelopmentOf Slice A (ballMap ρ))
    (hA' : (time p q r).IsDevelopmentOf Slice A' (ballMap ρ)) (h : (ghd h1 h2 hρ hA').IsExtension (ghd h1 h2 hρ hA)) : A ≤ A' := by
  obtain ⟨f, hf⟩ := h
  exact hA.le_of_isMorOn (kasner_isCkMetric p q r ∞) (f := f) hf.isMorOn fun x hx ↦ congrArg Subtype.val (congrFun hf.comp_eq x)

/-- **Two developments of Kasner's data, neither an extension of the other.** For every Ricci-flat Kasner metric there are a slope `Λ` and a radius `ρ` such
that the double cones `{Λ |s| + ‖y‖ < ρ}` and `{Λ |t - 1| + ‖y‖ < ρ}`, `t = e^s`, are GHDs `M`, `M'` of the same data on the ball. For such a pair see
`GHD.consequences_of_not_isExtension`. -/
theorem exists_two_developments : ∃ (ρ : ℝ) (hρ : 0 < ρ) (A A' : Opens Space) (hA : (time p q r).IsDevelopmentOf Slice A (ballMap ρ))
    (hA' : (time p q r).IsDevelopmentOf Slice A' (ballMap ρ)),
    ¬ (ghd h1 h2 hρ hA').IsExtension (ghd h1 h2 hρ hA) ∧ ¬ (ghd h1 h2 hρ hA).IsExtension (ghd h1 h2 hρ hA') := by
  obtain ⟨Λ, hΛ, ρ, hρ, hA, hA'⟩ := exists_isDevelopmentOf p q r
  obtain ⟨n1, n2⟩ := cones_not_le hΛ hρ
  exact ⟨ρ, hρ, _, _, hA, hA', fun h ↦ n1 (le_of_ghd_isExtension h1 h2 hρ hA hA' h), fun h ↦ n2 (le_of_ghd_isExtension h1 h2 hρ hA' hA h)⟩

/-- An open development in Kasner's spacetime is curved at every point, for `p ∉ {0, 1}`. -/
theorem riemann_ghd_ne_zero (hp : p ≠ 0) (hp' : p ≠ 1) {A : Opens Space} (hA : (time p q r).IsDevelopmentOf Slice A (ballMap ρ))
    (a : (ghd h1 h2 hρ hA).carrier) : (ghd h1 h2 hρ hA).metric.riemann a ≠ 0 := by
  intro h
  change A at a
  haveI : (kasner p q r).IsStrong := Metric.isStrong_of_finiteDimensional _
  haveI : ((kasner p q r).restrict A).IsStrong := Metric.isStrong_of_finiteDimensional _
  have hm : ((time p q r).restrict A).IsMorOn (time p q r) 2 ⊤ Subtype.val := .val (time p q r) 2 (by simp) A ⊤
  have hv : ∀ (x : A) (v : Space), mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (Subtype.val : A → Space) x v = v := fun x v ↦ mfderiv_opens_val A x v
  have h4 : ((kasner p q r).restrict A).riemann a = 0 := h
  have key : ∀ u v w : Space, (kasner p q r).riemann a.1 u v w = (0 : Space) := fun u v w ↦ by
    have h3 := hm.toIsIsometricOn.mfderiv_riemann ((kasner_isCkMetric p q r 2).restrict A) (kasner_isCkMetric p q r 2)
      (fun x _ v ↦ ⟨(v : Space), hv x v⟩) (x := a) trivial u v w
    rw [h4, hv, hv, hv, hv] at h3
    exact h3.symm
  exact kasner_riemann_ne_zero (q := q) (r := r) hp hp' a.1
    (ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ key u v w)

/-- **`k̄` counts**: the slices of two Kasner metrics have the same `ḡ`. If `p ≠ p'` no isometry between open sets that preserves the time orientation maps one
slice to the other near a point. -/
theorem not_exists_isometry_of_ne {p' q' r' : ℝ} (hp : p ≠ p') (x : Slice) :
    ¬ ∃ (O : Opens Space) (f : Space → Space), sliceMap x ∈ O ∧ (time p q r).IsMorOn (time p' q' r') ∞ O f ∧
      ∀ᶠ y in 𝓝 x, f (sliceMap y) = sliceMap y := by
  rintro ⟨O, f, hx, hf, heq⟩
  have h3 := ((slice_isSpacelikeHypersurface p q r).sameDataAt_of_isMorOn (time p q r) (slice_isSpacelikeHypersurface p' q' r') (time p' q' r')
    (kasner_isCkMetric p q r 1) (kasner_isCkMetric p' q' r' 1) sliceMap.contDiff.contMDiff sliceMap.contDiff.contMDiff
    (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) hf hx (heq.mono fun _ h ↦ h.symm)).second_eq (1, 0) (1, 0)
  rw [slice_secondFundamentalForm, slice_secondFundamentalForm] at h3
  simp at h3
  exact hp h3.symm

end Developments

/-- **An instance with every hypothesis proved, on a curved metric**: the exponents `(2/3, 2/3, -1/3)`. `k̄(∂_x, ∂_x) = 2/3`; two
developments `M`, `M'` of these data, with Riemann tensors nowhere `0`, neither an extension of the other, have a common extension, isometric to neither
by an isometry that commutes with the embeddings of the data (`GHD.IsIsometric`). -/
theorem instance_two_thirds : ∃ (ρ : ℝ) (hρ : 0 < ρ) (h1 : (2 / 3 : ℝ) + 2 / 3 + (-1 / 3) = 1) (h2 : (2 / 3 : ℝ) ^ 2 + (2 / 3) ^ 2 + (-1 / 3) ^ 2 = 1)
    (M M' N : GHD Space (ballData h1 h2 hρ)), N.IsExtension M ∧ N.IsExtension M' ∧ ¬ N.IsIsometric M ∧ ¬ N.IsIsometric M' ∧
      ¬ M'.IsExtension M ∧ ¬ M.IsExtension M' ∧ (∀ x : ball ρ, (ballData h1 h2 hρ).data.second x (1, 0) (1, 0) = 2 / 3) ∧
      (∀ a, M.metric.riemann a ≠ 0) ∧ ∀ a, M'.metric.riemann a ≠ 0 := by
  have h1 : (2 / 3 : ℝ) + 2 / 3 + (-1 / 3) = 1 := by norm_num
  have h2 : (2 / 3 : ℝ) ^ 2 + (2 / 3) ^ 2 + (-1 / 3) ^ 2 = 1 := by norm_num
  obtain ⟨ρ, hρ, A, A', hA, hA', n, n'⟩ := exists_two_developments h1 h2
  obtain ⟨⟨N, a, b, c, d⟩, -⟩ := GHD.consequences_of_not_isExtension n n'
  exact ⟨ρ, hρ, h1, h2, _, _, N, a, b, c, d, n, n', fun x ↦ (ballData_second h1 h2 hρ x _ _).trans (by simp),
    riemann_ghd_ne_zero h1 h2 hρ (by norm_num) (by norm_num) hA, riemann_ghd_ne_zero h1 h2 hρ (by norm_num) (by norm_num) hA'⟩

end Kasner

/-! ### Minkowski space -/

section Minkowski

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Minkowski space is the maximal GHD of the flat data `(F, ⟨·, ·⟩, 0)`**, `d ≥ 1`: every vacuum development of them embeds in it. Nothing is cited. -/
theorem minkowskiGHD_isMGHD_of_uniqueness (hd : 1 ≤ finrank ℝ F) : (minkowskiGHD F hd).IsMGHD := fun M ↦
  GHD.isExtension_iff_isExtensionOf.2 ((minkowski_isMaximalGHD (vacuumCommonDevelopment (minkowskiGHD F hd).finrank_add_one)).2
    M.carrier M.str M.emb M.isGHD)

/-- `minkowski_vacuum_isUniversal` with nothing cited: Minkowski space is the maximal vacuum development of the half-space `{t < a}`, `a > 0`. -/
theorem minkowski_vacuum_isUniversal_of_uniqueness {a : ℝ} (ha : 0 < a) :
    ∃ hS : {z : ℝ × F | z.1 = 0} ⊆ halfSpace F a, (minkowskiVacuumDev (halfSpace_causallyConvexIn a) hS).IsUniversal :=
  minkowski_vacuum_isUniversal vacuumLocalUniqueness ha

/-- **An instance of Theorem 3.6**, hypotheses and conclusion: the CGHD `{t < a}`, `a > 0`, of Minkowski space and itself has corresponding boundary points, so a
strictly larger CGHD exists. -/
theorem minkowskiGHD_halfSpace_exists_larger (hd : 1 ≤ finrank ℝ F) {a : ℝ} (ha : 0 < a) :
    ∃ U' : Opens (minkowskiGHD F hd).carrier, (minkowskiGHD F hd).IsCGHDIn (minkowskiGHD F hd) U' ∧ minkowskiGHDHalf hd a < U' := by
  obtain ⟨⟨U', h1, h2, -⟩, -⟩ := (minkowskiGHD_halfSpace_isCGHDIn hd ha).exists_larger ⟨_, _, minkowskiGHD_halfSpace_corresponding hd ha 0⟩
  exact ⟨U', h1, h2⟩

end Minkowski

end Lorentz
