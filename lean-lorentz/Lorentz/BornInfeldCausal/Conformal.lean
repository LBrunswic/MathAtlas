import Lorentz.CauchyNotions

/-!
# Conformal metrics have the same causal relations and the same inextendible timelike curves

Programme target T-loc-born-infeld-causal (`programme/roadmap.toml`; layer 3). **No label is marked.** The general lemma behind « causally equivalent
metrics » in Eperon–Reall–Sbierski 1802.03020, Lemma 3.31 (`ghd_02_19.tex:373`).

1. **Two metrics on one manifold.** `Metric.IsConformalTo g g'`: `g' = Ω g` with `Ω > 0`. For time orientations `τ`, `τ'` with the same sense
   (`g'(T', T) < 0`): `causality_eq` (`≤_U`, `≪_U` on every open `U`), `isInextendibleTimelike_iff` (the inextendible timelike curves of every open set,
   piecewise of any class), `isTimelikeCauchyOn_iff`.
2. **Two manifolds.** `Metric.IsConformalMap gN gM f`: `f` is C¹ and `f^* gM = Ω gN`, `Ω > 0`. A diffeomorphism that is conformal and preserves the time
   orientation is a causal isomorphism (`isCausalIso`), and carries the inextendible timelike curves of one to those of the other
   (`isInextendibleTimelike_comp_iff`).
3. **Any time orientations.** On a preconnected `N` the orientations do not matter for `isCausal_iff`, `globallyHyperbolic_iff_of_diffeomorph`,
   `isCauchySurface_iff_of_diffeomorph` and `isTimelikeCauchyOn_iff_of_diffeomorph`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the metrics are smooth | ⚠ weakened: continuous |
| `Ω` smooth | ⚠ weakened: any positive function. It is then continuous, being a quotient of values of two continuous metrics; this is not used |
| finite dimension, Hausdorff | ⚠ weakened: not used |
| `N` connected | ⚠ weakened: preconnected, part 3 only |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Relation
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]

private theorem pos_mul_neg_iff {r a : ℝ} (hr : 0 < r) : r * a < 0 ↔ a < 0 := by
  refine ⟨fun h ↦ not_le.1 fun h' ↦ absurd (mul_nonneg hr.le h') (not_le.2 h), mul_neg_of_pos_of_neg hr⟩

private theorem pos_mul_nonpos_iff {r a : ℝ} (hr : 0 < r) : r * a ≤ 0 ↔ a ≤ 0 := by
  rw [← not_lt, ← not_lt, mul_pos_iff_of_pos_left hr]

/-! ### 1. Two metrics on one manifold -/

/-- **`g'` is conformal to `g`**: `g' = Ω g` for a positive function `Ω`. -/
def Metric.IsConformalTo (g g' : Metric E N) : Prop :=
  ∀ x : N, ∃ r : ℝ, 0 < r ∧ ∀ v w : TangentSpace 𝓘(ℝ, E) x, g'.val x v w = r * g.val x v w

namespace Metric.IsConformalTo

variable {g g' : Metric E N} {τ : TimeOrientation g} {τ' : TimeOrientation g'}

theorem symm (h : g.IsConformalTo g') : g'.IsConformalTo g := fun x ↦ by
  obtain ⟨r, hr, h1⟩ := h x
  exact ⟨r⁻¹, inv_pos.2 hr, fun v w ↦ by rw [h1, inv_mul_cancel_left₀ hr.ne']⟩

theorem isCausalVector_iff (h : g.IsConformalTo g') {x : N} {v : TangentSpace 𝓘(ℝ, E) x} :
    g'.IsCausalVector v ↔ g.IsCausalVector v := by
  obtain ⟨r, hr, h1⟩ := h x
  unfold Metric.IsCausalVector
  rw [h1, pos_mul_nonpos_iff hr]

theorem isTimelike_iff (h : g.IsConformalTo g') {x : N} {v : TangentSpace 𝓘(ℝ, E) x} : g'.IsTimelike v ↔ g.IsTimelike v := by
  obtain ⟨r, hr, h1⟩ := h x
  unfold Metric.IsTimelike
  rw [h1, pos_mul_neg_iff hr]

variable (h : g.IsConformalTo g') (ho : ∀ x, g'.val x (τ'.field x) (τ.field x) < 0)
include h ho

theorem isFutureCausal_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} : τ'.IsFutureCausal v ↔ τ.IsFutureCausal v := by
  refine ⟨fun hv ↦ ⟨h.isCausalVector_iff.1 hv.1, ?_⟩, fun hv ↦ ⟨h.isCausalVector_iff.2 hv.1, ?_⟩⟩
  · have h2 := g'.val_neg_of_val_neg (τ'.timelike x) (h.isTimelike_iff.2 (τ.timelike x)) (ho x) hv.1 hv.2
    obtain ⟨r, hr, h1⟩ := h x
    rwa [h1, pos_mul_neg_iff hr] at h2
  · refine g'.val_neg_of_val_neg (h.isTimelike_iff.2 (τ.timelike x)) (τ'.timelike x) ?_ (h.isCausalVector_iff.2 hv.1) ?_
    · rw [g'.symm]; exact ho x
    · obtain ⟨r, hr, h1⟩ := h x
      rw [h1, pos_mul_neg_iff hr]; exact hv.2

theorem isFutureTimelike_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} : τ'.IsFutureTimelike v ↔ τ.IsFutureTimelike v :=
  ⟨fun hv ↦ ⟨h.isTimelike_iff.1 hv.1, ((h.isFutureCausal_iff ho).1 hv.isFutureCausal).2⟩,
    fun hv ↦ ⟨h.isTimelike_iff.2 hv.1, ((h.isFutureCausal_iff ho).2 hv.isFutureCausal).2⟩⟩

/-- **Conformal metrics have the same causal relations**, `≤_U` and `≪_U` on every open set `U`. -/
theorem causality_eq : τ'.causality = τ.causality := by
  obtain ⟨h1, h2⟩ := TimeOrientation.nested_of_cones (τ₁ := τ') (τ₂ := τ) fun _ _ ↦ (h.isFutureCausal_iff ho).1
  obtain ⟨h3, h4⟩ := TimeOrientation.nested_of_cones (τ₁ := τ) (τ₂ := τ') fun _ _ ↦ (h.isFutureCausal_iff ho).2
  refine Causal.causality_eq_of_toPrecausality ?_
  ext U x y
  exacts [⟨fun H ↦ h1 H, fun H ↦ h3 H⟩, ⟨fun H ↦ h2 H, fun H ↦ h4 H⟩]

variable {n : ℕ∞ω} {W : Opens N} {I : Set ℝ} {c : ℝ → N}

theorem isTimelikeSegment_iff {a b : ℝ} : τ'.IsTimelikeSegment n c a b ↔ τ.IsTimelikeSegment n c a b :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ h.isFutureTimelike_iff ho

theorem isPiecewiseTimelike_iff : τ'.IsPiecewiseTimelike n I c ↔ τ.IsPiecewiseTimelike n I c :=
  ⟨fun H ↦ ⟨H.1, fun t ht r hr hrt ↦ (H.left t ht r hr hrt).imp fun _ k ↦ ⟨k.1, (h.isTimelikeSegment_iff ho).1 k.2⟩,
      fun t ht r hr hrt ↦ (H.right t ht r hr hrt).imp fun _ k ↦ ⟨k.1, (h.isTimelikeSegment_iff ho).1 k.2⟩⟩,
    fun H ↦ ⟨H.1, fun t ht r hr hrt ↦ (H.left t ht r hr hrt).imp fun _ k ↦ ⟨k.1, (h.isTimelikeSegment_iff ho).2 k.2⟩,
      fun t ht r hr hrt ↦ (H.right t ht r hr hrt).imp fun _ k ↦ ⟨k.1, (h.isTimelikeSegment_iff ho).2 k.2⟩⟩⟩

/-- **Conformal metrics have the same inextendible timelike curves**, in every open set `W` and in every class C^n. -/
theorem isInextendibleTimelike_iff : τ'.IsInextendibleTimelike n W I c ↔ τ.IsInextendibleTimelike n W I c :=
  ⟨fun H ↦ ⟨(h.isPiecewiseTimelike_iff ho).1 H.1, H.2, H.3, H.4, H.5⟩,
    fun H ↦ ⟨(h.isPiecewiseTimelike_iff ho).2 H.1, H.2, H.3, H.4, H.5⟩⟩

/-- **Conformal metrics have the same Cauchy surfaces**, for the inextendible timelike curves. For ETT's Cauchy surfaces, `causality_eq`. -/
theorem isTimelikeCauchyOn_iff {S : Set N} : τ'.IsTimelikeCauchyOn n W S ↔ τ.IsTimelikeCauchyOn n W S :=
  forall₂_congr fun _ _ ↦ imp_congr_left (h.isInextendibleTimelike_iff ho)

end Metric.IsConformalTo

/-! ### 2. Conformal maps -/

/-- **`f : (N, gN) → (M, gM)` is conformal**: C¹, with `f^* gM = Ω gN` for a positive function `Ω`. -/
structure Metric.IsConformalMap (gN : Metric E N) (gM : Metric E' M) (f : N → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f
  exists_factor : ∀ x : N, ∃ r : ℝ, 0 < r ∧ ∀ v w : TangentSpace 𝓘(ℝ, E) x,
    gM.val (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w) = r * gN.val x v w

variable {gN : Metric E N} {gM : Metric E' M} {τN : TimeOrientation gN} {τM : TimeOrientation gM} {f : N → M}

theorem Metric.IsIsometricMap.isConformalMap (h : gN.IsIsometricMap gM f) : gN.IsConformalMap gM f :=
  ⟨h.contMDiff, fun x ↦ ⟨1, one_pos, fun v w ↦ by rw [h.val_mfderiv, one_mul]⟩⟩

namespace Metric.IsConformalMap

section Map

variable (h : gN.IsConformalMap gM f)
include h

theorem mfderiv_injective (x : N) : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x) := by
  obtain ⟨r, hr, h1⟩ := h.exists_factor x
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ gN.eq_zero_of_forall_val_eq_zero fun w ↦ ?_
  have h2 := h1 v w
  rw [hv] at h2
  have h3 : r * gN.val x v w = 0 := by rw [← h2]; simp
  exact (mul_eq_zero.1 h3).resolve_left hr.ne'

theorem isTimelike_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} :
    gM.IsTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) ↔ gN.IsTimelike v := by
  obtain ⟨r, hr, h1⟩ := h.exists_factor x
  unfold Metric.IsTimelike
  rw [h1, pos_mul_neg_iff hr]

theorem isCausalVector_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} :
    gM.IsCausalVector (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) ↔ gN.IsCausalVector v := by
  have h0 := map_eq_zero_iff _ (h.mfderiv_injective x) (x := v)
  obtain ⟨r, hr, h1⟩ := h.exists_factor x
  unfold Metric.IsCausalVector
  rw [h1, Ne, Ne, h0, pos_mul_nonpos_iff hr]

/-- On a preconnected `N` a conformal map preserves the time orientation or reverses it. -/
theorem preserves_or_reverses [PreconnectedSpace N] (τN : TimeOrientation gN) (τM : TimeOrientation gM) :
    τN.PreservesTimeOrientation τM f ∨ τN.PreservesTimeOrientation τM.reverse f := by
  set F : N → ℝ := fun x ↦ gM.val (f x) (τM.field (f x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (τN.field x)) with hF
  have hc : Continuous F :=
    τM.continuous_val_field.comp ((h.contMDiff.continuous_tangentMap le_rfl).comp τN.continuous_field)
  have hne : ∀ x, F x ≠ 0 := fun x ↦
    τM.val_field_ne_zero (h.isCausalVector_iff.2 (τN.isFutureTimelike_field x).isFutureCausal.1)
  by_cases hneg : ∀ x, F x < 0
  · exact Or.inl hneg
  · right
    push Not at hneg
    obtain ⟨x₀, hx₀⟩ := hneg
    intro x
    have hpos : 0 < F x := by
      by_contra hx
      obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨x, not_lt.1 hx⟩ ⟨x₀, hx₀⟩
      exact hne z hz
    simpa [TimeOrientation.reverse] using hpos

variable (ho : τN.PreservesTimeOrientation τM f)
include ho

theorem isFutureCausal_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} :
    τM.IsFutureCausal (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) ↔ τN.IsFutureCausal v := by
  unfold TimeOrientation.IsFutureCausal
  rw [h.isCausalVector_iff]
  refine and_congr_right fun hv ↦ ?_
  have h1 := h.isTimelike_iff.2 (τN.timelike x)
  have h2 := h.isCausalVector_iff.2 hv
  have h3 : gM.val (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (τN.field x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) < 0 ↔
      gN.val x (τN.field x) v < 0 := by
    obtain ⟨r, hr, h4⟩ := h.exists_factor x
    rw [h4, pos_mul_neg_iff hr]
  rw [← h3]
  refine ⟨gM.val_neg_of_val_neg (τM.timelike _) h1 (ho x) h2, gM.val_neg_of_val_neg h1 (τM.timelike _) ?_ h2⟩
  rw [gM.symm]
  exact ho x

theorem isFutureTimelike_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} :
    τM.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) ↔ τN.IsFutureTimelike v :=
  ⟨fun hv ↦ ⟨h.isTimelike_iff.1 hv.1, ((h.isFutureCausal_iff ho).1 hv.isFutureCausal).2⟩,
    fun hv ↦ ⟨h.isTimelike_iff.2 hv.1, ((h.isFutureCausal_iff ho).2 hv.isFutureCausal).2⟩⟩

/-- A conformal map that preserves the time orientation carries `≤_U` into `≤_W`, when it maps `U` into `W`. -/
theorem le_map {U : Opens N} {W : Opens M} (hUW : MapsTo f U W) {x y : N} (hxy : τN.causality.le U x y) :
    τM.causality.le W (f x) (f y) := by
  rcases hxy with ⟨rfl, hx⟩ | hxy
  · exact Or.inl ⟨rfl, hUW hx⟩
  · exact Or.inr (TransGen.lift f (fun _ _ ⟨γ, hγ⟩ ↦
      ⟨f ∘ γ, hγ.map h.contMDiff (fun _ _ hv ↦ (h.isFutureCausal_iff ho).2 hv) hUW⟩) hxy)

theorem lt_map {U : Opens N} {W : Opens M} (hUW : MapsTo f U W) {x y : N} (hxy : τN.causality.lt U x y) :
    τM.causality.lt W (f x) (f y) :=
  TransGen.lift f (fun _ _ ⟨γ, hγ⟩ ↦
    ⟨f ∘ γ, hγ.map h.contMDiff (fun _ _ hv ↦ (h.isFutureTimelike_iff ho).2 hv) hUW⟩) hxy

variable {n : ℕ∞ω} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') n f)
include hf

theorem isTimelikeSegment_comp {c : ℝ → N} {a b : ℝ} (hn : n ≠ 0) (hab : a < b) (hc : τN.IsTimelikeSegment n c a b) :
    τM.IsTimelikeSegment n (fun t ↦ f (c t)) a b := by
  refine ⟨hf.comp_contMDiffOn hc.1, fun t ht ↦ ?_⟩
  have h1 := ((hc.1 t ht).mdifferentiableWithinAt hn).hasMFDerivWithinAt
  have h2 := (h.contMDiff.mdifferentiable one_ne_zero (c t)).hasMFDerivAt.comp_hasMFDerivWithinAt t h1
  have h3 : (Metric.velocityOn (E := E') (fun t ↦ f (c t)) (Icc a b) t : E') =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f (c t) (Metric.velocityOn (E := E) c (Icc a b) t) : E') := by
    refine Metric.velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc hab t ht) (h2.congr_mfderiv ?_)
    ext
    let A : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc a b) t
    let B : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f (c t)
    change B (A 1) = ContinuousLinearMap.toSpanSingleton ℝ (B (A 1)) (1 : ℝ)
    simp
  exact (iff_of_eq (congrArg (fun q : E' ↦ τM.IsFutureTimelike (x := f (c t)) q) h3)).2
    ((h.isFutureTimelike_iff ho).2 (hc.2 t ht))

theorem isPiecewiseTimelike_comp {c : ℝ → N} {I : Set ℝ} (hn : n ≠ 0) (hc : τN.IsPiecewiseTimelike n I c) :
    τM.IsPiecewiseTimelike n I (fun t ↦ f (c t)) :=
  ⟨hc.1, fun t ht r hr hrt ↦ (hc.left t ht r hr hrt).imp fun _ k ↦ ⟨k.1, h.isTimelikeSegment_comp ho hf hn k.1.2 k.2⟩,
    fun t ht r hr hrt ↦ (hc.right t ht r hr hrt).imp fun _ k ↦ ⟨k.1, h.isTimelikeSegment_comp ho hf hn k.1.1 k.2⟩⟩

end Map

/-! ### Conformal diffeomorphisms -/

section Diffeo

variable {n : ℕ∞ω} {e : N ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ M} (hn : n ≠ 0) (h : gN.IsConformalMap gM e)
include hn h

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M] h in
/-- `d(e⁻¹)` at `e x` is a left inverse of `de` at `x`, on the model spaces. -/
theorem _root_.Lorentz.mfderiv_diffeomorph_symm (e : N ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ M) (x : N) (v : E) :
    (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) e.symm (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') e x v : E') : E) = v := by
  have h1 := mfderiv_comp x (e.symm.contMDiff.mdifferentiable hn (e x)) (e.contMDiff.mdifferentiable hn x)
  have h2 : (e.symm ∘ e) = id := funext e.symm_apply_apply
  rw [h2, mfderiv_id] at h1
  exact (congrArg (fun A : E →L[ℝ] E ↦ A v) h1).symm

theorem symm : gM.IsConformalMap gN e.symm := by
  refine ⟨e.symm.contMDiff.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn), fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨r, hr, h1⟩ := h.exists_factor x
  refine ⟨r⁻¹, inv_pos.2 hr, fun v w ↦ ?_⟩
  let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') e x
  let B : E' →L[ℝ] E := mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) e.symm (e x)
  have hBA : ∀ v, B (A v) = v := mfderiv_diffeomorph_symm hn e x
  have hAB : ∀ v, A (B v) = v := fun v ↦ by
    have h2 := mfderiv_diffeomorph_symm hn e.symm (e x) v
    have h3 : ∀ z, z = x → (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') e z : E →L[ℝ] E') (B v) = A (B v) := by rintro z rfl; rfl
    exact (h3 _ (e.symm_apply_apply x)).symm.trans h2
  have h4 : gN.form (e.symm (e x)) = gN.form x := congrArg gN.form (e.symm_apply_apply x)
  change gN.form (e.symm (e x)) (B v) (B w) = r⁻¹ * gM.form (e x) v w
  have h5 : gM.form (e x) (A (B v)) (A (B w)) = r * gN.form x (B v) (B w) := h1 _ _
  rw [hAB, hAB] at h5
  rw [h4, h5, inv_mul_cancel_left₀ hr.ne']

theorem preservesTimeOrientation_symm (ho : τN.PreservesTimeOrientation τM e) : τM.PreservesTimeOrientation τN e.symm := by
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨r, hr, h1⟩ := (h.symm hn).exists_factor (e x)
  let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') e x
  let B : E' →L[ℝ] E := mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) e.symm (e x)
  have h2 : gN.form (e.symm (e x)) (B (A (τN.field x))) (B (τM.field (e x))) =
      r * gM.form (e x) (A (τN.field x)) (τM.field (e x)) := h1 _ _
  have h3 : gM.form (e x) (τM.field (e x)) (A (τN.field x)) < 0 := ho x
  have h4 : B (A (τN.field x)) = τN.field x := mfderiv_diffeomorph_symm hn e x _
  have h5 : ∀ z, z = x → (τN.field z : E) = τN.field x := by rintro z rfl; rfl
  change gN.form (e.symm (e x)) (τN.field (e.symm (e x)) : E) (B (τM.field (e x))) < 0
  rw [h5 _ (e.symm_apply_apply x), ← h4, h2]
  refine mul_neg_of_pos_of_neg hr ?_
  exact (gM.symm (e x) _ _).trans_lt h3

variable (ho : τN.PreservesTimeOrientation τM e)

/-- **A conformal diffeomorphism that preserves the time orientation is a causal isomorphism.** -/
theorem isCausalIso (ho : τN.PreservesTimeOrientation τM e) : Causal.IsCausalIso τN.causality τM.causality e.toHomeomorph := by
  have h' := h.symm hn
  have ho' := h.preservesTimeOrientation_symm hn ho
  refine Causal.isCausalIso_iff.2 fun U x y ↦ ?_
  have h1 : MapsTo e U (e.toHomeomorph.opensCongr U) := fun z hz ↦ (Causal.mem_opensCongr (e := e.toHomeomorph)).2 hz
  have h2 : MapsTo e.symm (e.toHomeomorph.opensCongr U) U := fun z hz ↦ by
    obtain ⟨w, rfl⟩ := e.surjective z
    change e.symm (e w) ∈ U
    rw [e.symm_apply_apply]; exact (Causal.mem_opensCongr (e := e.toHomeomorph)).1 hz
  refine ⟨⟨h.le_map ho h1, fun H ↦ ?_⟩, ⟨h.lt_map ho h1, fun H ↦ ?_⟩⟩
  · have := h'.le_map ho' h2 H
    change τN.causality.le U (e.symm (e x)) (e.symm (e y)) at this
    rwa [e.symm_apply_apply, e.symm_apply_apply] at this
  · have := h'.lt_map ho' h2 H
    change τN.causality.lt U (e.symm (e x)) (e.symm (e y)) at this
    rwa [e.symm_apply_apply, e.symm_apply_apply] at this

variable {W : Opens N} {W' : Opens M} (hW : ∀ x, e x ∈ W' ↔ x ∈ W) {I : Set ℝ}

private theorem isInextendibleTimelike_comp_aux (ho : τN.PreservesTimeOrientation τM e) (hW : ∀ x, e x ∈ W' ↔ x ∈ W)
    {c : ℝ → N} (hc : τN.IsInextendibleTimelike n W I c) : τM.IsInextendibleTimelike n W' I (fun t ↦ e (c t)) := by
  have key : ∀ y : M, ∀ O ∈ 𝓝 (e.symm y), e.symm ⁻¹' O ∈ 𝓝 y := fun y O hO ↦ e.symm.contMDiff.continuous.continuousAt hO
  have hy' : ∀ y ∈ W', e.symm y ∈ W := fun y hy ↦ (hW _).1 (by rwa [e.apply_symm_apply])
  refine ⟨h.isPiecewiseTimelike_comp ho e.contMDiff hn hc.1, hc.2, fun t ht ↦ (hW _).2 (hc.mapsTo ht),
    fun y hy hf ↦ hc.not_isFutureEnd _ (hy' y hy) fun O hO ↦ ?_, fun y hy hf ↦ hc.not_isPastEnd _ (hy' y hy) fun O hO ↦ ?_⟩
  all_goals
    obtain ⟨t, ht, h1⟩ := hf _ (key y O hO)
    exact ⟨t, ht, fun s hs hst ↦ by simpa using h1 s hs hst⟩

/-- **A conformal diffeomorphism that preserves the time orientation carries the inextendible timelike curves of `W` to those of `W' = e(W)`**, and
conversely, for the curves piecewise C^m, `m ≤ n`. -/
theorem isInextendibleTimelike_comp_iff (ho : τN.PreservesTimeOrientation τM e) (hW : ∀ x, e x ∈ W' ↔ x ∈ W) {c : ℝ → N} :
    τM.IsInextendibleTimelike n W' I (fun t ↦ e (c t)) ↔ τN.IsInextendibleTimelike n W I c := by
  refine ⟨fun H ↦ ?_, h.isInextendibleTimelike_comp_aux hn ho hW⟩
  have := (h.symm hn).isInextendibleTimelike_comp_aux hn (h.preservesTimeOrientation_symm hn ho) (W := W') (W' := W)
    (fun y ↦ by rw [← hW, e.apply_symm_apply]) H
  simpa using this

/-- The Cauchy surfaces of the timelike curves correspond. -/
theorem isTimelikeCauchyOn_iff (ho : τN.PreservesTimeOrientation τM e) (hW : ∀ x, e x ∈ W' ↔ x ∈ W) {S : Set M} :
    τM.IsTimelikeCauchyOn n W' S ↔ τN.IsTimelikeCauchyOn n W (e ⁻¹' S) := by
  have key : ∀ (I : Set ℝ) (c : ℝ → N), (∃! y, y ∈ (fun t ↦ e (c t)) '' I ∩ S) ↔ ∃! x, x ∈ c '' I ∩ e ⁻¹' S := fun I c ↦ by
    constructor
    · rintro ⟨_, ⟨⟨t, ht, rfl⟩, hS⟩, hu⟩
      refine ⟨c t, ⟨mem_image_of_mem c ht, hS⟩, ?_⟩
      rintro _ ⟨⟨s, hs, rfl⟩, hsS⟩
      exact e.injective (hu _ ⟨⟨s, hs, rfl⟩, hsS⟩)
    · rintro ⟨_, ⟨⟨t, ht, rfl⟩, hS⟩, hu⟩
      refine ⟨e (c t), ⟨⟨t, ht, rfl⟩, hS⟩, ?_⟩
      rintro _ ⟨⟨s, hs, rfl⟩, hsS⟩
      exact congrArg e (hu _ ⟨⟨s, hs, rfl⟩, hsS⟩)
  refine ⟨fun H I c hc ↦ (key I c).1 (H _ _ ((h.isInextendibleTimelike_comp_iff hn ho hW).2 hc)), fun H I c hc ↦ ?_⟩
  have h1 : (fun t ↦ e (e.symm (c t))) = c := funext fun t ↦ e.apply_symm_apply _
  have h2 := (key I fun t ↦ e.symm (c t)).2 (H _ _ ((h.isInextendibleTimelike_comp_iff hn ho hW).1 (by rwa [h1])))
  rwa [h1] at h2

/-! ### 3. Any time orientations -/

variable [PreconnectedSpace N] (τN τM)

/-- **Global hyperbolicity is conformally invariant**, whatever the time orientations. -/
theorem globallyHyperbolic_iff_of_diffeomorph : τM.causality.GloballyHyperbolic ↔ τN.causality.GloballyHyperbolic := by
  rcases h.preserves_or_reverses τN τM with ho | ho
  · exact (h.isCausalIso hn ho).globallyHyperbolic_iff.symm
  · have := (h.isCausalIso hn ho).globallyHyperbolic_iff.symm
    rwa [TimeOrientation.reverse_causality, Causal.Causality.dual_globallyHyperbolic] at this

theorem isCausal_iff : τM.causality.IsCausal ↔ τN.causality.IsCausal := by
  rcases h.preserves_or_reverses τN τM with ho | ho
  · exact (h.isCausalIso hn ho).isCausal_iff.symm
  · have := (h.isCausalIso hn ho).isCausal_iff.symm
    rwa [TimeOrientation.reverse_causality, Causal.Causality.dual_isCausal] at this

/-- **ETT's Cauchy surfaces are conformally invariant**, whatever the time orientations. -/
theorem isCauchySurface_iff_of_diffeomorph {S : Set M} :
    τM.causality.IsCauchySurface S ↔ τN.causality.IsCauchySurface (e ⁻¹' S) := by
  rcases h.preserves_or_reverses τN τM with ho | ho
  · exact (h.isCausalIso hn ho).isCauchySurface_preimage_iff
  · have := (h.isCausalIso hn ho).isCauchySurface_preimage_iff (S := S)
    rwa [TimeOrientation.reverse_causality, Causal.Causality.IsCauchySurface, Causal.Causality.dual_isCauchySurfaceOn] at this

/-- **The Cauchy surfaces of the timelike curves are conformally invariant**, whatever the time orientations. -/
theorem isTimelikeCauchyOn_iff_of_diffeomorph {S : Set M} :
    τM.IsTimelikeCauchyOn n ⊤ S ↔ τN.IsTimelikeCauchyOn n ⊤ (e ⁻¹' S) := by
  rcases h.preserves_or_reverses τN τM with ho | ho
  · exact h.isTimelikeCauchyOn_iff (W := ⊤) (W' := ⊤) hn ho fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  · rw [← h.isTimelikeCauchyOn_iff hn ho (W := ⊤) (W' := ⊤) fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩]
    exact (TimeOrientation.isTimelikeCauchyOn_reverse_iff hn).symm

end Diffeo

end Metric.IsConformalMap

end Lorentz
