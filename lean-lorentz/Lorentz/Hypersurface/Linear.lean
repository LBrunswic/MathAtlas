import Lorentz.IsometricEmbedding
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Spacelike hyperplanes of a Lorentzian vector space: the future unit normal, and isometries

Target T-lor-hypersurfaces (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), part 1: linear
algebra at one point. No label is marked. `E` is a finite-dimensional normed space, `B` a Lorentzian
form (`IsLorentzForm`), `T` a timelike vector that says which cone is the future, `H` a subspace with
`finrank H + 1 = finrank E` on which `B` is positive definite.

* `IsLorentzForm.existsUnique_isFutureUnitNormal`: **there is exactly one `n` with `n ⊥ H`,
  `B(n, n) = -1`, `B(T, n) < 0`.**
* `IsLorentzForm.eq_of_eqOn_spacelike`: **two linear isometries between Lorentzian spaces of the same
  finite dimension that agree on `H` and preserve the future are equal.** The time orientation is
  needed: `timeReflection_isometry_eqOn_ne` (`Hypersurface/Examples.lean`).
* `IsLorentzForm.eq_of_forall_dual`: the same conclusion from less, for a set that is no hyperplane yet
  (the Cauchy surfaces of `Hypersurface/Cauchy.lean`): it is enough that no nonzero functional of the
  form `λ ∘ (L₁ - L₂)` vanishes on a timelike vector.
* `normalAt B A w`: the component of `w` orthogonal to the range of `A : F →L E`, an analytic function of
  `(B, A)` where `B` is nondegenerate on the range (`contDiffAt_normalAt`). It gives the regularity of
  the unit normal field.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the same finite dimension | ✓ carried, `finrank E = finrank E'` |
| `L₁`, `L₂` preserve the future cone | ✓ carried as `B'(T', Lᵢ T) < 0`, which is equivalent (`Metric.val_neg_of_val_neg`) |
| `H` spacelike | ✓ carried: `B` positive on `H ∖ {0}` |

## SCOPE (disclosed)

* The uniqueness of the normal does not use that `B` is Lorentzian, nor symmetric, only that it is
  positive on `H`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : E →L[ℝ] E →L[ℝ] ℝ} {B' : E' →L[ℝ] E' →L[ℝ] ℝ} {T n n' : E} {H : Submodule ℝ E}

/-! ### Forms -/

namespace IsLorentzForm

/-- A Lorentzian form is positive on the nonzero vectors orthogonal to a timelike one. -/
theorem pos_of_orthogonal (hB : IsLorentzForm B) {u v : E} (hu : B u u < 0) (h : B u v = 0)
    (hv : v ≠ 0) : 0 < B v v := by
  obtain ⟨t, -, ht⟩ := hB.signature
  exact Metric.pos_of_orthogonal_of_neg (V := E)
    (LinearMap.mk₂ ℝ (fun a b ↦ B a b) (by simp) (by simp) (by simp) (by simp)) hB.symm ht hu h hv

theorem eq_zero_of_forall (hB : IsLorentzForm B) {v : E} (h : ∀ w, B v w = 0) : v = 0 := by
  by_contra hv
  obtain ⟨t, -, ht⟩ := hB.signature
  exact (ht v (by rw [hB.symm]; exact h t) hv).ne' (h v)

/-- `Metric.val_neg_of_val_neg` for a form: `t, t'` timelike in one cone, `v` causal in the cone of
`t`; then `v` is in the cone of `t'`. -/
theorem neg_of_neg (hB : IsLorentzForm B) {t t' v : E} (ht : B t t < 0) (ht' : B t' t' < 0)
    (h : B t t' < 0) (hv : v ≠ 0) (hv' : B v v ≤ 0) (htv : B t v < 0) : B t' v < 0 :=
  (Metric.ofFormSpace (fun _ : E ↦ B) (fun _ ↦ hB) continuous_const).val_neg_of_val_neg
    (x := (0 : E)) (t := t) (t' := t') (v := v) ht ht' h ⟨hv, hv'⟩ htv

end IsLorentzForm

/-! ### The future unit normal of a spacelike hyperplane -/

/-- `n` is the **future unit normal** of `H` for the form `B` and the time orientation of the timelike
vector `T`: orthogonal to `H`, with `B(n, n) = -1`, in the cone of `T`. -/
structure IsFutureUnitNormal (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E) (H : Submodule ℝ E) (n : E) : Prop where
  orthogonal : ∀ h ∈ H, B n h = 0
  val_self : B n n = -1
  future : B T n < 0

/-- A hyperplane and a vector outside it span. -/
theorem exists_add_smul_of_finrank [FiniteDimensional ℝ E] (hH : finrank ℝ H + 1 = finrank ℝ E)
    (hn : n ∉ H) (v : E) : ∃ h ∈ H, ∃ a : ℝ, v = h + a • n := by
  have hn0 : n ≠ 0 := fun h ↦ hn (h ▸ H.zero_mem)
  have hinf : H ⊓ Submodule.span ℝ {n} = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx2
    by_contra h0
    have ha : a ≠ 0 := fun h ↦ h0 (by simp [h])
    exact hn ((H.smul_mem_iff ha).1 hx1)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq H (Submodule.span ℝ {n})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hn0, hH] at h1
  have h2 := Submodule.eq_top_of_finrank_eq h1
  have h3 : v ∈ H ⊔ Submodule.span ℝ {n} := h2 ▸ Submodule.mem_top
  obtain ⟨h, hh, y, hy, rfl⟩ := Submodule.mem_sup.1 h3
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  exact ⟨h, hh, a, rfl⟩

/-- A nonzero normal vector of a hyperplane on which `B` is positive is timelike. -/
theorem IsLorentzForm.neg_of_orthogonal_hyperplane [FiniteDimensional ℝ E] (hB : IsLorentzForm B)
    (hH : finrank ℝ H + 1 = finrank ℝ E) (hpos : ∀ h ∈ H, h ≠ 0 → 0 < B h h) (hn : n ≠ 0)
    (ho : ∀ h ∈ H, B n h = 0) : B n n < 0 := by
  have hnH : n ∉ H := fun h ↦ (hpos n h hn).ne' (ho n h)
  by_contra hneg
  obtain ⟨t, ht, -⟩ := hB.signature
  obtain ⟨h, hh, a, rfl⟩ := exists_add_smul_of_finrank hH hnH t
  have h1 : B (h + a • n) (h + a • n) = B h h + a ^ 2 * B n n := by
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, hB.symm h n, ho h hh]
    ring
  have h2 : 0 ≤ B h h := by
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    · exact (hpos h hh h0).le
  rw [h1] at ht
  nlinarith [mul_nonneg (sq_nonneg a) (not_lt.1 hneg)]

/-- **Uniqueness of the future unit normal** of a hyperplane on which `B` is positive. -/
theorem IsFutureUnitNormal.unique [FiniteDimensional ℝ E]
    (hH : finrank ℝ H + 1 = finrank ℝ E) (hpos : ∀ h ∈ H, h ≠ 0 → 0 < B h h)
    (h : IsFutureUnitNormal B T H n) (h' : IsFutureUnitNormal B T H n') : n = n' := by
  have hnH : n ∉ H := fun hn ↦ by
    have h1 := h.orthogonal n hn
    rw [h.val_self] at h1
    norm_num at h1
  obtain ⟨k, hk, a, ha⟩ := exists_add_smul_of_finrank hH hnH n'
  have h1 : B n' k = 0 := h'.orthogonal k hk
  have h2 : B k k = 0 := by
    rw [ha] at h1
    simpa [h.orthogonal k hk] using h1
  have hk0 : k = 0 := by
    by_contra h0
    exact (hpos k hk h0).ne' h2
  subst hk0
  rw [zero_add] at ha
  have h3 := h'.val_self
  have h4 := h'.future
  have h5 := h.future
  rw [ha] at h3 h4
  simp only [map_smul, _root_.smul_apply, smul_eq_mul, h.val_self] at h3 h4
  have h6 : 0 < a := by
    by_contra hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hn) h5.le]
  have h7 : a = 1 := by nlinarith
  rw [ha, h7, one_smul]

/-- A timelike vector orthogonal to `H` in the cone of `T` gives the future unit normal. -/
theorem isFutureUnitNormal_smul (ho : ∀ h ∈ H, B n h = 0) (hn : B n n < 0) (hT : B T n < 0) :
    IsFutureUnitNormal B T H ((√(-B n n))⁻¹ • n) := by
  have h1 : 0 < √(-B n n) := Real.sqrt_pos.2 (neg_pos.2 hn)
  refine ⟨fun h hh ↦ by simp [ho h hh], ?_, ?_⟩
  · have h2 : √(-B n n) ^ 2 = -B n n := Real.sq_sqrt (neg_pos.2 hn).le
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    field_simp
    linarith
  · simp only [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.2 h1) hT

/-- **The future unit normal of a spacelike hyperplane**: there is exactly one. -/
theorem IsLorentzForm.existsUnique_isFutureUnitNormal [FiniteDimensional ℝ E] (hB : IsLorentzForm B)
    (hT : B T T < 0) (hH : finrank ℝ H + 1 = finrank ℝ E) (hpos : ∀ h ∈ H, h ≠ 0 → 0 < B h h) :
    ∃! n, IsFutureUnitNormal B T H n := by
  obtain ⟨n, hn, ho⟩ : ∃ n : E, n ≠ 0 ∧ ∀ h ∈ H, B n h = 0 := by
    let L : E →ₗ[ℝ] (H →ₗ[ℝ] ℝ) :=
      LinearMap.mk₂ ℝ (fun (a : E) (b : H) ↦ B a b) (by simp) (by simp) (by simp) (by simp)
    have h1 : finrank ℝ (H →ₗ[ℝ] ℝ) < finrank ℝ E := by
      have : finrank ℝ (H →ₗ[ℝ] ℝ) = finrank ℝ H := Subspace.dual_finrank_eq
      omega
    obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := L) h1)
    exact ⟨n, hn0, fun h hh ↦ congrArg (fun f ↦ f ⟨h, hh⟩) (LinearMap.mem_ker.1 hn)⟩
  have hneg := hB.neg_of_orthogonal_hyperplane hH hpos hn ho
  have hTn : B T n ≠ 0 := fun h ↦ (hB.pos_of_orthogonal hT h hn).not_gt hneg
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb ↦ ha.unique hH hpos hb
  rcases lt_or_gt_of_ne hTn with h | h
  · exact ⟨_, isFutureUnitNormal_smul ho hneg h⟩
  · exact ⟨_, isFutureUnitNormal_smul (n := -n) (fun h hh ↦ by simp [ho h hh]) (by simpa using hneg)
      (by simpa using h)⟩

/-! ### Linear isometries -/

section Isometries

variable {T' : E'} {L L₁ L₂ : E →L[ℝ] E'}

theorem IsLorentzForm.injective_of_isometry (hB : IsLorentzForm B)
    (hL : ∀ v w, B' (L v) (L w) = B v w) : Function.Injective L := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ hB.eq_zero_of_forall fun w ↦ ?_
  rw [← hL, hv]
  simp

/-- An isometry which sends `T` to the cone of `T'` sends the cone of `T` to the cone of `T'`. -/
theorem IsLorentzForm.future_of_isometry (hB : IsLorentzForm B) (hB' : IsLorentzForm B')
    (hT : B T T < 0) (hT' : B' T' T' < 0) (hL : ∀ v w, B' (L v) (L w) = B v w)
    (hf : B' T' (L T) < 0) {v : E} (hv : v ≠ 0) (hv' : B v v ≤ 0) (hTv : B T v < 0) :
    B' T' (L v) < 0 :=
  hB'.neg_of_neg (t := L T) (by rwa [hL]) hT' (by rwa [hB'.symm])
    (fun h ↦ hv (hB.injective_of_isometry hL (h.trans (map_zero L).symm))) (by rwa [hL]) (by rwa [hL])

/-- An isometry that preserves the time orientation sends the future unit normal of `H` to the one of
its image. -/
theorem IsFutureUnitNormal.map (hB : IsLorentzForm B) (hB' : IsLorentzForm B') (hT : B T T < 0)
    (hT' : B' T' T' < 0) (hL : ∀ v w, B' (L v) (L w) = B v w) (hf : B' T' (L T) < 0)
    (hn : IsFutureUnitNormal B T H n) :
    IsFutureUnitNormal B' T' (H.map (L : E →ₗ[ℝ] E')) (L n) := by
  refine ⟨?_, by rw [hL, hn.val_self], hB.future_of_isometry hB' hT hT' hL hf ?_ ?_ hn.future⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact (hL n h).trans (hn.orthogonal h hh)
  · rintro rfl
    simpa using hn.val_self
  · rw [hn.val_self]; norm_num

/-- **Isometries are determined on a spacelike hyperplane** (the first-order step of Sbierski
1309.7591, Cor. 3.2, at one point): two linear isometries between Lorentzian spaces of the same finite
dimension, both sending the future to the future, that agree on a hyperplane `H` on which `B` is
positive definite, are equal. Each sends the future unit normal of `H` to the one of `L₁(H) = L₂(H)`. -/
theorem IsLorentzForm.eq_of_eqOn_spacelike [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hB : IsLorentzForm B) (hB' : IsLorentzForm B') (hdim : finrank ℝ E = finrank ℝ E')
    (hT : B T T < 0) (hT' : B' T' T' < 0) (hH : finrank ℝ H + 1 = finrank ℝ E)
    (hpos : ∀ h ∈ H, h ≠ 0 → 0 < B h h)
    (hL₁ : ∀ v w, B' (L₁ v) (L₁ w) = B v w) (hL₂ : ∀ v w, B' (L₂ v) (L₂ w) = B v w)
    (hf₁ : B' T' (L₁ T) < 0) (hf₂ : B' T' (L₂ T) < 0) (heq : ∀ h ∈ H, L₁ h = L₂ h) : L₁ = L₂ := by
  obtain ⟨n, hn, -⟩ := hB.existsUnique_isFutureUnitNormal hT hH hpos
  have h1 := hn.map hB hB' hT hT' hL₁ hf₁
  have h2 := hn.map hB hB' hT hT' hL₂ hf₂
  have hHeq : H.map (L₁ : E →ₗ[ℝ] E') = H.map (L₂ : E →ₗ[ℝ] E') := by
    ext y
    constructor
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, (heq h hh).symm⟩
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, heq h hh⟩
  rw [← hHeq] at h2
  have hinj : Function.Injective (L₁ : E →ₗ[ℝ] E') := hB.injective_of_isometry hL₁
  have h3 : L₁ n = L₂ n := by
    refine h1.unique ?_ ?_ h2
    · rw [← (Submodule.equivMapOfInjective _ hinj H).finrank_eq, hH, hdim]
    · rintro _ ⟨h, hh, rfl⟩ h0
      refine lt_of_lt_of_eq (hpos h hh ?_) (hL₁ h h).symm
      rintro rfl
      exact h0 (map_zero _)
  have hnH : n ∉ H := fun h ↦ by
    have := hn.orthogonal n h
    rw [hn.val_self] at this
    norm_num at this
  ext v
  obtain ⟨h, hh, a, rfl⟩ := exists_add_smul_of_finrank hH hnH v
  rw [map_add, map_add, map_smul, map_smul, h3, heq h hh]

/-- **Isometries agreeing along something that no timelike direction is tangent to.** Two linear
isometries of the same finite dimension, sending the future to the future, are equal as soon as every
functional `λ ∘ (L₁ - L₂)` that vanishes on some timelike vector is zero. If they were different,
`L₁ = L₂ ∘ r` with `r` the reflection in a vector `n`; `n` spacelike has a timelike vector orthogonal to
it, and `n` timelike is reversed. -/
theorem IsLorentzForm.eq_of_forall_dual [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hB : IsLorentzForm B) (hB' : IsLorentzForm B') (hdim : finrank ℝ E = finrank ℝ E')
    (hT : B T T < 0) (hT' : B' T' T' < 0)
    (hL₁ : ∀ v w, B' (L₁ v) (L₁ w) = B v w) (hL₂ : ∀ v w, B' (L₂ v) (L₂ w) = B v w)
    (hf₁ : B' T' (L₁ T) < 0) (hf₂ : B' T' (L₂ T) < 0)
    (h : ∀ (l : E' →L[ℝ] ℝ) (t : E), B t t < 0 → l (L₁ t - L₂ t) = 0 → ∀ v, l (L₁ v - L₂ v) = 0) :
    L₁ = L₂ := by
  by_contra hne
  have h1 : ∀ t, B t t < 0 → L₁ t - L₂ t ≠ 0 := by
    intro t ht h0
    refine hne (ContinuousLinearMap.ext fun v ↦ sub_eq_zero.1 ?_)
    exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l ↦ h l t ht (by rw [h0, map_zero]) v
  set u := L₁ T - L₂ T with hu
  have hu0 : u ≠ 0 := h1 T hT
  -- `L₁ - L₂` has rank one
  have h2 : ∀ v, ∃ k : ℝ, L₁ v - L₂ v = k • u := by
    intro v
    by_contra hv
    have hv' : L₁ v - L₂ v ∉ Submodule.span ℝ {u} := fun hm ↦ by
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hm
      exact hv ⟨k, hk.symm⟩
    have hcl : IsClosed ((Submodule.span ℝ {u} : Submodule ℝ E') : Set E') :=
      Submodule.closed_of_finiteDimensional _
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv' inferInstance
    have hfu : f u = 0 := by
      have : f u ∈ (Submodule.span ℝ {u}).map f :=
        Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self u)
      rw [hf2] at this
      exact (Submodule.mem_bot ℝ).1 this
    exact hf1 (h (LinearMap.toContinuousLinearMap f) T hT hfu v)
  choose k hk using h2
  have hL₂s : Function.Surjective L₂ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (L₂ : E →ₗ[ℝ] E')) hdim).1
      (hB.injective_of_isometry hL₂)
  obtain ⟨n, hn⟩ := hL₂s u
  have hn0 : n ≠ 0 := fun h0 ↦ hu0 (by rw [← hn, h0, map_zero])
  have hkT : k T = 1 := by
    have h3 : (1 - k T) • u = 0 := by rw [sub_smul, one_smul, ← hk T, hu, sub_self]
    linarith [(smul_eq_zero.1 h3).resolve_right hu0]
  -- `L₁ v = L₂ (v + k v • n)`
  have h3 : ∀ v, L₁ v = L₂ (v + k v • n) := fun v ↦ by
    rw [map_add, map_smul, hn, ← hk v]; abel
  have h4 : ∀ v w, k w * B v n + k v * B n w + k v * k w * B n n = 0 := fun v w ↦ by
    have h5 := (hL₁ v w).symm
    rw [h3, h3, hL₂] at h5
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul] at h5
    linarith
  -- so `k v B(n, n) = -2 B(v, n)`
  have h5 : ∀ v, k v * B n n = -2 * B v n := by
    have h6 := h4 T T
    rw [hkT, hB.symm n T] at h6
    intro v
    have h7 := h4 v T
    rw [hkT, hB.symm n T] at h7
    linear_combination 2 * h7 - k v * h6
  have hnn : B n n ≠ 0 := fun h0 ↦ hn0 (hB.eq_zero_of_forall fun w ↦ by
    have := h5 w
    rw [h0, mul_zero] at this
    rw [hB.symm]; linarith)
  rcases lt_or_gt_of_ne hnn with hneg | hpos
  · -- `n` timelike: it is reversed
    have hkn : k n = -2 := by
      have := h5 n
      exact mul_right_cancel₀ hnn this
    have h6 : L₁ n = -L₂ n := by
      rw [h3, hkn, ← map_neg]
      congr 1
      module
    have hTn : B T n ≠ 0 := fun h0 ↦ (hB.pos_of_orthogonal hT h0 hn0).not_gt hneg
    rcases lt_or_gt_of_ne hTn with h7 | h7
    · have h8 := hB.future_of_isometry hB' hT hT' hL₁ hf₁ hn0 hneg.le h7
      have h9 := hB.future_of_isometry hB' hT hT' hL₂ hf₂ hn0 hneg.le h7
      rw [h6, map_neg] at h8
      linarith
    · have hm : B T (-n) < 0 := by simpa using h7
      have hm0 : B (-n) (-n) ≤ 0 := by simpa using hneg.le
      have h8 := hB.future_of_isometry hB' hT hT' hL₁ hf₁ (neg_ne_zero.2 hn0) hm0 hm
      have h9 := hB.future_of_isometry hB' hT hT' hL₂ hf₂ (neg_ne_zero.2 hn0) hm0 hm
      rw [map_neg, h6] at h8
      rw [map_neg] at h9
      simp only [map_neg] at h8 h9
      linarith
  · -- `n` spacelike: a timelike vector is orthogonal to it
    set t := T - (B T n / B n n) • n with ht
    have h6 : B t n = 0 := by
      simp only [ht, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
        smul_eq_mul]
      field_simp
      ring
    have h7 : B t t < 0 := by
      have : B t t = B T T - (B T n) ^ 2 / B n n := by
        have h8 : B t t = B t T := by
          conv_lhs => rw [ht, map_sub (B (T - _)), map_smul, ← ht, h6]
          simp
        rw [h8, ht]
        simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
          smul_eq_mul, hB.symm n T]
        ring
      rw [this]
      have : 0 ≤ (B T n) ^ 2 / B n n := by positivity
      linarith
    refine h1 t h7 ?_
    have h8 := h5 t
    rw [h6, mul_zero] at h8
    rw [hk t, (mul_eq_zero.1 h8).resolve_right hnn, zero_smul]

end Isometries

/-! ### The normal component as an analytic function -/

section Normal

/-- The form `B` pulled back by `A`, the Gram matrix of `A`. -/
def gram (B : E →L[ℝ] E →L[ℝ] ℝ) (A : F →L[ℝ] E) : F →L[ℝ] F →L[ℝ] ℝ := B.bilinearComp A A

@[simp] theorem gram_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (A : F →L[ℝ] E) (v w : F) :
    gram B A v w = B (A v) (A w) := rfl

/-- The component of `w` orthogonal to the range of `A`, where `B` is nondegenerate on this range. -/
def normalAt (B : E →L[ℝ] E →L[ℝ] ℝ) (A : F →L[ℝ] E) (w : E) : E :=
  w - A ((gram B A).inverse ((B w).comp A))

/-- `gram B A` is an analytic function of `(B, A)`. -/
theorem contDiff_gram {n : ℕ∞ω} :
    ContDiff ℝ n fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (F →L[ℝ] E) ↦ gram p.1 p.2 := by
  have h1 : ContDiff ℝ n fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (F →L[ℝ] E) ↦
      (ContinuousLinearMap.compL ℝ F E ℝ).flip p.2 ∘L (p.1 ∘L p.2) :=
    ((ContinuousLinearMap.contDiff _).comp contDiff_snd).clm_comp (contDiff_fst.clm_comp contDiff_snd)
  exact h1

/-- A positive definite form of a finite-dimensional space is invertible. -/
theorem isInvertible_of_pos [FiniteDimensional ℝ F] {G : F →L[ℝ] F →L[ℝ] ℝ}
    (h : ∀ v, v ≠ 0 → 0 < G v v) : G.IsInvertible := by
  have hinj : Function.Injective (G : F →ₗ[ℝ] F →L[ℝ] ℝ) :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦ by
      by_contra h0
      have h1 : G v = 0 := hv
      exact (h v h0).ne' (by rw [h1]; rfl)
  have hd : finrank ℝ F = finrank ℝ (F →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (G : F →ₗ[ℝ] F →L[ℝ] ℝ) hinj hd).toContinuousLinearEquiv,
    by ext v w; rfl⟩

/-- `normalAt B A w` is analytic in `(B, A)`, near a point where `B` is nondegenerate on the range. -/
theorem contDiffAt_normalAt [CompleteSpace F] {n : ℕ∞ω} {B : E →L[ℝ] E →L[ℝ] ℝ} {A : F →L[ℝ] E} (w : E)
    (h : (gram B A).IsInvertible) :
    ContDiffAt ℝ n (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (F →L[ℝ] E) ↦ normalAt p.1 p.2 w) (B, A) := by
  obtain ⟨e, he⟩ := h
  have h1 : ContDiffAt ℝ n (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (F →L[ℝ] E) ↦ (gram p.1 p.2).inverse)
      (B, A) := by
    refine ContDiffAt.comp (g := ContinuousLinearMap.inverse) (B, A) ?_ contDiff_gram.contDiffAt
    change ContDiffAt ℝ n _ (gram B A)
    rw [← he]
    exact contDiffAt_map_inverse e
  have h2 : ContDiffAt ℝ n (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (F →L[ℝ] E) ↦ (p.1 w).comp p.2) (B, A) :=
    (contDiffAt_fst.clm_apply contDiffAt_const).clm_comp contDiffAt_snd
  exact contDiffAt_const.sub (contDiffAt_snd.clm_apply (h1.clm_apply h2))

/-- `normalAt B A w` is orthogonal to the range of `A`. -/
theorem normalAt_orthogonal {B : E →L[ℝ] E →L[ℝ] ℝ} {A : F →L[ℝ] E}
    (h : (gram B A).IsInvertible) (w : E) (v : F) : B (normalAt B A w) (A v) = 0 := by
  obtain ⟨e, he⟩ := h
  have h1 : gram B A ((gram B A).inverse ((B w).comp A)) = (B w).comp A := by
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply _
  have h2 := congrArg (fun l : F →L[ℝ] ℝ ↦ l v) h1
  simp only [gram_apply, ContinuousLinearMap.comp_apply] at h2
  simp [normalAt, h2]

/-- A vector orthogonal to the range of `A` is its own normal component. -/
theorem normalAt_of_orthogonal {B : E →L[ℝ] E →L[ℝ] ℝ} {A : F →L[ℝ] E} (w : E)
    (h : ∀ v, B w (A v) = 0) (hi : (gram B A).IsInvertible) : normalAt B A w = w := by
  have h1 : (B w).comp A = 0 := by ext v; exact h v
  obtain ⟨e, he⟩ := hi
  rw [normalAt, h1, map_zero, map_zero, sub_zero]

end Normal

end Lorentz
