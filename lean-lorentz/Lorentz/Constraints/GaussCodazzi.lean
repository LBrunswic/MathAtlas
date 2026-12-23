import Lorentz.Constraints.Calculus
import Lorentz.Hypersurface.Basic

/-!
# The equations of Gauss and Codazzi, in coordinates

Target T-lor-constraints (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 2: calculus on normed spaces. No label is
marked.

`B` is a field of symmetric nondegenerate forms on `E`, `f : K → E` a map with `f^* B` nondegenerate, `dim K + 1 = dim E`, and `n` a field
along `f` with `B(n, Df) = 0`, `B(n, n) = -1`. `k(v, w) = - B(n, ∇_v ∂_w f) = B(∇_v n, ∂_w f)` is the second fundamental form
(`secondIn`), `S = k^♯`. No signature is used but for the sign of `B(n, n)`.

* `IsNormalAlong B f n z`: these hypotheses, near `z`.
* `covHess_eq` (**Gauss's formula**): `∇_v ∂_w f = Df(Γ̄(v, w)) + k(v, w) n`.
* `deriv_normal_eq` (**Weingarten's formula**): `∇_v n = Df(S v)`.
* `curvature_eq`: **the equations of Gauss and Codazzi**:
  `R(∂_u f, ∂_v f) ∂_w f = Df(R̄(u, v)w + k(v, w) S u - k(u, w) S v) + ((∇̄_u k)(v, w) - (∇̄_v k)(u, w)) n`.
* `ricci_normal_eq`: `Ric(∂_w f, n) = (div k - d tr k)(w)`, contracted Codazzi.
* `trace_ricci_eq`: `R̄ - |k|² + (tr k)² = tr (f^* Ric) + Ric(n, n)`, contracted Gauss.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g` Lorentzian, the hypersurface spacelike | ⚠ weakened: `B` and `f^* B` nondegenerate, `B(n, n) = -1` |
| `g`, `ι` smooth | ⚠ weakened: `B` of class C², `f` of class C³, `n` of class C¹, at the point |
| codimension one | ✓ carried |

## SCOPE (disclosed)

* The equations before contraction, `curvature_eq`, are in coordinates only: no tensor on a hypersurface is defined for them.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap Module
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {K E : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **second fundamental form** `k(v, w) = - B(n, ∇_v ∂_w f)` of the map `f` with the normal field `n`. -/
def secondIn (B : E → E →L[ℝ] E →L[ℝ] ℝ) (f n : K → E) (y : K) : K →L[ℝ] K →L[ℝ] ℝ :=
  -(ContinuousLinearMap.compL ℝ K E ℝ (B (f y) (n y)) ∘L covHess B f y)

theorem secondIn_apply (B : E → E →L[ℝ] E →L[ℝ] ℝ) (f n : K → E) (y v w : K) :
    secondIn B f n y v w = -B (f y) (n y) (covHess B f y v w) := rfl

/-- `f : K → E` is, near `z`, a hypersurface with the unit timelike normal field `n`, for the field `B` of symmetric nondegenerate
forms. -/
structure IsNormalAlong (B : E → E →L[ℝ] E →L[ℝ] ℝ) (f n : K → E) (z : K) : Prop where
  finrank_add_one : finrank ℝ K + 1 = finrank ℝ E
  symm : ∀ y v w, B y v w = B y w v
  contDiffAt_form : ContDiffAt ℝ 2 B (f z)
  isInvertible : ∀ᶠ y in 𝓝 (f z), (B y).IsInvertible
  contDiffAt : ContDiffAt ℝ 3 f z
  contDiffAt_normal : ContDiffAt ℝ 1 n z
  isInvertible_pullField : ∀ᶠ y in 𝓝 z, (pullField B f y).IsInvertible
  orthogonal : ∀ᶠ y in 𝓝 z, ∀ w, B (f y) (n y) (fderiv ℝ f y w) = 0
  unit : ∀ᶠ y in 𝓝 z, B (f y) (n y) (n y) = -1

/-- The trace of an endomorphism of `E = A(K) ⊕ ℝ n`, `P` and `l` the two components. -/
theorem trace_eq_add [FiniteDimensional ℝ K] [FiniteDimensional ℝ E] {A : K →ₗ[ℝ] E} {n : E} {P : E →ₗ[ℝ] K} {l : E →ₗ[ℝ] ℝ}
    (h : ∀ e, e = A (P e) + l e • n) (T : E →ₗ[ℝ] E) : LinearMap.trace ℝ E T = LinearMap.trace ℝ K (P ∘ₗ T ∘ₗ A) + l (T n) := by
  have h1 : T = (T ∘ₗ A) ∘ₗ P + l.smulRight (T n) := by
    ext e
    conv_lhs => rw [h e]
    simp
  conv_lhs => rw [h1]
  rw [map_add, LinearMap.trace_smulRight, LinearMap.trace_comp_comm']

namespace IsNormalAlong

variable {B : E → E →L[ℝ] E →L[ℝ] ℝ} {f n : K → E} {z : K}

theorem eventually_nhds (h : IsNormalAlong B f n z) : ∀ᶠ y in 𝓝 z, IsNormalAlong B f n y := by
  filter_upwards [h.contDiffAt.continuousAt.eventually (h.contDiffAt_form.eventually (by simp)),
    h.contDiffAt.continuousAt.eventually h.isInvertible.eventually_nhds, h.contDiffAt.eventually (by simp),
    h.contDiffAt_normal.eventually (by simp), h.isInvertible_pullField.eventually_nhds, h.orthogonal.eventually_nhds,
    h.unit.eventually_nhds] with y a1 a2 a3 a4 a5 a6 a7
  exact ⟨h.finrank_add_one, h.symm, a1, a2, a3, a4, a5, a6, a7⟩

variable (h : IsNormalAlong B f n z)
include h

theorem isInv : (B (f z)).IsInvertible := h.isInvertible.self_of_nhds

theorem isInv' : (pullField B f z).IsInvertible := h.isInvertible_pullField.self_of_nhds

theorem contDiffAt_two : ContDiffAt ℝ 2 f z := h.contDiffAt.of_le (by norm_num)

theorem differentiableAt_form : DifferentiableAt ℝ B (f z) := h.contDiffAt_form.differentiableAt two_ne_zero

theorem ortho (w : K) : B (f z) (n z) (fderiv ℝ f z w) = 0 := h.orthogonal.self_of_nhds w

theorem ortho' (w : K) : B (f z) (fderiv ℝ f z w) (n z) = 0 := by rw [h.symm]; exact h.ortho w

theorem val_self : B (f z) (n z) (n z) = -1 := h.unit.self_of_nhds

theorem injective : Function.Injective (fderiv ℝ f z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ h.isInv'.injective (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [pullField_apply, hv]; simp

/-- `f^* B` is symmetric. -/
theorem pullField_symm (y v w : K) : pullField B f y v w = pullField B f y w v := h.symm _ _ _

/-- The two components of a vector for `E = Df(K) ⊕ ℝ n`. -/
theorem decomp [FiniteDimensional ℝ K] [FiniteDimensional ℝ E] (e : E) :
    e = fderiv ℝ f z ((pullField B f z).inverse ((B (f z) e).comp (fderiv ℝ f z))) + (-B (f z) e (n z)) • n z := by
  set A := fderiv ℝ f z with hA
  have hr := finrank_range_add_one (A := A) h.finrank_add_one h.injective
  have hn : n z ∉ LinearMap.range (A : K →ₗ[ℝ] E) := by
    rintro ⟨w, hw⟩
    have h1 := h.val_self
    have h2 := h.ortho w
    rw [← hA] at h2
    change A w = n z at hw
    rw [← hw] at h1 h2
    rw [h1] at h2
    norm_num at h2
  obtain ⟨_, ⟨v, rfl⟩, a, ha⟩ := exists_add_smul_of_finrank hr hn e
  change e = A v + a • n z at ha
  have h1 : (B (f z) e).comp A = pullField B f z v := by
    ext w
    rw [ha, pullField_apply, ← hA]
    simp [h.ortho w, hA]
  have h2 : (pullField B f z).inverse (pullField B f z v) = v := by
    obtain ⟨L, hL⟩ := h.isInv'
    rw [← hL, inverse_equiv]; exact L.symm_apply_apply v
  have h3 : B (f z) e (n z) = -a := by
    rw [ha]; simp [hA, h.ortho' v, h.val_self]
  rw [h1, h2, h3, neg_neg]; exact ha

/-- Two vectors of `E` with the same products with `Df(K)` and `n` are equal. -/
theorem ext_vec [FiniteDimensional ℝ K] [FiniteDimensional ℝ E] {a b : E}
    (h1 : ∀ w, B (f z) a (fderiv ℝ f z w) = B (f z) b (fderiv ℝ f z w)) (h2 : B (f z) a (n z) = B (f z) b (n z)) : a = b := by
  have h3 : (B (f z) a).comp (fderiv ℝ f z) = (B (f z) b).comp (fderiv ℝ f z) := ContinuousLinearMap.ext h1
  rw [h.decomp a, h.decomp b, h3, h2]

theorem secondIn_symm (v w : K) : secondIn B f n z v w = secondIn B f n z w v := by
  rw [secondIn_apply, secondIn_apply, covHess_symm h.contDiffAt_two h.differentiableAt_form h.symm]

theorem contDiffAt_pull : ContDiffAt ℝ 2 (pullField B f) z :=
  contDiffAt_pullField h.contDiffAt_form (h.contDiffAt.of_le (by norm_num))

variable [FiniteDimensional ℝ K] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ K] in
theorem differentiableAt_secondIn : DifferentiableAt ℝ (secondIn B f n) z := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : DifferentiableAt ℝ (covHess B f) z :=
    (contDiffAt_covHess (m := 1) (by norm_num; exact h.contDiffAt_form) h.isInv
      (by norm_num; exact h.contDiffAt)).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fun y ↦ B (f y) (n y)) z :=
    (h.differentiableAt_form.comp z (h.contDiffAt.differentiableAt (by norm_num))).clm_apply
      (h.contDiffAt_normal.differentiableAt one_ne_zero)
  exact (((ContinuousLinearMap.compL ℝ K E ℝ).differentiableAt.comp z h2).clm_comp h1).neg

/-- **Gauss's formula**: `∇_v ∂_w f = Df(Γ̄(v, w)) + k(v, w) n`, `Γ̄` the Christoffel map of `f^* B`. -/
theorem covHess_eq (v w : K) : covHess B f z v w =
    fderiv ℝ f z (christoffel (pullField B f) z v w) + secondIn B f n z v w • n z := by
  refine h.ext_vec (fun u ↦ ?_) ?_
  · have h1 := christoffel_koszul h.isInv' v w u
    have h2 := covHess_symm h.contDiffAt_two h.differentiableAt_form h.symm
    simp only [fderiv_pullField h.differentiableAt_form h.symm h.isInv h.contDiffAt_two] at h1
    rw [pullField_apply] at h1
    rw [h2 w v, h2 u v, h2 u w, h.symm _ (fderiv ℝ f z w) (covHess B f z v u), h.symm _ (fderiv ℝ f z v) (covHess B f z w u)] at h1
    simp only [map_add, map_smul, add_apply, smul_apply, h.ortho u, smul_zero, add_zero]
    linarith
  · simp only [map_add, map_smul, add_apply, smul_apply, h.ortho', h.val_self, secondIn_apply, smul_eq_mul]
    rw [h.symm _ _ (n z)]; ring

/-- **Weingarten's formula**: `∇_v n = Df(S v)`, `S = k^♯`. -/
theorem deriv_normal_eq (v : K) : fderiv ℝ n z v + christoffel B (f z) (fderiv ℝ f z v) (n z) =
    fderiv ℝ f z (raise (pullField B f z) (secondIn B f n z) v) := by
  have hnd := h.contDiffAt_normal.differentiableAt one_ne_zero
  refine h.ext_vec (fun u ↦ ?_) ?_
  · rw [apply_deriv_normal h.differentiableAt_form h.symm h.isInv h.contDiffAt_two hnd h.orthogonal, ← secondIn_apply,
      ← pullField_apply, raise_spec h.isInv']
  · have h3 := (h.differentiableAt_form.hasFDerivAt.comp z (h.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt)
    have h4 := (h3.clm_apply hnd.hasFDerivAt).clm_apply hnd.hasFDerivAt
    have h5 := (h4.congr_of_eventuallyEq (f₁ := fun _ ↦ (-1 : ℝ)) (h.unit.mono fun y hy ↦ hy.symm)).unique
      (hasFDerivAt_const (-1) z)
    have h6 := congrArg (fun L : K →L[ℝ] ℝ ↦ L v) h5
    simp only [add_apply, ContinuousLinearMap.comp_apply, flip_apply, zero_apply, Function.comp_apply,
      fderiv_eq_christoffel h.differentiableAt_form (.of_forall h.symm) h.isInv] at h6
    rw [h.symm _ (n z) (fderiv ℝ n z v), h.symm _ (n z) (christoffel B (f z) _ _)] at h6
    rw [h.ortho', map_add, add_apply]
    linarith

/-- The derivative of Gauss's formula, before the antisymmetrisation in `(u, v)`. -/
theorem deriv_covHess (u v w : K) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v w + fderiv ℝ (christoffel B) (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) (fderiv ℝ f z w) +
        christoffel B (f z) (fderiv ℝ (fderiv ℝ f) z u v) (fderiv ℝ f z w) +
        christoffel B (f z) (fderiv ℝ f z v) (fderiv ℝ (fderiv ℝ f) z u w) =
      fderiv ℝ (fderiv ℝ f) z u (christoffel (pullField B f) z v w) +
        fderiv ℝ f z (fderiv ℝ (christoffel (pullField B f)) z u v w) +
        fderiv ℝ (secondIn B f n) z u v w • n z + secondIn B f n z v w • fderiv ℝ n z u := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  have d1 := (h.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
  have hD2 : ContDiffAt ℝ 2 (fderiv ℝ f) z := h.contDiffAt.fderiv_right (by norm_num)
  have d2 := (hD2.differentiableAt two_ne_zero).hasFDerivAt
  have d3 := ((hD2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have dG := ((contDiffAt_christoffel (m := 1) (by norm_num) h.contDiffAt_form h.isInv).differentiableAt
    one_ne_zero).hasFDerivAt.comp z d1
  have dG' := ((contDiffAt_christoffel (m := 1) (by norm_num) h.contDiffAt_pull h.isInv').differentiableAt one_ne_zero).hasFDerivAt
  have dk := h.differentiableAt_secondIn.hasFDerivAt
  have dn := (h.contDiffAt_normal.differentiableAt one_ne_zero).hasFDerivAt
  have cv := hasFDerivAt_const (𝕜 := ℝ) v z
  have cw := hasFDerivAt_const (𝕜 := ℝ) w z
  have e1 := ((d3.clm_apply cv).clm_apply cw).add ((dG.clm_apply (d2.clm_apply cv)).clm_apply (d2.clm_apply cw))
  have e2 := (d2.clm_apply ((dG'.clm_apply cv).clm_apply cw)).add (((dk.clm_apply cv).clm_apply cw).smul dn)
  have e3 := e1.unique (e2.congr_of_eventuallyEq (h.eventually_nhds.mono fun y hy ↦ by
    have := hy.covHess_eq v w
    rw [covHess_apply] at this
    exact this))
  have e4 := congrArg (fun L : K →L[ℝ] E ↦ L u) e3
  simp at e4
  have e5 : ∀ a b c d e' f' g' h' : E, a + (b + (c + d)) = e' + f' + (g' + h') →
      a + d + c + b = f' + e' + h' + g' := fun a b c d e' f' g' h' H ↦ by
    calc a + d + c + b = a + (b + (c + d)) := by abel
      _ = _ := by rw [H]; abel
  exact e5 _ _ _ _ _ _ _ _ e4

/-- **The equations of Gauss and Codazzi**: the tangent part of `R(∂_u f, ∂_v f) ∂_w f` is
`R̄(u, v)w + k(v, w) S u - k(u, w) S v`, and its normal part is `(∇̄_u k)(v, w) - (∇̄_v k)(u, w)`. -/
theorem curvature_eq (u v w : K) :
    curvature (christoffel B) (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) (fderiv ℝ f z w) =
      fderiv ℝ f z (curvature (christoffel (pullField B f)) z u v w +
        secondIn B f n z v w • raise (pullField B f z) (secondIn B f n z) u -
        secondIn B f n z u w • raise (pullField B f z) (secondIn B f n z) v) +
      (covDerivForm (christoffel (pullField B f)) (secondIn B f n) z u v w -
        covDerivForm (christoffel (pullField B f)) (secondIn B f n) z v u w) • n z := by
  have hD2 : ContDiffAt ℝ 2 (fderiv ℝ f) z := h.contDiffAt.fderiv_right (by norm_num)
  have hs2 : ∀ a b, fderiv ℝ (fderiv ℝ f) z a b = fderiv ℝ (fderiv ℝ f) z b a := h.contDiffAt_two.isSymmSndFDerivAt (by simp)
  have hs3 : ∀ a b, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z a b = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z b a :=
    hD2.isSymmSndFDerivAt (by simp)
  have hsG := christoffel_symm (h.contDiffAt_pull.differentiableAt two_ne_zero) (.of_forall h.pullField_symm)
  -- the half of the curvature
  have key : ∀ a b c, fderiv ℝ (christoffel B) (f z) (fderiv ℝ f z a) (fderiv ℝ f z b) (fderiv ℝ f z c) +
      christoffel B (f z) (fderiv ℝ f z a) (christoffel B (f z) (fderiv ℝ f z b) (fderiv ℝ f z c)) =
      (fderiv ℝ f z (fderiv ℝ (christoffel (pullField B f)) z a b c + christoffel (pullField B f) z a
          (christoffel (pullField B f) z b c) + secondIn B f n z b c • raise (pullField B f z) (secondIn B f n z) a) +
        (fderiv ℝ (secondIn B f n) z a b c + secondIn B f n z a (christoffel (pullField B f) z b c)) • n z) -
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z a b c + christoffel B (f z) (fderiv ℝ (fderiv ℝ f) z a b) (fderiv ℝ f z c) +
        (christoffel B (f z) (fderiv ℝ f z b) (fderiv ℝ (fderiv ℝ f) z a c) +
          christoffel B (f z) (fderiv ℝ f z a) (fderiv ℝ (fderiv ℝ f) z b c))) := by
    intro a b c
    have g1 := h.deriv_covHess a b c
    have g2 := h.covHess_eq b c
    have g3 := h.covHess_eq a (christoffel (pullField B f) z b c)
    have g4 := h.deriv_normal_eq a
    rw [covHess_apply] at g2 g3
    have g5 : christoffel B (f z) (fderiv ℝ f z b) (fderiv ℝ f z c) = fderiv ℝ f z (christoffel (pullField B f) z b c) +
        secondIn B f n z b c • n z - fderiv ℝ (fderiv ℝ f) z b c := eq_sub_of_add_eq' g2
    have g6 := eq_sub_of_add_eq' g3
    have g7 := eq_sub_of_add_eq' g4
    have g8 : fderiv ℝ (christoffel B) (f z) (fderiv ℝ f z a) (fderiv ℝ f z b) (fderiv ℝ f z c) =
      (fderiv ℝ (fderiv ℝ f) z a (christoffel (pullField B f) z b c) +
        fderiv ℝ f z (fderiv ℝ (christoffel (pullField B f)) z a b c) +
        fderiv ℝ (secondIn B f n) z a b c • n z + secondIn B f n z b c • fderiv ℝ n z a) -
        christoffel B (f z) (fderiv ℝ f z b) (fderiv ℝ (fderiv ℝ f) z a c) -
        christoffel B (f z) (fderiv ℝ (fderiv ℝ f) z a b) (fderiv ℝ f z c) - fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z a b c := by
      rw [← g1]; abel
    rw [g8, g5]
    simp only [map_add, map_sub, map_smul]
    rw [g6, g7]
    simp only [smul_sub, add_smul]
    abel
  have k1 := key u v w
  have k2 := key v u w
  have h1 := curvature_apply (Γ := christoffel B) (y := f z) (fderiv ℝ f z u) (fderiv ℝ f z v) (fderiv ℝ f z w)
  have h2 : curvature (christoffel B) (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) (fderiv ℝ f z w) =
      (fderiv ℝ (christoffel B) (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) (fderiv ℝ f z w) +
      christoffel B (f z) (fderiv ℝ f z u) (christoffel B (f z) (fderiv ℝ f z v) (fderiv ℝ f z w))) -
      (fderiv ℝ (christoffel B) (f z) (fderiv ℝ f z v) (fderiv ℝ f z u) (fderiv ℝ f z w) +
      christoffel B (f z) (fderiv ℝ f z v) (christoffel B (f z) (fderiv ℝ f z u) (fderiv ℝ f z w))) := by
    rw [h1]; abel
  rw [h2, k1, k2, curvature_apply, covDerivForm_apply, covDerivForm_apply, hs3 v u, hs2 v u, hsG v u]
  simp only [map_add, map_sub, map_smul, sub_smul, add_smul]
  abel

/-! ### The contractions -/

/-- The trace of an endomorphism `T` of `E`: `tr T = tr ((u, v) ↦ B(T(∂_u f), ∂_v f)) - B(T n, n)`. -/
theorem trace_eq {T : E →ₗ[ℝ] E} {β : K →L[ℝ] K →L[ℝ] ℝ}
    (hβ : ∀ u v, B (f z) (T (fderiv ℝ f z u)) (fderiv ℝ f z v) = β u v) :
    LinearMap.trace ℝ E T = formTrace (pullField B f z) β - B (f z) (T (n z)) (n z) := by
  let P : E →L[ℝ] K := (pullField B f z).inverse ∘L (((ContinuousLinearMap.compL ℝ K E ℝ).flip (fderiv ℝ f z)) ∘L B (f z))
  let l : E →ₗ[ℝ] ℝ := -((B (f z)).flip (n z) : E →ₗ[ℝ] ℝ)
  have h1 := trace_eq_add (A := (fderiv ℝ f z : K →ₗ[ℝ] E)) (n := n z) (P := (P : E →ₗ[ℝ] K)) (l := l) h.decomp T
  rw [h1, formTrace, sub_eq_add_neg]
  congr 2
  ext u
  refine eq_raise h.isInv' fun v ↦ ?_
  rw [← hβ]
  change pullField B f z ((pullField B f z).inverse ((B (f z) (T (fderiv ℝ f z u))).comp (fderiv ℝ f z))) v = _
  rw [h.isInv'.self_apply_inverse]; rfl

omit [FiniteDimensional ℝ K] in
/-- `R(u, v)` is skew for `B`, at `f z`. -/
theorem skew (u v a b : E) : B (f z) (curvature (christoffel B) (f z) u v a) b =
    -B (f z) (curvature (christoffel B) (f z) u v b) a := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := curvature_skew h.contDiffAt_form (.of_forall h.symm) h.isInvertible
    ((contDiffAt_christoffel (m := 1) (by norm_num) h.contDiffAt_form h.isInv).differentiableAt one_ne_zero) u v a b
  rw [h.symm _ a] at h1
  linarith

theorem apply_curvature_normal (u v w : K) :
    B (f z) (curvature (christoffel B) (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) (n z)) (fderiv ℝ f z w) =
      covDerivForm (christoffel (pullField B f)) (secondIn B f n) z u v w -
        covDerivForm (christoffel (pullField B f)) (secondIn B f n) z v u w := by
  rw [h.skew, h.curvature_eq]
  simp only [map_add, map_smul, add_apply, smul_apply, h.ortho', h.val_self, smul_eq_mul]
  ring

/-- **The contracted equation of Codazzi**: `Ric(∂_w f, n) = div k(w) - d(tr k)(w)`, for the metric `f^* B`. -/
theorem ricci_normal_eq (w : K) : ricciTrace (curvature (christoffel B) (f z)) (fderiv ℝ f z w) (n z) =
    divIn (pullField B f) (secondIn B f n) z w -
      fderiv ℝ (fun y ↦ formTrace (pullField B f y) (secondIn B f n y)) z w := by
  rw [ricciTrace_apply, (hasFDerivAt_formTrace (h.contDiffAt_pull.of_le (by norm_num)) (.of_forall h.pullField_symm)
    h.isInvertible_pullField h.differentiableAt_secondIn).2 w, divIn_apply, ← formTrace_sub]
  have h0 : B (f z) (ricciEndo (curvature (christoffel B) (f z)) (fderiv ℝ f z w) (n z) (n z)) (n z) = 0 := by
    have := h.skew (n z) (fderiv ℝ f z w) (n z) (n z)
    rw [ricciEndo_apply]; linarith
  rw [h.trace_eq (β := covDerivSlot (christoffel (pullField B f)) (secondIn B f n) z w -
    covDerivForm (christoffel (pullField B f)) (secondIn B f n) z w) fun u v ↦ ?_, h0, sub_zero]
  rw [ricciEndo_apply, h.apply_curvature_normal, sub_apply, sub_apply, covDerivSlot_apply,
    covDerivForm_symm h.differentiableAt_secondIn (h.eventually_nhds.mono fun y hy ↦ hy.secondIn_symm)]

/-- **The contracted equation of Gauss**: `R̄ - |k|² + (tr k)² = tr (f^* Ric) + Ric(n, n)`, the trace, the norm and the scalar
curvature `R̄` for the metric `f^* B`. -/
theorem trace_ricci_eq : scalarCurvIn (pullField B f) z - formNormSq (pullField B f z) (secondIn B f n z) +
      formTrace (pullField B f z) (secondIn B f n z) ^ 2 =
    formTrace (pullField B f z) (gram (ricciTrace (curvature (christoffel B) (f z))).toContinuousBilinearMap (fderiv ℝ f z)) +
      ricciTrace (curvature (christoffel B) (f z)) (n z) (n z) := by
  set b := pullField B f z with hb
  set k := secondIn B f n z with hk
  set R := curvature (christoffel B) (f z) with hR
  set A := fderiv ℝ f z with hA
  -- `(v, w) ↦ B(R(n, ∂_v f) ∂_w f, n)`
  let ρ : K →L[ℝ] K →L[ℝ] ℝ := (LinearMap.mk₂ ℝ (fun v w ↦ B (f z) (R (n z) (A v) (A w)) (n z))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)).toContinuousBilinearMap
  have hρ : ∀ v w, ρ v w = B (f z) (R (n z) (A v) (A w)) (n z) := fun _ _ ↦ rfl
  -- `(v, w) ↦ k(S v, w)`
  let κ : K →L[ℝ] K →L[ℝ] ℝ := k ∘L raise b k
  have h1 : formTrace b κ = formNormSq b k := by rw [formNormSq_of_symm h.secondIn_symm]; rfl
  have hnn : ricciTrace R (n z) (n z) = formTrace b ρ := by
    rw [ricciTrace_apply, h.trace_eq (β := ρ) fun u v ↦ ?_]
    · have h2 := h.skew (n z) (n z) (n z) (n z)
      rw [ricciEndo_apply, sub_eq_self]; linarith
    · rw [ricciEndo_apply, h.skew, hρ, ← hR, ← hA, hR, curvature_antisymm (n z) (A u)]
      simp
  have hvw : gram (ricciTrace R).toContinuousBilinearMap A =
      (ricciTrace (curvature (christoffel (pullField B f)) z)).toContinuousBilinearMap + formTrace b k • k - κ - ρ := by
    ext v w
    have h3 := h.trace_eq (T := ricciEndo R (A v) (A w))
      (β := (((LinearMap.mk₂ ℝ (fun u s ↦ b (curvature (christoffel (pullField B f)) z u v w) s)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)).toContinuousBilinearMap) +
        k v w • k - (k.flip w).smulRight (k v))) fun u s ↦ by
      rw [ricciEndo_apply, hR, hA, h.curvature_eq u v w]
      simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, h.ortho, smul_zero, add_zero, ← pullField_apply,
        smulRight_apply, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply, flip_apply, ← hk, ← hb]
      rw [raise_spec (b := b) h.isInv' k u s, raise_spec (b := b) h.isInv' k v s]
    rw [gram_apply, LinearMap.toContinuousBilinearMap_apply, ricciTrace_apply, h3, formTrace_sub, formTrace_add, formTrace_smul]
    have h4 : formTrace b (((LinearMap.mk₂ ℝ (fun u s ↦ b (curvature (christoffel (pullField B f)) z u v w) s)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)).toContinuousBilinearMap)) =
        ricciTrace (curvature (christoffel (pullField B f)) z) v w := by
      rw [formTrace, ricciTrace_apply]
      congr 1
      ext u
      exact (eq_raise h.isInv' fun s ↦ rfl).symm
    have h5 : formTrace b ((k.flip w).smulRight (k v)) = κ v w := by
      have h6 : (raise b ((k.flip w).smulRight (k v)) : K →ₗ[ℝ] K) = (k.flip w : K →ₗ[ℝ] ℝ).smulRight (raise b k v) := by
        ext u
        change b.inverse (k u w • k v) = k u w • b.inverse (k v)
        rw [map_smul]
      rw [formTrace, h6, LinearMap.trace_smulRight]; rfl
    rw [h4, h5]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, LinearMap.toContinuousBilinearMap_apply, hρ, ricciEndo_apply]
    ring
  rw [hvw, formTrace_sub, formTrace_sub, formTrace_add, formTrace_smul, h1, hnn]
  change formTrace b _ - _ + _ = _
  ring

end IsNormalAlong

end Lorentz
