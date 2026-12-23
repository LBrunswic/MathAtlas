import Lorentz.Ricci.Curvature
import Lorentz.SecondFundamentalForm.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The scalar curvature and the divergence of a tensor field, in coordinates

Target T-lor-constraints (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 1: calculus on a finite-dimensional normed
space `K`. No label is marked.

`b` is a nondegenerate bilinear form, `T` a bilinear form; `B`, `k` are fields of bilinear forms, the coefficients in a chart of a
metric and of a 2-covariant tensor field. No signature is used.

* `raise b T`: the endomorphism `T^♯`, `b(T^♯ v, w) = T(v, w)` (`raise_spec`).
* `formTrace b T = tr T^♯`, that is `b^{ij} T_{ij}`; `formNormSq b T = tr (T^♯ ∘ (Tᵗ)^♯)`, that is `b^{il} b^{jm} T_{ij} T_{lm}`.
* `scalarCurvIn B y = b^{ij} Ric_{ij}`, with the conventions of `Ricci/Curvature`: positive on round spheres.
* `covDerivForm Γ k y u v w = (∇_u k)(v, w) = D_u k(v, w) - k(Γ(u, v), w) - k(v, Γ(u, w))`.
* `divIn B k y w = b^{ij} (∇_i k)(∂_j, w)`, that is `∇^i k_{ij} w^j`.
* `hasFDerivAt_formTrace`: `d(tr k)(w) = tr (∇_w k)`.
* `formTrace_pullback`, `formNormSq_pullback`, `covDerivForm_pullback`, `scalarCurvIn_pullback`, `divIn_pullback`: **naturality** under
  a map `φ` of class C² with `B = φ^* B'`, `k = φ^* k'` and `Dφ` bijective.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `ḡ` positive definite | ⚠ weakened: nondegenerate |
| `ḡ`, `k̄` smooth | ⚠ weakened: `B` of class C² (C¹ for `d tr k`), `k` differentiable, at the point |

## SCOPE (disclosed)

* Where `b` is degenerate `raise` is `0`, and where `B` is not of class C² `scalarCurvIn` is a junk value.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {K K' : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup K'] [NormedSpace ℝ K']

/-! ### Contractions with a nondegenerate form -/

/-- `T` with its **second index raised** by `b`: the endomorphism with `b(raise b T v, w) = T(v, w)`. -/
def raise (b T : K →L[ℝ] K →L[ℝ] ℝ) : K →L[ℝ] K := b.inverse ∘L T

/-- **The trace** `b^{ij} T_{ij}` of the bilinear form `T` for `b`. -/
def formTrace (b T : K →L[ℝ] K →L[ℝ] ℝ) : ℝ := LinearMap.trace ℝ K (raise b T : K →ₗ[ℝ] K)

/-- **The square of the norm** `T_{ij} T^{ij} = b^{il} b^{jm} T_{ij} T_{lm}` of the bilinear form `T` for `b`. -/
def formNormSq (b T : K →L[ℝ] K →L[ℝ] ℝ) : ℝ :=
  LinearMap.trace ℝ K ((raise b T : K →ₗ[ℝ] K) ∘ₗ (raise b T.flip : K →ₗ[ℝ] K))

variable {b T : K →L[ℝ] K →L[ℝ] ℝ} {b' T' : K' →L[ℝ] K' →L[ℝ] ℝ}

theorem raise_spec (hb : b.IsInvertible) (T : K →L[ℝ] K →L[ℝ] ℝ) (v w : K) : b (raise b T v) w = T v w := by
  rw [raise, ContinuousLinearMap.comp_apply, hb.self_apply_inverse]

theorem eq_raise (hb : b.IsInvertible) {v a : K} (h : ∀ w, b a w = T v w) : a = raise b T v :=
  hb.injective (ContinuousLinearMap.ext fun w ↦ (h w).trans (raise_spec hb T v w).symm)

theorem raise_self (hb : b.IsInvertible) : raise b b = .id ℝ K :=
  ContinuousLinearMap.ext fun _ ↦ (eq_raise hb fun _ ↦ rfl).symm

theorem formTrace_self [FiniteDimensional ℝ K] (hb : b.IsInvertible) : formTrace b b = Module.finrank ℝ K := by
  rw [formTrace, raise_self hb]; exact LinearMap.trace_id ℝ K

theorem formTrace_add (b T₁ T₂ : K →L[ℝ] K →L[ℝ] ℝ) : formTrace b (T₁ + T₂) = formTrace b T₁ + formTrace b T₂ := by
  rw [formTrace, raise, ContinuousLinearMap.comp_add]; exact map_add _ _ _

theorem formTrace_smul (b : K →L[ℝ] K →L[ℝ] ℝ) (c : ℝ) (T : K →L[ℝ] K →L[ℝ] ℝ) :
    formTrace b (c • T) = c * formTrace b T := by
  rw [formTrace, raise, ContinuousLinearMap.comp_smul]; exact map_smul _ _ _

@[simp] theorem formTrace_zero (b : K →L[ℝ] K →L[ℝ] ℝ) : formTrace b 0 = 0 := by
  rw [formTrace, raise, ContinuousLinearMap.comp_zero]; exact map_zero _

theorem formTrace_neg (b T : K →L[ℝ] K →L[ℝ] ℝ) : formTrace b (-T) = -formTrace b T := by
  rw [← neg_one_smul ℝ T, formTrace_smul]; ring

theorem formTrace_sub (b T₁ T₂ : K →L[ℝ] K →L[ℝ] ℝ) : formTrace b (T₁ - T₂) = formTrace b T₁ - formTrace b T₂ := by
  rw [sub_eq_add_neg, formTrace_add, formTrace_neg]; ring

theorem formNormSq_of_symm (h : ∀ v w, T v w = T w v) : formNormSq b T =
    LinearMap.trace ℝ K ((raise b T : K →ₗ[ℝ] K) ∘ₗ (raise b T : K →ₗ[ℝ] K)) := by
  have h1 : T.flip = T := by ext v w; exact h w v
  rw [formNormSq, h1]

theorem formNormSq_smul (b : K →L[ℝ] K →L[ℝ] ℝ) (c : ℝ) (T : K →L[ℝ] K →L[ℝ] ℝ) :
    formNormSq b (c • T) = c ^ 2 * formNormSq b T := by
  have h1 : ∀ T : K →L[ℝ] K →L[ℝ] ℝ, (raise b (c • T) : K →ₗ[ℝ] K) = c • (raise b T : K →ₗ[ℝ] K) := fun T ↦ by
    rw [raise, ContinuousLinearMap.comp_smul]; rfl
  have h2 : (c • T).flip = c • T.flip := rfl
  rw [formNormSq, formNormSq, h2, h1, h1, LinearMap.smul_comp, LinearMap.comp_smul, map_smul, map_smul]
  simp only [smul_eq_mul]; ring

@[simp] theorem formNormSq_zero (b : K →L[ℝ] K →L[ℝ] ℝ) : formNormSq b 0 = 0 := by
  simpa using formNormSq_smul b 0 0

theorem formNormSq_neg (b T : K →L[ℝ] K →L[ℝ] ℝ) : formNormSq b (-T) = formNormSq b T := by
  rw [← neg_one_smul ℝ T, formNormSq_smul]; ring

theorem formNormSq_self [FiniteDimensional ℝ K] (hb : b.IsInvertible) (hs : ∀ v w, b v w = b w v) : formNormSq b b = Module.finrank ℝ K := by
  rw [formNormSq_of_symm hs, raise_self hb]; exact LinearMap.trace_id ℝ K

/-- Endomorphisms conjugate by a linear bijection have the same trace. -/
theorem trace_eq_of_semiconj {A : K →L[ℝ] K'} (hA : Function.Bijective A) {S : K →ₗ[ℝ] K} {S' : K' →ₗ[ℝ] K'}
    (h : ∀ v, A (S v) = S' (A v)) : LinearMap.trace ℝ K S = LinearMap.trace ℝ K' S' := by
  let L : K ≃ₗ[ℝ] K' := LinearEquiv.ofBijective (A : K →ₗ[ℝ] K') hA
  rw [← LinearMap.trace_conj' S L]
  congr 1
  ext v'
  obtain ⟨v, rfl⟩ := L.surjective v'
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact h v

section Natural

variable {A : K →L[ℝ] K'} (hA : Function.Bijective A) (hb : b.IsInvertible) (hb' : b'.IsInvertible)
  (hbA : ∀ v w, b v w = b' (A v) (A w)) (hTA : ∀ v w, T v w = T' (A v) (A w))
include hA hb hb' hbA hTA

theorem raise_pullback (v : K) : A (raise b T v) = raise b' T' (A v) := by
  refine eq_raise hb' fun w' ↦ ?_
  obtain ⟨w, rfl⟩ := hA.2 w'
  rw [← hbA, ← hTA, raise_spec hb]

/-- **The trace is natural** under a linear bijection. -/
theorem formTrace_pullback : formTrace b T = formTrace b' T' :=
  trace_eq_of_semiconj hA fun v ↦ raise_pullback hA hb hb' hbA hTA v

/-- **The norm is natural** under a linear bijection. -/
theorem formNormSq_pullback : formNormSq b T = formNormSq b' T' :=
  trace_eq_of_semiconj hA fun v ↦ by
    change A (raise b T (raise b T.flip v)) = raise b' T' (raise b' T'.flip (A v))
    rw [raise_pullback hA hb hb' hbA hTA, raise_pullback (T := T.flip) (T' := T'.flip) hA hb hb' hbA fun v w ↦ hTA w v]

end Natural

/-! ### The scalar curvature and the divergence -/

/-- **The covariant derivative of a field of bilinear forms**:
`(∇_u k)(v, w) = D_u k(v, w) - k(Γ(u, v), w) - k(v, Γ(u, w))`. -/
def covDerivForm (Γ : K → K →L[ℝ] K →L[ℝ] K) (k : K → K →L[ℝ] K →L[ℝ] ℝ) (y u : K) : K →L[ℝ] K →L[ℝ] ℝ :=
  fderiv ℝ k y u - k y ∘L Γ y u - (k y).bilinearComp (.id ℝ K) (Γ y u)

variable {Γ : K → K →L[ℝ] K →L[ℝ] K} {k k₂ : K → K →L[ℝ] K →L[ℝ] ℝ} {y : K}

theorem covDerivForm_apply (u v w : K) : covDerivForm Γ k y u v w =
    fderiv ℝ k y u v w - k y (Γ y u v) w - k y v (Γ y u w) := rfl

theorem covDerivForm_congr (h : k =ᶠ[𝓝 y] k₂) (u : K) : covDerivForm Γ k y u = covDerivForm Γ k₂ y u := by
  rw [covDerivForm, covDerivForm, h.fderiv_eq, h.eq_of_nhds]

theorem covDerivForm_symm (hk : DifferentiableAt ℝ k y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, k z v w = k z w v) (u v w : K) :
    covDerivForm Γ k y u v w = covDerivForm Γ k y u w v := by
  rw [covDerivForm_apply, covDerivForm_apply, fderiv_symm hk hs, hs.self_of_nhds (Γ y u v), hs.self_of_nhds v]
  ring

variable [FiniteDimensional ℝ K] [FiniteDimensional ℝ K']

/-- **The scalar curvature** `b^{ij} Ric_{ij}` of the field `B` of symmetric nondegenerate forms, at `y`. -/
def scalarCurvIn (B : K → K →L[ℝ] K →L[ℝ] ℝ) (y : K) : ℝ :=
  formTrace (B y) (ricciTrace (curvature (christoffel B) y)).toContinuousBilinearMap

/-- `(u, v) ↦ (∇_u k)(v, w)`, for `w` fixed. -/
def covDerivSlot (Γ : K → K →L[ℝ] K →L[ℝ] K) (k : K → K →L[ℝ] K →L[ℝ] ℝ) (y w : K) : K →L[ℝ] K →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v ↦ covDerivForm Γ k y u v w)
    (fun a b v ↦ by simp only [covDerivForm_apply, map_add, add_apply]; ring)
    (fun c a v ↦ by simp only [covDerivForm_apply, map_smul, smul_apply, smul_eq_mul]; ring)
    (fun u a b ↦ by simp) (fun c u a ↦ by simp)).toContinuousBilinearMap

@[simp] theorem covDerivSlot_apply (u v w : K) : covDerivSlot Γ k y w u v = covDerivForm Γ k y u v w := rfl

/-- **The divergence** `w ↦ ∇^i k_{ij} w^j = b^{il} (∇_l k)(∂_i, w)` of the field `k` for the Levi-Civita connection of `B`. -/
def divIn (B k : K → K →L[ℝ] K →L[ℝ] ℝ) (y : K) : K →ₗ[ℝ] ℝ where
  toFun w := formTrace (B y) (covDerivSlot (christoffel B) k y w)
  map_add' v w := by
    rw [← formTrace_add]; congr 1; ext a c; simp
  map_smul' c w := by
    rw [RingHom.id_apply, smul_eq_mul, ← formTrace_smul]; congr 1; ext a c; simp

theorem divIn_apply (B k : K → K →L[ℝ] K →L[ℝ] ℝ) (y w : K) :
    divIn B k y w = formTrace (B y) (covDerivSlot (christoffel B) k y w) := rfl

variable {B : K → K →L[ℝ] K →L[ℝ] ℝ}

theorem scalarCurvIn_congr {B₂ : K → K →L[ℝ] K →L[ℝ] ℝ} (h : B =ᶠ[𝓝 y] B₂) : scalarCurvIn B y = scalarCurvIn B₂ y := by
  have h1 : christoffel B =ᶠ[𝓝 y] christoffel B₂ := h.eventually_nhds.mono fun z hz ↦ christoffel_congr hz
  rw [scalarCurvIn, scalarCurvIn, curvature_congr h1, h.eq_of_nhds]

theorem divIn_congr {B₂ : K → K →L[ℝ] K →L[ℝ] ℝ} (h : B =ᶠ[𝓝 y] B₂) (hk : k =ᶠ[𝓝 y] k₂) : divIn B k y = divIn B₂ k₂ y := by
  ext w
  rw [divIn_apply, divIn_apply, h.eq_of_nhds]
  congr 1
  ext u v
  simp only [covDerivSlot_apply, covDerivForm_apply, christoffel_congr h, hk.fderiv_eq, hk.eq_of_nhds]

theorem divIn_neg (B k : K → K →L[ℝ] K →L[ℝ] ℝ) (y w : K) : divIn B (-k) y w = -divIn B k y w := by
  rw [divIn_apply, divIn_apply, ← formTrace_neg]
  congr 1
  ext u v
  rw [neg_apply, neg_apply, covDerivSlot_apply, covDerivSlot_apply, covDerivForm_apply, covDerivForm_apply, fderiv_neg]
  simp only [Pi.neg_apply, neg_apply]
  ring

/-! ### The derivative of the trace -/

/-- **`d(tr k)(w) = tr (∇_w k)`**: the trace commutes with the Levi-Civita connection. -/
theorem hasFDerivAt_formTrace (hB : ContDiffAt ℝ 1 B y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v)
    (hi : ∀ᶠ z in 𝓝 y, (B z).IsInvertible) (hk : DifferentiableAt ℝ k y) :
    DifferentiableAt ℝ (fun z ↦ formTrace (B z) (k z)) y ∧
      ∀ w, fderiv ℝ (fun z ↦ formTrace (B z) (k z)) y w = formTrace (B y) (covDerivForm (christoffel B) k y w) := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hi0 := hi.self_of_nhds
  have hBd := hB.differentiableAt one_ne_zero
  have hA : DifferentiableAt ℝ (fun z ↦ raise (B z) (k z)) y := by
    obtain ⟨e, he⟩ := id hi0
    have h1 : ContDiffAt ℝ 1 (fun z ↦ (B z).inverse) y := by
      have h := contDiffAt_map_inverse (n := 1) e
      rw [he] at h
      exact h.comp y hB
    exact (h1.differentiableAt one_ne_zero).clm_comp hk
  let t : (K →L[ℝ] K) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ K) ∘ₗ (ContinuousLinearMap.coeLM ℝ : (K →L[ℝ] K) →ₗ[ℝ] (K →ₗ[ℝ] K)))
  have h2 : HasFDerivAt (fun z ↦ formTrace (B z) (k z)) (t ∘L fderiv ℝ (fun z ↦ raise (B z) (k z)) y) y :=
    t.hasFDerivAt.comp y hA.hasFDerivAt
  refine ⟨h2.differentiableAt, fun w ↦ ?_⟩
  rw [h2.fderiv]
  change LinearMap.trace ℝ K ((fderiv ℝ (fun z ↦ raise (B z) (k z)) y w : K →L[ℝ] K) : K →ₗ[ℝ] K) = _
  set A := raise (B y) (k y) with hAdef
  set G := christoffel B y w with hG
  have key : (fderiv ℝ (fun z ↦ raise (B z) (k z)) y w : K →L[ℝ] K) =
      raise (B y) (covDerivForm (christoffel B) k y w) - G ∘L A + A ∘L G := by
    ext v
    refine hi0.injective (ContinuousLinearMap.ext fun s ↦ ?_)
    have cv := hasFDerivAt_const (𝕜 := ℝ) v y
    have cs := hasFDerivAt_const (𝕜 := ℝ) s y
    have e1 := (hBd.hasFDerivAt.clm_apply (hA.hasFDerivAt.clm_apply cv)).clm_apply cs
    have e2 := (hk.hasFDerivAt.clm_apply cv).clm_apply cs
    have e3 := e1.unique (e2.congr_of_eventuallyEq (hi.mono fun z hz ↦ raise_spec hz (k z) v s))
    have e4 := congrArg (fun L : K →L[ℝ] ℝ ↦ L w) e3
    simp at e4
    rw [fderiv_eq_christoffel hBd hs hi0, ← hAdef] at e4
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_add, map_sub]
    rw [raise_spec hi0, covDerivForm_apply, hAdef, raise_spec hi0, ← hAdef]
    have e5 : B y (A v) (christoffel B y w s) = k y v (christoffel B y w s) := raise_spec hi0 _ _ _
    rw [e5] at e4
    linarith
  rw [key]
  have e6 : (((raise (B y) (covDerivForm (christoffel B) k y w) - G ∘L A + A ∘L G : K →L[ℝ] K)) : K →ₗ[ℝ] K) =
      (raise (B y) (covDerivForm (christoffel B) k y w) : K →ₗ[ℝ] K) - (G : K →ₗ[ℝ] K) * (A : K →ₗ[ℝ] K) +
        (A : K →ₗ[ℝ] K) * (G : K →ₗ[ℝ] K) := rfl
  rw [e6, map_add, map_sub, LinearMap.trace_mul_comm ℝ (G : K →ₗ[ℝ] K)]
  simp [formTrace]

/-! ### Naturality -/

section Natural

variable {B' k' : K' → K' →L[ℝ] K' →L[ℝ] ℝ} {φ : K → K'}

omit [FiniteDimensional ℝ K] [FiniteDimensional ℝ K'] in
/-- **The covariant derivative is natural** under a map that carries the connection to the connection. -/
theorem covDerivForm_pullback {Γ' : K' → K' →L[ℝ] K' →L[ℝ] K'} (hφ : ContDiffAt ℝ 2 φ y) (hk' : DifferentiableAt ℝ k' (φ y))
    (hk : k =ᶠ[𝓝 y] pullField k' φ)
    (h : ∀ v w, fderiv ℝ φ y (Γ y v w) = fderiv ℝ (fderiv ℝ φ) y v w + Γ' (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w))
    (u v w : K) : covDerivForm Γ k y u v w =
      covDerivForm Γ' k' (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y v) (fderiv ℝ φ y w) := by
  rw [covDerivForm_congr hk, covDerivForm_apply, covDerivForm_apply, fderiv_pullField_apply hk' hφ, pullField_apply,
    pullField_apply, h, h]
  simp only [map_add, add_apply]
  ring

variable (hφ : ContDiffAt ℝ 2 φ y) (hφ' : Function.Bijective (fderiv ℝ φ y))
  (hB : B =ᶠ[𝓝 y] pullField B' φ) (hBd : ContDiffAt ℝ 2 B y) (hBd' : ContDiffAt ℝ 2 B' (φ y))
  (hs' : ∀ z v w, B' z v w = B' z w v) (hi : ∀ᶠ z in 𝓝 y, (B z).IsInvertible) (hi' : ∀ᶠ z in 𝓝 (φ y), (B' z).IsInvertible)
include hφ hφ' hB hBd hBd' hs' hi hi'

omit [FiniteDimensional ℝ K'] in
/-- The transformation law of the Christoffel map near `y`. -/
theorem eventually_christoffel_pullback : ∀ᶠ z in 𝓝 y, ∀ v w, fderiv ℝ φ z (christoffel B z v w) =
    fderiv ℝ (fderiv ℝ φ) z v w + christoffel B' (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w) := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  have h1 : ∀ᶠ z in 𝓝 y, Function.Surjective (fderiv ℝ φ z) := by
    let L : K ≃L[ℝ] K' := (LinearEquiv.ofBijective (fderiv ℝ φ y : K →ₗ[ℝ] K') hφ').toContinuousLinearEquiv
    have h2 : (L : K →L[ℝ] K') = fderiv ℝ φ y := by ext v; rfl
    have h3 : range ((↑) : (K ≃L[ℝ] K') → K →L[ℝ] K') ∈ 𝓝 (fderiv ℝ φ y) := h2 ▸ ContinuousLinearEquiv.nhds L
    filter_upwards [(hφ.fderiv_right (m := 1) (by norm_num)).continuousAt.preimage_mem_nhds h3] with z hz
    obtain ⟨M, hM⟩ := hz
    rw [← hM]; exact M.surjective
  filter_upwards [hφ.eventually (by simp), hB.eventually_nhds, hBd.eventually (by simp),
    hφ.continuousAt.eventually (hBd'.eventually (by simp)), hi, hφ.continuousAt.eventually hi', h1]
    with z a1 a2 a3 a4 a5 a6 a7 v w
  exact christoffel_pullback_of_differentiableAt a1 (a3.differentiableAt two_ne_zero) (a4.differentiableAt two_ne_zero)
    (hs' _) (a2.mono fun x hx a b ↦ by rw [hx, pullField_apply]) a5 a6 a7 v w

/-- **The scalar curvature is natural.** -/
theorem scalarCurvIn_pullback : scalarCurvIn B y = scalarCurvIn B' (φ y) := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  haveI : CompleteSpace K' := FiniteDimensional.complete ℝ K'
  have h := eventually_christoffel_pullback hφ hφ' hB hBd hBd' hs' hi hi'
  have hR := curvature_pullback hφ (contDiffAt_christoffel (m := 1) (by norm_num) hBd hi.self_of_nhds)
    (contDiffAt_christoffel (m := 1) (by norm_num) hBd' hi'.self_of_nhds) h
  refine formTrace_pullback hφ' hi.self_of_nhds hi'.self_of_nhds
    (fun v w ↦ by rw [hB.eq_of_nhds, pullField_apply]) fun v w ↦ ?_
  simp only [LinearMap.toContinuousBilinearMap_apply]
  exact (ricciTrace_pullback hφ' hR v w).symm

/-- **The divergence is natural.** -/
theorem divIn_pullback (hk' : DifferentiableAt ℝ k' (φ y)) (hk : k =ᶠ[𝓝 y] pullField k' φ) (w : K) :
    divIn B k y w = divIn B' k' (φ y) (fderiv ℝ φ y w) := by
  have h := eventually_christoffel_pullback hφ hφ' hB hBd hBd' hs' hi hi'
  refine formTrace_pullback hφ' hi.self_of_nhds hi'.self_of_nhds
    (fun v w ↦ by rw [hB.eq_of_nhds, pullField_apply]) fun u v ↦ ?_
  exact covDerivForm_pullback hφ hk' hk h.self_of_nhds u v w

end Natural

end Lorentz
