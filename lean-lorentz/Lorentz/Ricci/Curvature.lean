import Lorentz.Geodesic.Christoffel
import Mathlib.LinearAlgebra.Trace

/-!
# The curvature of a Christoffel map on a normed space, and its Ricci contraction

Target T-lor-ricci (`programme/roadmap.toml`). No label is marked.

`Γ : E → E →L[ℝ] E →L[ℝ] E` is a Christoffel map: `∇_u X = DX(u) + Γ(u, X)`.

**Conventions** (those of Misner–Thorne–Wheeler and Hawking–Ellis, from memory; O'Neill's Riemann tensor has the
opposite sign, his Ricci tensor is the same):

* `curvature Γ y u v w` is `R(u, v)w = ∇_u∇_v w - ∇_v∇_u w - ∇_[u,v] w`, that is
  `D_uΓ(v, w) - D_vΓ(u, w) + Γ(u, Γ(v, w)) - Γ(v, Γ(u, w))`. With `R(∂_c, ∂_d)∂_b = R^a_{bcd} ∂_a`:
  `R^a_{bcd} = ∂_c Γ^a_{db} - ∂_d Γ^a_{cb} + Γ^a_{ce} Γ^e_{db} - Γ^a_{de} Γ^e_{cb}`.
* `ricciTrace R v w` is `Ric(v, w) = tr (u ↦ R(u, v)w)`, that is `Ric_{db} = R^a_{bad}`. It is positive on round spheres (by hand).

* `curvature_eq_commutator`: the definition is the commutator of the covariant derivatives.
* `contDiffAt_three_of_christoffel`: a C² map that carries a C¹ Christoffel map to a C¹ one is of class C³.
* `curvature_pullback`: **such a map carries the curvature to the curvature**, `Dφ(R(u, v)w) = R'(Dφ u, Dφ v)(Dφ w)`.
* `ricciTrace_pullback`: hence the Ricci contraction to the Ricci contraction, when `Dφ` is bijective.
* `curvature_antisymm`, `curvature_bianchi`, `curvature_skew`, `ricciTrace_symm`: the symmetries, for the Christoffel map
  of a field of symmetric bilinear forms. The Ricci form is symmetric.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `B` of class C² | weakened: `Γ` of class C¹ at the point, for the naturality; differentiable, for the commutator and the Bianchi identity. Carried in `curvature_skew` and `ricciTrace_symm` |
| `φ` of class C³ | weakened: C² |
| `E` finite-dimensional | not used for the curvature; carried for the symmetry of the Ricci form |

## SCOPE (disclosed)

* `ricciTrace` is `0`, a junk value, in infinite dimension, as `LinearMap.trace` is.
* Where `Γ` is not differentiable, `curvature` is a junk value.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Half of the curvature, before the antisymmetrisation in `(u, v)`: `D_uΓ(v, w) + Γ(u, Γ(v, w))`. -/
def preCurvature (Γ : E → E →L[ℝ] E →L[ℝ] E) (y : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ Γ y + (compL ℝ E E E).bilinearComp (Γ y) (Γ y)

/-- **The curvature** `R(u, v)w` of the Christoffel map `Γ` at `y`; the conventions are in the module docstring. -/
def curvature (Γ : E → E →L[ℝ] E →L[ℝ] E) (y : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  preCurvature Γ y - (preCurvature Γ y).flip

variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {Γ' : E' → E' →L[ℝ] E' →L[ℝ] E'} {y : E}

/-- `R(u, v)w = D_uΓ(v, w) - D_vΓ(u, w) + Γ(u, Γ(v, w)) - Γ(v, Γ(u, w))`. -/
theorem curvature_apply (u v w : E) : curvature Γ y u v w =
    fderiv ℝ Γ y u v w - fderiv ℝ Γ y v u w + Γ y u (Γ y v w) - Γ y v (Γ y u w) := by
  change (fderiv ℝ Γ y u v w + Γ y u (Γ y v w)) - (fderiv ℝ Γ y v u w + Γ y v (Γ y u w)) = _
  abel

theorem curvature_congr {Γ₂ : E → E →L[ℝ] E →L[ℝ] E} (h : Γ =ᶠ[𝓝 y] Γ₂) : curvature Γ y = curvature Γ₂ y := by
  rw [curvature, curvature, preCurvature, preCurvature, h.fderiv_eq, h.eq_of_nhds]

/-- A Christoffel map that vanishes near `y` has no curvature there. -/
theorem curvature_of_eventuallyEq_zero (h : Γ =ᶠ[𝓝 y] fun _ ↦ 0) : curvature Γ y = 0 := by
  rw [curvature_congr h]
  ext u v w
  simp [curvature_apply]

theorem hasFDerivAt_christoffel_apply (hΓ : DifferentiableAt ℝ Γ y) (v w : E) :
    HasFDerivAt (fun z ↦ Γ z v w) (((fderiv ℝ Γ y).flip v).flip w) y := by
  have h := (hΓ.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y)
  refine h.congr_fderiv ?_
  ext a
  simp

/-- The covariant derivative `∇_u X` of a vector field in the constant direction `u`. -/
def covDeriv (Γ : E → E →L[ℝ] E →L[ℝ] E) (u : E) (X : E → E) (z : E) : E := fderiv ℝ X z u + Γ z u (X z)

/-- **The curvature is the commutator of the covariant derivatives**: `∇_u∇_v X - ∇_v∇_u X = R(u, v)X` for constant fields
`u`, `v`, whose bracket is `0`, and `X` of class C². -/
theorem curvature_eq_commutator (hΓ : DifferentiableAt ℝ Γ y) {X : E → E} (hX : ContDiffAt ℝ 2 X y) (u v : E) :
    covDeriv Γ u (covDeriv Γ v X) y - covDeriv Γ v (covDeriv Γ u X) y = curvature Γ y u v (X y) := by
  have h1 := (hX.differentiableAt two_ne_zero).hasFDerivAt
  have h2 := ((hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : ∀ a, HasFDerivAt (covDeriv Γ a X) _ y := fun a ↦
    (h2.clm_apply (hasFDerivAt_const a y)).add
      ((hΓ.hasFDerivAt.clm_apply (hasFDerivAt_const a y)).clm_apply h1)
  have h4 : fderiv ℝ (fderiv ℝ X) y u v = fderiv ℝ (fderiv ℝ X) y v u := hX.isSymmSndFDerivAt (by simp) u v
  change (fderiv ℝ (covDeriv Γ v X) y u + Γ y u (fderiv ℝ X y v + Γ y v (X y))) -
    (fderiv ℝ (covDeriv Γ u X) y v + Γ y v (fderiv ℝ X y u + Γ y u (X y))) = _
  rw [(h3 u).fderiv, (h3 v).fderiv, curvature_apply]
  simp [h4]
  abel

/-! ### Naturality -/

section Natural

variable {φ : E → E'}

/-- **A C² map that carries a C¹ Christoffel map to a C¹ one is of class C³**: `D²φ` is then a C¹ expression in `Dφ`. -/
theorem contDiffAt_three_of_christoffel (hφ : ContDiffAt ℝ 2 φ y) (hΓ : ContDiffAt ℝ 1 Γ y)
    (hΓ' : ContDiffAt ℝ 1 Γ' (φ y))
    (h : ∀ᶠ z in 𝓝 y, ∀ v w, fderiv ℝ φ z (Γ z v w) =
      fderiv ℝ (fderiv ℝ φ) z v w + Γ' (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w)) : ContDiffAt ℝ 3 φ y := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ φ) y := hφ.fderiv_right (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fun z ↦ Γ' (φ z)) y := hΓ'.comp y (hφ.of_le (by norm_num))
  have h2 : fderiv ℝ (fderiv ℝ φ) =ᶠ[𝓝 y] fun z ↦ (compL ℝ E E E' (fderiv ℝ φ z)) ∘L Γ z -
      ((compL ℝ E E' E').flip (fderiv ℝ φ z)) ∘L ((Γ' (φ z)) ∘L fderiv ℝ φ z) := by
    filter_upwards [h] with z hz
    ext v w
    exact (sub_eq_of_eq_add (hz v w)).symm
  have h3 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ φ)) y := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ h2
    exact (((compL ℝ E E E').contDiff.contDiffAt.comp y hD).clm_comp hΓ).sub
      ((((compL ℝ E E' E').flip).contDiff.contDiffAt.comp y hD).clm_comp (h1.clm_comp hD))
  have key : ∀ {G : Type (max u u')} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {n : ℕ},
      ContDiffAt ℝ 1 f y → ContDiffAt ℝ n (fderiv ℝ f) y → ContDiffAt ℝ (n + 1) f y := by
    intro G _ _ f n hf hf'
    refine contDiffAt_succ_iff_hasFDerivAt.2 ⟨fderiv ℝ f, ?_, hf'⟩
    refine ⟨_, hf.eventually (by simp), fun z hz ↦
      (ContDiffAt.differentiableAt (show ContDiffAt ℝ 1 f z from hz) one_ne_zero).hasFDerivAt⟩
  have h4 : ContDiffAt ℝ 2 (fderiv ℝ φ) y := by
    have := key (n := 1) hD (by exact_mod_cast h3)
    norm_num at this
    exact this
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 2)).2 ⟨fderiv ℝ φ, ?_, by exact_mod_cast h4⟩
  exact ⟨_, hφ.eventually (by simp), fun z hz ↦
    (ContDiffAt.differentiableAt (show ContDiffAt ℝ 2 φ z from hz) two_ne_zero).hasFDerivAt⟩

/-- **The curvature is natural**: a C² map `φ` that carries `Γ` to `Γ'` near `y`, both of class C¹, carries the curvature of
`Γ` to that of `Γ'`. -/
theorem curvature_pullback (hφ : ContDiffAt ℝ 2 φ y) (hΓ : ContDiffAt ℝ 1 Γ y)
    (hΓ' : ContDiffAt ℝ 1 Γ' (φ y))
    (h : ∀ᶠ z in 𝓝 y, ∀ v w, fderiv ℝ φ z (Γ z v w) =
      fderiv ℝ (fderiv ℝ φ) z v w + Γ' (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w)) (u v w : E) :
    fderiv ℝ φ y (curvature Γ y u v w) =
      curvature Γ' (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y v) (fderiv ℝ φ y w) := by
  have h3 := contDiffAt_three_of_christoffel hφ hΓ hΓ' h
  have hD2 : ContDiffAt ℝ 2 (fderiv ℝ φ) y := h3.fderiv_right (by norm_num)
  have d1 := (hφ.differentiableAt two_ne_zero).hasFDerivAt
  have d2 := (hD2.differentiableAt two_ne_zero).hasFDerivAt
  have d3 := ((hD2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have dΓ := (hΓ.differentiableAt one_ne_zero).hasFDerivAt
  have dΓ' := (hΓ'.differentiableAt one_ne_zero).hasFDerivAt.comp y d1
  have hs2 : ∀ a b, fderiv ℝ (fderiv ℝ φ) y a b = fderiv ℝ (fderiv ℝ φ) y b a := hφ.isSymmSndFDerivAt (by simp)
  have hs3 : ∀ a b, fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y a b = fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y b a :=
    hD2.isSymmSndFDerivAt (by simp)
  have h0 := h.self_of_nhds
  -- the derivative of the transformation law
  have key : ∀ a b c, fderiv ℝ (fderiv ℝ φ) y a (Γ y b c) + fderiv ℝ φ y (fderiv ℝ Γ y a b c) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y a b c +
        (fderiv ℝ Γ' (φ y) (fderiv ℝ φ y a) (fderiv ℝ φ y b) (fderiv ℝ φ y c) +
          Γ' (φ y) (fderiv ℝ (fderiv ℝ φ) y a b) (fderiv ℝ φ y c) +
          Γ' (φ y) (fderiv ℝ φ y b) (fderiv ℝ (fderiv ℝ φ) y a c)) := by
    intro a b c
    have cb := hasFDerivAt_const (𝕜 := ℝ) b y
    have cc := hasFDerivAt_const (𝕜 := ℝ) c y
    have e1 := d2.clm_apply ((dΓ.clm_apply cb).clm_apply cc)
    have e2 := ((d3.clm_apply cb).clm_apply cc).add
      ((dΓ'.clm_apply (d2.clm_apply cb)).clm_apply (d2.clm_apply cc))
    have e3 := e1.unique (e2.congr_of_eventuallyEq (h.mono fun z hz ↦ hz b c))
    have e4 := congrArg (fun L : E →L[ℝ] E' ↦ L a) e3
    simp at e4
    rw [add_comm, e4]
    abel
  have k1 := key u v w
  have k2 := key v u w
  rw [← eq_sub_iff_add_eq'] at k1 k2
  rw [curvature_apply, curvature_apply, map_sub, map_add, map_sub, k1, k2, h0 u, h0 v (Γ y u w), h0 v w, h0 u w,
    hs3 v u, hs2 v u, map_add, map_add]
  abel

end Natural

/-! ### The Ricci contraction -/

/-- The linear map `u ↦ R(u, v)w`. -/
def ricciEndo (R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (v w : E) : E →ₗ[ℝ] E := ((R.flip v).flip w : E →L[ℝ] E)

@[simp] theorem ricciEndo_apply (R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (u v w : E) : ricciEndo R v w u = R u v w := rfl

/-- **The Ricci contraction** `Ric(v, w) = tr (u ↦ R(u, v)w)`. -/
def ricciTrace (R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w ↦ LinearMap.trace ℝ E (ricciEndo R v w))
    (fun a b w ↦ by rw [← map_add]; congr 1; ext u; simp)
    (fun c a w ↦ by rw [← map_smul]; congr 1; ext u; simp)
    (fun v a b ↦ by rw [← map_add]; congr 1; ext u; simp)
    (fun c v a ↦ by rw [← map_smul]; congr 1; ext u; simp)

theorem ricciTrace_apply (R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (v w : E) :
    ricciTrace R v w = LinearMap.trace ℝ E (ricciEndo R v w) := rfl

/-- **The Ricci contraction is natural** under a linear bijection that carries `R` to `R'`. -/
theorem ricciTrace_pullback {R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E} {R' : E' →L[ℝ] E' →L[ℝ] E' →L[ℝ] E'} {A : E →L[ℝ] E'}
    (hA : Function.Bijective A) (h : ∀ u v w, A (R u v w) = R' (A u) (A v) (A w)) (v w : E) :
    ricciTrace R' (A v) (A w) = ricciTrace R v w := by
  let L : E ≃ₗ[ℝ] E' := LinearEquiv.ofBijective (A : E →ₗ[ℝ] E') hA
  rw [ricciTrace_apply, ricciTrace_apply, ← LinearMap.trace_conj' (ricciEndo R v w) L]
  congr 1
  ext u'
  obtain ⟨u, rfl⟩ := L.surjective u'
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (h u v w).symm

/-! ### The symmetries -/

theorem curvature_antisymm (u v w : E) : curvature Γ y u v w = -curvature Γ y v u w := by
  rw [curvature_apply, curvature_apply]; abel

/-- **The first Bianchi identity**, for a symmetric Christoffel map. -/
theorem curvature_bianchi (hΓ : DifferentiableAt ℝ Γ y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, Γ z v w = Γ z w v) (u v w : E) :
    curvature Γ y u v w + curvature Γ y v w u + curvature Γ y w u v = 0 := by
  have h1 : ∀ a b c, fderiv ℝ Γ y a b c = fderiv ℝ Γ y a c b := fun a b c ↦ by
    have := (hasFDerivAt_christoffel_apply hΓ b c).unique
      ((hasFDerivAt_christoffel_apply hΓ c b).congr_of_eventuallyEq (hs.mono fun z hz ↦ hz b c))
    exact congrArg (fun L : E →L[ℝ] E ↦ L a) this
  have h0 := hs.self_of_nhds
  simp only [curvature_apply]
  rw [h1 u v w, h1 v w u, h1 w u v, h0 w u, h0 v w, h0 u v]
  abel

section Form

variable {B : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- **`R(u, v)` is skew for the metric**: `B(R(u, v)w, z) + B(w, R(u, v)z) = 0`. -/
theorem curvature_skew (hB : ContDiffAt ℝ 2 B y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v)
    (hinv : ∀ᶠ z in 𝓝 y, (B z).IsInvertible) (hΓ : DifferentiableAt ℝ (christoffel B) y) (u v w z : E) :
    B y (curvature (christoffel B) y u v w) z + B y w (curvature (christoffel B) y u v z) = 0 := by
  have hBd := (hB.differentiableAt two_ne_zero)
  have h2 := ((hB.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsnd : ∀ a b, fderiv ℝ (fderiv ℝ B) y a b = fderiv ℝ (fderiv ℝ B) y b a := hB.isSymmSndFDerivAt (by simp)
  have hpar : ∀ᶠ x in 𝓝 y, ∀ a b c, fderiv ℝ B x a b c =
      B x (christoffel B x a b) c + B x b (christoffel B x a c) := by
    filter_upwards [hB.eventually (by simp), hs.eventually_nhds, hinv] with x h1 h2 h3 a b c
    exact fderiv_eq_christoffel (h1.differentiableAt two_ne_zero) h2 h3 a b c
  have hp := hpar.self_of_nhds
  have key : ∀ a b, fderiv ℝ (fderiv ℝ B) y a b w z =
      (B y (christoffel B y a (christoffel B y b w)) z + B y (christoffel B y b w) (christoffel B y a z)) +
        B y (fderiv ℝ (christoffel B) y a b w) z +
      ((B y (christoffel B y a w) (christoffel B y b z) + B y w (christoffel B y a (christoffel B y b z))) +
        B y w (fderiv ℝ (christoffel B) y a b z)) := by
    intro a b
    have cb := hasFDerivAt_const (𝕜 := ℝ) b y
    have cw := hasFDerivAt_const (𝕜 := ℝ) w y
    have cz := hasFDerivAt_const (𝕜 := ℝ) z y
    have e1 := ((h2.clm_apply cb).clm_apply cw).clm_apply cz
    have e2 := (hBd.hasFDerivAt.clm_apply ((hΓ.hasFDerivAt.clm_apply cb).clm_apply cw)).clm_apply cz
    have e3 := (hBd.hasFDerivAt.clm_apply cw).clm_apply ((hΓ.hasFDerivAt.clm_apply cb).clm_apply cz)
    have e4 := e1.unique ((e2.add e3).congr_of_eventuallyEq (hpar.mono fun x hx ↦ hx b w z))
    have e5 := congrArg (fun L : E →L[ℝ] ℝ ↦ L a) e4
    simp at e5
    rw [e5, hp a (christoffel B y b w) z, hp a w (christoffel B y b z)]
    ring
  have k1 := key u v
  rw [hsnd u v, key v u] at k1
  rw [curvature_apply, curvature_apply]
  simp only [map_sub, map_add, add_apply, sub_apply]
  linarith

/-- An endomorphism skew for a nondegenerate form has trace `0`. -/
theorem trace_eq_zero_of_skew [FiniteDimensional ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : b.IsInvertible) {A : E →ₗ[ℝ] E}
    (hA : ∀ v w, b (A v) w + b v (A w) = 0) : LinearMap.trace ℝ E A = 0 := by
  obtain ⟨L, hL⟩ := hb
  let T : E ≃ₗ[ℝ] Module.Dual ℝ E := L.toLinearEquiv.trans LinearMap.toContinuousLinearMap.symm
  have hT : ∀ v w, T v w = b v w := fun v w ↦ by rw [← hL]; rfl
  have h1 : T.conj A = -Module.Dual.transpose (R := ℝ) A := by
    ext l w
    obtain ⟨v, rfl⟩ := T.surjective l
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hT]
    change _ = -(T v (A w))
    rw [hT]
    linarith [hA v w]
  have h2 := LinearMap.trace_conj' A T
  rw [h1, map_neg, LinearMap.trace_transpose'] at h2
  linarith

/-- **The Ricci form is symmetric.** -/
theorem ricciTrace_symm [FiniteDimensional ℝ E] (hB : ContDiffAt ℝ 2 B y)
    (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v) (hinv : ∀ᶠ z in 𝓝 y, (B z).IsInvertible) (v w : E) :
    ricciTrace (curvature (christoffel B) y) v w = ricciTrace (curvature (christoffel B) y) w v := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hΓ : DifferentiableAt ℝ (christoffel B) y :=
    (contDiffAt_christoffel (m := 1) (by norm_num) hB hinv.self_of_nhds).differentiableAt one_ne_zero
  have hΓs : ∀ᶠ z in 𝓝 y, ∀ v w, christoffel B z v w = christoffel B z w v := by
    filter_upwards [hB.eventually (by simp), hs.eventually_nhds] with x h1 h2 a b
    exact christoffel_symm (h1.differentiableAt two_ne_zero) h2 a b
  rw [ricciTrace_apply, ricciTrace_apply, ← sub_eq_zero, ← map_sub]
  have h1 : ricciEndo (curvature (christoffel B) y) v w - ricciEndo (curvature (christoffel B) y) w v =
      -((curvature (christoffel B) y v w : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    ext u
    have h2 := curvature_bianchi hΓ hΓs u v w
    rw [curvature_antisymm w u v] at h2
    simp only [LinearMap.sub_apply, ricciEndo_apply, LinearMap.neg_apply, coe_coe]
    rw [← sub_eq_zero, ← h2]
    abel
  rw [h1, map_neg, trace_eq_zero_of_skew hinv.self_of_nhds
    fun a b ↦ curvature_skew hB hs hinv hΓ v w a b, neg_zero]

end Form

end Lorentz
