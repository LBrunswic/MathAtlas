import Lorentz.MetricRegularity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# The Christoffel map of a field of bilinear forms on a normed space

`B : E → E →L[ℝ] E →L[ℝ] ℝ` is a field of symmetric bilinear forms, the coefficients of a metric in
a chart. Its Christoffel map `Lorentz.christoffel B y : E →L[ℝ] E →L[ℝ] E` is characterised by the
**Koszul identity**, without indices:
`B_y(Γ(v, w), u) = ½ (D_v B(w, u) + D_w B(v, u) - D_u B(v, w))`.

* `Lorentz.christoffel_koszul`, `Lorentz.eq_christoffel_iff`: the identity, and uniqueness.
* `Lorentz.christoffel_symm`: `Γ` is symmetric. `Lorentz.fderiv_eq_christoffel`: `B` is parallel,
  `D_z B(v, w) = B(Γ(z, v), w) + B(v, Γ(z, w))`.
* `Lorentz.contDiffAt_christoffel`: `Γ` is `C^m` when `B` is `C^{m+1}`.
* `Lorentz.christoffel_pullback`: for `B = φ^* B'` with `φ` of class C²,
  `Dφ(Γ(v, w)) = D²φ(v, w) + Γ'(Dφ v, Dφ w)`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `E` finite-dimensional | ⚠ weakened: the flat map `B y : E → E'` is invertible (`IsInvertible`) |
| `B` of class C^n, `n ≥ 2` | ⚠ weakened: differentiable at the point, for the identities |

## SCOPE (disclosed)

* No signature is used, only the symmetry and the invertibility of the flat map. Where the flat map
  is not invertible `christoffel` is `0`, a junk value.
* `E` is complete for the regularity only, which differentiates the inversion of operators.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

-- mathlib's own setting; the norm of `E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ` is not found without it
set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Koszul combination `(v, w, u) ↦ ½ (D v w u + D w v u - D u v w)` of the derivative `D` of a
field of bilinear forms. -/
def koszul (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (D + D.flip -
    ((flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] _) ∘L D.flip)

theorem koszul_apply (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (v w u : E) :
    koszul D v w u = 1 / 2 * (D v w u + D w v u - D u v w) := rfl

@[simp] theorem koszul_zero : koszul (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) = 0 := by
  ext v w u; simp [koszul_apply]

theorem contDiff_koszul {n : ℕ∞ω} : ContDiff ℝ n (koszul (E := E)) := by
  have hflip : ContDiff ℝ n (fun D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ ↦ D.flip) := by
    change ContDiff ℝ n (flipₗᵢ ℝ E E (E →L[ℝ] ℝ))
    exact LinearIsometryEquiv.contDiff _
  exact ((contDiff_id.add hflip).sub (contDiff_const.clm_comp hflip)).const_smul (1 / 2 : ℝ)

/-- The **Christoffel map** `Γ_y(v, w)` of the field `B` of bilinear forms: the vector that
represents, for `B y`, the Koszul combination of the derivative of `B`
(`christoffel_koszul`, `eq_christoffel_iff`). -/
def christoffel (B : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) : E →L[ℝ] E →L[ℝ] E :=
  (compL ℝ E (E →L[ℝ] ℝ) E (B y).inverse) ∘L koszul (fderiv ℝ B y)

variable {B B' : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E}

theorem christoffel_apply (v w : E) :
    christoffel B y v w = (B y).inverse (koszul (fderiv ℝ B y) v w) := rfl

/-- **The Koszul identity.** -/
theorem christoffel_koszul (hy : (B y).IsInvertible) (v w u : E) :
    B y (christoffel B y v w) u =
      1 / 2 * (fderiv ℝ B y v w u + fderiv ℝ B y w v u - fderiv ℝ B y u v w) := by
  rw [christoffel_apply, hy.self_apply_inverse, koszul_apply]

/-- The Koszul identity characterises the Christoffel map. -/
theorem eq_christoffel_iff (hy : (B y).IsInvertible) (v w z : E) :
    z = christoffel B y v w ↔ ∀ u, B y z u =
      1 / 2 * (fderiv ℝ B y v w u + fderiv ℝ B y w v u - fderiv ℝ B y u v w) := by
  refine ⟨fun h u ↦ h ▸ christoffel_koszul hy v w u, fun h ↦ hy.injective ?_⟩
  ext u
  rw [h, christoffel_koszul hy]

/-- A field constant near `y` has no Christoffel map there. -/
theorem christoffel_of_eventuallyEq_const {B₀ : E →L[ℝ] E →L[ℝ] ℝ} (h : B =ᶠ[𝓝 y] fun _ ↦ B₀) :
    christoffel B y = 0 := by
  have h1 : fderiv ℝ B y = 0 := by rw [h.fderiv_eq]; simp
  ext v w
  simp [christoffel_apply, h1]

theorem christoffel_congr (h : B =ᶠ[𝓝 y] B') : christoffel B y = christoffel B' y := by
  rw [christoffel, christoffel, h.fderiv_eq, h.eq_of_nhds]

theorem fderiv_apply_apply (hB : DifferentiableAt ℝ B y) (u v w : E) :
    fderiv ℝ B y u v w = fderiv ℝ (fun z ↦ B z v w) y u := by
  have h := ((hB.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y))
  rw [h.fderiv]
  simp

/-- The derivative of a field of symmetric forms is symmetric. -/
theorem fderiv_symm (hB : DifferentiableAt ℝ B y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v)
    (u v w : E) : fderiv ℝ B y u v w = fderiv ℝ B y u w v := by
  rw [fderiv_apply_apply hB, fderiv_apply_apply hB]
  congr 1
  exact Filter.EventuallyEq.fderiv_eq (hs.mono fun z hz ↦ hz v w)

/-- **`Γ` is symmetric** (the connection has no torsion). -/
theorem christoffel_symm (hB : DifferentiableAt ℝ B y)
    (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v) (v w : E) :
    christoffel B y v w = christoffel B y w v := by
  rw [christoffel_apply, christoffel_apply]
  congr 1
  ext u
  rw [koszul_apply, koszul_apply, fderiv_symm hB hs u v w]
  ring

/-- **The field is parallel**: `D_z B(v, w) = B(Γ(z, v), w) + B(v, Γ(z, w))`. -/
theorem fderiv_eq_christoffel (hB : DifferentiableAt ℝ B y)
    (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v) (hy : (B y).IsInvertible) (z v w : E) :
    fderiv ℝ B y z v w = B y (christoffel B y z v) w + B y v (christoffel B y z w) := by
  rw [hs.self_of_nhds v, christoffel_koszul hy, christoffel_koszul hy, fderiv_symm hB hs z w v,
    fderiv_symm hB hs v z w, fderiv_symm hB hs w z v]
  ring

/-- **`Γ` loses one derivative**: it is `C^m` at `y` when `B` is `C^n`, `m + 1 ≤ n`. -/
theorem contDiffAt_christoffel [CompleteSpace E] {m n : ℕ∞ω} (hmn : m + 1 ≤ n)
    (hB : ContDiffAt ℝ n B y) (hy : (B y).IsInvertible) : ContDiffAt ℝ m (christoffel B) y := by
  obtain ⟨e, he⟩ := id hy
  have h1 : ContDiffAt ℝ m (fun z ↦ (B z).inverse) y := by
    have h := contDiffAt_map_inverse (n := m) e
    rw [he] at h
    exact h.comp y (hB.of_le (le_self_add.trans hmn))
  have h2 : ContDiffAt ℝ m (fun z ↦ koszul (fderiv ℝ B z)) y :=
    contDiff_koszul.contDiffAt.comp y (hB.fderiv_right hmn)
  exact ((compL ℝ E (E →L[ℝ] ℝ) E).contDiff.contDiffAt.comp y h1).clm_comp h2

/-- **The change of the Christoffel map** by a map `φ : E → E'` of class C² with `B = φ^* B'` near `y`:
`Dφ(Γ(v, w)) = D²φ(v, w) + Γ'(Dφ v, Dφ w)`. For `E = E'` this is `christoffel_pullback`. -/
theorem christoffel_pullback_of_differentiableAt {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    {B' : E' → E' →L[ℝ] E' →L[ℝ] ℝ} {y : E} {φ : E → E'} (hφ : ContDiffAt ℝ 2 φ y)
    (hB : DifferentiableAt ℝ B y) (hB' : DifferentiableAt ℝ B' (φ y))
    (hs : ∀ v w, B' (φ y) v w = B' (φ y) w v)
    (h : ∀ᶠ z in 𝓝 y, ∀ a b, B z a b = B' (φ z) (fderiv ℝ φ z a) (fderiv ℝ φ z b))
    (hy : (B y).IsInvertible) (hy' : (B' (φ y)).IsInvertible)
    (hsurj : Function.Surjective (fderiv ℝ φ y)) (v w : E) :
    fderiv ℝ φ y (christoffel B y v w) =
      fderiv ℝ (fderiv ℝ φ) y v w + christoffel B' (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w) := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ y) y := (hφ.differentiableAt two_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h3 := hB'.hasFDerivAt.comp y h1
  have hsnd : ∀ a b, fderiv ℝ (fderiv ℝ φ) y a b = fderiv ℝ (fderiv ℝ φ) y b a :=
    hφ.isSymmSndFDerivAt (by simp)
  -- the derivative of the pull-back
  have hD : ∀ a b c, fderiv ℝ (fun z ↦ B z b c) y a =
      fderiv ℝ B' (φ y) (fderiv ℝ φ y a) (fderiv ℝ φ y b) (fderiv ℝ φ y c) +
      B' (φ y) (fderiv ℝ (fderiv ℝ φ) y a b) (fderiv ℝ φ y c) +
      B' (φ y) (fderiv ℝ φ y b) (fderiv ℝ (fderiv ℝ φ) y a c) := by
    intro a b c
    have h4 := (h3.clm_apply (h2.clm_apply (hasFDerivAt_const b y))).clm_apply
      (h2.clm_apply (hasFDerivAt_const c y))
    have h5 := h4.congr_of_eventuallyEq (f₁ := fun z ↦ B z b c) (h.mono fun z hz ↦ hz b c)
    rw [h5.fderiv]
    simp
    ring
  refine hy'.injective (ContinuousLinearMap.ext fun u' ↦ ?_)
  obtain ⟨u, rfl⟩ := hsurj u'
  have h6 : B' (φ y) (fderiv ℝ φ y (christoffel B y v w)) (fderiv ℝ φ y u) =
      B y (christoffel B y v w) u := (h.self_of_nhds _ _).symm
  rw [h6, christoffel_koszul hy, map_add, add_apply, christoffel_koszul hy',
    fderiv_apply_apply hB, fderiv_apply_apply hB, fderiv_apply_apply hB, hD v w u,
    hD w v u, hD u v w, hsnd w v, hsnd u v, hsnd u w,
    hs (fderiv ℝ φ y w), hs (fderiv ℝ φ y v)]
  ring

/-- **The change of coordinates**: for `B = φ^* B'` near `y`,
`Dφ(Γ(v, w)) = D²φ(v, w) + Γ'(Dφ v, Dφ w)`. -/
theorem christoffel_pullback {φ : E → E} (hφ : ContDiffAt ℝ 2 φ y)
    (hB' : DifferentiableAt ℝ B' (φ y))
    (hs : ∀ v w, B' (φ y) v w = B' (φ y) w v)
    (h : B =ᶠ[𝓝 y] fun z ↦ (B' (φ z)).bilinearComp (fderiv ℝ φ z) (fderiv ℝ φ z))
    (hy : (B y).IsInvertible) (hy' : (B' (φ y)).IsInvertible)
    (hsurj : Function.Surjective (fderiv ℝ φ y)) (v w : E) :
    fderiv ℝ φ y (christoffel B y v w) =
      fderiv ℝ (fderiv ℝ φ) y v w + christoffel B' (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w) := by
  have hf := contDiff_bilinearComp_self (E := E) (n := 1)
  have hBd : DifferentiableAt ℝ B y :=
    ((hf.differentiable one_ne_zero _).comp y ((hB'.comp y (hφ.differentiableAt two_ne_zero)).prodMk
      ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero))).congr_of_eventuallyEq h
  exact christoffel_pullback_of_differentiableAt hφ hBd hB' hs
    (h.mono fun z hz a b ↦ by simp [hz, bilinearComp_apply]) hy hy' hsurj v w

/-! ### The geodesic spray -/

/-- The **geodesic spray** of `B`, the vector field `(x, v) ↦ (v, -Γ_x(v, v))` on `E × E`. -/
def spray (B : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E × E) : E × E :=
  (p.2, -christoffel B p.1 p.2 p.2)

@[simp] theorem spray_fst (p : E × E) : (spray B p).1 = p.2 := rfl

@[simp] theorem spray_snd (p : E × E) : (spray B p).2 = -christoffel B p.1 p.2 p.2 := rfl

/-- The zero section is stationary. -/
@[simp] theorem spray_zero (x : E) : spray B (x, 0) = 0 := by simp [spray]

/-- The spray is homogeneous of degree two. -/
theorem spray_smul (c : ℝ) (p : E × E) :
    spray B (p.1, c • p.2) = c • ((spray B p).1, c • (spray B p).2) := by
  simp [spray, smul_smul]

theorem contDiffAt_spray [CompleteSpace E] {m n : ℕ∞ω} (hmn : m + 1 ≤ n) {p : E × E}
    (hB : ContDiffAt ℝ n B p.1) (hy : (B p.1).IsInvertible) : ContDiffAt ℝ m (spray B) p := by
  have h : ContDiffAt ℝ m (fun q : E × E ↦ christoffel B q.1) p :=
    (contDiffAt_christoffel hmn hB hy).comp p contDiffAt_fst
  exact contDiffAt_snd.prodMk ((h.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg

/-- `B(v, v)` is constant along the spray: its derivative vanishes. -/
theorem hasDerivWithinAt_form_spray (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v)
    (hB : DifferentiableAt ℝ B y) (hy : (B y).IsInvertible) {x v : ℝ → E} {J : Set ℝ} {t : ℝ}
    (hxt : x t = y) (hx : HasDerivWithinAt x (v t) J t)
    (hv : HasDerivWithinAt v (-christoffel B y (v t) (v t)) J t) :
    HasDerivWithinAt (fun s ↦ B (x s) (v s) (v s)) 0 J t := by
  subst hxt
  have h1 := hB.hasFDerivAt.comp_hasDerivWithinAt t hx
  have h2 := (h1.clm_apply hv).clm_apply hv
  refine h2.congr_deriv ?_
  simp [fderiv_eq_christoffel hB hs hy, hs.self_of_nhds (v t)]

end Lorentz
