import Lorentz.Geodesic.Christoffel
import Lorentz.Hypersurface.Linear

/-!
# The covariant second derivative of a map, in coordinates

Target T-lor-second-fundamental-form (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 1: calculus on
normed spaces. No label is marked.

`B` is a field of symmetric bilinear forms on `E`, the coefficients of a metric in a chart, and `f : G → E` a map.

* `covHess B f z v w = D²f(v, w) + Γ(Df v, Df w)`, the **covariant second derivative** `∇_v ∂_w f`: symmetric
  (`covHess_symm`), covariant at the target for a map that respects the first jet of the forms (`covHess_comp_left`),
  and changed by a tangent vector under a reparametrisation of the source (`covHess_comp_right`).
* `contDiffAt_covHess`: its regularity.
* `pullField B f`, the coefficients of `f^* B`; `fderiv_pullField`: `D_z (f^* B)(v, w) = B(∇_z ∂_v f, ∂_w f) + B(∂_v f, ∇_z ∂_w f)`.
* `pullField_jet_congr`, `jet_eq_of_pullField_jet_eq`: the first jet of `f^* P` depends on the first jet of `P` only, and determines
  it if `f` is a submersion.
* `apply_deriv_normal`: `B(∇_v n, Df w) = - B(n, ∇_v ∂_w f)` for a field `n` normal to `f`.
* `IsNormalMap`, `IsNormalMap.pullField_eventually`, `IsNormalMap.fderiv_time`, `IsNormalMap.fderiv_space`: **for
  `Φ(s, z)` with `Φ(0, z) = f z`, `∂_s Φ(0, z) = n z` unit normal and `∇_s ∂_s Φ(0, z) = 0`, the first jet of `Φ^* B` along
  `s = 0` is given by `f^* B` and `k = - B(n, ∇ ∂ f)`**: `Φ^* B = -ds² + f^* B` and `∂_s (Φ^* B) = 2 k` there.
* `IsNormalMap.jet_eq`: so two such maps, for two metrics with the same `(f^* B, k)`, pull them back to fields with the same
  first jet.

## SCOPE (disclosed)

* No signature is used. The Christoffel map needs the flat map of `B` invertible.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {E E' G G' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : E → E →L[ℝ] E →L[ℝ] ℝ} {B' : E' → E' →L[ℝ] E' →L[ℝ] ℝ} {f : G → E} {z : G}

/-! ### The covariant second derivative -/

/-- The **covariant second derivative** of the map `f` for the field of forms `B`:
`(v, w) ↦ D²f(v, w) + Γ(Df v, Df w)`. -/
def covHess (B : E → E →L[ℝ] E →L[ℝ] ℝ) (f : G → E) (z : G) : G →L[ℝ] G →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ f) z + (christoffel B (f z)).bilinearComp (fderiv ℝ f z) (fderiv ℝ f z)

theorem covHess_apply (v w : G) : covHess B f z v w =
    fderiv ℝ (fderiv ℝ f) z v w + christoffel B (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) := rfl

theorem covHess_congr {f₁ : G → E} (h : f₁ =ᶠ[𝓝 z] f) : covHess B f₁ z = covHess B f z := by
  rw [covHess, covHess, h.fderiv.fderiv_eq, h.fderiv_eq, h.eq_of_nhds]

/-- The Christoffel map depends on the first jet of the field only. -/
theorem christoffel_congr_jet {B₁ : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E} (h : B₁ y = B y)
    (h' : fderiv ℝ B₁ y = fderiv ℝ B y) : christoffel B₁ y = christoffel B y := by
  rw [christoffel, christoffel, h, h']

theorem covHess_symm (hf : ContDiffAt ℝ 2 f z) (hB : DifferentiableAt ℝ B (f z))
    (hs : ∀ y v w, B y v w = B y w v) (v w : G) : covHess B f z v w = covHess B f z w v := by
  rw [covHess_apply, covHess_apply, christoffel_symm hB (.of_forall hs),
    hf.isSymmSndFDerivAt (by simp) v w]

theorem hasFDerivAt_fderiv_of_contDiffAt (hf : ContDiffAt ℝ 2 f z) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

theorem eventually_differentiableAt (hf : ContDiffAt ℝ 2 f z) : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
  ((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero

/-- The second derivative of a composition. -/
theorem fderiv_fderiv_comp {ψ : E → E'} (hψ : ContDiffAt ℝ 2 ψ (f z)) (hf : ContDiffAt ℝ 2 f z) (v w : G) :
    fderiv ℝ (fderiv ℝ (ψ ∘ f)) z v w =
      fderiv ℝ (fderiv ℝ ψ) (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) +
        fderiv ℝ ψ (f z) (fderiv ℝ (fderiv ℝ f) z v w) := by
  have h1 : fderiv ℝ (ψ ∘ f) =ᶠ[𝓝 z] fun y ↦ (fderiv ℝ ψ (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [hf.continuousAt.eventually (eventually_differentiableAt hψ),
      eventually_differentiableAt hf] with y h h'
    exact fderiv_comp y h h'
  have h2 := ((hasFDerivAt_fderiv_of_contDiffAt hψ).comp z
    (hf.differentiableAt two_ne_zero).hasFDerivAt).clm_comp (hasFDerivAt_fderiv_of_contDiffAt hf)
  rw [h1.fderiv_eq]
  erw [h2.fderiv]
  simp [add_comm]

/-- **A change of the source** changes the covariant second derivative by a tangent vector. -/
theorem covHess_comp_right {χ : G' → G} {z' : G'} (hf : ContDiffAt ℝ 2 f (χ z')) (hχ : ContDiffAt ℝ 2 χ z')
    (v w : G') : covHess B (f ∘ χ) z' v w =
      covHess B f (χ z') (fderiv ℝ χ z' v) (fderiv ℝ χ z' w) +
        fderiv ℝ f (χ z') (fderiv ℝ (fderiv ℝ χ) z' v w) := by
  have h1 := fderiv_comp z' (hf.differentiableAt two_ne_zero) (hχ.differentiableAt two_ne_zero)
  rw [covHess_apply, covHess_apply, fderiv_fderiv_comp hf hχ, h1]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  abel

/-! ### The pull-back of a field of forms -/

/-- The coefficients of the **pull-back** `f^* B`. -/
def pullField (B : E → E →L[ℝ] E →L[ℝ] ℝ) (f : G → E) (z : G) : G →L[ℝ] G →L[ℝ] ℝ := gram (B (f z)) (fderiv ℝ f z)

theorem pullField_apply (v w : G) : pullField B f z v w = B (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) := rfl

theorem pullField_congr {f₁ : G → E} (h : f₁ =ᶠ[𝓝 z] f) : pullField B f₁ z = pullField B f z := by
  rw [pullField, pullField, h.fderiv_eq, h.eq_of_nhds]

theorem differentiableAt_pullField (hB : DifferentiableAt ℝ B (f z)) (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (pullField B f) z := by
  have h1 : DifferentiableAt ℝ (fun y ↦ B (f y)) z := hB.comp z (hf.differentiableAt two_ne_zero)
  have h2 : DifferentiableAt ℝ (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (G →L[ℝ] E) ↦ gram p.1 p.2) (B (f z), fderiv ℝ f z) :=
    (contDiff_gram (n := 1)).differentiable one_ne_zero _
  exact DifferentiableAt.comp z (g := fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (G →L[ℝ] E) ↦ gram p.1 p.2)
    (f := fun y ↦ (B (f y), fderiv ℝ f y)) h2 (h1.prodMk (hasFDerivAt_fderiv_of_contDiffAt hf).differentiableAt)

theorem contDiffAt_pullField {n : ℕ∞ω} (hB : ContDiffAt ℝ n B (f z)) (hf : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (pullField B f) z := by
  have h1 : ContDiffAt ℝ n (fun y ↦ B (f y)) z := hB.comp z (hf.of_le le_self_add)
  have h2 : ContDiffAt ℝ n (fderiv ℝ f) z := hf.fderiv_right le_rfl
  exact ContDiffAt.comp z (g := fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (G →L[ℝ] E) ↦ gram p.1 p.2)
    (f := fun y ↦ (B (f y), fderiv ℝ f y)) contDiff_gram.contDiffAt (h1.prodMk h2)

theorem pullField_comp {ψ : E → E'} (hψ : DifferentiableAt ℝ ψ (f z)) (hf : DifferentiableAt ℝ f z) :
    pullField B' (ψ ∘ f) z = pullField (pullField B' ψ) f z := by
  ext v w
  rw [pullField_apply, pullField_apply, pullField_apply, fderiv_comp z hψ hf]
  rfl

/-- The derivative of the pull-back, by the product rule. -/
theorem fderiv_pullField_apply (hB : DifferentiableAt ℝ B (f z)) (hf : ContDiffAt ℝ 2 f z) (a v w : G) :
    fderiv ℝ (pullField B f) z a v w =
      fderiv ℝ B (f z) (fderiv ℝ f z a) (fderiv ℝ f z v) (fderiv ℝ f z w) +
        B (f z) (fderiv ℝ (fderiv ℝ f) z a v) (fderiv ℝ f z w) +
        B (f z) (fderiv ℝ f z v) (fderiv ℝ (fderiv ℝ f) z a w) := by
  have h2 := hasFDerivAt_fderiv_of_contDiffAt hf
  have h3 := hB.hasFDerivAt.comp z (hf.differentiableAt two_ne_zero).hasFDerivAt
  have h4 := (h3.clm_apply (h2.clm_apply (hasFDerivAt_const v z))).clm_apply
    (h2.clm_apply (hasFDerivAt_const w z))
  rw [fderiv_apply_apply (differentiableAt_pullField hB hf)]
  change fderiv ℝ (fun y ↦ (B ∘ f) y (fderiv ℝ f y v) (fderiv ℝ f y w)) z a = _
  rw [h4.fderiv]
  simp
  ring

/-- **The pull-back is parallel along the map**: `D_a (f^* B)(v, w) = B(∇_a ∂_v f, ∂_w f) + B(∂_v f, ∇_a ∂_w f)`. -/
theorem fderiv_pullField (hB : DifferentiableAt ℝ B (f z)) (hs : ∀ y v w, B y v w = B y w v)
    (hi : (B (f z)).IsInvertible) (hf : ContDiffAt ℝ 2 f z) (a v w : G) :
    fderiv ℝ (pullField B f) z a v w =
      B (f z) (covHess B f z a v) (fderiv ℝ f z w) + B (f z) (fderiv ℝ f z v) (covHess B f z a w) := by
  rw [fderiv_pullField_apply hB hf, fderiv_eq_christoffel hB (.of_forall hs) hi, covHess_apply, covHess_apply]
  simp only [map_add, add_apply]
  ring

/-- **The first jet of a pull-back depends on the first jet of the field only.** -/
theorem pullField_jet_congr {P P' : E → E →L[ℝ] E →L[ℝ] ℝ} (hP : DifferentiableAt ℝ P (f z))
    (hP' : DifferentiableAt ℝ P' (f z)) (h : P (f z) = P' (f z)) (h' : fderiv ℝ P (f z) = fderiv ℝ P' (f z))
    (hf : ContDiffAt ℝ 2 f z) :
    pullField P f z = pullField P' f z ∧ fderiv ℝ (pullField P f) z = fderiv ℝ (pullField P' f) z := by
  refine ⟨by rw [pullField, pullField, h], ?_⟩
  ext a v w
  rw [fderiv_pullField_apply hP hf, fderiv_pullField_apply hP' hf, h, h']

/-- **The first jet of `P` is determined by the first jet of `f^* P`**, for `f` a submersion at the point. -/
theorem jet_eq_of_pullField_jet_eq {P P' : E → E →L[ℝ] E →L[ℝ] ℝ} (hP : DifferentiableAt ℝ P (f z))
    (hP' : DifferentiableAt ℝ P' (f z)) (hf : ContDiffAt ℝ 2 f z) (hsurj : Function.Surjective (fderiv ℝ f z))
    (h : pullField P f z = pullField P' f z) (h' : fderiv ℝ (pullField P f) z = fderiv ℝ (pullField P' f) z) :
    P (f z) = P' (f z) ∧ fderiv ℝ P (f z) = fderiv ℝ P' (f z) := by
  have h1 : P (f z) = P' (f z) := by
    ext v w
    obtain ⟨v, rfl⟩ := hsurj v
    obtain ⟨w, rfl⟩ := hsurj w
    exact congrArg (fun B : G →L[ℝ] G →L[ℝ] ℝ ↦ B v w) h
  refine ⟨h1, ?_⟩
  ext a v w
  obtain ⟨a, rfl⟩ := hsurj a
  obtain ⟨v, rfl⟩ := hsurj v
  obtain ⟨w, rfl⟩ := hsurj w
  have h2 := congrArg (fun B : G →L[ℝ] G →L[ℝ] G →L[ℝ] ℝ ↦ B a v w) h'
  simp only [fderiv_pullField_apply hP hf, fderiv_pullField_apply hP' hf, h1] at h2
  linarith

/-- **The covariant second derivative is covariant**: `Dψ(∇_v ∂_w f) = ∇_v ∂_w (ψ ∘ f)` when `B` and `ψ^* B'` have the same
first jet at `f z`. -/
theorem covHess_comp_left {ψ : E → E'} (hψ : ContDiffAt ℝ 2 ψ (f z)) (hf : ContDiffAt ℝ 2 f z)
    (hB' : DifferentiableAt ℝ B' (ψ (f z))) (hs : ∀ v w, B' (ψ (f z)) v w = B' (ψ (f z)) w v)
    (h : B (f z) = pullField B' ψ (f z)) (h' : fderiv ℝ B (f z) = fderiv ℝ (pullField B' ψ) (f z))
    (hi : (B (f z)).IsInvertible) (hi' : (B' (ψ (f z))).IsInvertible)
    (hsurj : Function.Surjective (fderiv ℝ ψ (f z))) (v w : G) :
    fderiv ℝ ψ (f z) (covHess B f z v w) = covHess B' (ψ ∘ f) z v w := by
  have h1 := christoffel_pullback_of_differentiableAt (B := pullField B' ψ) hψ (differentiableAt_pullField hB' hψ) hB' hs
    (.of_forall fun y a b ↦ rfl) (h ▸ hi) hi' hsurj (fderiv ℝ f z v) (fderiv ℝ f z w)
  rw [covHess_apply, covHess_apply, map_add, christoffel_congr_jet h h', h1, fderiv_fderiv_comp hψ hf,
    fderiv_comp z (hψ.differentiableAt two_ne_zero) (hf.differentiableAt two_ne_zero)]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  abel

/-- The covariant second derivative is of class C^m, for `B` of class C^{m+1} and `f` of class C^{m+2}. -/
theorem contDiffAt_covHess [CompleteSpace E] {m : ℕ∞ω} (hB : ContDiffAt ℝ (m + 1) B (f z))
    (hi : (B (f z)).IsInvertible) (hf : ContDiffAt ℝ (m + 1 + 1) f z) : ContDiffAt ℝ m (covHess B f) z := by
  have h1 : ContDiffAt ℝ (m + 1) (fderiv ℝ f) z := hf.fderiv_right le_rfl
  have h2 : ContDiffAt ℝ m (fun y ↦ christoffel B (f y)) z :=
    (contDiffAt_christoffel le_rfl hB hi).comp z (hf.of_le (le_self_add.trans le_self_add))
  have hD := h1.of_le le_self_add
  have hflip₁ : ContDiff ℝ m (fun T : G →L[ℝ] G →L[ℝ] E ↦ T.flip) := by
    change ContDiff ℝ m (ContinuousLinearMap.flipₗᵢ ℝ G G E)
    exact LinearIsometryEquiv.contDiff _
  have hflip₂ : ContDiff ℝ m (fun T : G →L[ℝ] E →L[ℝ] E ↦ T.flip) := by
    change ContDiff ℝ m (ContinuousLinearMap.flipₗᵢ ℝ G E E)
    exact LinearIsometryEquiv.contDiff _
  have h3 : ContDiffAt ℝ m (fun y ↦ (christoffel B (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)) z :=
    hflip₁.contDiffAt.comp z ((hflip₂.contDiffAt.comp z (h2.clm_comp hD)).clm_comp hD)
  exact (h1.fderiv_right le_rfl).add h3

/-! ### A field normal to a map -/

/-- **The derivative of a normal field**: if `n` is orthogonal to `Df` near `z`, then
`B(Dn v + Γ(Df v, n), Df w) = - B(n, ∇_v ∂_w f)`. -/
theorem apply_deriv_normal (hB : DifferentiableAt ℝ B (f z)) (hs : ∀ y v w, B y v w = B y w v)
    (hi : (B (f z)).IsInvertible) (hf : ContDiffAt ℝ 2 f z) {n : G → E} (hn : DifferentiableAt ℝ n z)
    (ho : ∀ᶠ y in 𝓝 z, ∀ w, B (f y) (n y) (fderiv ℝ f y w) = 0) (v w : G) :
    B (f z) (fderiv ℝ n z v + christoffel B (f z) (fderiv ℝ f z v) (n z)) (fderiv ℝ f z w) =
      -B (f z) (n z) (covHess B f z v w) := by
  have h3 := hB.hasFDerivAt.comp z (hf.differentiableAt two_ne_zero).hasFDerivAt
  have h4 := (h3.clm_apply hn.hasFDerivAt).clm_apply
    ((hasFDerivAt_fderiv_of_contDiffAt hf).clm_apply (hasFDerivAt_const w z))
  have h5 := (h4.congr_of_eventuallyEq (f₁ := fun _ ↦ (0 : ℝ)) (ho.mono fun y hy ↦ (hy w).symm)).unique
    (hasFDerivAt_const 0 z)
  have h6 := congrArg (fun L : G →L[ℝ] ℝ ↦ L v) h5
  simp only [add_apply, comp_apply, flip_apply, zero_apply, Function.comp_apply, comp_zero, zero_add,
    fderiv_eq_christoffel hB (.of_forall hs) hi] at h6
  rw [covHess_apply]
  simp only [map_add, add_apply] at h6 ⊢
  linarith

/-! ### Maps with the normal as time derivative -/

section NormalMap

variable {f : F → E} {n : F → E} {Φ : ℝ × F → E} {z : F}

/-- `Φ : ℝ × F → E` is a **normal map** of `f` at `z`: `Φ(0, ·) = f` and `∂_s Φ(0, ·) = n` near `z`, with `n` a unit
timelike normal of `f`, and `∇_s ∂_s Φ(0, z) = 0`. The normal exponential map read in a chart is one. -/
structure IsNormalMap (B : E → E →L[ℝ] E →L[ℝ] ℝ) (f n : F → E) (Φ : ℝ × F → E) (z : F) : Prop where
  contDiffAt : ContDiffAt ℝ 2 Φ (0, z)
  zero : ∀ᶠ y in 𝓝 z, Φ (0, y) = f y
  time : ∀ᶠ y in 𝓝 z, fderiv ℝ Φ (0, y) (1, 0) = n y
  normal : ∀ᶠ y in 𝓝 z, ∀ w, B (f y) (n y) (fderiv ℝ f y w) = 0
  unit : ∀ᶠ y in 𝓝 z, B (f y) (n y) (n y) = -1
  accel : covHess B Φ (0, z) (1, 0) (1, 0) = 0

theorem hasFDerivAt_zero_prod (y : F) :
    HasFDerivAt (fun y : F ↦ ((0 : ℝ), y)) (ContinuousLinearMap.inr ℝ ℝ F) y :=
  (hasFDerivAt_const (0 : ℝ) y).prodMk (hasFDerivAt_id y)

namespace IsNormalMap

theorem differentiableAt (h : IsNormalMap B f n Φ z) : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ Φ (0, y) :=
  (by fun_prop : ContinuousAt (fun y : F ↦ ((0 : ℝ), y)) z).eventually (eventually_differentiableAt h.contDiffAt)

theorem fderiv_apply (h : IsNormalMap B f n Φ z) :
    ∀ᶠ y in 𝓝 z, ∀ X : ℝ × F, fderiv ℝ Φ (0, y) X = X.1 • n y + fderiv ℝ f y X.2 := by
  filter_upwards [h.differentiableAt, h.time, h.zero.eventually_nhds] with y h1 h2 h3 X
  have h4 : fderiv ℝ f y = (fderiv ℝ Φ (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ F) :=
    ((h1.hasFDerivAt.comp y (hasFDerivAt_zero_prod y)).congr_of_eventuallyEq
      (EventuallyEq.symm h3)).fderiv
  have h5 : X = X.1 • ((1 : ℝ), (0 : F)) + (0, X.2) := by ext <;> simp
  conv_lhs => rw [h5, map_add, map_smul, h2]
  rw [h4]; rfl

/-- **Along `s = 0`, `Φ^* B = -ds² + f^* B`.** -/
theorem pullField_eventually (h : IsNormalMap B f n Φ z) (hs : ∀ y v w, B y v w = B y w v) :
    ∀ᶠ y in 𝓝 z, ∀ X Y : ℝ × F, pullField B Φ (0, y) X Y = -(X.1 * Y.1) + pullField B f y X.2 Y.2 := by
  filter_upwards [h.fderiv_apply, h.zero, h.normal, h.unit] with y h1 h2 h3 h4 X Y
  rw [pullField_apply, pullField_apply, h1, h1, h2]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h3, h4, hs _ (fderiv ℝ f y X.2) (n y)]
  ring

theorem contDiffAt_base (h : IsNormalMap B f n Φ z) : ContDiffAt ℝ 2 f z :=
  (ContDiffAt.comp z (f := fun y : F ↦ ((0 : ℝ), y)) h.contDiffAt (by fun_prop)).congr_of_eventuallyEq
    (EventuallyEq.symm h.zero)

variable (hB : DifferentiableAt ℝ B (f z)) (hs : ∀ y v w, B y v w = B y w v)
include hB hs

/-- The derivatives of `Φ^* B` along `s = 0` are those of `f^* B`. -/
theorem fderiv_space (h : IsNormalMap B f n Φ z) (a : F) (X Y : ℝ × F) :
    fderiv ℝ (pullField B Φ) (0, z) (0, a) X Y = fderiv ℝ (pullField B f) z a X.2 Y.2 := by
  have h0 := h.zero.self_of_nhds
  have hP := differentiableAt_pullField (f := Φ) (z := (0, z)) (by rwa [h0]) h.contDiffAt
  have h1 := ((hP.hasFDerivAt.comp z (hasFDerivAt_zero_prod z)).clm_apply (hasFDerivAt_const X z)).clm_apply
    (hasFDerivAt_const Y z)
  have h2 := ((differentiableAt_pullField hB h.contDiffAt_base).hasFDerivAt.clm_apply
    (hasFDerivAt_const X.2 z)).clm_apply (hasFDerivAt_const Y.2 z)
  have h3 := (h2.const_add (-(X.1 * Y.1))).congr_of_eventuallyEq
    (f₁ := fun y ↦ (pullField B Φ ∘ fun y : F ↦ ((0 : ℝ), y)) y X Y)
    ((h.pullField_eventually hs).mono fun y hy ↦ hy X Y)
  have h4 := congrArg (fun L : F →L[ℝ] ℝ ↦ L a) (h1.unique h3)
  simpa using h4

/-- **The time derivative of `Φ^* B` along `s = 0` is twice the second fundamental form** `k = - B(n, ∇ ∂ f)`. -/
theorem fderiv_time (h : IsNormalMap B f n Φ z) (hi : (B (f z)).IsInvertible) (X Y : ℝ × F) :
    fderiv ℝ (pullField B Φ) (0, z) (1, 0) X Y = -2 * B (f z) (n z) (covHess B f z X.2 Y.2) := by
  have h0 := h.zero.self_of_nhds
  have hB' : DifferentiableAt ℝ B (Φ (0, z)) := by rwa [h0]
  have hi' : (B (Φ (0, z))).IsInvertible := by rwa [h0]
  have hD := h.fderiv_apply.self_of_nhds
  have key := fderiv_pullField hB' hs hi' h.contDiffAt
  have hsy := covHess_symm h.contDiffAt hB' hs
  -- along the slice
  have hsp : ∀ v w : F, covHess B Φ (0, z) (0, v) (0, w) = covHess B f z v w := fun v w ↦ by
    have h1 := covHess_comp_right (B := B) (χ := fun y : F ↦ ((0 : ℝ), y)) (z' := z) h.contDiffAt (by fun_prop) v w
    have h2 : fderiv ℝ (fun y : F ↦ ((0 : ℝ), y)) = fun _ ↦ ContinuousLinearMap.inr ℝ ℝ F :=
      funext fun y ↦ (hasFDerivAt_zero_prod y).fderiv
    have h3 : (Φ ∘ fun y : F ↦ ((0 : ℝ), y)) =ᶠ[𝓝 z] f := h.zero
    rw [covHess_congr h3, h2, fderiv_fun_const] at h1
    simpa using h1.symm
  have e1 : ∀ v : F, B (f z) (covHess B Φ (0, z) (1, 0) (0, v)) (n z) = 0 := fun v ↦ by
    have h1 := key (0, v) (1, 0) (1, 0)
    rw [h.fderiv_space hB hs, h0, hD, hsy (0, v)] at h1
    simp only [one_smul, map_zero, add_zero] at h1
    rw [hs _ (n z)] at h1
    linarith
  have e2 : ∀ v w : F, B (f z) (covHess B Φ (0, z) (1, 0) (0, v)) (fderiv ℝ f z w) =
      -B (f z) (n z) (covHess B f z v w) := fun v w ↦ by
    have h1 := key (0, v) (1, 0) (0, w)
    rw [h.fderiv_space hB hs, h0, hD, hD, hsy (0, v) (1, 0), hsp] at h1
    simp only [one_smul, zero_smul, map_zero, add_zero, zero_add, zero_apply] at h1
    linarith
  have e3 : ∀ X : ℝ × F, covHess B Φ (0, z) (1, 0) X = covHess B Φ (0, z) (1, 0) (0, X.2) := fun X ↦ by
    have h5 : X = X.1 • ((1 : ℝ), (0 : F)) + (0, X.2) := by ext <;> simp
    conv_lhs => rw [h5, map_add, map_smul, h.accel, smul_zero, zero_add]
  have e4 : B (f z) (n z) (covHess B f z Y.2 X.2) = B (f z) (n z) (covHess B f z X.2 Y.2) := by
    rw [covHess_symm h.contDiffAt_base hB hs]
  rw [key, h0, hD, hD, e3 X, e3 Y, hs _ (X.1 • n z + _)]
  simp only [map_add, map_smul, smul_eq_mul, e1, e2, e4]
  ring

omit hB hs in
/-- **The first jet of `Φ^* B` along `s = 0` is determined by `f^* B` and `k`.** -/
theorem jet_eq {B' : E' → E' →L[ℝ] E' →L[ℝ] ℝ} {f' n' : F → E'} {Φ' : ℝ × F → E'}
    (h : IsNormalMap B f n Φ z) (h' : IsNormalMap B' f' n' Φ' z)
    (hB : DifferentiableAt ℝ B (f z)) (hs : ∀ y v w, B y v w = B y w v) (hi : (B (f z)).IsInvertible)
    (hB' : DifferentiableAt ℝ B' (f' z)) (hs' : ∀ y v w, B' y v w = B' y w v) (hi' : (B' (f' z)).IsInvertible)
    (h₁ : pullField B f =ᶠ[𝓝 z] pullField B' f')
    (h₂ : ∀ v w, B (f z) (n z) (covHess B f z v w) = B' (f' z) (n' z) (covHess B' f' z v w)) :
    pullField B Φ (0, z) = pullField B' Φ' (0, z) ∧
      fderiv ℝ (pullField B Φ) (0, z) = fderiv ℝ (pullField B' Φ') (0, z) := by
  constructor
  · refine ContinuousLinearMap.ext fun X ↦ ContinuousLinearMap.ext fun Y ↦ ?_
    rw [(h.pullField_eventually hs).self_of_nhds, (h'.pullField_eventually hs').self_of_nhds, h₁.self_of_nhds]
  · refine ContinuousLinearMap.ext fun Z ↦ ContinuousLinearMap.ext fun X ↦ ContinuousLinearMap.ext fun Y ↦ ?_
    have h5 : Z = Z.1 • ((1 : ℝ), (0 : F)) + (0, Z.2) := by ext <;> simp
    rw [h5, map_add, map_smul, map_add, map_smul]
    simp only [add_apply, smul_apply]
    rw [h.fderiv_time hB hs hi, h'.fderiv_time hB' hs' hi', h.fderiv_space hB hs, h'.fderiv_space hB' hs',
      h₁.fderiv_eq, h₂]

end IsNormalMap

end NormalMap

end Lorentz
