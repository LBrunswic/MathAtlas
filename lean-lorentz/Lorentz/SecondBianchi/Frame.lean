import Lorentz.SecondBianchi.Contraction

/-!
# The second Bianchi identity along a frame field

Target T-lor-second-bianchi (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), in the form that T-loc-vacuum-reduced-system asks. No label is
marked.

`A y : F →L[ℝ] E` is a frame field, `F` a normed space, the model of the frame: `A y` is invertible near the point.

* `frameConn Γ A`: `ω(u)v = A⁻¹ (∂_{A u} (A v) + Γ(A u, A v))`. `frameCurvature Γ A`: `𝓡(a, b)c = A⁻¹ R(A a, A b)(A c)`.
  Both are of the class one expects: `contDiffAt_frameConn`, `contDiffAt_frameCurvature`.
* `frameCovCurvature Γ A`: `(D_u 𝓡)(a, b)c = ∂_{A u} 𝓡(a, b)c + ω(u)𝓡(a, b)c - 𝓡(ω(u)a, b)c - 𝓡(a, ω(u)b)c - 𝓡(a, b)ω(u)c`, the last four terms being
  `connAct 𝓡 (ω(u))`. `frame_covCurvature_spec`: it is `∇R` read in the frame.
* `frameCovCurvature_second_bianchi`, `frame_div_spec`, `metricTrace_frameCovCurvature_eq_zero`: the two identities in the frame.
* **`fderiv_frameCurvature_eq`**: if `ω(e₀) = 0`, then `∂_{A e₀} 𝓡(a, b) = (D_a 𝓡)(e₀, b) - (D_b 𝓡)(e₀, a)`. Exact for every symmetric connection.
* **`fderiv_frameCurvature_eq_div`**: if moreover `Ric = 0` near the point and `e₀` is unit timelike, orthogonal to the `e i`, then
  `∂_{A e₀} 𝓡(e₀, j) = ∑ i k, h i k (D_{e_i} 𝓡)(e_k, j)`, `h` the inverse of the matrix `B(A e_i, A e_k)`.

* `frameElectric` is `F j = 𝓡(e₀, e_j)`, `frameMagnetic` is `G i j = 𝓡(e_i, e_j)`. **`fderiv_frameElectric_sub`, `fderiv_frameMagnetic_sub`**: the two
  equations of evolution as `SymmetricHyperbolic.exists_nhds_forall_eq_zero_maxwell` takes them, with its signs, for `Y = A e₀`, `X i = A e_i`, `H = h`,
  `Z = F →L[ℝ] F`. The right sides are products of `ω` and `𝓡`, with the coefficients `h` in the first.
* For the bounds that this theorem asks: `connAct_sub`, `norm_connAct_apply_le`; `exists_norm_le_of_antisymm`: `|𝓡| ≤ C (|F| + |G|)`;
  `contDiffAt_frameElectric`, `contDiffAt_frameMagnetic`: `F` and `G` are C¹.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| metric of class C³ | carried, at the point only |
| the frame is parallel along `∂_t` | ⚠ weakened: `ω(e₀) = 0` at the point; not used by the identities in terms of `D` |
| the frame is of class C^∞ | ⚠ weakened: C¹ at the point, invertible near it |
| `Ric = 0` | carried, near the point, for the equation of `𝓡(e₀, j)` only |
| `∂_t` unit timelike, orthogonal to the slices | ⚠ weakened: `A e₀` unit timelike and orthogonal to the `A e_i` at the point, for the same equation only |

## SCOPE (disclosed)

* Nothing is said of the existence of a parallel frame, nor of the equations for `A` and `ω`.
* `fderiv_frameCurvature_eq` and `fderiv_frameCurvature_eq_div` give the derivatives of `𝓡` as a map into `F →L F →L F →L F`, evaluated at constant vectors.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `(a, b, c) ↦ P (T(A a, A b)(A c))`. -/
def pullEnd (A : F →L[ℝ] E) (P : E →L[ℝ] F) (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) : F →L[ℝ] F →L[ℝ] F →L[ℝ] F :=
  ((compL ℝ F (E →L[ℝ] E) (F →L[ℝ] F) ((compL ℝ F E F P) ∘L ((compL ℝ F E E).flip A))) ∘L ((compL ℝ F E (E →L[ℝ] E)).flip A)) ∘L (T ∘L A)

theorem pullEnd_apply (A : F →L[ℝ] E) (P : E →L[ℝ] F) (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (a b c : F) :
    pullEnd A P T a b c = P (T (A a) (A b) (A c)) := rfl

/-- **The connection in the frame `A`**: `ω(u)v = A⁻¹ (∂_{A u} (A v) + Γ(A u, A v))`. -/
def frameConn (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → F →L[ℝ] E) (y : E) : F →L[ℝ] F →L[ℝ] F :=
  (compL ℝ F E F (A y).inverse) ∘L ((fderiv ℝ A y + ((compL ℝ F E E).flip (A y)) ∘L Γ y) ∘L A y)

/-- **The curvature in the frame `A`**: `𝓡(a, b)c = A⁻¹ R(A a, A b)(A c)`. -/
def frameCurvature (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → F →L[ℝ] E) (y : E) : F →L[ℝ] F →L[ℝ] F →L[ℝ] F :=
  pullEnd (A y) (A y).inverse (curvature Γ y)

/-- **The covariant derivative of the curvature in the frame `A`**: `D_u 𝓡 = ∂_{A u} 𝓡 + connAct 𝓡 (ω(u))`, that is
`(D_u 𝓡)(a, b)c = ∂_{A u} 𝓡(a, b)c + ω(u)𝓡(a, b)c - 𝓡(ω(u)a, b)c - 𝓡(a, ω(u)b)c - 𝓡(a, b)ω(u)c`. -/
def frameCovCurvature (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → F →L[ℝ] E) (y : E) : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] F :=
  fderiv ℝ (frameCurvature Γ A) y ∘L A y + connAct (frameCurvature Γ A y) ∘L frameConn Γ A y

variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {A : E → F →L[ℝ] E} {y : E}

theorem frameConn_apply (u v : F) :
    frameConn Γ A y u v = (A y).inverse (fderiv ℝ A y (A y u) v + Γ y (A y u) (A y v)) := rfl

theorem frameCurvature_apply (a b c : F) : frameCurvature Γ A y a b c = (A y).inverse (curvature Γ y (A y a) (A y b) (A y c)) := rfl

theorem frameCovCurvature_apply (u : F) : frameCovCurvature Γ A y u =
    fderiv ℝ (frameCurvature Γ A) y (A y u) + connAct (frameCurvature Γ A y) (frameConn Γ A y u) := rfl

/-- `A ω(u)v = ∂_{A u} (A v) + Γ(A u, A v)`. -/
theorem frame_conn_spec (hA : (A y).IsInvertible) (u v : F) :
    A y (frameConn Γ A y u v) = fderiv ℝ A y (A y u) v + Γ y (A y u) (A y v) := by
  rw [frameConn_apply, hA.self_apply_inverse]

/-- `A 𝓡(a, b)c = R(A a, A b)(A c)`. -/
theorem frame_curvature_spec (hA : (A y).IsInvertible) (a b c : F) :
    A y (frameCurvature Γ A y a b c) = curvature Γ y (A y a) (A y b) (A y c) := by
  rw [frameCurvature_apply, hA.self_apply_inverse]

theorem frameCurvature_antisymm (a b : F) : frameCurvature Γ A y a b = -frameCurvature Γ A y b a := by
  ext c
  rw [neg_apply, frameCurvature_apply, frameCurvature_apply, curvature_antisymm, map_neg]

/-- The curvature in a frame is `C^m` when `Γ` is `C^{m+1}` and the frame `C^m`. -/
theorem contDiffAt_frameCurvature [CompleteSpace E] {m n : ℕ∞ω} (hmn : m + 1 ≤ n) (hΓ : ContDiffAt ℝ n Γ y) (hA : ContDiffAt ℝ m A y)
    (hi : (A y).IsInvertible) : ContDiffAt ℝ m (frameCurvature Γ A) y := by
  have hR := contDiffAt_curvature hmn hΓ
  have hP : ContDiffAt ℝ m (fun z ↦ (A z).inverse) y := by
    obtain ⟨e, he⟩ := id hi
    haveI : CompleteSpace F := (e.symm.isUniformEmbedding.completeSpace_congr e.symm.surjective).1 inferInstance
    have h := contDiffAt_map_inverse (n := m) e
    rw [he] at h
    exact h.comp y hA
  have h1 : ContDiffAt ℝ m (fun z ↦ (compL ℝ F E F (A z).inverse) ∘L ((compL ℝ F E E).flip (A z))) y :=
    ((compL ℝ F E F).contDiff.contDiffAt.comp y hP).clm_comp ((compL ℝ F E E).flip.contDiff.contDiffAt.comp y hA)
  have h2 : ContDiffAt ℝ m (fun z ↦ (compL ℝ F E (E →L[ℝ] E)).flip (A z)) y :=
    (compL ℝ F E (E →L[ℝ] E)).flip.contDiff.contDiffAt.comp y hA
  exact (((compL ℝ F (E →L[ℝ] E) (F →L[ℝ] F)).contDiff.contDiffAt.comp y h1).clm_comp h2).clm_comp (hR.clm_comp hA)

/-- The connection in a frame is `C^m` when `Γ` is `C^m` and the frame `C^{m+1}`. -/
theorem contDiffAt_frameConn [CompleteSpace E] {m n : ℕ∞ω} (hmn : m + 1 ≤ n) (hΓ : ContDiffAt ℝ m Γ y) (hA : ContDiffAt ℝ n A y)
    (hi : (A y).IsInvertible) : ContDiffAt ℝ m (frameConn Γ A) y := by
  have hA' : ContDiffAt ℝ m A y := hA.of_le (le_self_add.trans hmn)
  have hP : ContDiffAt ℝ m (fun z ↦ (A z).inverse) y := by
    obtain ⟨e, he⟩ := id hi
    haveI : CompleteSpace F := (e.symm.isUniformEmbedding.completeSpace_congr e.symm.surjective).1 inferInstance
    have h := contDiffAt_map_inverse (n := m) e
    rw [he] at h
    exact h.comp y hA'
  exact ((compL ℝ F E F).contDiff.contDiffAt.comp y hP).clm_comp (((hA.fderiv_right hmn).add
    (((compL ℝ F E E).flip.contDiff.contDiffAt.comp y hA').clm_comp hΓ)).clm_comp hA')

section

variable [CompleteSpace E] (hΓ : ContDiffAt ℝ 2 Γ y) (hA : ContDiffAt ℝ 1 A y) (hi : ∀ᶠ z in 𝓝 y, (A z).IsInvertible)
include hΓ hA hi

/-- **`D𝓡` is `∇R` read in the frame**: `A (D_u 𝓡)(a, b)c = (∇_{A u} R)(A a, A b)(A c)`. -/
theorem frame_covCurvature_spec (u a b c : F) :
    A y (frameCovCurvature Γ A y u a b c) = covCurvature Γ y (A y u) (A y a) (A y b) (A y c) :=
  covDeriv_intertwine (hA.differentiableAt one_ne_zero)
    ((contDiffAt_frameCurvature (m := 1) (by norm_num) hΓ hA hi.self_of_nhds).differentiableAt one_ne_zero)
    ((contDiffAt_curvature (m := 1) (by norm_num) hΓ).differentiableAt one_ne_zero)
    (hi.mono fun _ hz ↦ frame_curvature_spec hz) (fun v ↦ (frame_conn_spec hi.self_of_nhds u v).symm) a b c

/-- **The second Bianchi identity in a frame**: `(D_a 𝓡)(b, c) + (D_b 𝓡)(c, a) + (D_c 𝓡)(a, b) = 0`. -/
theorem frameCovCurvature_second_bianchi (hs : ∀ v w, Γ y v w = Γ y w v) (a b c : F) :
    frameCovCurvature Γ A y a b c + frameCovCurvature Γ A y b c a + frameCovCurvature Γ A y c a b = 0 := by
  ext w
  refine hi.self_of_nhds.injective ?_
  simp only [add_apply, map_add, zero_apply, map_zero, frame_covCurvature_spec hΓ hA hi]
  exact covCurvature_second_bianchi hΓ hs _ _ _ _

theorem frameCovCurvature_antisymm (u a b : F) : frameCovCurvature Γ A y u a b = -frameCovCurvature Γ A y u b a := by
  ext w
  refine hi.self_of_nhds.injective ?_
  simp only [neg_apply, map_neg, frame_covCurvature_spec hΓ hA hi]
  exact covCurvature_antisymm hΓ _ _ _ _

/-- **The equation of evolution of `𝓡(a, b)`**, exact for every symmetric connection: if the frame is parallel in the direction `e₀`, `ω(e₀) = 0`, then
`∂_{A e₀} 𝓡(a, b) = (D_a 𝓡)(e₀, b) - (D_b 𝓡)(e₀, a)`, where `D_a = ∂_{A a} +` terms `ω · 𝓡`. -/
theorem fderiv_frameCurvature_eq (hs : ∀ v w, Γ y v w = Γ y w v) {e₀ : F} (h0 : frameConn Γ A y e₀ = 0) (a b : F) :
    fderiv ℝ (frameCurvature Γ A) y (A y e₀) a b =
      (fderiv ℝ (frameCurvature Γ A) y (A y a) e₀ b - fderiv ℝ (frameCurvature Γ A) y (A y b) e₀ a) +
        (connAct (frameCurvature Γ A y) (frameConn Γ A y a) e₀ b - connAct (frameCurvature Γ A y) (frameConn Γ A y b) e₀ a) := by
  have h1 := frameCovCurvature_second_bianchi hΓ hA hi hs e₀ a b
  rw [frameCovCurvature_antisymm hΓ hA hi a b e₀, frameCovCurvature_apply, frameCovCurvature_apply, frameCovCurvature_apply, h0, map_zero,
    add_zero] at h1
  simp only [add_apply] at h1
  rw [← sub_eq_zero, ← h1]
  abel

end

section Metric

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {B : E → E →L[ℝ] E →L[ℝ] ℝ} (hB : ContDiffAt ℝ 3 B y)
  (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v) (hinv : ∀ᶠ z in 𝓝 y, (B z).IsInvertible) (hA : ContDiffAt ℝ 1 A y)
  (hi : ∀ᶠ z in 𝓝 y, (A z).IsInvertible)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The form of the frame, `H(v, w) = b(A v, A w)`, is nondegenerate. -/
theorem isInvertible_frameForm {b : E →L[ℝ] E →L[ℝ] ℝ} {L : F →L[ℝ] E} (hb : b.IsInvertible) (hL : L.IsInvertible) :
    (b.bilinearComp L L).IsInvertible := by
  obtain ⟨β, rfl⟩ := hb
  obtain ⟨ℓ, rfl⟩ := hL
  exact ⟨(ℓ.trans β).trans (ℓ.symm.arrowCongr (.refl ℝ ℝ)), by ext v w; simp⟩

include hB hs hinv hA hi

/-- **The divergence in the frame** is that of the Riemann tensor: `A (H^{ik} (D_{e_i} 𝓡)(e_k, j)c) = (div R)(A j)(A c)`. -/
theorem frame_div_spec (j c : F) :
    A y (metricTrace ((B y).bilinearComp (A y) (A y)) (fixThird (frameCovCurvature (christoffel B) A y) j) c) =
      divCurvature B y (A y j) (A y c) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi0 := hi.self_of_nhds
  exact metricTrace_pullback (Y := E) hi0.bijective hinv.self_of_nhds (isInvertible_frameForm hinv.self_of_nhds hi0) (fun _ _ ↦ rfl)
    (S := fixThird (covCurvature (christoffel B) y) (A y j)) (ContinuousLinearMap.apply ℝ E (A y c)) (A y ∘L ContinuousLinearMap.apply ℝ F c)
    fun v w ↦ frame_covCurvature_spec (christoffel_data hB hs hinv.self_of_nhds).1 hA hi v w j c

/-- **The contracted identity in a frame**: `H^{ik} (D_{e_i} 𝓡)(e_k, j) = 0` for a metric Ricci-flat near `y`. -/
theorem metricTrace_frameCovCurvature_eq_zero (hRic : ∀ᶠ z in 𝓝 y, ricciTrace (curvature (christoffel B) z) = 0) (j : F) :
    metricTrace ((B y).bilinearComp (A y) (A y)) (fixThird (frameCovCurvature (christoffel B) A y) j) = 0 := by
  ext c
  refine hi.self_of_nhds.injective ?_
  rw [frame_div_spec hB hs hinv hA hi, divCurvature_eq_zero hB hs hinv hRic]
  simp

/-- **The equation of evolution of `𝓡(e₀, j)`** for a metric Ricci-flat near `y`: if `e₀` is unit timelike and orthogonal to the `e i`, `(e₀, e i)` a basis of
the model of the frame, and `ω(e₀) = 0`, then `∂_{A e₀} 𝓡(e₀, j) = ∑ i k, h i k (D_{e_i} 𝓡)(e_k, j)`, with `h` the inverse of the matrix `B(A e_i, A e_k)`. -/
theorem fderiv_frameCurvature_eq_div (hRic : ∀ᶠ z in 𝓝 y, ricciTrace (curvature (christoffel B) z) = 0) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Module.Basis (Option ι) ℝ F) (h0 : frameConn (christoffel B) A y (e none) = 0)
    (h1 : B y (A y (e none)) (A y (e none)) = -1) (h2 : ∀ i, B y (A y (e none)) (A y (e (some i))) = 0) {h : ι → ι → ℝ}
    (hh : ∀ i j, ∑ k, h i k * B y (A y (e (some k))) (A y (e (some j))) = if i = j then 1 else 0) (j : F) :
    fderiv ℝ (frameCurvature (christoffel B) A) y (A y (e none)) (e none) j =
      ∑ i, ∑ k, h i k • fderiv ℝ (frameCurvature (christoffel B) A) y (A y (e (some i))) (e (some k)) j +
        ∑ i, ∑ k, h i k • connAct (frameCurvature (christoffel B) A y) (frameConn (christoffel B) A y (e (some i))) (e (some k)) j := by
  have key := metricTrace_frameCovCurvature_eq_zero hB hs hinv hA hi hRic j
  rw [metricTrace_eq_split (isInvertible_frameForm hinv.self_of_nhds hi.self_of_nhds) (fun _ _ ↦ hs.self_of_nhds _ _) e h1 h2 hh] at key
  simp only [fixThird_apply] at key
  rw [frameCovCurvature_apply (e none), h0, map_zero, add_zero] at key
  rw [neg_add_eq_zero.1 key, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [frameCovCurvature_apply]; exact smul_add _ _ _

end Metric

/-! ### In the shape of the Maxwell-like systems -/

section Components

variable {ι : Type*} [Fintype ι]

/-- The components `F_j = 𝓡(e₀, e_j)` of the curvature in a frame. -/
def frameElectric (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → F →L[ℝ] E) (e₀ : F) (e : ι → F) (y : E) : ι → F →L[ℝ] F :=
  fun j ↦ frameCurvature Γ A y e₀ (e j)

/-- The components `G_ij = 𝓡(e_i, e_j)` of the curvature in a frame. -/
def frameMagnetic (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → F →L[ℝ] E) (e : ι → F) (y : E) : ι → ι → F →L[ℝ] F :=
  fun i j ↦ frameCurvature Γ A y (e i) (e j)

omit [Fintype ι] in
theorem frameMagnetic_antisymm (e : ι → F) (i j : ι) : frameMagnetic Γ A e y i j = -frameMagnetic Γ A e y j i :=
  frameCurvature_antisymm _ _

theorem hasFDerivAt_frameCurvature_apply (hR : DifferentiableAt ℝ (frameCurvature Γ A) y) (a b : F) :
    HasFDerivAt (fun z ↦ frameCurvature Γ A z a b) (((fderiv ℝ (frameCurvature Γ A) y).flip a).flip b) y := by
  refine ((hR.hasFDerivAt.clm_apply (hasFDerivAt_const a y)).clm_apply (hasFDerivAt_const b y)).congr_fderiv ?_
  ext u : 1
  simp

omit [Fintype ι] in
theorem fderiv_frameElectric (hR : DifferentiableAt ℝ (frameCurvature Γ A) y) (e₀ : F) (e : ι → F) (u : E) (j : ι) :
    fderiv ℝ (frameElectric Γ A e₀ e) y u j = fderiv ℝ (frameCurvature Γ A) y u e₀ (e j) := by
  have h : HasFDerivAt (frameElectric Γ A e₀ e) _ y := hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_frameCurvature_apply hR e₀ (e j)
  rw [h.fderiv]; rfl

theorem fderiv_frameMagnetic (hR : DifferentiableAt ℝ (frameCurvature Γ A) y) (e : ι → F) (u : E) (i j : ι) :
    fderiv ℝ (frameMagnetic Γ A e) y u i j = fderiv ℝ (frameCurvature Γ A) y u (e i) (e j) := by
  have h : HasFDerivAt (frameMagnetic Γ A e) _ y :=
    hasFDerivAt_pi.2 fun i ↦ hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_frameCurvature_apply hR (e i) (e j)
  rw [h.fderiv]; rfl

/-- **`∂_Y G_ij - (∂_{X i} F_j - ∂_{X j} F_i)` has no derivative of the curvature**: it is `[ω(e_i) · 𝓡](e₀, e_j) - [ω(e_j) · 𝓡](e₀, e_i)`. Here `Y = A e₀`,
`X i = A e_i`, and `ω(e₀) = 0`. -/
theorem fderiv_frameMagnetic_sub [CompleteSpace E] (hΓ : ContDiffAt ℝ 2 Γ y) (hA : ContDiffAt ℝ 1 A y) (hi : ∀ᶠ z in 𝓝 y, (A z).IsInvertible)
    (hs : ∀ v w, Γ y v w = Γ y w v) {e₀ : F} (h0 : frameConn Γ A y e₀ = 0) (e : ι → F) (i j : ι) :
    fderiv ℝ (frameMagnetic Γ A e) y (A y e₀) i j -
        (fderiv ℝ (frameElectric Γ A e₀ e) y (A y (e i)) j - fderiv ℝ (frameElectric Γ A e₀ e) y (A y (e j)) i) =
      connAct (frameCurvature Γ A y) (frameConn Γ A y (e i)) e₀ (e j) - connAct (frameCurvature Γ A y) (frameConn Γ A y (e j)) e₀ (e i) := by
  have hR := (contDiffAt_frameCurvature (m := 1) (by norm_num) hΓ hA hi.self_of_nhds).differentiableAt one_ne_zero
  rw [fderiv_frameMagnetic hR, fderiv_frameElectric hR, fderiv_frameElectric hR, fderiv_frameCurvature_eq hΓ hA hi hs h0]
  abel

/-- **`∂_Y F_j - ∑ i k, h i k ∂_{X i} G_kj` has no derivative of the curvature** when `Ric = 0` near `y`: it is `∑ i k, h i k [ω(e_i) · 𝓡](e_k, e_j)`. Here
`Y = A e₀` is unit timelike, orthogonal to the `X i = A e_i`, `ω(e₀) = 0`, and `h` is the inverse of the matrix `B(X i, X k)`. -/
theorem fderiv_frameElectric_sub [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {B : E → E →L[ℝ] E →L[ℝ] ℝ} (hB : ContDiffAt ℝ 3 B y)
    (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v) (hinv : ∀ᶠ z in 𝓝 y, (B z).IsInvertible) (hA : ContDiffAt ℝ 1 A y)
    (hi : ∀ᶠ z in 𝓝 y, (A z).IsInvertible) (hRic : ∀ᶠ z in 𝓝 y, ricciTrace (curvature (christoffel B) z) = 0) [DecidableEq ι]
    (e : Module.Basis (Option ι) ℝ F) (h0 : frameConn (christoffel B) A y (e none) = 0)
    (h1 : B y (A y (e none)) (A y (e none)) = -1) (h2 : ∀ i, B y (A y (e none)) (A y (e (some i))) = 0) {h : ι → ι → ℝ}
    (hh : ∀ i j, ∑ k, h i k * B y (A y (e (some k))) (A y (e (some j))) = if i = j then 1 else 0) (j : ι) :
    fderiv ℝ (frameElectric (christoffel B) A (e none) fun i ↦ e (some i)) y (A y (e none)) j -
        ∑ i, ∑ k, h i k • fderiv ℝ (frameMagnetic (christoffel B) A fun i ↦ e (some i)) y (A y (e (some i))) k j =
      ∑ i, ∑ k, h i k • connAct (frameCurvature (christoffel B) A y) (frameConn (christoffel B) A y (e (some i))) (e (some k)) (e (some j)) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hR := (contDiffAt_frameCurvature (m := 1) (by norm_num) (christoffel_data hB hs hinv.self_of_nhds).1 hA
    hi.self_of_nhds).differentiableAt one_ne_zero
  simp only [fderiv_frameElectric hR, fderiv_frameMagnetic hR]
  rw [fderiv_frameCurvature_eq_div hB hs hinv hA hi hRic e h0 h1 h2 hh, add_sub_cancel_left]

end Components

/-! ### Estimates of the right sides -/

section Estimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {A : E → F →L[ℝ] E} {y : E} {ι : Type*} [Fintype ι]

/-- `connAct` is bilinear: the difference of two values. -/
theorem connAct_sub (T T' : F →L[ℝ] F →L[ℝ] F →L[ℝ] F) (L L' : F →L[ℝ] F) :
    connAct T L - connAct T' L' = connAct (T - T') L + connAct T' (L - L') := by
  ext a b c
  simp only [sub_apply, add_apply, connAct_apply, map_sub]
  abel

theorem norm_connAct_apply_le (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] F) (L : F →L[ℝ] F) (a b : F) :
    ‖connAct T L a b‖ ≤ 4 * ‖T‖ * ‖L‖ * ‖a‖ * ‖b‖ := by
  have hT : ∀ a b c, ‖T a b c‖ ≤ ‖T‖ * ‖a‖ * ‖b‖ * ‖c‖ := fun a b c ↦
    ((T a b).le_opNorm c).trans (mul_le_mul_of_nonneg_right (T.le_opNorm₂ a b) (norm_nonneg c))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c ↦ ?_
  rw [connAct_apply]
  have h1 : ‖L (T a b c)‖ ≤ ‖T‖ * ‖L‖ * ‖a‖ * ‖b‖ * ‖c‖ :=
    (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hT a b c) (norm_nonneg L)).trans_eq (by ring))
  have h2 : ‖T (L a) b c‖ ≤ ‖T‖ * ‖L‖ * ‖a‖ * ‖b‖ * ‖c‖ :=
    (hT _ b c).trans ((by gcongr; exact L.le_opNorm a : _ ≤ ‖T‖ * (‖L‖ * ‖a‖) * ‖b‖ * ‖c‖).trans_eq (by ring))
  have h3 : ‖T a (L b) c‖ ≤ ‖T‖ * ‖L‖ * ‖a‖ * ‖b‖ * ‖c‖ :=
    (hT a _ c).trans ((by gcongr; exact L.le_opNorm b : _ ≤ ‖T‖ * ‖a‖ * (‖L‖ * ‖b‖) * ‖c‖).trans_eq (by ring))
  have h4 : ‖T a b (L c)‖ ≤ ‖T‖ * ‖L‖ * ‖a‖ * ‖b‖ * ‖c‖ :=
    (hT a b _).trans ((by gcongr; exact L.le_opNorm c : _ ≤ ‖T‖ * ‖a‖ * ‖b‖ * (‖L‖ * ‖c‖)).trans_eq (by ring))
  have h5 := norm_sub_le (L (T a b c) - T (L a) b c - T a (L b) c) (T a b (L c))
  have h6 := norm_sub_le (L (T a b c) - T (L a) b c) (T a (L b) c)
  have h7 := norm_sub_le (L (T a b c)) (T (L a) b c)
  linarith

/-- `F_j` and `G_ij` are of class C¹ when `Γ` is C² and the frame C¹. -/
theorem contDiffAt_frameElectric [CompleteSpace E] (hΓ : ContDiffAt ℝ 2 Γ y) (hA : ContDiffAt ℝ 1 A y) (hi : (A y).IsInvertible) (e₀ : F)
    (e : ι → F) : ContDiffAt ℝ 1 (frameElectric Γ A e₀ e) y :=
  contDiffAt_pi.2 fun j ↦ ((contDiffAt_frameCurvature (m := 1) (by norm_num) hΓ hA hi).clm_apply contDiffAt_const).clm_apply contDiffAt_const

theorem contDiffAt_frameMagnetic [CompleteSpace E] (hΓ : ContDiffAt ℝ 2 Γ y) (hA : ContDiffAt ℝ 1 A y) (hi : (A y).IsInvertible)
    (e : ι → F) : ContDiffAt ℝ 1 (frameMagnetic Γ A e) y :=
  contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 fun j ↦
    ((contDiffAt_frameCurvature (m := 1) (by norm_num) hΓ hA hi).clm_apply contDiffAt_const).clm_apply contDiffAt_const

/-- **The components `T(e₀, e_j)`, `T(e_i, e_j)` bound a bilinear map `T` antisymmetric in its two arguments**, with a constant that does not
depend on `T`. For `T = 𝓡`, or the difference of two of them, these are `frameElectric` and `frameMagnetic`. -/
theorem exists_norm_le_of_antisymm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (e : Module.Basis (Option ι) ℝ F) :
    ∃ C, 0 ≤ C ∧ ∀ T : F →L[ℝ] F →L[ℝ] Z, (∀ a b, T a b = -T b a) →
      ‖T‖ ≤ C * (‖fun j ↦ T (e none) (e (some j))‖ + ‖fun i j ↦ T (e (some i)) (e (some j))‖) := by
  haveI : FiniteDimensional ℝ F := .of_basis e
  let c : Option ι → F →L[ℝ] ℝ := fun o ↦ LinearMap.toContinuousLinearMap (e.coord o)
  refine ⟨(∑ o, ‖c o‖) * ∑ o, ‖c o‖, by positivity, fun T hT ↦ ?_⟩
  set f : ι → Z := fun j ↦ T (e none) (e (some j))
  set g : ι → ι → Z := fun i j ↦ T (e (some i)) (e (some j))
  have h2 : ∀ a, T a a = 0 := fun a ↦ by
    have h : (2 : ℝ) • T a a = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 (hT a a)
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  have h3 := norm_nonneg f
  have h4 := norm_nonneg g
  have key : ∀ o o', ‖T (e o) (e o')‖ ≤ ‖f‖ + ‖g‖ := fun o o' ↦ by
    rcases o with _ | i <;> rcases o' with _ | j
    · rw [h2, norm_zero]; positivity
    · exact (norm_le_pi_norm f j).trans (by linarith)
    · rw [hT, norm_neg]; exact (norm_le_pi_norm f i).trans (by linarith)
    · exact ((norm_le_pi_norm (g i) j).trans (norm_le_pi_norm g i)).trans (by linarith)
  have hc : ∀ a, ∑ o, c o a • e o = a := fun a ↦ e.sum_repr a
  have hc' : ∀ a, ∑ o, ‖c o a‖ ≤ (∑ o, ‖c o‖) * ‖a‖ := fun a ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun o _ ↦ (c o).le_opNorm a
  refine T.opNorm_le_bound₂ (by positivity) fun a b ↦ ?_
  have h5 : T a b = ∑ o, ∑ o', c o a • c o' b • T (e o) (e o') := by
    conv_lhs => rw [← hc a, ← hc b]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun o' _ ↦ smul_comm _ _ _
  rw [h5]
  calc _ ≤ ∑ o, ∑ o', ‖c o a‖ * (‖c o' b‖ * (‖f‖ + ‖g‖)) := norm_sum_le_of_le _ fun o _ ↦ norm_sum_le_of_le _ fun o' _ ↦ by
        rw [norm_smul, norm_smul]; gcongr; exact key o o'
    _ = (∑ o, ‖c o a‖) * (∑ o, ‖c o b‖) * (‖f‖ + ‖g‖) := by simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ ((∑ o, ‖c o‖) * ‖a‖) * ((∑ o, ‖c o‖) * ‖b‖) * (‖f‖ + ‖g‖) := by gcongr <;> exact hc' _
    _ = _ := by ring

end Estimates

end Lorentz
