import Lorentz.VacuumReduced.Frame

/-!
# Metrics `-dt² + h(t, y)`: the transport equation of the connection, the Gram matrix

Target T-loc-vacuum-reduced-system (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* **`frameCurvature_eq_frameConn`**, the second structure equation in any frame of class C², for a symmetric connection of class C¹ on a Banach space:
  `𝓡(a, b)c = ∂_{A a} ω(b)c - ∂_{A b} ω(a)c + ω(a)ω(b)c - ω(b)ω(a)c - ω(ω(a)b - ω(b)a)c`.
* **`IsParallelFrame.fderiv_frameConn_time`**: `∂_t ω(u)v = 𝓡(∂_t, u)v - ω(ω(u)∂_t)v`.
* `IsGaussianForm B y₀`: near `(0, y₀)`, `B` is symmetric and `B(∂_t, v) = -v_t`; `B(0, y₀)` is positive definite on `K`. No regularity is in the definition.
  `IsGaussianForm.split`, `.isInvertible`, `.christoffel_time`: `Γ(∂_t, ∂_t) = 0`; `.christoffel_spec`; `.exists_isParallelFrame`.
* **`IsGaussianForm.frame_gram`**: `B(t, y)(A v, A w) = B(0, y)(v, w)`.
* `sliceBasis k`: the basis `∂_t, k_i` of `ℝ × K`. `gramInv B k (t, y)`: the inverse of the matrix `B(0, y)(k_i, k_j)`; `gramInv_mul`, `gramInv_symm`,
  `IsGaussianForm.gramInv_pos`, `contDiffAt_gramInv`.

## Hypothesis checklist

| the target | here |
|---|---|
| `Ric = 0` | ⚠ weakened: not used in this file |
| `B` smooth | ⚠ weakened: C¹ for the Gram matrix, C³ in `christoffel_spec`, C^{m+1} for a frame of class C^m |
| `h` positive definite | ⚠ weakened: at `(0, y₀)` |

## SCOPE (disclosed)

* Where `B(0, y)` is degenerate `gramInv` is a junk value.
* `K` is of finite dimension, but for the structure equation, `sliceBasis`, `IsGaussianForm.split` and `IsGaussianForm.christoffel_time`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

/-! ### The structure equation of a frame -/

section Structure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {A : E → F →L[ℝ] E} {y : E}

/-- **The second structure equation in a frame**, for a symmetric connection:
`𝓡(a, b)c = ∂_{A a} ω(b)c - ∂_{A b} ω(a)c + ω(a)ω(b)c - ω(b)ω(a)c - ω(ω(a)b - ω(b)a)c`; the bracket of `A a` and `A b` is `A (ω(a)b - ω(b)a)`. -/
theorem frameCurvature_eq_frameConn [CompleteSpace E] (hΓ : ContDiffAt ℝ 1 Γ y) (hs : ∀ v w, Γ y v w = Γ y w v) (hA : ContDiffAt ℝ 2 A y)
    (hi : ∀ᶠ z in 𝓝 y, (A z).IsInvertible) (a b c : F) : frameCurvature Γ A y a b c =
      fderiv ℝ (frameConn Γ A) y (A y a) b c - fderiv ℝ (frameConn Γ A) y (A y b) a c +
        frameConn Γ A y a (frameConn Γ A y b c) - frameConn Γ A y b (frameConn Γ A y a c) -
          frameConn Γ A y (frameConn Γ A y a b - frameConn Γ A y b a) c := by
  have hi0 := hi.self_of_nhds
  have hω := (contDiffAt_frameConn (m := 1) (n := 2) (by norm_num) hΓ hA hi0).differentiableAt one_ne_zero
  have dω := hω.hasFDerivAt
  have dA := (hA.differentiableAt two_ne_zero).hasFDerivAt
  have dA2 := ((hA.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have dΓ := (hΓ.differentiableAt one_ne_zero).hasFDerivAt
  have hsnd : ∀ u v, fderiv ℝ (fderiv ℝ A) y u v = fderiv ℝ (fderiv ℝ A) y v u := hA.isSymmSndFDerivAt (by simp)
  have hD : ∀ u v, fderiv ℝ A y (A y u) v = A y (frameConn Γ A y u v) - Γ y (A y u) (A y v) := fun u v ↦ by
    rw [frame_conn_spec hi0]; abel
  -- the derivative of `A ω(b)c = ∂_{A b} (A c) + Γ(A b, A c)` along `A a`
  have key : ∀ a b, A y (fderiv ℝ (frameConn Γ A) y (A y a) b c) = fderiv ℝ (fderiv ℝ A) y (A y a) (A y b) c +
      fderiv ℝ Γ y (A y a) (A y b) (A y c) + fderiv ℝ A y (fderiv ℝ A y (A y a) b) c + Γ y (fderiv ℝ A y (A y a) b) (A y c) +
        Γ y (A y b) (fderiv ℝ A y (A y a) c) - fderiv ℝ A y (A y a) (frameConn Γ A y b c) := fun a b ↦ by
    have cb := hasFDerivAt_const (𝕜 := ℝ) b y
    have cc := hasFDerivAt_const (𝕜 := ℝ) c y
    have e1 := dA.clm_apply ((dω.clm_apply cb).clm_apply cc)
    have e2 := ((dA2.clm_apply (dA.clm_apply cb)).clm_apply cc).add ((dΓ.clm_apply (dA.clm_apply cb)).clm_apply (dA.clm_apply cc))
    have e3 := e1.unique (e2.congr_of_eventuallyEq (hi.mono fun z hz ↦ frame_conn_spec hz b c))
    have e4 := congrArg (fun L : E →L[ℝ] E ↦ L (A y a)) e3
    simp at e4
    rw [← eq_sub_iff_add_eq] at e4
    rw [e4]; abel
  have key2 : ∀ a b, fderiv ℝ A y (fderiv ℝ A y (A y a) b) c + Γ y (fderiv ℝ A y (A y a) b) (A y c) =
      A y (frameConn Γ A y (frameConn Γ A y a b) c) - A y (frameConn Γ A y ((A y).inverse (Γ y (A y a) (A y b))) c) := fun a b ↦ by
    have e : fderiv ℝ A y (A y a) b = A y (frameConn Γ A y a b - (A y).inverse (Γ y (A y a) (A y b))) := by
      rw [map_sub, hi0.self_apply_inverse, hD]
    rw [e, ← frame_conn_spec hi0, map_sub, sub_apply, map_sub]
  refine hi0.injective ?_
  rw [frame_curvature_spec hi0, curvature_apply]
  simp only [map_sub, map_add, sub_apply, key]
  have k1 := key2 a b
  have k2 := key2 b a
  rw [hs (A y b) (A y a)] at k2
  rw [hsnd (A y b) (A y a)]
  simp only [hD _ c, hD _ (frameConn Γ A y _ c), map_sub] at k1 k2 ⊢
  rw [← sub_eq_zero] at k1 k2 ⊢
  rw [← sub_eq_zero.2 (k2.trans k1.symm)]
  abel

end Structure

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

section Transport

variable [FiniteDimensional ℝ K] {Γ : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K} {A : ℝ × K → ℝ × K →L[ℝ] ℝ × K} {y₀ : K}

/-- **The transport equation of the connection**: `∂_t ω(u)v = 𝓡(∂_t, u)v - ω(ω(u)∂_t)v`. No derivative on the right. -/
theorem IsParallelFrame.fderiv_frameConn_time (h : IsParallelFrame Γ 2 A y₀) (hΓ : ContDiffAt ℝ 1 Γ (0, y₀))
    (h0 : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), Γ p (1, 0) (1, 0) = 0) (hs : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ v w, Γ p v w = Γ p w v) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ u v, fderiv ℝ (frameConn Γ A) p (1, 0) u v =
      frameCurvature Γ A p (1, 0) u v - frameConn Γ A p (frameConn Γ A p u (1, 0)) v := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  filter_upwards [hΓ.eventually (by simp), hs, h.contDiffAt, h.isInvertible.eventually_nhds,
    h.apply_time (by norm_num) hΓ.continuousAt h0, (h.frameConn_time (by norm_num) hΓ.continuousAt h0).eventually_nhds]
    with p h1 h2 h3 h4 h5 h6 u v
  have hω := (contDiffAt_frameConn (m := 1) (n := 2) (by norm_num) h1 h3 h4.self_of_nhds).differentiableAt one_ne_zero
  have d := (hω.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : K)) p)).unique
    ((hasFDerivAt_const (0 : ℝ × K →L[ℝ] ℝ × K) p).congr_of_eventuallyEq h6)
  have d' : fderiv ℝ (frameConn Γ A) p (A p u) (1, 0) = 0 := by
    simpa using congrArg (fun L : ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K ↦ L (A p u)) d
  rw [frameCurvature_eq_frameConn h1 h2 h3 h4, h5, d', h6.self_of_nhds]
  simp

end Transport

/-! ### Metrics `-dt² + h(t, y)` -/

/-- **`B = -dt² + h(t, y)` near `(0, y₀)`**, with `h` positive definite at `(0, y₀)`: `B(∂_t, v) = -v_t` and `B` symmetric. -/
structure IsGaussianForm (B : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ) (y₀ : K) : Prop where
  symm : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ v w, B p v w = B p w v
  time : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ v, B p (1, 0) v = -v.1
  pos : ∀ w ≠ (0 : K), 0 < B (0, y₀) (0, w) (0, w)

variable {B : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ} {y₀ : K}

namespace IsGaussianForm

/-- `B(v, w) = -v_t w_t + h(v_K, w_K)`. -/
theorem split (h : IsGaussianForm B y₀) : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ v w, B p v w = -(v.1 * w.1) + B p (0, v.2) (0, w.2) := by
  filter_upwards [h.symm, h.time] with p h1 h2 v w
  have e : ∀ v : ℝ × K, v = v.1 • ((1 : ℝ), (0 : K)) + (0, v.2) := fun v ↦ by ext <;> simp
  conv_lhs => rw [e v, e w]
  simp only [map_add, map_smul, add_apply, smul_apply, h2, h1 (0, v.2) (1, 0), smul_eq_mul]
  simp [mul_comm]

/-- `∂_t` is geodesic: `Γ(∂_t, ∂_t) = 0`. -/
theorem christoffel_time (h : IsGaussianForm B y₀) (hB : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), DifferentiableAt ℝ B p)
    (hi : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), (B p).IsInvertible) : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), christoffel B p (1, 0) (1, 0) = 0 := by
  filter_upwards [h.time.eventually_nhds, hB, hi] with p h1 h2 h3
  have e : ∀ u w, fderiv ℝ B p u (1, 0) w = 0 := fun u w ↦ by
    rw [fderiv_apply_apply h2, ((hasFDerivAt_const (-w.1) p).congr_of_eventuallyEq (h1.mono fun z hz ↦ hz w)).fderiv]; rfl
  refine ((eq_christoffel_iff h3 _ _ 0).2 fun u ↦ ?_).symm
  simp [e]

variable [FiniteDimensional ℝ K]

theorem isInvertible (h : IsGaussianForm B y₀) (hB : ContinuousAt B (0, y₀)) : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), (B p).IsInvertible := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hinj : Function.Injective (B (0, y₀)) := (injective_iff_map_eq_zero _).2 fun v hv ↦ by
    have h1 := h.split.self_of_nhds v (-v.1, v.2)
    have h2 : v.2 = 0 := by
      by_contra hne
      have := h.pos _ hne
      rw [hv] at h1
      simp only [zero_apply] at h1
      nlinarith [mul_self_nonneg v.1]
    rw [hv, h2] at h1
    simp only [zero_apply, Prod.mk_zero_zero, map_zero, add_zero] at h1
    exact Prod.ext (mul_self_eq_zero.1 (by linarith)) h2
  have hdim : Module.finrank ℝ (ℝ × K) = Module.finrank ℝ (ℝ × K →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ℝ × K) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  let L : (ℝ × K) ≃L[ℝ] (ℝ × K →L[ℝ] ℝ) := (LinearEquiv.ofInjectiveOfFinrankEq (B (0, y₀) : ℝ × K →ₗ[ℝ] _) hinj hdim).toContinuousLinearEquiv
  have hL : B (0, y₀) = (L : ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ) := ContinuousLinearMap.ext fun v ↦ rfl
  rw [ContinuousAt, hL] at hB
  exact (hB.eventually (ContinuousLinearEquiv.nhds L)).mono fun p ⟨e, he⟩ ↦ ⟨e, he⟩

/-- **What the metric gives to its Christoffel map**, for `B` of class C³: `Γ` is C² and symmetric, `Γ(∂_t, ∂_t) = 0`. -/
theorem christoffel_spec (h : IsGaussianForm B y₀) (hB : ContDiffAt ℝ 3 B (0, y₀)) : ContDiffAt ℝ 2 (christoffel B) (0, y₀) ∧
    (∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ v w, christoffel B p v w = christoffel B p w v) ∧
      ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), christoffel B p (1, 0) (1, 0) = 0 := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hi := h.isInvertible hB.continuousAt
  have h1 := christoffel_data hB h.symm hi.self_of_nhds
  exact ⟨h1.1, h1.2, h.christoffel_time ((hB.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt three_ne_zero) hi⟩

/-- **A parallel frame exists for a metric `-dt² + h` of class C^{m+1}**, `m ≥ 1` finite or `∞`, and it is C^m. -/
theorem exists_isParallelFrame (h : IsGaussianForm B y₀) {m : ℕ∞} (hm : m ≠ 0) (hB : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ContDiffAt ℝ (m + 1) B p) :
    ∃ A, IsParallelFrame (christoffel B) m A y₀ := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  refine Lorentz.exists_isParallelFrame hm ?_
  filter_upwards [hB, h.isInvertible hB.self_of_nhds.continuousAt] with p h1 h2 using contDiffAt_christoffel le_rfl h1 h2

variable {A : ℝ × K → ℝ × K →L[ℝ] ℝ × K}

/-- **The Gram matrix of the parallel frame does not depend on `t`**: `B(t, y)(A v, A w) = B(0, y)(v, w)`. -/
theorem frame_gram (h : IsGaussianForm B y₀) (hB : ContDiffAt ℝ 1 B (0, y₀)) (hA : IsParallelFrame (christoffel B) 1 A y₀) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ v w, B p (A p v) (A p w) = B (0, p.2) v w := by
  have h0 : ContDiffAt ℝ 1 (fun p : ℝ × K ↦ B (0, p.2)) (0, y₀) :=
    ContDiffAt.comp (0, y₀) (g := B) (f := fun p : ℝ × K ↦ ((0 : ℝ), p.2)) hB (contDiffAt_const.prodMk contDiffAt_snd)
  have hA1 := hA.contDiffAt.self_of_nhds
  -- one pair of vectors at a time
  have key : ∀ v w, ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), B p (A p v) (A p w) - B (0, p.2) v w = 0 := fun v w ↦ by
    refine eventually_eq_zero_of_transport (C := 0) (((hB.clm_apply (hA1.clm_apply contDiffAt_const)).clm_apply (hA1.clm_apply contDiffAt_const)).sub
      ((h0.clm_apply contDiffAt_const).clm_apply contDiffAt_const)) ?_ (hA.zero.mono fun y hy ↦ by simp [hy])
    filter_upwards [hB.eventually (by simp), h0.eventually (by simp), hA.contDiffAt, hA.parallel, h.symm.eventually_nhds, h.isInvertible hB.continuousAt]
      with p h1 h2 h3 h4 h5 h6
    have dB := (h1.differentiableAt one_ne_zero)
    have dA := (h3.differentiableAt one_ne_zero).hasFDerivAt
    have d0 := ((h2.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const v p)).clm_apply (hasFDerivAt_const w p)
    have e0 : fderiv ℝ (fun p : ℝ × K ↦ B (0, p.2)) p (1, 0) = 0 := by
      have a1 := (h2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_line p.1 p.2)
      exact a1.unique (hasDerivAt_const p.1 (B (0, p.2)))
    have d := ((dB.hasFDerivAt.clm_apply (dA.clm_apply (hasFDerivAt_const v p))).clm_apply (dA.clm_apply (hasFDerivAt_const w p))).sub d0
    rw [zero_mul, norm_le_zero_iff]
    refine (congrArg (fun L : ℝ × K →L[ℝ] ℝ ↦ L (1, 0)) d.fderiv).trans ?_
    have e1 := fderiv_eq_christoffel dB h5 h6 (1, 0) (A p v) (A p w)
    simp [e0, h4, e1]
  have h7 : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ i j, B p (A p (Module.finBasis ℝ (ℝ × K) i)) (A p (Module.finBasis ℝ (ℝ × K) j)) -
      B (0, p.2) (Module.finBasis ℝ (ℝ × K) i) (Module.finBasis ℝ (ℝ × K) j) = 0 :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ key _ _
  filter_upwards [h7] with p hp v w
  have e : (B p).bilinearComp (A p) (A p) = B (0, p.2) := by
    refine ContinuousLinearMap.coe_injective ((Module.finBasis ℝ (ℝ × K)).ext fun i ↦ ?_)
    refine ContinuousLinearMap.coe_injective ((Module.finBasis ℝ (ℝ × K)).ext fun j ↦ ?_)
    exact sub_eq_zero.1 (hp i j)
  exact congrArg (fun L : ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ ↦ L v w) e

end IsGaussianForm

/-! ### The inverse of the Gram matrix -/

section Basis

variable {ι : Type*}

/-- The basis `∂_t, k_i` of `ℝ × K`, for a basis `k` of `K`. -/
def sliceBasis (k : Module.Basis ι ℝ K) : Module.Basis (Option ι) ℝ (ℝ × K) :=
  (((Module.Basis.singleton Unit ℝ).prod k).reindex ((Equiv.optionEquivSumPUnit ι).trans (Equiv.sumComm ι Unit)).symm)

@[simp] theorem sliceBasis_none (k : Module.Basis ι ℝ K) : sliceBasis k none = (1, 0) := by
  simp [sliceBasis]

@[simp] theorem sliceBasis_some (k : Module.Basis ι ℝ K) (i : ι) : sliceBasis k (some i) = (0, k i) := by
  simp [sliceBasis]

@[simp] theorem sliceBasis_repr (k : Module.Basis ι ℝ K) (v : ℝ × K) (i : ι) : (sliceBasis k).repr v (some i) = k.repr v.2 i := by
  rw [sliceBasis, Module.Basis.repr_reindex_apply]
  exact Module.Basis.prod_repr_inr _ _ v i

variable [FiniteDimensional ℝ K]

/-- **The inverse of the Gram matrix** `B(0, y)(k_i, k_j)` of the basis `k` of `K`, at the foot `(0, y)` of `(t, y)`: the coordinates of the vectors that
represent the coordinate forms. -/
def gramInv (B : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ) (k : Module.Basis ι ℝ K) (p : ℝ × K) (i j : ι) : ℝ :=
  (sliceBasis k).coord (some j) ((B (0, p.2)).inverse (LinearMap.toContinuousLinearMap ((sliceBasis k).coord (some i))))

variable (k : Module.Basis ι ℝ K)

section

variable [Fintype ι]

theorem contDiffAt_gramInv {n : ℕ∞ω} (hB : ContDiffAt ℝ n B (0, y₀)) (hi : (B (0, y₀)).IsInvertible) : ContDiffAt ℝ n (gramInv B k) (0, y₀) := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  have h0 : ContDiffAt ℝ n (fun p : ℝ × K ↦ B (0, p.2)) (0, y₀) :=
    ContDiffAt.comp (0, y₀) (g := B) (f := fun p : ℝ × K ↦ ((0 : ℝ), p.2)) hB (contDiffAt_const.prodMk contDiffAt_snd)
  have h1 : ContDiffAt ℝ n (fun p : ℝ × K ↦ (B (0, p.2)).inverse) (0, y₀) := by
    obtain ⟨e, he⟩ := hi
    have h := contDiffAt_map_inverse (n := n) e
    rw [he] at h
    exact ContDiffAt.comp (0, y₀) (f := fun p : ℝ × K ↦ B (0, p.2)) h h0
  exact contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 fun j ↦
    (LinearMap.toContinuousLinearMap ((sliceBasis k).coord (some j))).contDiff.contDiffAt.comp (0, y₀) (h1.clm_apply contDiffAt_const)

end

variable {k}

/-- At a foot where `B = -dt² + h` is nondegenerate, `gramInv` is the inverse of the matrix of `h`. -/
theorem gramInv_mul [Fintype ι] [DecidableEq ι] {p : ℝ × K} (hi : (B (0, p.2)).IsInvertible) (ht : ∀ v, B (0, p.2) (1, 0) v = -v.1) (i j : ι) :
    ∑ l, gramInv B k p i l * B (0, p.2) (0, k l) (0, k j) = if i = j then 1 else 0 := by
  set w := (B (0, p.2)).inverse (LinearMap.toContinuousLinearMap ((sliceBasis k).coord (some i))) with hw
  have h1 : B (0, p.2) w (0, k j) = if i = j then 1 else 0 := by
    rw [hw, hi.self_apply_inverse, ← sliceBasis_some k j]
    simp [Finsupp.single_apply, eq_comm]
  have h2 : ∑ o, (sliceBasis k).coord o w • sliceBasis k o = w := (sliceBasis k).sum_repr w
  rw [← h1]
  conv_rhs => rw [← h2]
  rw [Fintype.sum_option, sliceBasis_none]
  simp only [map_add, map_smul, add_apply, smul_apply, ht, map_sum, sum_apply, sliceBasis_some, smul_eq_mul]
  simp [gramInv, hw]

theorem gramInv_eq {p : ℝ × K} (hi : (B (0, p.2)).IsInvertible) (i j : ι) :
    gramInv B k p i j = B (0, p.2) ((B (0, p.2)).inverse (LinearMap.toContinuousLinearMap ((sliceBasis k).coord (some j))))
      ((B (0, p.2)).inverse (LinearMap.toContinuousLinearMap ((sliceBasis k).coord (some i)))) := by
  rw [hi.self_apply_inverse]; rfl

theorem gramInv_symm {p : ℝ × K} (hi : (B (0, p.2)).IsInvertible) (hs : ∀ v w, B (0, p.2) v w = B (0, p.2) w v) (i j : ι) :
    gramInv B k p i j = gramInv B k p j i := by
  rw [gramInv_eq hi, gramInv_eq hi, hs]

theorem IsGaussianForm.gramInv_pos [Fintype ι] (h : IsGaussianForm B y₀) (hi : (B (0, y₀)).IsInvertible) (ξ : ι → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, gramInv B k (0, y₀) i j * ξ i * ξ j := by
  classical
  set β := B (0, y₀) with hβ
  let c : ι → ℝ × K := fun i ↦ β.inverse (LinearMap.toContinuousLinearMap ((sliceBasis k).coord (some i)))
  let w : ℝ × K := ∑ i, ξ i • c i
  have h1 : ∑ i, ∑ j, gramInv B k (0, y₀) i j * ξ i * ξ j = β w w := by
    simp only [w, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gramInv_eq hi, h.symm.self_of_nhds]
    simp only [c, hβ]
    ring
  have h2 : ∀ o, β w (sliceBasis k o) = o.elim 0 ξ := fun o ↦ by
    have : ∀ i, β (c i) = LinearMap.toContinuousLinearMap ((sliceBasis k).coord (some i)) := fun i ↦ hi.self_apply_inverse _
    simp only [w, map_sum, map_smul, sum_apply, smul_apply, this]
    rcases o with _ | j
    · simp
    · simp [Finsupp.single_apply]
  have h3 : w.1 = 0 := by
    have := h2 none
    rw [sliceBasis_none, h.symm.self_of_nhds, h.time.self_of_nhds] at this
    simpa using this
  have h4 : w = (0, w.2) := Prod.ext h3 rfl
  rw [h1, h4]
  refine h.pos _ fun h5 ↦ hξ (funext fun i ↦ ?_)
  have := h2 (some i)
  rw [h4, h5, Prod.mk_zero_zero, map_zero] at this
  simpa using this.symm

end Basis

end Lorentz
