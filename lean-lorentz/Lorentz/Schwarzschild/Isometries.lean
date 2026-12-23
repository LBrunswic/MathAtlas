import Lorentz.Schwarzschild.Regions
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# The isometries of the Schwarzschild regions, and their effect on the time orientation

Programme target T-loc-schw-regions (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601, § 4.1 (`InexSchwarzschild2.tex`). **No label is marked**: § 4.1 has no
ledger row.

* **`extIso m σ a A`, `intIso m σ a A`**: the map `(t, r, θ) ↦ (σ t + a, r, A θ)`, `σ = ±1`, `a ∈ ℝ`, `A ∈ O(d)`, a homeomorphism of the region, smooth, isometric
  (`extIso_isIsometricMap`, `intIso_isIsometricMap`).
* **Time orientation.** In `M_ext` they preserve it for `σ = 1` (`extIso_preserves`) and reverse it for `σ = -1` (`extIso_reverses`). In `M_int` they all preserve it, the
  reflections of `t` included
  (`intIso_preserves`).
* Their effect on `≪` (`extIso_lt_iff`, `extIso_neg_lt_iff`, `intIso_lt_iff`; `Causal.IsCausalIso`) and on the timelike curves of Definitions 2.1 and 2.2 (`extIso_isFutureDirectedCurve`, …).
* **`exists_rotation`**, `exists_rotation_sph`: (ChooseRotation), `:1797–1803`: some rotation of determinant 1 sends `p` to `q` and moves no point of the sphere by more than
  the distance of `p` and `q`.

## SCOPE (disclosed)

* The distance on the sphere is the angle in `ℝ^d` (`InnerProductGeometry.angle`). That it is the distance of the round metric is not proved.
* That these maps are all the isometries of the regions is not claimed.
* The rotation of `exists_rotation` is the product of the maps `x ↦ 2⟨x, e⟩e - x` of the lines of `p` and `p + q`, or of two reflections in hyperplanes when `q = -p`. That it fixes the orthogonal complement of `span {p, q}` (`:1804`) is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable {d : ℕ} {m : ℝ}

/-! ### The maps `(t, r, θ) ↦ (±t + a, r, A θ)` -/

/-- The map `(t, r) ↦ (σ t + a, r)` of an open set of the plane that is invariant by the translations and the reflections of `t`; `σ = ±1`. -/
def timeMap (W : Opens (ℝ × ℝ)) (hW : ∀ ⦃p⦄, p ∈ W → ∀ t, (t, p.2) ∈ W) (σ : ℤˣ) (a : ℝ) : W ≃ₜ W where
  toFun p := ⟨(((σ : ℤ) : ℝ) * p.1.1 + a, p.1.2), hW p.2 _⟩
  invFun p := ⟨(((σ : ℤ) : ℝ) * (p.1.1 - a), p.1.2), hW p.2 _⟩
  left_inv p := by
    have h : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
    exact Subtype.ext (Prod.ext (by change _ * (_ * p.1.1 + a - a) = _; rw [add_sub_cancel_right, ← mul_assoc, h, one_mul]) rfl)
  right_inv p := by
    have h : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
    exact Subtype.ext (Prod.ext (by change _ * (_ * (p.1.1 - a)) + a = _; rw [← mul_assoc, h, one_mul, sub_add_cancel]) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The action of a linear isometry of `ℝ^d` on `S^{d-1}`, a homeomorphism. -/
def sphEquiv (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : Sph d ≃ₜ Sph d where
  toFun := WarpedProduct.sphereMap A.toLinearIsometry
  invFun := WarpedProduct.sphereMap A.symm.toLinearIsometry
  left_inv q := Subtype.ext (A.symm_apply_apply q)
  right_inv q := Subtype.ext (A.apply_symm_apply q)
  continuous_toFun := (A.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (A.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_sphEquiv (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (q : Sph d) : (sphEquiv A q : EuclideanSpace ℝ (Fin d)) = A q := rfl

theorem extPlane_inv ⦃p : ℝ × ℝ⦄ (hp : p ∈ extPlane d m) (t : ℝ) : (t, p.2) ∈ extPlane d m := hp

theorem intPlane_inv ⦃p : ℝ × ℝ⦄ (hp : p ∈ intPlane d m) (t : ℝ) : (t, p.2) ∈ intPlane d m := hp

variable (m) in
/-- **The map `(t, r, θ) ↦ (σ t + a, r, A θ)` of `M_ext`**, `σ = ±1`, `A ∈ O(d)`: the translations of `t` are `σ = 1`, `A = 1`; the reflection `t ↦ -t` is `σ = -1`, `a = 0`, `A = 1`; the
rotations are `σ = 1`, `a = 0`. -/
def extIso (σ : ℤˣ) (a : ℝ) (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : Exterior d m ≃ₜ Exterior d m :=
  (timeMap (extPlane d m) extPlane_inv σ a).prodCongr (sphEquiv A)

variable (m) in
/-- **The map `(t, r, θ) ↦ (σ t + a, r, A θ)` of `M_int`**, `σ = ±1`, `A ∈ O(d)`. -/
def intIso (σ : ℤˣ) (a : ℝ) (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : Interior d m ≃ₜ Interior d m :=
  (timeMap (intPlane d m) intPlane_inv σ a).prodCongr (sphEquiv A)

variable (σ : ℤˣ) (a : ℝ) (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))

theorem extIso_apply (x : Exterior d m) : (extIso m σ a A x).1.1 = (((σ : ℤ) : ℝ) * x.1.1.1 + a, x.1.1.2) ∧ ((extIso m σ a A x).2 : EuclideanSpace ℝ (Fin d)) = A x.2 := ⟨rfl, rfl⟩

theorem intIso_apply (x : Interior d m) : (intIso m σ a A x).1.1 = (((σ : ℤ) : ℝ) * x.1.1.1 + a, x.1.1.2) ∧ ((intIso m σ a A x).2 : EuclideanSpace ℝ (Fin d)) = A x.2 := ⟨rfl, rfl⟩

section TimeMap

variable {W : Opens (ℝ × ℝ)} {hW : ∀ ⦃p⦄, p ∈ W → ∀ t, (t, p.2) ∈ W}

theorem contMDiff_timeMap (n : ℕ∞ω) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n (timeMap W hW σ a) := by
  have h1 : ContDiff ℝ n fun p : ℝ × ℝ ↦ (((σ : ℤ) : ℝ) * p.1 + a, p.2) := by fun_prop
  exact fun p ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 ((h1.contMDiff.comp contMDiff_subtype_val) p)

theorem mfderiv_timeMap (p : W) (v : ℝ × ℝ) : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (timeMap W hW σ a) p v : ℝ × ℝ) = (((σ : ℤ) : ℝ) * v.1, v.2) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (((σ : ℤ) : ℝ) * p.1 + a, p.2)) (((((σ : ℤ) : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p.1 :=
    ((hasFDerivAt_fst.const_mul _).add_const a).prodMk hasFDerivAt_snd
  have h2 : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → ℝ × ℝ) := (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
  have h3 := (h2 (timeMap W hW σ a p)).hasMFDerivAt.comp p ((contMDiff_timeMap (hW := hW) σ a 1).mdifferentiable one_ne_zero p).hasMFDerivAt
  have h4 := h1.hasMFDerivAt.comp p (h2 p).hasMFDerivAt
  have h5 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L v) (hasMFDerivAt_unique h3 h4)
  have h6 := mfderiv_opens_val (E' := ℝ × ℝ) W (timeMap W hW σ a p) (show ℝ × ℝ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (timeMap W hW σ a) p v)
  have h7 := mfderiv_opens_val W p v
  refine h6.symm.trans (h5.trans ?_)
  change (((σ : ℤ) : ℝ) * (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → ℝ × ℝ) p v : ℝ × ℝ).1, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → ℝ × ℝ) p v : ℝ × ℝ).2) = _
  rw [h7]

/-- The maps are isometric for `-D dt² + D⁻¹ dr²`. -/
theorem isIsometricMap_timeMap {g : Metric (ℝ × ℝ) W} (hg : ∀ p : W, g.form p = planeForm d m p.1) : g.IsIsometricMap g (timeMap W hW σ a) := by
  refine ⟨contMDiff_timeMap σ a 1, fun p v w ↦ ?_⟩
  change g.form _ (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (timeMap W hW σ a) p v : ℝ × ℝ) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (timeMap W hW σ a) p w : ℝ × ℝ) = g.form p v w
  rw [mfderiv_timeMap, mfderiv_timeMap, hg, hg, planeForm_apply, planeForm_apply]
  have h : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  change -(D d m p.1.2 * (_ * (v : ℝ × ℝ).1 * (_ * (w : ℝ × ℝ).1))) + _ = _
  rw [show ((σ : ℤ) : ℝ) * (v : ℝ × ℝ).1 * (((σ : ℤ) : ℝ) * (w : ℝ × ℝ).1) = (((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ)) * ((v : ℝ × ℝ).1 * (w : ℝ × ℝ).1) by ring, h, one_mul]
  rfl

end TimeMap

variable [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

omit hm in
/-- `O(d)` acts smoothly. -/
theorem contMDiff_sphEquiv (n : ℕ∞ω) : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)) n (sphEquiv A) := WarpedProduct.contMDiff_sphereMap A.toLinearIsometry

omit hm in
/-- **The maps `(t, r, θ) ↦ (±t + a, r, A θ)` are smooth.** -/
theorem contMDiff_extIso (n : ℕ∞ω) : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) n (extIso m σ a A) :=
  WarpedProduct.contMDiff_prodMk ((contMDiff_timeMap σ a n).comp WarpedProduct.contMDiff_fst) ((contMDiff_sphEquiv A n).comp WarpedProduct.contMDiff_snd)

omit hm in
theorem contMDiff_intIso (n : ℕ∞ω) : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) n (intIso m σ a A) :=
  WarpedProduct.contMDiff_prodMk ((contMDiff_timeMap σ a n).comp WarpedProduct.contMDiff_fst) ((contMDiff_sphEquiv A n).comp WarpedProduct.contMDiff_snd)

/-- **They are isometries of `g_ext`.** -/
theorem extIso_isIsometricMap : (extMetric d m).IsIsometricMap (extMetric d m) (extIso m σ a A) :=
  WarpedProduct.isIsometricMap_prodMap (isIsometricMap_timeMap (d := d) (m := m) σ a fun _ ↦ rfl) (fun _ ↦ rfl) (WarpedProduct.contMDiff_sphereMap A.toLinearIsometry)
    (WarpedProduct.roundMetric_sphereMap A.toLinearIsometry)

/-- **They are isometries of `g_int`.** -/
theorem intIso_isIsometricMap : (intMetric d m).IsIsometricMap (intMetric d m) (intIso m σ a A) :=
  WarpedProduct.isIsometricMap_prodMap (isIsometricMap_timeMap (d := d) (m := m) σ a fun _ ↦ rfl) (fun _ ↦ rfl) (WarpedProduct.contMDiff_sphereMap A.toLinearIsometry)
    (WarpedProduct.roundMetric_sphereMap A.toLinearIsometry)

/-- The first component of the differential. -/
private theorem mfderiv_iso_fst {W : Opens (ℝ × ℝ)} {hW : ∀ ⦃p⦄, p ∈ W → ∀ t, (t, p.2) ∈ W} (x : W × Sph d) (v : Model d) :
    (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) ((timeMap W hW σ a).prodCongr (sphEquiv A)) x v : Model d).1 = (((σ : ℤ) : ℝ) * v.1.1, v.1.2) := by
  have a1 := (((contMDiff_timeMap (hW := hW) σ a 1).mdifferentiable one_ne_zero x.1).hasMFDerivAt).comp x (WarpedProduct.hasMFDerivAt_fst (E := ℝ × ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) x)
  have a2 := (((contMDiff_sphEquiv A 1).mdifferentiable one_ne_zero x.2).hasMFDerivAt).comp x (WarpedProduct.hasMFDerivAt_snd (E := ℝ × ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) x)
  have a3 := congrArg (fun L : Model d →L[ℝ] Model d ↦ (L v).1) (WarpedProduct.hasMFDerivAt_prodMk a1 a2).mfderiv
  exact a3.trans (mfderiv_timeMap σ a x.1 v.1)

/-- **The translations of `t` and the rotations preserve the time orientation of `M_ext`.** -/
theorem extIso_preserves : (extTime d m).PreservesTimeOrientation (extTime d m) (extIso m 1 a A) := fun x ↦ by
  have h1 := mfderiv_iso_fst (hW := extPlane_inv (d := d) (m := m)) 1 a A x ((1, 0), 0)
  change (extMetric d m).form (extIso m 1 a A x) ((1, 0), 0) (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) (extIso m 1 a A) x (((1, 0), 0) : Model d) : Model d) < 0
  rw [extMetric_form]
  change -(D d m x.1.1.2 * (1 * (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) (extIso m 1 a A) x (((1, 0), 0) : Model d) : Model d).1.1)) + _ * (0 * _) + _ * sphForm d _ 0 _ < 0
  unfold extIso
  rw [h1, map_zero]
  simpa using D_pos x.1.2

/-- **The reflections `t ↦ -t + a` reverse the time orientation of `M_ext`.** -/
theorem extIso_reverses : (extTime d m).PreservesTimeOrientation (extTime d m).reverse (extIso m (-1) a A) := fun x ↦ by
  have h1 := mfderiv_iso_fst (hW := extPlane_inv (d := d) (m := m)) (-1) a A x ((1, 0), 0)
  change (extMetric d m).form (extIso m (-1) a A x) (-((1, 0), 0)) (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) (extIso m (-1) a A) x (((1, 0), 0) : Model d) : Model d) < 0
  rw [map_neg, neg_apply, extMetric_form]
  change -(-(D d m x.1.1.2 * (1 * (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) (extIso m (-1) a A) x (((1, 0), 0) : Model d) : Model d).1.1)) + _ * (0 * _) + _ * sphForm d _ 0 _) < 0
  unfold extIso
  rw [h1, map_zero]
  simpa using D_pos x.1.2

/-- **All of them preserve the time orientation of `M_int`**, the reflections of `t` included. -/
theorem intIso_preserves : (intTime d m).PreservesTimeOrientation (intTime d m) (intIso m σ a A) := fun x ↦ by
  have h1 := mfderiv_iso_fst (hW := intPlane_inv (d := d) (m := m)) σ a A x ((0, -1), 0)
  change (intMetric d m).form (intIso m σ a A x) ((0, -1), 0) (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) (intIso m σ a A) x (((0, -1), 0) : Model d) : Model d) < 0
  rw [intMetric_form]
  change -(D d m x.1.1.2 * (0 * _)) + (D d m x.1.1.2)⁻¹ * (-1 * (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) (intIso m σ a A) x (((0, -1), 0) : Model d) : Model d).1.2) + _ * sphForm d _ 0 _ < 0
  unfold intIso
  rw [h1, map_zero]
  simpa using D_neg x.1.2.1 x.1.2.2

/-! ### Their effect on the relations and the curves -/

theorem extIso_isCausalIso : Causal.IsCausalIso (extTime d m).causality (extTime d m).causality (extIso m 1 a A) :=
  (extIso_isIsometricMap 1 a A).isCausalIso rfl (extIso_preserves a A)

/-- The reflections exchange past and future in `M_ext`. -/
theorem extIso_isCausalIso_dual : Causal.IsCausalIso (extTime d m).causality (extTime d m).causality.dual (extIso m (-1) a A) := by
  rw [← TimeOrientation.reverse_causality]
  exact (extIso_isIsometricMap (-1) a A).isCausalIso rfl (extIso_reverses a A)

theorem intIso_isCausalIso : Causal.IsCausalIso (intTime d m).causality (intTime d m).causality (intIso m σ a A) :=
  (intIso_isIsometricMap σ a A).isCausalIso rfl (intIso_preserves σ a A)

theorem extIso_lt_iff {x y : Exterior d m} : (extTime d m).causality.lt ⊤ (extIso m 1 a A x) (extIso m 1 a A y) ↔ (extTime d m).causality.lt ⊤ x y :=
  ((extIso_isIsometricMap 1 a A).rel_iff rfl (extIso_preserves a A) (extIso m 1 a A).injective (U := ⊤) (W := ⊤) (by simp)).2.symm

theorem extIso_neg_lt_iff {x y : Exterior d m} : (extTime d m).causality.lt ⊤ (extIso m (-1) a A x) (extIso m (-1) a A y) ↔ (extTime d m).causality.lt ⊤ y x := by
  rw [← TimeOrientation.reverse_lt_iff]
  exact ((extIso_isIsometricMap (-1) a A).rel_iff rfl (extIso_reverses a A) (extIso m (-1) a A).injective (U := ⊤) (W := ⊤) (by simp)).2.symm

theorem intIso_lt_iff {x y : Interior d m} : (intTime d m).causality.lt ⊤ (intIso m σ a A x) (intIso m σ a A y) ↔ (intTime d m).causality.lt ⊤ x y :=
  ((intIso_isIsometricMap σ a A).rel_iff rfl (intIso_preserves σ a A) (intIso m σ a A).injective (U := ⊤) (W := ⊤) (by simp)).2.symm

variable {n : ℕ∞ω} {I : Set ℝ}

/-- The image of a future-directed timelike curve of `M_ext` (Definitions 2.1, 2.2) by a translation of `t` and a rotation is one. -/
theorem extIso_isFutureDirectedCurve (hn : n ≠ 0) {γ : ℝ → Exterior d m} (hγ : (extTime d m).IsFutureDirectedCurve n I γ) :
    (extTime d m).IsFutureDirectedCurve n I (fun s ↦ extIso m 1 a A (γ s)) :=
  hγ.map_of_cones hn (contMDiff_extIso 1 a A n) fun _ _ hv ↦ ((extIso_isIsometricMap 1 a A).isFutureTimelike_iff (extIso_preserves a A)).2 hv

/-- The image by a reflection of `t` is past-directed. -/
theorem extIso_isPastDirectedCurve (hn : n ≠ 0) {γ : ℝ → Exterior d m} (hγ : (extTime d m).IsFutureDirectedCurve n I γ) :
    (extTime d m).IsPastDirectedCurve n I (fun s ↦ extIso m (-1) a A (γ s)) :=
  TimeOrientation.isPastDirectedCurve_iff_reverse.2
    (hγ.map_of_cones hn (contMDiff_extIso (-1) a A n) fun _ _ hv ↦ ((extIso_isIsometricMap (-1) a A).isFutureTimelike_iff (extIso_reverses a A)).2 hv)

theorem intIso_isFutureDirectedCurve (hn : n ≠ 0) {γ : ℝ → Interior d m} (hγ : (intTime d m).IsFutureDirectedCurve n I γ) :
    (intTime d m).IsFutureDirectedCurve n I (fun s ↦ intIso m σ a A (γ s)) :=
  hγ.map_of_cones hn (contMDiff_intIso σ a A n) fun _ _ hv ↦ ((intIso_isIsometricMap σ a A).isFutureTimelike_iff (intIso_preserves σ a A)).2 hv

/-! ### Rotations that send a point of the sphere to another -/

section Rotation

open InnerProductGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Gram's determinant of three unit vectors is `≥ 0`. -/
theorem gram_three_nonneg {p q x : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1) :
    inner ℝ p x ^ 2 + inner ℝ q x ^ 2 - 2 * inner ℝ p q * inner ℝ p x * inner ℝ q x ≤ 1 - inner ℝ p q ^ 2 := by
  set c := inner ℝ p q with hc
  set α := inner ℝ p x with hα
  set β := inner ℝ q x with hβ
  have hpp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hqq : inner ℝ q q = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hc1 : c ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm p q
    rw [hp, hq, one_mul] at this
    exact (sq_le_one_iff_abs_le_one _).2 this
  rcases hc1.lt_or_eq with h | h
  · have h1 : 0 ≤ inner ℝ ((1 - c ^ 2) • x - (α - c * β) • p - (β - c * α) • q) ((1 - c ^ 2) • x - (α - c * β) • p - (β - c * α) • q) := real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hpp, hqq, hxx, real_inner_comm p x, real_inner_comm q x, real_inner_comm p q, ← hc, ← hα, ← hβ] at h1
    have h2 : 0 ≤ (1 - c ^ 2) * (1 - c ^ 2 - (α ^ 2 + β ^ 2 - 2 * c * α * β)) := by nlinarith
    have := nonneg_of_mul_nonneg_right h2 (by linarith)
    linarith
  · have h1 : inner ℝ (p - c • q) (p - c • q) = 0 := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hpp, hqq, real_inner_comm p q, ← hc]
      linear_combination -h
    have h2 : α = c * β := by
      have h3 := inner_self_eq_zero.1 h1
      have h4 : inner ℝ (p - c • q) x = 0 := by rw [h3, inner_zero_left]
      rw [inner_sub_left, real_inner_smul_left] at h4
      linarith
    rw [h2, h]; nlinarith

variable [FiniteDimensional ℝ V]

/-- **Of two points `p`, `q` of the unit sphere, one is sent to the other by a rotation, of determinant 1, that moves every point of the sphere by at most their distance** (`:1797–1803`,
(ChooseRotation)); the distance of the sphere is the angle. -/
theorem exists_rotation (hV : 2 ≤ finrank ℝ V) {p q : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ∃ A : V ≃ₗᵢ[ℝ] V, LinearMap.det A.toLinearMap = 1 ∧ A p = q ∧ ∀ x, ‖x‖ = 1 → angle (A x) x ≤ angle p q := by
  have hpp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hqq : inner ℝ q q = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hdet : ∀ K L : Submodule ℝ V, LinearMap.det (K.reflection.trans L.reflection).toLinearMap = (-1) ^ finrank ℝ Lᗮ * (-1) ^ finrank ℝ Kᗮ := fun K L ↦ by
    rw [← Submodule.det_reflection, ← Submodule.det_reflection, ← LinearMap.det_comp]; rfl
  by_cases hs : p + q = 0
  · obtain rfl : q = -p := (neg_eq_of_add_eq_zero_right hs).symm
    obtain ⟨e, he0, he⟩ : ∃ e : V, e ≠ 0 ∧ inner ℝ p e = 0 := by
      have h1 : 0 < finrank ℝ (ℝ ∙ p)ᗮ := by
        have h2 := (ℝ ∙ p).finrank_add_finrank_orthogonal
        have h3 := finrank_span_singleton (K := ℝ) (v := p) (by rintro rfl; simp at hp)
        omega
      haveI := finrank_pos_iff.1 h1
      obtain ⟨e, he⟩ := exists_ne (0 : (ℝ ∙ p)ᗮ)
      exact ⟨e, fun h ↦ he (Subtype.ext h), Submodule.mem_orthogonal_singleton_iff_inner_right.1 e.2⟩
    refine ⟨(ℝ ∙ p)ᗮ.reflection.trans (ℝ ∙ e)ᗮ.reflection, ?_, ?_, fun x _ ↦ ?_⟩
    · rw [hdet, Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal, finrank_span_singleton he0, finrank_span_singleton (by rintro rfl; simp at hp)]
      norm_num
    · rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_orthogonalComplement_singleton_eq_neg]
      refine Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_)
      rw [inner_neg_right, real_inner_comm, he, neg_zero]
    · rw [angle_self_neg_of_nonzero (by rintro rfl; simp at hp)]
      exact angle_le_pi _ _
  · set c := inner ℝ p q with hc
    have hn : ‖p + q‖ ^ 2 = 2 * (1 + c) := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, hpp, hqq, real_inner_comm p q, ← hc]; ring
    have hc0 : 0 < 1 + c := by
      have : 0 < ‖p + q‖ ^ 2 := pow_pos (norm_pos_iff.2 hs) 2
      linarith
    have hr : ∀ x, (ℝ ∙ (p + q)).reflection x = (inner ℝ (p + q) x / (1 + c)) • (p + q) - x := fun x ↦ by
      rw [Submodule.reflection_singleton_apply]
      change 2 • (inner ℝ (p + q) x / ‖p + q‖ ^ 2) • (p + q) - x = _
      rw [hn, two_smul, ← add_smul]
      congr 2
      field_simp
      ring
    have hr' : ∀ x, (ℝ ∙ p).reflection x = (2 * inner ℝ p x) • p - x := fun x ↦ by
      rw [Submodule.reflection_singleton_apply]
      change 2 • (inner ℝ p x / ‖p‖ ^ 2) • p - x = _
      rw [hp, two_smul, ← add_smul]
      congr 2
      ring
    refine ⟨(ℝ ∙ p).reflection.trans (ℝ ∙ (p + q)).reflection, ?_, ?_, fun x hx ↦ ?_⟩
    · have h1 := (ℝ ∙ p).finrank_add_finrank_orthogonal
      have h2 := (ℝ ∙ (p + q)).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton (by rintro rfl; simp at hp)] at h1
      rw [finrank_span_singleton hs] at h2
      rw [hdet, show finrank ℝ (ℝ ∙ (p + q))ᗮ = finrank ℝ (ℝ ∙ p)ᗮ by omega, ← mul_pow]
      norm_num
    · rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self p), hr, inner_add_left, hpp, real_inner_comm p q, ← hc,
        div_self hc0.ne', one_smul, add_sub_cancel_left]
    · have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
      have h1 := gram_three_nonneg hp hq hx
      have h2 : inner ℝ ((ℝ ∙ (p + q)).reflection ((ℝ ∙ p).reflection x)) x =
          2 * inner ℝ p x * inner ℝ q x - (inner ℝ p x + inner ℝ q x) ^ 2 / (1 + c) + 1 := by
        rw [hr, hr', inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left, hxx, inner_add_left, inner_add_left, hpp,
          real_inner_comm p q, ← hc]
        field_simp
        ring
      have h3 : c ≤ inner ℝ ((ℝ ∙ (p + q)).reflection ((ℝ ∙ p).reflection x)) x := by
        rw [h2, ← hc] at *
        have h4 : (inner ℝ p x + inner ℝ q x) ^ 2 / (1 + c) ≤ 1 - c + 2 * inner ℝ p x * inner ℝ q x := by
          rw [div_le_iff₀ hc0]; nlinarith
        linarith
      unfold angle
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hx, hp, hq, one_mul, div_one, div_one]
      exact Real.arccos_le_arccos h3

end Rotation

omit hm in
/-- **(ChooseRotation)** (`:1797–1803`) on `S^{d-1}`. The rotation `h` acts on the regions by `extIso m 1 0 h` and `intIso m 1 0 h`. -/
theorem exists_rotation_sph (p q : Sph d) : ∃ A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), LinearMap.det A.toLinearMap = 1 ∧ sphEquiv A p = q ∧
    ∀ x : Sph d, InnerProductGeometry.angle (sphEquiv A x : EuclideanSpace ℝ (Fin d)) x ≤ InnerProductGeometry.angle (p : EuclideanSpace ℝ (Fin d)) q := by
  obtain ⟨A, h1, h2, h3⟩ := exists_rotation (V := EuclideanSpace ℝ (Fin d)) (by rw [finrank_euclideanSpace_fin]; exact (Nat.le_succ 2).trans hd.out) (norm_eq_of_mem_sphere p) (norm_eq_of_mem_sphere q)
  exact ⟨A, h1, Subtype.ext h2, fun x ↦ h3 x (norm_eq_of_mem_sphere x)⟩

end Schwarzschild
end Lorentz
