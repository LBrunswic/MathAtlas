import Lorentz.MinkowskiInextendible.Theorem

/-!
# Theorem 3.1 on `ℝ^{d+1}` with the matrix `diag(-1, 1, …, 1)`

Target T-loc-minkowski-c0-inextendible (`programme/roadmap.toml`; layer 3, model C0), part 5. Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`.

* **`schwthm:MinkInex`** — Theorem 3.1, `:475–478`: `Lorentz.sbierski_theorem_3_1_coord`.

The statement, with the paper's macro for `M_Mink` written out:

> For every $d \geq 1$, the $(d+1)$-dimensional Minkowski spacetime $(M_{\mathrm{Mink}}, m)$ is $C^0$-inextendible.

The paper's Minkowski metric is the matrix `m_{μν} = diag(-1, 1, …, 1)` on `ℝ^{d+1}` (`:268–276`). `MinkowskiInextendible/Theorem.lean` proves the theorem on
`ℝ × ℝ^d`; here it is carried to `ℝ^{d+1}` by the coordinates `x ↦ (x₀, (x₁, …, x_d))`.

* `TimeOrientation.IsCkExtension.comp_isometry`: an extension `ι` of `(N, gN)` and an isometry `Φ : N' → N` give the extension `ι ∘ Φ` of `(N', gN')`.
* `coordMinkowski d`, `coordMinkowskiTime d`: the metric `m` on `ℝ^{d+1}` and its time orientation by `e₀`; `coordMinkowski_apply_stdVec`: its matrix is
  `minkowskiMatrix d = diag(-1, 1, …, 1)`.
* `sbierski_theorem_3_1_coord`: **Theorem 3.1** for `(ℝ^{d+1}, m)`, `d ≥ 1`; the statement also says which metric and which time orientation these are.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 1` | ✓ carried |
| `m = -dx₀² + dx₁² + … + dx_d²` on `ℝ^{d+1}`, `∂/∂x₀` future-directed (`:467`) | ✓ in the statement: the components `m(e_μ, e_ν)` and the orienting field |
| the extensions of Definition 2.15, not asked to be time-orientable | ✓ carried by `IsCkInextendible` |

## SCOPE (disclosed)

* The topology and the smooth structure of `ℝ^{d+1}` are the standard ones of `EuclideanSpace ℝ (Fin (d + 1))`.
* `IsCkInextendible` excludes the extensions in the universe of `ℝ^{d+1}`; `TimeOrientation.IsCkInextendible.not_isCkExtension` gives those of the other universes.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Lorentz

universe u u' u₀ v v' v₀

/-- **Extensions compose with isometries**: `ι : N → M` is a C^k-extension of `(N, gN)` and `Φ : N' → N` a smooth isometric homeomorphism, `(N', gN')` as in
Definition 2.15. Then `ι ∘ Φ` is a C^k-extension of `(N', gN')`. -/
theorem TimeOrientation.IsCkExtension.comp_isometry {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
    {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
    {E₀ : Type u₀} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {N' : Type v₀} [TopologicalSpace N'] [ChartedSpace E₀ N'] [IsManifold 𝓘(ℝ, E₀) 1 N']
    {gN : Metric E N} {gM : Metric E' M} {gN' : Metric E₀ N'} {ι : N → M} {k : ℕ∞} {τ : TimeOrientation gN} (h : τ.IsCkExtension gM k ι)
    (τ' : TimeOrientation gN') (hN' : IsSettingManifold E₀ N') (hg' : gN'.IsCkMetric ∞) (hd : Module.finrank ℝ E₀ = Module.finrank ℝ E)
    (Φ : N' ≃ₜ N) (hΦ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ Φ) (hΦi : gN'.IsIsometricMap gN Φ) : τ'.IsCkExtension gM k (ι ∘ Φ) where
  setting_source := hN'
  connected_source := haveI := h.connected_source; Φ.symm.surjective.connectedSpace Φ.symm.continuous
  isCkMetric_source := hg'
  setting := h.setting
  connected := h.connected
  contMDiff := h.contMDiff.comp hΦ
  isEmbedding := h.isEmbedding.comp Φ.isEmbedding
  val_mfderiv := (h.isIsometricMap.comp hΦi).val_mfderiv
  range_ne_univ := by rw [Φ.surjective.range_comp]; exact h.range_ne_univ
  finrank_eq := hd.trans h.finrank_eq
  isCkMetric := h.isCkMetric

/-- The coordinates `x ↦ (x₀, (x₁, …, x_d))`. -/
def timeSpaceCoord (d : ℕ) : CoordSpace d ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (x 0, WithLp.toLp 2 fun i ↦ x i.succ)
      invFun := fun p ↦ WithLp.toLp 2 (Fin.cons p.1 p.2)
      map_add' := fun p q ↦ rfl
      map_smul' := fun c p ↦ rfl
      left_inv := fun x ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      right_inv := fun p ↦ by refine Prod.ext (by simp) ?_; ext i; simp }

theorem timeSpaceCoord_apply {d : ℕ} (x : CoordSpace d) : timeSpaceCoord d x = (x 0, WithLp.toLp 2 fun i ↦ x i.succ) := rfl

theorem timeSpaceCoord_isLocalDiffeomorph (d : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 1 (timeSpaceCoord d) := fun _ ↦
  isLocalDiffeomorphAt_of_mfderiv (timeSpaceCoord d).contDiff.contMDiff.contMDiffAt (timeSpaceCoord d)
    (by rw [mfderiv_eq_fderiv, (timeSpaceCoord d).fderiv])

theorem mfderiv_timeSpaceCoord {d : ℕ} (x v : CoordSpace d) :
    (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (timeSpaceCoord d) x v : ℝ × EuclideanSpace ℝ (Fin d)) =
      timeSpaceCoord d v := by
  rw [mfderiv_eq_fderiv, (timeSpaceCoord d).fderiv]; rfl

/-- **The Minkowski metric `m = diag(-1, 1, …, 1)` on `ℝ^{d+1}`**: that of `ℝ × ℝ^d`, in the coordinates `x ↦ (x₀, (x₁, …, x_d))`. -/
def coordMinkowski (d : ℕ) : Metric (CoordSpace d) (CoordSpace d) :=
  (minkowski (EuclideanSpace ℝ (Fin d))).pullback (timeSpaceCoord d) (timeSpaceCoord_isLocalDiffeomorph d)

/-- Its time orientation, by `e₀`. -/
def coordMinkowskiTime (d : ℕ) : TimeOrientation (coordMinkowski d) :=
  (minkowskiTime (EuclideanSpace ℝ (Fin d))).pullback (timeSpaceCoord d) (timeSpaceCoord_isLocalDiffeomorph d)

/-- `m(v, w) = -v₀ w₀ + ∑ v_i w_i`. -/
theorem coordMinkowski_apply {d : ℕ} (x v w : CoordSpace d) :
    (coordMinkowski d).form x v w = -(v 0 * w 0) + ∑ i : Fin d, v i.succ * w i.succ := by
  change minkowskiForm _ (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (timeSpaceCoord d) x v : ℝ × EuclideanSpace ℝ (Fin d))
    (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (timeSpaceCoord d) x w : ℝ × EuclideanSpace ℝ (Fin d)) = _
  rw [mfderiv_timeSpaceCoord, mfderiv_timeSpaceCoord, minkowskiForm_apply, timeSpaceCoord_apply, timeSpaceCoord_apply, PiLp.inner_apply]
  simp [mul_comm]

/-- **The components `m_{μν} = m(e_μ, e_ν)` are the matrix `diag(-1, 1, …, 1)`.** -/
theorem coordMinkowski_apply_stdVec {d : ℕ} (x : CoordSpace d) (μ ν : Fin (d + 1)) :
    (coordMinkowski d).form x (stdVec μ) (stdVec ν) = minkowskiMatrix d μ ν := by
  rw [coordMinkowski_apply, minkowskiMatrix, Matrix.diagonal_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν
  · simp
  · simpa using (Fin.succ_ne_zero j).symm
  · simp
  · simp [eq_comm]

/-- The field of the time orientation is `e₀`. -/
theorem coordMinkowskiTime_field {d : ℕ} (x : CoordSpace d) : ((coordMinkowskiTime d).field x : CoordSpace d) = stdVec 0 := by
  let L := (timeSpaceCoord_isLocalDiffeomorph d).mfderivToContinuousLinearEquiv one_ne_zero x
  refine L.symm_apply_eq.2 ?_
  refine Eq.trans ?_ (mfderiv_timeSpaceCoord x (stdVec 0)).symm
  refine Prod.ext (by simp [timeSpaceCoord_apply, minkowskiTime]) ?_
  ext i
  simp [timeSpaceCoord_apply, minkowskiTime]

theorem coordMinkowski_isCkMetric (d : ℕ) : (coordMinkowski d).IsCkMetric ∞ :=
  (minkowski_isCkMetric _ ∞).pullback (k := ∞) (by simp) _ (timeSpaceCoord d).contDiff.contMDiff

/-- **Sbierski 1507.00601, Theorem 3.1**, on `ℝ^{d+1}` with the metric `m_{μν} = diag(-1, 1, …, 1)`: for every `d ≥ 1`. The metric has
the components `m_{μν}` and `∂/∂x₀` is future-directed; `ℝ^{d+1}` is a connected manifold as in Definition 2.15, with a smooth metric; and it is C⁰-inextendible. -/
theorem sbierski_theorem_3_1_coord (d : ℕ) (hd : 1 ≤ d) :
    (∀ (x : CoordSpace d) (μ ν : Fin (d + 1)), (coordMinkowski d).form x (stdVec μ) (stdVec ν) = minkowskiMatrix d μ ν) ∧
    (∀ x : CoordSpace d, ((coordMinkowskiTime d).field x : CoordSpace d) = stdVec 0) ∧
    IsSettingManifold (CoordSpace d) (CoordSpace d) ∧ ConnectedSpace (CoordSpace d) ∧ (coordMinkowski d).IsCkMetric ∞ ∧
      (coordMinkowskiTime d).IsCkInextendible 0 := by
  refine ⟨coordMinkowski_apply_stdVec, coordMinkowskiTime_field, ⟨inferInstance, inferInstance, inferInstance, by simp; omega⟩, inferInstance, coordMinkowski_isCkMetric d, ?_⟩
  rintro ⟨X⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := sbierski_theorem_3_1 d hd
  let Φ := (timeSpaceCoord d).symm.toHomeomorph
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, CoordSpace d) ∞ Φ := (timeSpaceCoord d).symm.contDiff.contMDiff
  have hi : (minkowski (EuclideanSpace ℝ (Fin d))).IsIsometricMap (coordMinkowski d) Φ := by
    refine ⟨hΦ.of_le (by simp), fun p v w ↦ ?_⟩
    have h : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, CoordSpace d) Φ p v : CoordSpace d) =
        (timeSpaceCoord d).symm v := fun v ↦ by
      rw [mfderiv_eq_fderiv]
      exact congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] CoordSpace d ↦ L v) (timeSpaceCoord d).symm.fderiv
    have key : ∀ v w : CoordSpace d, (coordMinkowski d).form (Φ p) v w = minkowskiForm _ (timeSpaceCoord d v) (timeSpaceCoord d w) := by
      intro v w
      rw [coordMinkowski_apply, minkowskiForm_apply, timeSpaceCoord_apply, timeSpaceCoord_apply, PiLp.inner_apply]
      simp [mul_comm]
    change (coordMinkowski d).form (Φ p) _ _ = minkowskiForm _ v w
    rw [key, h, h]
    simp
  exact minkowski_not_isCkExtension (X.isCkExtension.comp_isometry (minkowskiTime (EuclideanSpace ℝ (Fin d))) h1 h4 (by rw [h3]; simp) Φ hΦ hi)

end Lorentz
