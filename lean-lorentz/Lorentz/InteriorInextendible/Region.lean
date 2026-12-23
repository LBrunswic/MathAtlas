import Lorentz.RegularFlowCharts.Assembly
import Lorentz.InteriorDiameter

/-!
# The set `N` of Step 2 as Step 3 of Theorem 4.11 uses it

Programme target T-loc-schw-interior-spacelike-diameter (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`; line numbers refer to it.
**No label is marked here.** The lines are `:1867–1879` and `:1922–1991`.

* `StepData.exists_convex_trace`: `Σ = ]t₀ - λ, t₀ + λ[ × {r₁} × S^{d-1}` is convex in the charts of `{r = r₁}`; this is what replaces its closure, a manifold with boundary (`:1941`).
* `StepData.rot`: the action of `O(d)` on `N`, by isometries. **`StepData.exists_finite_rotations`**: finitely many rotations send every point of `N` into `I⁺(w)`, when the part of `N` over a ball
  `B_κ(ω₀)` of the sphere is there (`:1987`).
* `StepData.not_lt_of_mem_region`: then `N` does not meet `I⁻(w)`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0`, the parameters of Step 2 | ✓ carried, `StepData` |
| (BlockContained), `:1869–1871`, with `w = γ(-μ)` | ✓ its consequence for `N`, the hypothesis `hw`; `sbierski_theorem_4_11_step_2` gives it |

## SCOPE (disclosed)

* The ball of the sphere is for the angle, as in Step 2.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function Module InnerProductGeometry
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] (R : StepData d m)

namespace StepData

omit hd hm in
/-- `{r = r₁}`, with the inequalities that `radLevel` asks. -/
theorem r₁_mem : 0 < R.r₁ ∧ R.r₁ < rPlus d m := ⟨R.r₁_pos, R.r₁_lt_rPlus⟩

/-- `Σ = ]t₀ - λ, t₀ + λ[ × {r₁} × S^{d-1}` is the part of `{r = r₁}` in `N` (`:1879`). -/
theorem radLevel_mem_region_iff (q : ℝ × Sph d) : radLevel R.r₁_mem q ∈ R.region ↔ |q.1 - R.t₀| < R.lam := by
  rw [R.mem_region_iff]
  change R.r₁ < R.r₀ ∧ |q.1 - R.t₀| < R.lam - |rStarInt d m R.r₁ - rStarInt d m R.r₁| ↔ _
  rw [sub_self, abs_zero, sub_zero]
  exact and_iff_right R.r₁_lt

/-- In each preferred chart of `{r = r₁} = ℝ × S^{d-1}` the set `Σ` is the trace of a slab `]t₀ - λ, t₀ + λ[ × ℝ^{d-1}`, which is convex. -/
theorem exists_convex_trace (z : ℝ × Sph d) : ∃ C : Set (HypModel d), Convex ℝ C ∧
    ∀ x ∈ (chartAt (HypModel d) z).source, radLevel R.r₁_mem x ∈ R.region ↔ chartAt (HypModel d) z x ∈ C := by
  refine ⟨_root_.Metric.ball R.t₀ R.lam ×ˢ univ, (convex_ball _ _).prod convex_univ, fun x _ ↦ ?_⟩
  rw [R.radLevel_mem_region_iff]
  change _ ↔ x.1 ∈ _root_.Metric.ball R.t₀ R.lam ∧ _
  rw [_root_.Metric.mem_ball, Real.dist_eq]
  exact (and_iff_left trivial).symm

/-- The points of `Σ`, as points of the Cauchy hypersurface `Σ_f`, `f = r₁`, of `N`, are in `{r = r₁}`. -/
theorem surface_mem_range (q : R.slab) : (R.isProfile_const.surface q).1 ∈ range (radLevel (d := d) R.r₁_mem) := ⟨q.1, rfl⟩

/-! ### The rotations of `N` -/

/-- `O(d)` keeps `N`. -/
theorem rot_mem_region (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (x : Interior d m) : intIso m 1 0 A x ∈ R.region ↔ x ∈ R.region := by
  have h1 := (intIso_apply (m := m) 1 0 A x).1
  rw [R.mem_region_iff, R.mem_region_iff, h1]
  simp

/-- **The action of `A ∈ O(d)` on `N`** (`:1987`). -/
def rot (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : R.region → R.region :=
  restrictMap (A := intIso m 1 0 A) fun x hx ↦ (R.rot_mem_region A x).2 hx

theorem contMDiff_rot (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) ∞ (R.rot A) :=
  contMDiff_restrictMap _ (contMDiff_intIso 1 0 A ∞)

theorem isIsometricMap_rot (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ((intMetric d m).restrict R.region).IsIsometricMap ((intMetric d m).restrict R.region) (R.rot A) :=
  isIsometricMap_restrictMap _ (contMDiff_intIso 1 0 A ∞) (intIso_isIsometricMap 1 0 A)

theorem bijective_rot (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : Bijective (R.rot A) := by
  refine ⟨fun x y h ↦ Subtype.ext ((intIso m 1 0 A).injective (congrArg Subtype.val h)), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := (intIso m 1 0 A).surjective y.1
  exact ⟨⟨x, (R.rot_mem_region A x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩

/-! ### The part of `N` over a ball of the sphere -/

variable {w : Interior d m} {ω₀ : Sph d} {κ : ℝ} (hκ : 0 < κ)
  (hw : ∀ z ∈ R.region, angle (ω₀ : EuclideanSpace ℝ (Fin d)) z.2 < κ → (intTime d m).causality.lt ⊤ w z)
include hκ hw

/-- **`N` does not meet `I⁻(w)`**, if its part over `B_κ(ω₀)` is in `I⁺(w)`: a point of `N` has the radius of a point of `N` over `ω₀`, so less than `r(w)`, and `r` decreases to the future. -/
theorem not_lt_of_mem_region {p : Interior d m} (hp : p ∈ R.region) : ¬ (intTime d m).causality.lt ⊤ p w := fun h ↦ by
  have h1 : ((p.1, ω₀) : Interior d m) ∈ R.region := (R.mem_region_iff_of_angle p.1 p.2 ω₀).1 hp
  have h2 := hw _ h1 (by rw [angle_self (ne_zero_of_mem_unit_sphere ω₀)]; exact hκ)
  exact lt_asymm (int_lt_of_lt h).1 (int_lt_of_lt h2).1

/-- `Σ` has a point in `I⁺(w)`. -/
theorem exists_lt_radLevel : ∃ z, (intTime d m).causality.lt ⊤ w (radLevel (d := d) R.r₁_mem z) :=
  ⟨(R.t₀, ω₀), hw _ ((R.radLevel_mem_region_iff _).2 (by simpa using R.lam_pos)) (by
    change angle (ω₀ : EuclideanSpace ℝ (Fin d)) ω₀ < κ
    rw [angle_self (ne_zero_of_mem_unit_sphere ω₀)]; exact hκ)⟩

/-- **Finitely many rotations** (`:1987`): there are `R_1, …, R_K ∈ SO(d)` such that every point of `N` is sent into `I⁺(w)` by one of them. -/
theorem exists_finite_rotations : ∃ t : Finset (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)), (∀ A ∈ t, LinearMap.det A.toLinearMap = 1) ∧
    ∀ p : R.region, ∃ A : t, (intTime d m).causality.lt ⊤ w (R.rot A.1 p).1 := by
  classical
  let V : Set (Sph d) := {θ | angle (ω₀ : EuclideanSpace ℝ (Fin d)) θ < κ}
  have hV : IsOpen V := isOpen_lt (continuous_iff_continuousAt.2 fun θ ↦
    (continuousAt_angle (x := ((ω₀ : EuclideanSpace ℝ (Fin d)), (θ : EuclideanSpace ℝ (Fin d)))) (ne_zero_of_mem_unit_sphere ω₀) (ne_zero_of_mem_unit_sphere θ)).comp
      (f := fun θ : Sph d ↦ ((ω₀ : EuclideanSpace ℝ (Fin d)), (θ : EuclideanSpace ℝ (Fin d)))) (by fun_prop)) continuous_const
  obtain ⟨t, ht⟩ := exists_finset_forall_mem (R := fun A : {A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) // LinearMap.det A.toLinearMap = 1} ↦ sphEquiv A.1)
    (fun A ↦ (sphEquiv A.1).continuous) hV fun θ ↦ by
      obtain ⟨A, h1, h2, -⟩ := exists_rotation_sph θ ω₀
      refine ⟨⟨A, h1⟩, ?_⟩
      change angle (ω₀ : EuclideanSpace ℝ (Fin d)) (sphEquiv A θ) < κ
      rw [h2, angle_self (ne_zero_of_mem_unit_sphere ω₀)]; exact hκ
  refine ⟨t.image Subtype.val, fun A hA ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hA
    exact B.2
  · obtain ⟨A, hA, h⟩ := ht p.1.2
    exact ⟨⟨A.1, Finset.mem_image_of_mem _ hA⟩, hw _ (R.rot A.1 p).2 h⟩

end StepData

end Schwarzschild

end Lorentz
