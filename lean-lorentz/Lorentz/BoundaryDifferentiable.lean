import Lorentz.BoundaryGraph
import Lorentz.Schwarzschild.Isometries
import Mathlib.Analysis.Calculus.Rademacher

/-!
# A boundary chart whose graph has a spacelike direction at its centre (Sbierski 2312.07443, Proposition 2.5)

Programme target T-loc-c0-boundary-differentiable (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`.

> **Proposition 2.5.** Let (M, g) be a (d + 1)-dimensional time oriented and globally hyperbolic Lorentzian manifold with g ∈ C², ι : M → M̃ a C⁰-extension, and ∂⁺ι(M) ≠ ∅. Let d ≥ 2. Then there exist a
> p̃ ∈ ∂⁺ι(M), a future boundary chart φ̃ around p̃ as in Proposition 2.1 such that f is differentiable at 0 with df(0)(∂₁) = 0. (`:366–369`)

* **`exists_isFutureBoundaryChart_differentiableAt`**: the proposition. **`exists_isPastBoundaryChart_differentiableAt`**: its time reversal, which the proof of Theorem 1.6 uses (`:1158–1163`).
* `IsFutureBoundaryChart.recenter`: a boundary chart, centred at another point of its graph and with its space coordinates rotated, is a boundary chart of that point.
* `exists_differentiableAt_rotation`: Rademacher's theorem, and a rotation that takes the `i`-th direction to the kernel of the differential.
* `exists_abs_le_of_fderiv_eq_zero`: the bound (4.5) with `≤`, for any constant. The print has `<`, which is for `x₁ ≠ 0`.
* `WarpedProduct.half_instance_differentiableAt`: an instance.

## The proof, against the print

The print takes a point `y₀` where the graph function `h` of a first chart is differentiable (Rademacher), completes a spacelike vector tangent to the graph to an orthonormal basis at that point, changes the
coordinates affinely, repeats the proof of Proposition 2.1 in the new chart, and gets the differentiability of the new graph function from the tangent cones of the appendix (`:370–403`, Lemma A.5). Here the change of
coordinates is a translation and a rotation `R` of the space coordinates only, `x ↦ (h(y₀) + x₀, y₀ + R x')`, with `R e₁` in the kernel of `dh(y₀)`, which is not `0` for `d ≥ 2`. The new graph function is
`x ↦ h(y₀ + R x) - h(y₀)`: nothing is to be proved again, and the appendix is not used. The matrix `m` is invariant by `R`, so `|g̃ - m|` grows by a factor `(d + 1)²` at most; the first chart is taken with `δ/(d + 1)²`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `(M, g)` globally hyperbolic, `g ∈ C²` | ⚠ weakened: a set `S` without isolated points, met exactly once by every inextendible timelike curve; a Cauchy hypersurface is one. The class of `g` is not used |
| `∂⁺ι(M) ≠ ∅` | a point `q` of it; the point `p̃` found is in any given neighbourhood of `q` |
| `d ≥ 2` | carried, for the kernel |
| « as in Proposition 2.1 », `δ > 0` | carried. `f` and `ε₀` are the same for all small `ε₁` |
| `∂₁` | any direction `e_i`, `i : Fin d` |

## SCOPE (disclosed)

* The metric is not said to be `m` at `p̃`. The proof in print has it, by the orthonormal basis; the statement does not, and `|g̃ - m| < δ` holds at every point. The proof of
  Theorem 1.6 (`:1154–1384`) uses the cones of `g̃_n`, `g̃_w` and `|g̃_{μν}| ≤ 1 + δ`, not the value at `p̃`.
* That `d ≥ 2` is needed (`:363–365`) is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter Function MeasureTheory
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

/-! ### A rotation of the space coordinates -/

section Rotation

variable {d : ℕ}

/-- `(x₀, x') ↦ (x₀, R x')`. -/
def spaceRot (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : CoordSpace d →L[ℝ] CoordSpace d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ flowPoint (x 0) (R (spacePart d x))
      map_add' := fun x y ↦ by ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
      map_smul' := fun c x ↦ by ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp }

variable (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))

theorem spaceRot_apply (x : CoordSpace d) : spaceRot R x = flowPoint (x 0) (R (spacePart d x)) := rfl

@[simp] theorem spaceRot_zero (x : CoordSpace d) : spaceRot R x 0 = x 0 := rfl

@[simp] theorem spacePart_spaceRot (x : CoordSpace d) : spacePart d (spaceRot R x) = R (spacePart d x) := spacePart_flowPoint _ _

@[simp] theorem spaceRot_symm (x : CoordSpace d) : spaceRot R.symm (spaceRot R x) = x := by
  rw [spaceRot_apply R.symm, spacePart_spaceRot, R.symm_apply_apply]; exact flowPoint_spacePart x

@[simp] theorem spaceRot_symm' (x : CoordSpace d) : spaceRot R (spaceRot R.symm x) = x := by
  rw [spaceRot_apply R, spacePart_spaceRot, R.apply_symm_apply]; exact flowPoint_spacePart x

theorem spaceRot_stdVec_zero : spaceRot R (stdVec 0) = stdVec 0 := by
  rw [spaceRot_apply, spacePart_stdVec_zero, map_zero]
  ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [Fin.succ_ne_zero]

theorem norm_spaceRot (x : CoordSpace d) : ‖spaceRot R x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq_spacePart, norm_sq_eq_spacePart x, spacePart_spaceRot, R.norm_map, spaceRot_zero]

/-- The Minkowski form by its matrix. -/
private theorem sum_minkowski (X Y : CoordSpace d) : ∑ α, ∑ β, X α * Y β * minkowskiMatrix d α β = -(X 0 * Y 0) + inner ℝ (spacePart d X) (spacePart d Y) := by
  have h1 : ∀ α, ∑ β, X α * Y β * minkowskiMatrix d α β = X α * Y α * (Fin.cons (-1) fun _ ↦ 1 : Fin (d + 1) → ℝ) α := fun α ↦ by
    rw [Finset.sum_eq_single α (fun β _ hβ ↦ by simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hβ.symm]) (by simp)]
    simp [minkowskiMatrix]
  simp only [h1]
  rw [Fin.sum_univ_succ, PiLp.inner_apply]
  simp [mul_comm]

variable {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gM : Metric E' M} {ψ : OpenPartialHomeomorph M (CoordSpace d)}

/-- The new coordinates `x`, `ψ = c + (x₀, R x')`. -/
def affineHomeo (c : CoordSpace d) : CoordSpace d ≃ₜ CoordSpace d where
  toFun z := spaceRot R.symm (z - c)
  invFun x := c + spaceRot R x
  left_inv z := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The metric in the rotated chart** is as near to the Minkowski metric, up to the factor `(d + 1)²`. -/
theorem abs_form_spaceRot_sub_lt {z : CoordSpace d} {δ : ℝ} (h : ∀ α β, |gM.components ψ z α β - minkowskiMatrix d α β| < δ) (μ ν : Fin (d + 1)) :
    |gM.val (ψ.symm z) (chartVector (E := E') ψ z (spaceRot R (stdVec μ))) (chartVector (E := E') ψ z (spaceRot R (stdVec ν))) - minkowskiMatrix d μ ν| < ((d : ℝ) + 1) ^ 2 * δ := by
  set X := spaceRot R (stdVec μ) with hX
  set Y := spaceRot R (stdVec ν) with hY
  have h1 : gM.val (ψ.symm z) (chartVector (E := E') ψ z X) (chartVector (E := E') ψ z Y) = ∑ α, ∑ β, X α * Y β * gM.components ψ z α β := by
    rw [chartVector_eq_sum _ _ X, chartVector_eq_sum _ _ Y]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum, Metric.components]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have h2 : minkowskiMatrix d μ ν = ∑ α, ∑ β, X α * Y β * minkowskiMatrix d α β := by
    rw [sum_minkowski, hX, hY, spaceRot_zero, spaceRot_zero, spacePart_spaceRot, spacePart_spaceRot, R.inner_map_map, ← sum_minkowski]
    simp
  have hn : ∀ μ α, |spaceRot R (stdVec μ) α| ≤ 1 := fun μ α ↦ by
    have h3 : |spaceRot R (stdVec μ) α| ≤ ‖spaceRot R (stdVec μ)‖ := by simpa using PiLp.norm_apply_le (spaceRot R (stdVec μ)) α
    rw [norm_spaceRot] at h3; simpa using h3
  rw [h1, h2, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc ∑ α, |∑ β, X α * Y β * (gM.components ψ z α β - minkowskiMatrix d α β)| ≤ ∑ α, ∑ β, |gM.components ψ z α β - minkowskiMatrix d α β| :=
        Finset.sum_le_sum fun α _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ by
          rw [abs_mul, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (hn _ _) (abs_nonneg _) (hn _ _)))
    _ < ∑ _α : Fin (d + 1), ∑ _β : Fin (d + 1), δ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun α _ ↦ Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun β _ ↦ h α β
    _ = ((d : ℝ) + 1) ^ 2 * δ := by simp; ring

end Rotation

/-! ### The chart about another point of the graph -/

section Recenter

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN} {d : ℕ} {S : Set N}

/-- **A future boundary chart, about any point of its graph and with its space coordinates rotated**, is a future boundary chart of that point: with `y₀` in the base and `R` a rotation, the graph function is
`x ↦ f(y₀ + R x) - f(y₀)`. The bound `δ` on the metric becomes `(d + 1)² δ`. `R` is any linear isometry, a reflection too. -/
theorem IsFutureBoundaryChart.recenter {δ ε₀ ε₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {ψ : OpenPartialHomeomorph M (CoordSpace d)} {p : M} (h : IsFutureBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ spaceCube d ε₁) (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ e₀ > 0, ∃ r > 0, ∀ e₁ ∈ Ioc 0 r, ∃ χ : OpenPartialHomeomorph M (CoordSpace d),
      IsFutureBoundaryChart gM ι τ S (((d : ℝ) + 1) ^ 2 * δ) e₀ e₁ (fun x ↦ f (y₀ + R x) - f y₀) χ (ψ.symm (flowPoint (f y₀) y₀)) ∧ χ.source ⊆ ψ.source := by
  obtain ⟨K, hK⟩ := h.lipschitz
  have hf₀ := h.mem_Ioo y₀ hy₀
  -- the sizes
  set e₀ := ε₀ - |f y₀| with he₀
  have he₀0 : 0 < e₀ := sub_pos.2 (abs_lt.2 hf₀)
  obtain ⟨ρ, hρ, hball⟩ := _root_.Metric.isOpen_iff.1 (isOpen_spaceCube d ε₁) y₀ hy₀
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  obtain ⟨r, hr, -, hcube⟩ := exists_spaceCube_norm_lt d (lt_min hρ (div_pos he₀0 hK0))
  refine ⟨e₀, he₀0, r, hr, fun e₁ he₁ ↦ ?_⟩
  have hn : ∀ x ∈ spaceCube d e₁, ‖x‖ < min ρ (e₀ / (K + 1)) := fun x hx ↦ hcube x fun i ↦ ⟨by linarith [(hx i).1, he₁.2], by linarith [(hx i).2, he₁.2]⟩
  have hbase : ∀ x ∈ spaceCube d e₁, y₀ + R x ∈ spaceCube d ε₁ := fun x hx ↦ hball (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, R.norm_map]; exact (hn x hx).trans_le (min_le_left _ _))
  have hfn : ∀ x ∈ spaceCube d e₁, |f (y₀ + R x) - f y₀| < e₀ := fun x hx ↦ by
    have h1 := hK.dist_le_mul _ (hbase x hx) _ hy₀
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, R.norm_map] at h1
    have h2 := (hn x hx).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hK0] at h2
    have := norm_nonneg x
    nlinarith
  have h0c : (0 : EuclideanSpace ℝ (Fin d)) ∈ spaceCube d e₁ := fun i ↦ by simpa using he₁.1
  -- the chart
  set c : CoordSpace d := flowPoint (f y₀) y₀ with hc
  have hc0 : c 0 = f y₀ := rfl
  have hcs : spacePart d c = y₀ := spacePart_flowPoint _ _
  have hct : c ∈ ψ.target := (h.mem_target c).2 ⟨hf₀, by rwa [hcs]⟩
  set T : Set (CoordSpace d) := {x | x 0 ∈ Ioo (-e₀) e₀ ∧ spacePart d x ∈ spaceCube d e₁} with hT
  have hTo : IsOpen T := (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : CoordSpace d ↦ x 0)).inter ((isOpen_spaceCube d e₁).preimage (spacePart d).continuous)
  have hTsub : ∀ x ∈ T, c + spaceRot R x ∈ ψ.target := fun x hx ↦ by
    refine (h.mem_target _).2 ⟨?_, ?_⟩
    · rw [PiLp.add_apply, spaceRot_zero, hc0]
      have h1 := neg_abs_le (f y₀); have h2 := le_abs_self (f y₀)
      exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    · rw [map_add, spacePart_spaceRot, hcs]; exact hbase _ hx.2
  let ψ' := ψ.transHomeomorph (affineHomeo R c)
  let χ : OpenPartialHomeomorph M (CoordSpace d) := (ψ'.symm.restrOpen T hTo).symm
  have hsymm : ∀ x, χ.symm x = ψ.symm (c + spaceRot R x) := fun _ ↦ rfl
  have hχ : ∀ q, χ q = spaceRot R.symm (ψ q - c) := fun _ ↦ rfl
  have hχ0 : ∀ q, χ q 0 = ψ q 0 - f y₀ := fun q ↦ by rw [hχ, spaceRot_zero, PiLp.sub_apply, hc0]
  have hχs : ∀ q, y₀ + R (spacePart d (χ q)) = spacePart d (ψ q) := fun q ↦ by rw [hχ, spacePart_spaceRot, R.apply_symm_apply, map_sub, hcs, add_sub_cancel]
  have htar : χ.target = T := inter_eq_right.2 hTsub
  have hsub : χ.source ⊆ ψ.source := fun q hq ↦ by
    have h1 : ψ.symm (c + spaceRot R (χ q)) = q := χ.left_inv hq
    rw [← h1]; exact ψ.map_target (hTsub _ (by have := χ.map_source hq; rwa [htar] at this))
  have hvec : ∀ x ∈ T, ∀ X, (chartVector (E := E') χ x X : E') = chartVector (E := E') ψ (c + spaceRot R x) (spaceRot R X) := fun x hx X ↦ by
    have h1 := ((h.contMDiffOn_symm.contMDiffAt (ψ.open_target.mem_nhds (hTsub x hx))).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasFDerivAt (fun x : CoordSpace d ↦ c + spaceRot R x) (spaceRot R) x := (spaceRot R).hasFDerivAt.const_add c
    exact congrArg (fun L : CoordSpace d →L[ℝ] E' ↦ L X) (h1.comp x h2.hasMFDerivAt).mfderiv
  have hpsrc : ψ.symm c ∈ χ.source := by
    have h1 := χ.map_target (show (0 : CoordSpace d) ∈ χ.target by rw [htar]; exact ⟨by simpa using he₀0, by rwa [map_zero]⟩)
    rwa [hsymm, map_zero, add_zero] at h1
  refine ⟨χ, ⟨he₀0, he₁.1, hpsrc, ?_, ?_, ?_, fun x ↦ by rw [htar]; rfl, fun x hx μ ν ↦ ?_, ?_, fun x hx ↦ abs_lt.1 (hfn x hx), by simp, fun x hx hxf ↦ ?_, fun q hq hqf ↦ ?_, fun x hx hxf ↦ ?_,
    fun a ha hma h0 h1 ↦ ?_, fun a ha hma ↦ ?_⟩, hsub⟩
  · rw [hχ, ψ.right_inv hct, sub_self, map_zero]
  · exact (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞ fun z : CoordSpace d ↦ spaceRot R.symm (z - c))).comp_contMDiffOn (h.contMDiffOn.mono hsub)
  · rw [htar]; exact h.contMDiffOn_symm.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞ fun x : CoordSpace d ↦ c + spaceRot R x)).contMDiffOn hTsub
  · rw [htar] at hx
    have h1 : gM.components χ x μ ν = gM.form (ψ.symm (c + spaceRot R x)) (chartVector (E := E') ψ (c + spaceRot R x) (spaceRot R (stdVec μ)) : E') (chartVector (E := E') ψ (c + spaceRot R x) (spaceRot R (stdVec ν)) : E') := by
      change gM.form (ψ.symm (c + spaceRot R x)) (chartVector (E := E') χ x (stdVec μ) : E') (chartVector (E := E') χ x (stdVec ν) : E') = _
      rw [hvec x hx, hvec x hx]
    rw [h1]
    exact abs_form_spaceRot_sub_lt R (fun α β ↦ h.near _ (hTsub x hx) α β) μ ν
  · refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx x' hx' ↦ ?_⟩
    have h1 := hK.dist_le_mul _ (hbase x hx) _ (hbase x' hx')
    rwa [dist_eq_norm (y₀ + R x), add_sub_add_left_eq_sub, ← map_sub, R.norm_map, ← dist_eq_norm, ← dist_sub_right _ _ (f y₀)] at h1
  · rw [htar] at hx
    exact h.below (c + spaceRot R x) (hTsub x hx) (by rw [PiLp.add_apply, spaceRot_zero, hc0, map_add, spacePart_spaceRot, hcs]; linarith)
  · have h1 := h.orientation q (hsub hq) (by rw [hχ0, hχs] at hqf; linarith)
    have h2 : (chartVector (E := E') χ (χ (ι q)) (stdVec 0) : E') = chartVector (E := E') ψ (ψ (ι q)) (stdVec 0) := by
      rw [hvec _ (by have := χ.map_source hq; rwa [htar] at this), spaceRot_stdVec_zero, hχ, spaceRot_symm', add_sub_cancel]
    rw [h2]; exact h1
  · rw [htar] at hx
    exact h.graph (c + spaceRot R x) (hTsub x hx) (by rw [PiLp.add_apply, spaceRot_zero, hc0, map_add, spacePart_spaceRot, hcs]; linarith)
  · refine h.achronal a ha (fun t ht ↦ hsub (hma ht)) ?_ ?_
    · rw [hχ0, hχs] at h0; linarith
    · rw [hχ0, hχs] at h1; linarith
  · obtain ⟨h1, h2⟩ := h.stays_below a ha fun t ht ↦ hsub (hma ht)
    simp only [hχ0, hχs]
    exact ⟨fun h3 h4 ↦ by linarith [h1 (by linarith) (by linarith)], fun h3 h4 ↦ by linarith [h2 (by linarith) (by linarith)]⟩

end Recenter

/-! ### A point where the graph is differentiable -/

section Differentiable

/-- **Rademacher, and a direction in the kernel**: a Lipschitz function on an open non-empty set `B` of `ℝ^d`, `d ≥ 2`, is differentiable at a point `y₀` of `B`, and there is a linear isometry `R` such that
`x ↦ f(y₀ + R x) - f(y₀)` is differentiable at `0` with a zero derivative in the `i`-th direction. -/
theorem exists_differentiableAt_rotation {d : ℕ} (hd : 2 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsOpen B) (hne : B.Nonempty) {K : NNReal} (hf : LipschitzOnWith K f B)
    (i : Fin d) : ∃ y₀ ∈ B, ∃ R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ (fun x ↦ f (y₀ + R x) - f y₀) 0 ∧
      fderiv ℝ (fun x ↦ f (y₀ + R x) - f y₀) 0 (EuclideanSpace.single i 1) = 0 := by
  have h1 := hf.ae_differentiableWithinAt_of_mem (μ := volume)
  obtain ⟨y₀, hy₀, h2⟩ : ∃ y₀ ∈ B, DifferentiableWithinAt ℝ f B y₀ := by
    by_contra hno
    push Not at hno
    have h4 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ∉ B := by filter_upwards [h1] with x hx hxB using hno x hxB (hx hxB)
    have h3 : volume B = 0 := by simpa using ae_iff.1 h4
    exact (hB.measure_pos volume hne).ne' h3
  have h2 := h2.differentiableAt (hB.mem_nhds hy₀)
  set D := fderiv ℝ f y₀ with hD
  -- a unit vector of the kernel
  have hker : LinearMap.ker D.toLinearMap ≠ ⊥ := D.toLinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self, finrank_euclideanSpace_fin]; omega)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv : D v = 0 := hv
  obtain ⟨R, -, hR, -⟩ := Schwarzschild.exists_rotation (V := EuclideanSpace ℝ (Fin d)) (by rwa [finrank_euclideanSpace_fin]) (p := EuclideanSpace.single i 1) (q := ‖v‖⁻¹ • v) (by simp) (norm_smul_inv_norm (𝕜 := ℝ) hv0)
  have h3 : HasFDerivAt (fun x ↦ f (y₀ + R x) - f y₀) (D ∘L (R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) 0 := by
    have h4 : HasFDerivAt (fun x ↦ y₀ + R x) (R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 := (R.toContinuousLinearEquiv.hasFDerivAt).const_add y₀
    have h5 : HasFDerivAt f D (y₀ + R 0) := by rw [map_zero, add_zero]; exact h2.hasFDerivAt
    exact (h5.comp 0 h4).sub_const _
  refine ⟨y₀, hy₀, R, h3.differentiableAt, ?_⟩
  rw [h3.fderiv]
  change D (R (EuclideanSpace.single i 1)) = 0
  rw [hR, map_smul, hv, smul_zero]

/-- The bound (4.5) (`:1169–1178`) that the proof of Theorem 1.6 takes from `∂₁f(0) = 0`: `|f(s e_i)| ≤ η |s|` for small `s`. With `η < 1/10` it gives the printed strict bound for `s ≠ 0`. -/
theorem exists_abs_le_of_fderiv_eq_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : DifferentiableAt ℝ f 0) (h0 : f 0 = 0) {i : Fin d} (hi : fderiv ℝ f 0 (EuclideanSpace.single i 1) = 0) {η : ℝ}
    (hη : 0 < η) : ∃ μ > 0, ∀ s : ℝ, |s| < μ → |f (EuclideanSpace.single i s)| ≤ η * |s| := by
  have e : ∀ s : ℝ, (EuclideanSpace.single i s : EuclideanSpace ℝ (Fin d)) = s • EuclideanSpace.single i 1 := fun s ↦ by ext j; by_cases hj : j = i <;> simp [hj]
  have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hf.hasFDerivAt).def hη
  obtain ⟨μ, hμ, h2⟩ := _root_.Metric.eventually_nhds_iff.1 h1
  refine ⟨μ, hμ, fun s hs ↦ ?_⟩
  have h3 := @h2 (EuclideanSpace.single i s) (by rw [dist_zero_right]; simpa using hs)
  rw [zero_add, h0, sub_zero, e s, map_smul, hi, smul_zero, sub_zero, ← e s] at h3
  simpa using h3

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN} {d : ℕ} {S : Set N}

/-- **Sbierski 2312.07443, Proposition 2.5** (`:366–369`), for the future boundary. -/
theorem exists_isFutureBoundaryChart_differentiableAt (X : τ.IsExtensionOfClass gM l k ι) (hd : finrank ℝ E' = d + 1) (hd2 : 2 ≤ d) (hS : Preperfect S) (hSm : τ.IsMetOnce ∞ S) {q : M}
    (hq : q ∈ τ.futureBoundary gM ι) {δ : ℝ} (hδ : 0 < δ) {O : Set M} (hO : O ∈ 𝓝 q) (i : Fin d) :
    ∃ p ∈ O ∩ τ.futureBoundary gM ι, ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, DifferentiableAt ℝ f 0 ∧ fderiv ℝ f 0 (EuclideanSpace.single i 1) = 0 ∧
      ∃ ε₀ > 0, ∃ r > 0, ∀ ε₁ ∈ Ioc 0 r, ∃ ψ : OpenPartialHomeomorph M (CoordSpace d), IsFutureBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p ∧ ψ.source ⊆ O := by
  have hc : (0 : ℝ) < ((d : ℝ) + 1) ^ 2 := by positivity
  obtain ⟨ε₀, -, r, hr, h1⟩ := exists_isFutureBoundaryChart X hd hS hSm hq (div_pos hδ hc) hO
  obtain ⟨h, ψ, hψ, hψO⟩ := h1 r ⟨hr, le_rfl⟩
  obtain ⟨K, hK⟩ := hψ.lipschitz
  obtain ⟨y₀, hy₀, R, h2, h3⟩ := exists_differentiableAt_rotation hd2 (isOpen_spaceCube d r) ⟨0, fun i ↦ by simpa using hr⟩ hK i
  have ht : (flowPoint (h y₀) y₀ : CoordSpace d) ∈ ψ.target := (hψ.mem_target _).2 ⟨hψ.mem_Ioo y₀ hy₀, by rwa [spacePart_flowPoint]⟩
  obtain ⟨e₀, he₀, r', hr', h4⟩ := hψ.recenter hy₀ R
  refine ⟨ψ.symm (flowPoint (h y₀) y₀), ⟨hψO (ψ.map_target ht), hψ.graph _ ht (by rw [spacePart_flowPoint]; rfl)⟩, _, h2, h3, e₀, he₀, r', hr', fun e₁ he₁ ↦ ?_⟩
  obtain ⟨χ, h5, h6⟩ := h4 e₁ he₁
  rw [mul_div_cancel₀ _ hc.ne'] at h5
  exact ⟨χ, h5, h6.trans hψO⟩

/-- **Proposition 2.5 for the past boundary**, the form used in the proof of Theorem 1.6 (`:1158–1163`). -/
theorem exists_isPastBoundaryChart_differentiableAt (X : τ.IsExtensionOfClass gM l k ι) (hd : finrank ℝ E' = d + 1) (hd2 : 2 ≤ d) (hS : Preperfect S) (hSm : τ.IsMetOnce ∞ S) {q : M}
    (hq : q ∈ τ.pastBoundary gM ι) {δ : ℝ} (hδ : 0 < δ) {O : Set M} (hO : O ∈ 𝓝 q) (i : Fin d) :
    ∃ p ∈ O ∩ τ.pastBoundary gM ι, ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, DifferentiableAt ℝ f 0 ∧ fderiv ℝ f 0 (EuclideanSpace.single i 1) = 0 ∧
      ∃ ε₀ > 0, ∃ r > 0, ∀ ε₁ ∈ Ioc 0 r, ∃ ψ : OpenPartialHomeomorph M (CoordSpace d), IsPastBoundaryChart gM ι τ S δ ε₀ ε₁ f ψ p ∧ ψ.source ⊆ O := by
  obtain ⟨p, hp, f, h1, h2, ε₀, h3, r, h4, h5⟩ := exists_isFutureBoundaryChart_differentiableAt (X.congr τ.reverse) hd hd2 hS hSm.reverse hq hδ hO i
  refine ⟨p, hp, fun x ↦ -f x, h1.neg, by rw [fderiv_fun_neg, _root_.neg_apply, h2, neg_zero], ε₀, h3, r, h4, fun ε₁ hε₁ ↦ ?_⟩
  obtain ⟨ψ, h6, h7⟩ := h5 ε₁ hε₁
  exact ⟨_, h6.flip, h7⟩

end Differentiable

/-! ### An instance -/

namespace WarpedProduct

private theorem fact_dim (d : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) := ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_dim

/-- **An instance of the hypotheses**, for every `d ≥ 2`: the half `{t < 0}` of the static cylinder `ℝ × S^d`, `Σ = {t = -1}`; the future boundary, and the past one for the opposite time orientation. -/
theorem half_instance_differentiableAt {d : ℕ} (hd : 2 ≤ d) (q₀ : unitSph d) (i : Fin d) {δ : ℝ} (hδ : 0 < δ) :
    (∃ p ∈ (halfCylTime d).futureBoundary (wholeMetric d) (halfIncl d), ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, DifferentiableAt ℝ f 0 ∧ fderiv ℝ f 0 (EuclideanSpace.single i 1) = 0 ∧
      ∃ ε₀ > 0, ∃ r > 0, ∀ ε₁ ∈ Ioc 0 r, ∃ ψ, IsFutureBoundaryChart (d := d) (wholeMetric d) (halfIncl d) (halfCylTime d) {x | x.1.1 = -1} δ ε₀ ε₁ f ψ p) ∧
    ∃ p ∈ (halfCylTime d).reverse.pastBoundary (wholeMetric d) (halfIncl d), ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, DifferentiableAt ℝ f 0 ∧ fderiv ℝ f 0 (EuclideanSpace.single i 1) = 0 ∧
      ∃ ε₀ > 0, ∃ r > 0, ∀ ε₁ ∈ Ioc 0 r, ∃ ψ, IsPastBoundaryChart (d := d) (wholeMetric d) (halfIncl d) (halfCylTime d).reverse {x | x.1.1 = -1} δ ε₀ ε₁ f ψ p := by
  have hd1 : 1 ≤ d := by omega
  have X := half_isExtensionOfClass d hd1 q₀
  have hfr : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 := by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm]
  have hS := flrwTime_isCauchyHypersurface (ha := continuousOn_const) (ha0 := fun _ _ ↦ one_pos) (isBoundedEmbedding_sphere (V := EuclideanSpace ℝ (Fin (d + 1))) (n := d)) (J := negLine)
    ordConnected_Iio (a := fun _ ↦ 1) contDiffOn_const (isCkForm_roundMetric 2) (by rwa [finrank_euclideanSpace_fin]) ⟨-1, by change (-1 : ℝ) < 0; norm_num⟩
  have hSe : range (timeSlice (F := unitSph d) (⟨-1, by change (-1 : ℝ) < 0; norm_num⟩ : negLine)) = {x | x.1.1 = -1} := by
    rw [range_timeSlice]; ext x; exact Subtype.ext_iff
  have hpre := hS.isEmbeddedHypersurface.preperfect X.setting_source.two_le_finrank
  have hmet := hS.isMetOnce
  rw [hSe] at hpre hmet
  have h0 := zero_mem_futureBoundary_half d hd1 q₀
  obtain ⟨p, hp, f, h1, h2, ε₀, h3, r, h4, h5⟩ := exists_isFutureBoundaryChart_differentiableAt X hfr hd hpre hmet h0 hδ univ_mem i
  obtain ⟨p', hp', f', h1', h2', ε₀', h3', r', h4', h5'⟩ :=
    exists_isPastBoundaryChart_differentiableAt (X.congr (halfCylTime d).reverse) hfr hd hpre hmet.reverse (by rwa [TimeOrientation.pastBoundary_reverse]) hδ univ_mem i
  exact ⟨⟨p, hp.2, f, h1, h2, ε₀, h3, r, h4, fun ε₁ hε₁ ↦ (h5 ε₁ hε₁).imp fun _ h ↦ h.1⟩, p', hp'.2, f', h1', h2', ε₀', h3', r', h4', fun ε₁ hε₁ ↦ (h5' ε₁ hε₁).imp fun _ h ↦ h.1⟩

end WarpedProduct

end Lorentz
