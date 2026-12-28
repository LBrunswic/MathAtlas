import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Charts whose first coordinate is a given function

Target `T-loc-singular-smooth-cauchy-time`. No label of ETT is certified. A step of differential topology, by the inverse function theorem; mathlib has smooth embeddings at the pin, and no embedded submanifold.

* **`exists_chart_fst_eq`**: `a` a chart into `ℝ × F` of the maximal atlas of class `C^n`, `f` a function of class `C^n` whose derivative along the first axis is not zero at `x`, read in `a`. Near `x` the pair `(f, a₂)` is a chart
  of the maximal atlas. So the levels of `f` are slices `{first coordinate = s}`, and what `a` reads as `{a₂ = 0}` is still read so.

## SCOPE (disclosed)

* The levels are not made into manifolds here. In lean-gx, `GX.SplittingSmooth` does it for `F = ℂ` from charts `(T - c, ζ)` whose second coordinate is free; keeping `a₂` is what is new here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Causal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `(t, w) ↦ (L (t, w), w)`, invertible when `L (1, 0) ≠ 0`. -/
def shearEquiv (L : ℝ × F →L[ℝ] ℝ) (hL : L (1, 0) ≠ 0) : (ℝ × F) ≃L[ℝ] (ℝ × F) :=
  .equivOfInverse (L.prod (.snd ℝ ℝ F))
    (((L (1, 0))⁻¹ • (ContinuousLinearMap.fst ℝ ℝ F - L.comp ((0 : ℝ × F →L[ℝ] ℝ).prod (.snd ℝ ℝ F)))).prod (.snd ℝ ℝ F))
    (fun v ↦ by
      have h1 : L v = v.1 * L (1, 0) + L (0, v.2) := by
        rw [← smul_eq_mul, ← map_smul, ← map_add]; simp
      refine Prod.ext ?_ rfl
      change (L (1, 0))⁻¹ * (L v - L (0, v.2)) = v.1
      rw [h1]; field_simp; ring)
    (fun v ↦ by
      refine Prod.ext ?_ rfl
      set c := (L (1, 0))⁻¹ * (v.1 - L (0, v.2)) with hc
      change L (c, v.2) = v.1
      have h1 : L (c, v.2) = c * L (1, 0) + L (0, v.2) := by
        rw [← smul_eq_mul, ← map_smul, ← map_add]; simp
      rw [h1, hc]; field_simp; ring)

theorem coe_shearEquiv (L : ℝ × F →L[ℝ] ℝ) (hL : L (1, 0) ≠ 0) : (shearEquiv L hL : ℝ × F →L[ℝ] ℝ × F) = L.prod (.snd ℝ ℝ F) := rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × F) M] {n : ℕ∞ω}

/-- A chart of the maximal atlas followed by a change of coordinates of the groupoid. -/
theorem trans_mem_maximalAtlas {H : Type*} [TopologicalSpace H] [ChartedSpace H M] {G : StructureGroupoid H} {a : OpenPartialHomeomorph M H}
    (ha : a ∈ G.maximalAtlas M) {ψ : OpenPartialHomeomorph H H} (hψ : ψ ∈ G) : a.trans ψ ∈ G.maximalAtlas M := by
  refine mem_maximalAtlas_iff.2 fun b hb ↦ ?_
  obtain ⟨h1, h2⟩ := mem_maximalAtlas_iff.1 ha b hb
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact G.trans (G.symm hψ) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact G.trans h2 hψ

/-- **A chart whose first coordinate is `f`.** -/
theorem exists_chart_fst_eq [CompleteSpace F] (hn1 : 1 ≤ n) {a : OpenPartialHomeomorph M (ℝ × F)}
    (ha : a ∈ (contDiffGroupoid n 𝓘(ℝ, ℝ × F)).maximalAtlas M) {f : M → ℝ} (hf : ContDiffOn ℝ n (f ∘ a.symm) a.target) {x : M} (hx : x ∈ a.source)
    (h0 : fderiv ℝ (f ∘ a.symm) (a x) (1, 0) ≠ 0) :
    ∃ b ∈ (contDiffGroupoid n 𝓘(ℝ, ℝ × F)).maximalAtlas M, x ∈ b.source ∧ b.source ⊆ a.source ∧ ∀ y ∈ b.source, b y = (f y, (a y).2) := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn1).ne'
  set g := f ∘ a.symm with hg
  have hgA : ∀ v ∈ a.target, ContDiffAt ℝ n g v := fun v hv ↦ hf.contDiffAt (a.open_target.mem_nhds hv)
  -- the change of coordinates `v ↦ (g v, v₂)`
  let Φ : ℝ × F → ℝ × F := fun v ↦ (g v, v.2)
  have hΦ : ∀ v ∈ a.target, ContDiffAt ℝ n Φ v := fun v hv ↦ (hgA v hv).prodMk contDiffAt_snd
  have hΦ' : ∀ v ∈ a.target, ∀ h : fderiv ℝ g v (1, 0) ≠ 0, HasFDerivAt Φ (shearEquiv _ h : ℝ × F →L[ℝ] ℝ × F) v := fun v hv h ↦
    ((hgA v hv).differentiableAt hn0).hasFDerivAt.prodMk hasFDerivAt_snd
  -- where it is a local diffeomorphism
  have hAo : IsOpen (a.target ∩ (fun v ↦ fderiv ℝ g v (1, 0)) ⁻¹' {0}ᶜ) := by
    refine ContinuousOn.isOpen_inter_preimage ?_ a.open_target isOpen_compl_singleton
    exact (hf.continuousOn_fderiv_of_isOpen a.open_target hn1).clm_apply continuousOn_const
  have hx' : a x ∈ a.target := a.map_source hx
  let φ₀ := (hΦ _ hx').toOpenPartialHomeomorph Φ (hΦ' _ hx' h0) hn0
  let φ := φ₀.restrOpen _ hAo
  have hφ : ⇑φ = Φ := rfl
  have hφs : φ.source = φ₀.source ∩ (a.target ∩ (fun v ↦ fderiv ℝ g v (1, 0)) ⁻¹' {0}ᶜ) := φ₀.restrOpen_source _ hAo
  have hφG : φ ∈ contDiffGroupoid n 𝓘(ℝ, ℝ × F) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · have h1 : ContDiffOn ℝ n φ φ.source := fun v hv ↦ (hΦ v (hφs ▸ hv).2.1).contDiffWithinAt
      simpa [contDiffPregroupoid] using h1
    · have h1 : ContDiffOn ℝ n φ.symm φ.target := fun w hw ↦ by
        have h2 := φ.map_target hw
        rw [hφs] at h2
        exact (φ.contDiffAt_symm hw (hΦ' _ h2.2.1 h2.2.2) (hΦ _ h2.2.1)).contDiffWithinAt
      simpa [contDiffPregroupoid] using h1
  refine ⟨a.trans φ, trans_mem_maximalAtlas ha hφG, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hφs]
    exact ⟨hx, (hΦ _ hx').mem_toOpenPartialHomeomorph_source (hΦ' _ hx' h0) hn0, hx', h0⟩
  · rw [OpenPartialHomeomorph.trans_source] at hy
    exact hy.1
  · rw [OpenPartialHomeomorph.trans_source] at hy
    have hya : y ∈ a.source := hy.1
    change (f (a.symm (a y)), (a y).2) = _
    rw [a.left_inv hya]

end Causal
