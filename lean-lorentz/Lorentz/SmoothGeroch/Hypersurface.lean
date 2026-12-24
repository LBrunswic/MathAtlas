import Lorentz.SmoothGeroch.Flow
import Lorentz.SpacelikeDiameter.Hypersurface
import Lorentz.GloballyHyperbolic
import Lorentz.NoUGHDFlat.Product
import Causal.CauchySeparation

/-!
# Cauchy surfaces of a causal Lorentzian manifold: the splitting, and why they are hypersurfaces

Programme target T-loc-smooth-geroch-splitting (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/labeled/ETT.tex`, `theo:geroch_mr`, `:1002–1008`, the last
sentence. **No label is marked.**

> Moreover, if these properties hold, then $M$ is homeomorphic to $\Sigma\times \RR$. (`:1007`)

> Two elements are missing: on the one hand the fact that the topology of a globally hyperbolic spacetime $M$ splits, $M\simeq \Sigma\times \RR$; on the other hand that every Cauchy surface is a $\CC^0$-surface.
> (`:1310–1312`, on what `theo:geroch` does not give for Lorentzian manifolds)

Both are proved here.

`S` is any subset met exactly once by every inextensible causal curve (ETT's Cauchy surface, `def:cauchy_surface`, `:999–1001`, as ruled in DEC-14). For a causal spacetime with a **continuous** metric:

* **`TimeOrientation.exists_isCauchySplitting`**: `M` is homeomorphic to `S × ℝ`, by `(x, t) ↦ φ t x` for the flow `φ` of a smooth complete timelike field; so `(x, 0) ↦ x` and the lines `{x} × ℝ` are causal curves.
* **`TimeOrientation.exists_chart_isCauchySurface`**: `S` is a **topological hypersurface**, locally flat: near each of its points there is a homeomorphism from an open set of `M` to one of `ℝ × ℝ^d` which
  sends `S` to `{0} × ℝ^d`. ETT's definition asks a subset only; that a Cauchy surface is a $\CC^0$-surface is said at `:1311–1312`.
* `TimeOrientation.isClosed_of_isCauchySurface`: `S` is closed, by lean-causal's `IsCauchySurface.sigma_separe_of_nonemptyChronalCones`; `TimeOrientation.nonempty_homeomorph_isCauchySurface`: any two Cauchy surfaces are
  homeomorphic.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `M` a Lorentzian manifold | ✓ smooth, of finite dimension, Hausdorff, second countable; ⚠ weakened: `g` continuous |
| a time orientation (implicit in the paper) | ✓ carried |
| (i) globally hyperbolic | ⚠ weakened: causal |
| `Σ` a Cauchy hypersurface | ⚠ weakened: a subset, ETT's Cauchy surface; that it is a hypersurface is proved |

## SCOPE (disclosed)

* `S` need not be a smooth hypersurface, and the homeomorphism is not smooth in general.
* The slices `φ_t(S)` of the splitting are not said to be Cauchy surfaces.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-- The shear `(s, y) ↦ (s - h y, y)` of `ℝ × F` over an open set `B` on which `h` is continuous. -/
def graphShear {F : Type*} [TopologicalSpace F] (h : F → ℝ) {B : Set F} (hB : IsOpen B) (hh : ContinuousOn h B) : OpenPartialHomeomorph (ℝ × F) (ℝ × F) where
  toFun z := (z.1 - h z.2, z.2)
  invFun z := (z.1 + h z.2, z.2)
  source := univ ×ˢ B
  target := univ ×ˢ B
  map_source' _ hz := ⟨trivial, hz.2⟩
  map_target' _ hz := ⟨trivial, hz.2⟩
  left_inv' z _ := by simp
  right_inv' z _ := by simp
  open_source := isOpen_univ.prod hB
  open_target := isOpen_univ.prod hB
  continuousOn_toFun := (continuousOn_fst.sub (hh.comp continuousOn_snd fun _ hz ↦ hz.2)).prodMk continuousOn_snd
  continuousOn_invFun := (continuousOn_fst.add (hh.comp continuousOn_snd fun _ hz ↦ hz.2)).prodMk continuousOn_snd

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M]

namespace TimeOrientation

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
include E in
/-- A second countable manifold is σ-compact. -/
theorem _root_.Lorentz.sigmaCompactSpace_of_secondCountable : SigmaCompactSpace M :=
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  inferInstance

/-- **The splitting along any Cauchy surface** `S` (ETT's, a subset), for a causal spacetime with a continuous metric: a homeomorphism `ψ : S × ℝ → M` with `ψ(x, 0) = x`, whose lines `t ↦ ψ(x, t)` are causal. -/
theorem exists_isCauchySplitting (τ : TimeOrientation g) (hc : τ.causality.IsCausal) {S : Set M} (hS : τ.causality.IsCauchySurface S) :
    ∃ ψ : S × ℝ ≃ₜ M, τ.causality.IsCauchySplitting S ψ :=
  haveI := sigmaCompactSpace_of_secondCountable (E := E) (M := M)
  τ.causality_hasChronalCausalFlow.nonempty_isCauchySplitting hc hS (isAcausal_of_isCauchySurface hS)

omit [FiniteDimensional ℝ E] in
/-- **A Cauchy surface is closed**, for a causal spacetime with a continuous metric: lean-causal's `IsCauchySurface.sigma_separe_of_nonemptyChronalCones`, its hypotheses discharged. It also gives `J^±(S)` closed. -/
theorem isClosed_of_isCauchySurface (τ : TimeOrientation g) (hc : τ.causality.IsCausal) {S : Set M} (hS : τ.causality.IsCauchySurface S) : IsClosed S := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := hS.sigma_separe_of_nonemptyChronalCones hc τ.causality_causallyArcConnected (fun x ↦ (Jplus_Jminus_ne_singleton hc x).2) τ.causality_nonemptyChronalCones
  exact h

/-- **Any two Cauchy surfaces of a causal spacetime are homeomorphic**, for a continuous metric: follow the orbits of a complete timelike field from one to the other. -/
theorem nonempty_homeomorph_isCauchySurface (τ : TimeOrientation g) (hc : τ.causality.IsCausal) {S S' : Set M} (hS : τ.causality.IsCauchySurface S)
    (hS' : τ.causality.IsCauchySurface S') : Nonempty (S ≃ₜ S') := by
  haveI := sigmaCompactSpace_of_secondCountable (E := E) (M := M)
  obtain ⟨φ, hφ, hch⟩ := τ.causality_hasChronalCausalFlow
  have hcont : ∀ {R : Set M} (hR : τ.causality.IsCauchySurface R), Continuous (hφ.hitTime hR) := fun hR ↦
    hφ.continuous_hitTime hc hR (isAcausal_of_isCauchySurface hR) (hφ.isClosed_Jplus hc hch hR (isAcausal_of_isCauchySurface hR)) (hφ.isClosed_Jminus hc hch hR (isAcausal_of_isCauchySurface hR))
  have key : ∀ {R R' : Set M} (hR : τ.causality.IsCauchySurface R) (hR' : τ.causality.IsCauchySurface R') (x : M), x ∈ R →
      φ (hφ.hitTime hR (φ (hφ.hitTime hR' x) x)) (φ (hφ.hitTime hR' x) x) = x := fun hR hR' x hx ↦ by
    have h1 : φ (-hφ.hitTime hR' x) (φ (hφ.hitTime hR' x) x) = x := by rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
    rw [hφ.hitTime_eq hc hR (t := -hφ.hitTime hR' x) (by rw [h1]; exact hx), h1]
  exact ⟨{ toFun := fun x ↦ ⟨φ (hφ.hitTime hS' x) x, hφ.apply_hitTime_mem hS' x⟩
           invFun := fun x ↦ ⟨φ (hφ.hitTime hS x) x, hφ.apply_hitTime_mem hS x⟩
           left_inv := fun x ↦ Subtype.ext (key hS hS' x x.2)
           right_inv := fun x ↦ Subtype.ext (key hS' hS x x.2)
           continuous_toFun := (φ.continuous ((hcont hS').comp continuous_subtype_val) continuous_subtype_val).subtype_mk _
           continuous_invFun := (φ.continuous ((hcont hS).comp continuous_subtype_val) continuous_subtype_val).subtype_mk _ }⟩

/-- **A Cauchy surface is a topological hypersurface**, locally flat, for a causal spacetime of dimension `d + 1` with a continuous metric: near `p ∈ S` there is a homeomorphism `e` from an open set of `M` to an
open set of `ℝ × ℝ^d` with `S = {e₀ = 0}` in its domain. In a chart with a timelike `∂/∂x₀`, `S` is the graph of a continuous function `h`, and `e = (x₀ - h(x₁, …, x_d), x₁, …, x_d)`. -/
theorem exists_chart_isCauchySurface (τ : TimeOrientation g) (hc : τ.causality.IsCausal) {S : Set M} (hS : τ.causality.IsCauchySurface S) {d : ℕ} (hd : finrank ℝ E = d + 1) (p : M) :
    ∃ e : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin d)), p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ (e x).1 = 0 := by
  haveI := sigmaCompactSpace_of_secondCountable (E := E) (M := M)
  obtain ⟨T, φ, hT, hF, hint, hφ, hch⟩ := τ.exists_complete_flow
  have hac := isAcausal_of_isCauchySurface hS
  have hcont : Continuous (hφ.hitTime hS) := hφ.continuous_hitTime hc hS hac (hφ.isClosed_Jplus hc hch hS hac) (hφ.isClosed_Jminus hc hch hS hac)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨Δ, ε, χ, hχ, -⟩ := exists_isFlowChart_of_smooth hd hT (fun x ↦ (hF x).1.isCausalVector.1) p Filter.univ_mem
  have h0 : (0 : ℝ) ∈ Ioo (-Δ) Δ := ⟨by linarith [hχ.pos_time], hχ.pos_time⟩
  let B : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, y i ∈ Ioo (-ε) ε}
  have hB : IsOpen B := by
    simp only [B, setOf_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (by fun_prop)
  -- the point of the slice `x₀ = 0` below `y`, and the time from it to `S`
  let σ : EuclideanSpace ℝ (Fin d) → M := fun y ↦ χ.symm (flowPoint 0 y)
  have hσ : ContinuousOn σ B := χ.continuousOn_symm.comp (((timeSpaceEquiv d).continuous.comp (Continuous.prodMk_right (0 : ℝ))).continuousOn) fun y hy ↦ hχ.mem_target.2 (flowPoint_mem h0 hy)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ hφ.hitTime hS (σ y)
  have hh : ContinuousOn h B := hcont.comp_continuousOn hσ
  -- the lines of the chart are orbits
  have hline : ∀ y ∈ B, ∀ s ∈ Ioo (-Δ) Δ, χ.symm (flowPoint s y) = φ s (σ y) := fun y hy s hs ↦
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) h0 (hT.of_le (by simp)) (hχ.isMIntegralCurveOn hn hy) ((hint (σ y)).isMIntegralCurveOn _)
      (by rw [Flow.map_zero_apply]) hs
  refine ⟨(χ.trans (timeSpaceEquiv d).symm.toHomeomorph.toOpenPartialHomeomorph).trans (graphShear h hB hh), ?_, fun x hx ↦ ?_⟩
  · have h1 := (hχ.mem_target.1 (χ.map_source hχ.mem_source)).2
    simpa [graphShear, B, hχ.mem_source] using h1
  · have hxs : x ∈ χ.source := by simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff] at hx; exact hx.1.1
    have h1 := hχ.mem_target.1 (χ.map_source hxs)
    set s := χ x 0
    set y := spacePart d (χ x)
    have hy : y ∈ B := h1.2
    have h2 : x = φ s (σ y) := by rw [← hline y hy s h1.1, flowPoint_spacePart, χ.left_inv hxs]
    change x ∈ S ↔ s - h y = 0
    constructor
    · intro hxS
      rw [h2] at hxS
      rw [show h y = s from hφ.hitTime_eq hc hS hxS, sub_self]
    · intro h3
      rw [h2, sub_eq_zero.1 h3]
      exact hφ.apply_hitTime_mem hS (σ y)

end TimeOrientation

end Lorentz
