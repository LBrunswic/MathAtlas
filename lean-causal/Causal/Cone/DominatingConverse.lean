import Causal.Cone.DominatingBridge

/-!
# From order to hypersurfaces: the bridge is an equivalence

Target `T-loc-dominating-converse` (`programme/roadmap.toml`). **No label is marked**: no label of `ETT.tex`. The converse of
`thm:bridge` of the lecture notes, `lectures/ett/16-dominating.tex` (`Causal.UniqueAcross.dominates`).

> *Let C be a closed cone field with no empty fibre, and u a solution on M. The causality of C dominates at u if and only if u is unique
> across the hypersurfaces of C.* (the author's notes on the catalogue of equations, R1)

* `IncAt.exists_nhds_lt`: **`φ` increases along the causal curves near `p`** if `dφ_p > 0` on `C(p)`: there is a neighbourhood `N` of `p`
  such that `x ≤_N y` and `x ≠ y` give `φ x < φ y`.
* **`uniqueAcrossUp_of_determinedByPast`, `uniqueAcrossDown_of_determinedByFuture`, `uniqueAcross_of_dominates`**: the converse, each half alone.
* **`determinedByPast_iff_uniqueAcrossUp`, `determinedByFuture_iff_uniqueAcrossDown`, `dominates_iff_uniqueAcross`**: the equivalence.
* `not_determinedByPast_of_eq_of_lt`, `not_determinedByFuture_of_eq_of_gt`, `not_dominates_of_eq_of_lt`, `not_dominates_of_eq_of_gt`: **the
  negative criterion**, one function `φ` and one solution `v` near one point.
* `UniqueAcrossUp.eventuallyEq_of_contMDiffAt`, `UniqueAcrossDown.eventuallyEq_of_contMDiffAt`: uniqueness across the functions of class
  `C^∞` gives it across the functions which are continuous, and of class `C¹` at `p`.

## The proof

No integral along a curve. In the chart at `p`, let `l` be the derivative of `φ`. It is positive on the cone at `p`, so
`δ ‖w‖ ≤ l w` on the cones at the near points (`ClosedConeField.exists_norm_le_form`), and `δ ‖Δ‖ ≤ l Δ` for the increment `Δ` of a causal curve near `p`
(`IsLipCurve.norm_sub_le_form`). As `φ` is strictly differentiable at `p`, its increment is `l Δ` up to `(δ/2) ‖Δ‖`. So it is at least
`(δ/2) ‖Δ‖`.

## Hypothesis checklist

| R1 | the converse | the equivalence |
|---|---|---|
| `M` of class `C^∞`, Hausdorff, with a countable basis | ⚠ weakened: class `C¹`, finite dimension; neither Hausdorff nor σ-compact | ✓ as in `thm:bridge` |
| no empty fibre | ⚠ weakened: not used | ⚠ weakened: not used |
| each fibre in an open half space | ⚠ weakened: not used (`IncAt C φ p` gives it at `p`) | ✓ carried, `hreg`; it cannot be omitted, see SCOPE |
| `u` a solution on `M` | ⚠ weakened: any map | ⚠ weakened: any map |
| `φ` of class `C^∞` | ⚠ weakened: continuous on `V`, of class `C¹` at `p` | ✓ |

## SCOPE (disclosed)

* The equivalence is false with a full fibre: there « `dφ_p > 0` on `C(p)` » never holds, so `UniqueAcross` says nothing. See
  `fullCone_uniqueAcross_not_dominates` in the Model file.
* An empty fibre at `p` is allowed: then nothing is before `p` near `p`, and both sides say that all the solutions near `p` are `u` near `p`.
* The reformulation of R1 with the set of the covectors across which uniqueness holds is not stated.
* The instances are in `Causal.Model.DominatingConverse`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {B : Type w}

/-! ### A function which increases along the causal curves near a point -/

/-- **If `dφ_p > 0` on `C(p)`, then `φ` increases strictly along the causal curves near `p`**: `p` has a neighbourhood `N` such that
`x ≤_N y` and `x ≠ y` give `φ x < φ y`. The fibre at `p` may be empty.

If `φ` is of class `C¹` on the whole of `M`, and `M` is Hausdorff, this follows from `isOpen_setOf_incAt` and `lt_of_coneLe_of_incAt`: `N` is the open set
of the points where `φ` increases along the cones. Here `φ` is of class `C¹` at `p` only, and `M` need not be Hausdorff. -/
theorem IncAt.exists_nhds_lt {C : ClosedConeField E M} {φ : M → ℝ} {p : M} (hinc : IncAt C φ p)
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) : ∃ N ∈ 𝓝 p, ∀ x y, ConeLe C.withZero N x y → x ≠ y → φ x < φ y := by
  set e := chartAt E p with he
  have hps : p ∈ e.source := mem_chart_source E p
  have hq : e p ∈ e.target := e.map_source hps
  have hpp : e.symm (e p) = p := e.left_inv hps
  have hφ' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ (e.symm (e p)) := by rwa [hpp]
  have hc : ContDiffAt ℝ 1 (φ ∘ e.symm) (e p) :=
    contMDiffAt_iff_contDiffAt.1 (hφ'.comp (e p) (contMDiffAt_chart_symm hq))
  set l := fderiv ℝ (φ ∘ e.symm) (e p) with hl
  obtain ⟨δ, hδ, hev⟩ := C.exists_norm_le_form (y := p) (p := l) hq fun w hw ↦ by
    rw [hl, ← dAt_chartVec hq (hφ'.mdifferentiableAt one_ne_zero)]
    have h1 : IncAt C φ (e.symm (e p)) := by rwa [hpp]
    exact h1 _ hw
  obtain ⟨c, hcδ⟩ : ∃ c : NNReal, (c : ℝ) = δ / 2 := ⟨⟨δ / 2, (half_pos hδ).le⟩, rfl⟩
  obtain ⟨s, hs, happ⟩ := (hc.hasStrictFDerivAt one_ne_zero).approximates_deriv_on_nhds
    (c := c) (Or.inr (NNReal.coe_pos.1 (hcδ ▸ half_pos hδ)))
  refine ⟨e.source ∩ e ⁻¹' (s ∩ {q | ∀ w, chartVec p (q, w) ∈ C.withZero → δ * ‖w‖ ≤ l w}),
    inter_mem (e.open_source.mem_nhds hps) (e.continuousAt hps (inter_mem hs hev)), ?_⟩
  rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩ hne
  have ha : a ∈ Icc a b := ⟨le_rfl, hγ.le⟩
  have hb : b ∈ Icc a b := ⟨hγ.le, le_rfl⟩
  have h1 := hγ.norm_sub_le_form hδ.le (y := p) (p := l) (fun t ht ↦ (hγ.mem t ht).1)
    (fun t ht ↦ (hγ.mem t ht).2.2) ha hb hγ.le
  have h2 := happ _ (hγ.mem b hb).2.1 _ (hγ.mem a ha).2.1
  simp only [Function.comp_apply] at h2
  rw [e.left_inv (hγ.mem a ha).1, e.left_inv (hγ.mem b hb).1, Real.norm_eq_abs] at h2
  have h3 : 0 < ‖e (γ b) - e (γ a)‖ := norm_pos_iff.2 fun h ↦
    hne (e.injOn (hγ.mem a ha).1 (hγ.mem b hb).1 (sub_eq_zero.1 h).symm)
  have h4 := (abs_le.1 h2).1
  rw [hcδ] at h4
  have h6 := mul_pos hδ h3
  linarith

/-! ### The converse of the bridge -/

variable {𝓔 : Equation M B} {u : M → B} {P : ConePair E M} {V : Opens M} {p : M} {v : V → B} {φ : M → ℝ}

/-- **Determined by the past, so unique across, upwards**, at one point `p`, and for `φ` continuous, of class `C¹` at `p`. -/
theorem eventuallyEq_of_determinedByPast (h : P.causality.DeterminedByPast 𝓔 u) (hp : p ∈ V) (hv : v ∈ 𝓔.Sol V)
    (hφ : ContinuousOn φ V) (hφp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) (hinc : IncAt P.causal φ p)
    (hvu : ∀ z : V, φ z < φ p → v z = u z) : ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z := by
  obtain ⟨N, hN, hlt⟩ := hinc.exists_nhds_lt hφp
  obtain ⟨U, hpU, hUN, hU⟩ := h p (N ∩ V) (inter_mem hN (V.isOpen.mem_nhds hp))
  have hUV : U ≤ V := fun z hz ↦ (hUN hz).2
  have h1 := hU _ (𝓔.restrict hUV hv) fun y hy hne ↦ by
    have h2 : φ y < φ p := hlt y p (ConeLe.mono hy Subset.rfl fun z hz ↦ (hUN hz).1) hne
    have hyV : y ∈ V := hUV (P.causality.le_mem_left hy)
    filter_upwards [(hφ.continuousAt (V.isOpen.mem_nhds hyV)).eventually_lt continuousAt_const h2] with z hz hzU
    exact hvu ⟨z, hUV hzU⟩ hz
  filter_upwards [h1, U.isOpen.mem_nhds hpU] with z hz hzU hzV using hz hzU

/-- **Determined by the future, so unique across, downwards**, at one point `p`. -/
theorem eventuallyEq_of_determinedByFuture (h : P.causality.DeterminedByFuture 𝓔 u) (hp : p ∈ V) (hv : v ∈ 𝓔.Sol V)
    (hφ : ContinuousOn φ V) (hφp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) (hinc : IncAt P.causal φ p)
    (hvu : ∀ z : V, φ p < φ z → v z = u z) : ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z := by
  obtain ⟨N, hN, hlt⟩ := hinc.exists_nhds_lt hφp
  obtain ⟨U, hpU, hUN, hU⟩ := h p (N ∩ V) (inter_mem hN (V.isOpen.mem_nhds hp))
  have hUV : U ≤ V := fun z hz ↦ (hUN hz).2
  have h1 := hU _ (𝓔.restrict hUV hv) fun y hy hne ↦ by
    have hy' : P.causality.le U p y := hy
    have h2 : φ p < φ y := hlt p y (ConeLe.mono hy' Subset.rfl fun z hz ↦ (hUN hz).1) hne.symm
    have hyV : y ∈ V := hUV (P.causality.le_mem_right hy')
    filter_upwards [continuousAt_const.eventually_lt (hφ.continuousAt (V.isOpen.mem_nhds hyV)) h2] with z hz hzU
    exact hvu ⟨z, hUV hzU⟩ hz
  filter_upwards [h1, U.isOpen.mem_nhds hpU] with z hz hzU hzV using hz hzU

/-- **The converse of `thm:bridge`, the past half**: if `u` is determined by the past for the causality of `P`, it is unique across the
hypersurfaces of the closed cone field, upwards. Nothing is asked of the fibres. -/
theorem uniqueAcrossUp_of_determinedByPast (h : P.causality.DeterminedByPast 𝓔 u) : UniqueAcrossUp P.causal 𝓔 u :=
  fun V _ hp _ hv _ hφ hinc hvu ↦ eventuallyEq_of_determinedByPast h hp hv hφ.continuousOn
    ((hφ.contMDiffAt (V.isOpen.mem_nhds hp)).of_le (by simp)) hinc hvu

/-- **The converse of `thm:bridge`, the future half.** -/
theorem uniqueAcrossDown_of_determinedByFuture (h : P.causality.DeterminedByFuture 𝓔 u) : UniqueAcrossDown P.causal 𝓔 u :=
  fun V _ hp _ hv _ hφ hinc hvu ↦ eventuallyEq_of_determinedByFuture h hp hv hφ.continuousOn
    ((hφ.contMDiffAt (V.isOpen.mem_nhds hp)).of_le (by simp)) hinc hvu

/-- **The converse of `thm:bridge`**: if the causality of `P` dominates the equation at `u`, then `u` is unique across the hypersurfaces
of its closed cone field. Nothing is asked of the fibres. -/
theorem uniqueAcross_of_dominates (h : P.causality.Dominates 𝓔 u) : UniqueAcross P.causal 𝓔 u :=
  ⟨uniqueAcrossUp_of_determinedByPast h.1, uniqueAcrossDown_of_determinedByFuture h.2⟩

/-! ### The negative criterion -/

/-- **A criterion for « not determined by the past »**: near `p`, a solution `v` equal to `u` where `φ < φ p`, with `dφ_p > 0` on `C(p)`,
which is not `u` near `p`. -/
theorem not_determinedByPast_of_eq_of_lt (hp : p ∈ V) (hv : v ∈ 𝓔.Sol V) (hφ : ContinuousOn φ V)
    (hφp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) (hinc : IncAt P.causal φ p) (hvu : ∀ z : V, φ z < φ p → v z = u z)
    (hne : ¬ ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z) : ¬ P.causality.DeterminedByPast 𝓔 u :=
  fun h ↦ hne (eventuallyEq_of_determinedByPast h hp hv hφ hφp hinc hvu)

/-- **A criterion for « not determined by the future »**: the same with `φ > φ p`. -/
theorem not_determinedByFuture_of_eq_of_gt (hp : p ∈ V) (hv : v ∈ 𝓔.Sol V) (hφ : ContinuousOn φ V)
    (hφp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) (hinc : IncAt P.causal φ p) (hvu : ∀ z : V, φ p < φ z → v z = u z)
    (hne : ¬ ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z) : ¬ P.causality.DeterminedByFuture 𝓔 u :=
  fun h ↦ hne (eventuallyEq_of_determinedByFuture h hp hv hφ hφp hinc hvu)

/-- **The negative criterion**: one hypersurface which a solution crosses, upwards, and the causality does not dominate at `u`. -/
theorem not_dominates_of_eq_of_lt (hp : p ∈ V) (hv : v ∈ 𝓔.Sol V) (hφ : ContinuousOn φ V)
    (hφp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) (hinc : IncAt P.causal φ p) (hvu : ∀ z : V, φ z < φ p → v z = u z)
    (hne : ¬ ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z) : ¬ P.causality.Dominates 𝓔 u :=
  fun h ↦ not_determinedByPast_of_eq_of_lt hp hv hφ hφp hinc hvu hne h.1

/-- **The negative criterion**, downwards. -/
theorem not_dominates_of_eq_of_gt (hp : p ∈ V) (hv : v ∈ 𝓔.Sol V) (hφ : ContinuousOn φ V)
    (hφp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) (hinc : IncAt P.causal φ p) (hvu : ∀ z : V, φ p < φ z → v z = u z)
    (hne : ¬ ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z) : ¬ P.causality.Dominates 𝓔 u :=
  fun h ↦ not_determinedByFuture_of_eq_of_gt hp hv hφ hφp hinc hvu hne h.2

/-! ### The equivalence -/

section Iff

variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Determined by the past iff unique across, upwards**, if no fibre is full. -/
theorem determinedByPast_iff_uniqueAcrossUp (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) :
    P.causality.DeterminedByPast 𝓔 u ↔ UniqueAcrossUp P.causal 𝓔 u :=
  ⟨uniqueAcrossUp_of_determinedByPast, fun h ↦ h.determinedByPast hreg⟩

/-- **Determined by the future iff unique across, downwards**, if no fibre is full. -/
theorem determinedByFuture_iff_uniqueAcrossDown (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) :
    P.causality.DeterminedByFuture 𝓔 u ↔ UniqueAcrossDown P.causal 𝓔 u :=
  ⟨uniqueAcrossDown_of_determinedByFuture, fun h ↦ h.determinedByFuture hreg⟩

/-- **The bridge is an equivalence** (R1): the causality of a cone pair without full fibre dominates the equation at `u` if and only if `u` is
unique across the hypersurfaces of the closed cone field. -/
theorem dominates_iff_uniqueAcross (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) :
    P.causality.Dominates 𝓔 u ↔ UniqueAcross P.causal 𝓔 u := ⟨uniqueAcross_of_dominates, fun h ↦ h.dominates hreg⟩

/-- **From the class `C^∞` to the class `C¹`, upwards**: uniqueness across the functions of class `C^∞` gives it across a function which is
continuous, and of class `C¹` at `p` only. -/
theorem UniqueAcrossUp.eventuallyEq_of_contMDiffAt (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (h : UniqueAcrossUp P.causal 𝓔 u) (hp : p ∈ V) (hv : v ∈ 𝓔.Sol V) (hφ : ContinuousOn φ V)
    (hφp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) (hinc : IncAt P.causal φ p) (hvu : ∀ z : V, φ z < φ p → v z = u z) :
    ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z :=
  eventuallyEq_of_determinedByPast (h.determinedByPast hreg) hp hv hφ hφp hinc hvu

/-- **From the class `C^∞` to the class `C¹`, downwards.** -/
theorem UniqueAcrossDown.eventuallyEq_of_contMDiffAt (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (h : UniqueAcrossDown P.causal 𝓔 u) (hp : p ∈ V) (hv : v ∈ 𝓔.Sol V) (hφ : ContinuousOn φ V)
    (hφp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p) (hinc : IncAt P.causal φ p) (hvu : ∀ z : V, φ p < φ z → v z = u z) :
    ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z :=
  eventuallyEq_of_determinedByFuture (h.determinedByFuture hreg) hp hv hφ hφp hinc hvu

end Iff

end Causal
