import Causal.Model.Determination
import Causal.Cone.DominatingBridge
import Causal.Model.Ray

/-!
# From hypersurfaces to order: an instance, the functions which do not depend on the time

Target `T-loc-dominating-bridge` (`programme/roadmap.toml`, DEC-386); layer 3: models are imported. **No label is marked**: no label
of `ETT.tex`. The theorem is `thm:bridge` of the lecture notes, `lectures/ett/16-dominating.tex`.

> Let $C$ be a closed cone field on $M$ with no empty fibre, and $\Omega\subset C$ an open cone field, which may be empty. If
> $u\in\mathrm{Sol}(M)$ is unique across the hypersurfaces of $C$, the causality of $\Omega\subset C$ dominates the equation at $u$.
> (`thm:bridge`)

On `ℝ × F`, `F` a normed space of finite dimension, the equation is « `u` does not depend on `t` » (`verticalEquation`), and the closed
cone field is the constant half-line of `(1, 0)` (`rayPair (1, 0)`, in `Causal.Model.Ray`), with the empty open cone field: `≪` is
empty. On a convex open `U`, `x ≤_U y` iff `y` is `x` or is above `x` on the same vertical line (`rayCausality_one_zero_le_iff`).

* `verticalEquation_uniqueAcross`: **every solution is unique across the hypersurfaces of the half-line**: a function `φ` with
  `∂_t φ(p) > 0` has points with `φ < φ(p)` just below `p`, and a solution is constant along the vertical lines.
* `verticalEquation_dominates`: so, by `UniqueAcross.dominates`, the causality of the half-line dominates the equation, at every solution.
* **`bridge_example`**: on `ℝ × ℝ`, all the hypotheses of the theorem hold together, for a solution which is not constant, and an equation
  whose solutions near a point are not all equal.

## Hypothesis checklist

| `thm:bridge` | here |
|---|---|
| `M` a manifold of class `C^∞`, Hausdorff, with a countable basis | ✓ `ℝ × F`, `F` of finite dimension; `ℝ × ℝ` in `bridge_example` |
| `C` a closed cone field, each fibre in an open half space | ✓ `rayPair (1, 0)`, `rayPair_regular` |
| no empty fibre | ✓ `rayPair_nonempty`, stated in `bridge_example`; the theorem does not use it |
| `Ω ⊆ C` open, perhaps empty | ✓ the empty one |
| `u ∈ Sol(M)` | ✓ any solution; `u(t, x) = x` in `bridge_example` |
| `u` unique across the hypersurfaces of `C` | ✓ `verticalEquation_uniqueAcross` |

## SCOPE (disclosed)

* The solutions are maps without regularity in the space variable, with values in any type.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Metric
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {B : Type v} {u : ℝ × F → B}

omit [NormedSpace ℝ F] in
/-- Two solutions equal on an open set are equal along the vertical lines which meet it, near `p`. -/
theorem verticalEquation_eventuallyEq (hu : (verticalEquation F B).IsSolution u) {V : Opens (ℝ × F)} {v : V → B}
    (hv : v ∈ (verticalEquation F B).Sol V) {p : ℝ × F} {r a : ℝ} (hr : 0 < r) (hV : ball p r ⊆ V) (ha : |a - p.1| < r)
    {O : Set (ℝ × F)} (hO : IsOpen O) (hpO : (a, p.2) ∈ O) (h : ∀ z : V, (z : ℝ × F) ∈ O → v z = u z) :
    ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z := by
  have hc : Continuous fun z : ℝ × F ↦ ((a, z.2) : ℝ × F) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_mem (hO.mem_nhds hpO), ball_mem_nhds p hr] with z hzO hzb hzV
  have hzb' : |z.1 - p.1| < r ∧ dist z.2 p.2 < r := by rwa [mem_ball, Prod.dist_eq, max_lt_iff] at hzb
  have hseg : ∀ t ∈ uIcc a z.1, ((t, z.2) : ℝ × F) ∈ V := fun t ht ↦ by
    refine hV (mem_ball.2 ?_)
    rw [Prod.dist_eq]
    refine max_lt ?_ hzb'.2
    have h1 := abs_lt.1 hzb'.1
    have h2 := abs_lt.1 ha
    rw [Real.dist_eq, abs_lt]
    rcases mem_uIcc.1 ht with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> constructor <;> linarith
  have h1 := verticalEquation_eq hv hseg
  have h2 := verticalEquation_eq (hu.restrict V) hseg
  exact h1.symm.trans ((h ⟨(a, z.2), hseg a left_mem_uIcc⟩ hzO).trans h2)

/-- **Every solution of `∂_t u = 0` is unique across the hypersurfaces of the half-line of `(1, 0)`.** -/
theorem verticalEquation_uniqueAcross (hu : (verticalEquation F B).IsSolution u) :
    UniqueAcross (rayPair (1, 0) (one_zero_ne_zero F)).causal (verticalEquation F B) u := by
  have key : ∀ (V : Opens (ℝ × F)) (p : ℝ × F), p ∈ V → ∀ φ : ℝ × F → ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ) ∞ φ V → IncAt (rayPair (1, 0) (one_zero_ne_zero F)).causal φ p →
      ∃ r > 0, ball p r ⊆ V ∧ (∃ a, |a - p.1| < r ∧ φ (a, p.2) < φ p) ∧ ∃ a, |a - p.1| < r ∧ φ p < φ (a, p.2) := by
    intro V p hp φ hφ hinc
    obtain ⟨r, hr, hV⟩ := Metric.isOpen_iff.1 V.isOpen p hp
    have hd : DifferentiableAt ℝ φ p := mdifferentiableAt_iff_differentiableAt.1
      ((hφ.contMDiffAt (V.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
    have hpos : 0 < fderiv ℝ φ p (1, 0) := by
      have := hinc ((1, 0) : ℝ × F) (mem_rayCone_one_zero.2 ⟨one_pos, rfl⟩)
      unfold dAt at this
      rwa [mfderiv_eq_fderiv] at this
    have hline : HasDerivAt (fun t : ℝ ↦ ((t, p.2) : ℝ × F)) (1, 0) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
    have hder : HasDerivAt (fun t : ℝ ↦ φ (t, p.2)) (fderiv ℝ φ p (1, 0)) p.1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ ((t, p.2) : ℝ × F)) p.1 hd.hasFDerivAt hline
    have hslope := (hasDerivAt_iff_tendsto_slope.1 hder).eventually (lt_mem_nhds hpos)
    have hball : ∀ᶠ t in 𝓝 p.1, |t - p.1| < r := ball_mem_nhds p.1 hr
    refine ⟨r, hr, hV, ?_, ?_⟩
    · obtain ⟨a, ⟨h1, h2⟩, h3⟩ := (((hslope.filter_mono (nhdsWithin_mono p.1 (s := Iio p.1) fun _ h ↦ ne_of_lt h)).and
        (hball.filter_mono nhdsWithin_le_nhds)).and (self_mem_nhdsWithin : Iio p.1 ∈ 𝓝[<] p.1)).exists
      refine ⟨a, h2, ?_⟩
      rw [slope_def_field] at h1
      by_contra hc
      exact absurd h1 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (not_lt.1 hc)) (sub_neg.2 h3).le))
    · obtain ⟨a, ⟨h1, h2⟩, h3⟩ := (((hslope.filter_mono (nhdsWithin_mono p.1 (s := Ioi p.1) fun _ h ↦ ne_of_gt h)).and
        (hball.filter_mono nhdsWithin_le_nhds)).and (self_mem_nhdsWithin : Ioi p.1 ∈ 𝓝[>] p.1)).exists
      refine ⟨a, h2, ?_⟩
      rw [slope_def_field] at h1
      exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 h3)).1 h1)
  have hmem : ∀ {V : Opens (ℝ × F)} {p : ℝ × F} {r a : ℝ}, 0 < r → ball p r ⊆ V → |a - p.1| < r → ((a, p.2) : ℝ × F) ∈ V :=
    fun {V p r a} hr hV ha ↦ hV (mem_ball.2 (by
      rw [Prod.dist_eq, dist_self]
      exact max_lt ha hr))
  constructor
  · intro V p hp v hv φ hφ hinc h
    obtain ⟨r, hr, hV, ⟨a, ha, hlt⟩, -⟩ := key V p hp φ hφ hinc
    exact verticalEquation_eventuallyEq hu hv hr hV ha (hφ.continuousOn.isOpen_inter_preimage V.isOpen isOpen_Iio)
      ⟨hmem hr hV ha, hlt⟩ fun z hz ↦ h z hz.2
  · intro V p hp v hv φ hφ hinc h
    obtain ⟨r, hr, hV, -, a, ha, hlt⟩ := key V p hp φ hφ hinc
    exact verticalEquation_eventuallyEq hu hv hr hV ha (hφ.continuousOn.isOpen_inter_preimage V.isOpen isOpen_Ioi)
      ⟨hmem hr hV ha, hlt⟩ fun z hz ↦ h z hz.2

/-- **The causality of the half-line of `(1, 0)` dominates `∂_t u = 0`**, at every solution, by the theorem. -/
theorem verticalEquation_dominates [FiniteDimensional ℝ F] :
    (rayCausality (1, 0) (one_zero_ne_zero F)).DominatesEquation (verticalEquation F B) :=
  fun _ hu ↦ (verticalEquation_uniqueAcross hu).dominates rayPair_regular

/-- **An instance of `thm:bridge`** on `ℝ × ℝ`: the constant half-line of `(1, 0)`, whose fibres are regular and not empty, the equation
`∂_t u = 0`, its solution `u(t, x) = x`, which is unique across the hypersurfaces; `v = 0` is another solution, equal to `u` near no point. The
conclusion: the causality dominates the equation at `u`. -/
theorem bridge_example :
    let P := rayPair (1, 0) (one_zero_ne_zero ℝ)
    let u : ℝ × ℝ → ℝ := fun p ↦ p.2
    let v : ℝ × ℝ → ℝ := fun _ ↦ 0
    ((∀ x, IsRegularCone (coneAt P.causal.carrier x)) ∧ (∀ x, (coneAt P.causal.carrier x).Nonempty) ∧
      (verticalEquation ℝ ℝ).IsSolution u ∧ UniqueAcross P.causal (verticalEquation ℝ ℝ) u ∧
      (verticalEquation ℝ ℝ).IsSolution v ∧ ∀ p, ¬ v =ᶠ[𝓝 p] u) ∧
    P.causality.Dominates (verticalEquation ℝ ℝ) u := by
  intro P u v
  have hsol : ∀ f : ℝ → ℝ, (verticalEquation ℝ ℝ).IsSolution fun p ↦ f p.2 := fun f p ↦ Eventually.of_forall fun s _ ↦ rfl
  have hu : (verticalEquation ℝ ℝ).IsSolution u := hsol fun x ↦ x
  refine ⟨⟨rayPair_regular, rayPair_nonempty, hu,
    verticalEquation_uniqueAcross hu, hsol fun _ ↦ 0, fun p hp ↦ ?_⟩, verticalEquation_dominates u hu⟩
  have hc : Tendsto (fun x : ℝ ↦ ((p.1, x) : ℝ × ℝ)) (𝓝 p.2) (𝓝 p) := (by fun_prop : Continuous fun x : ℝ ↦ ((p.1, x) : ℝ × ℝ)).tendsto p.2
  have h1 : ∀ᶠ x in 𝓝 p.2, (0 : ℝ) = x := hc.eventually hp
  obtain ⟨x, hx, hx'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : {p.2}ᶜ ∈ 𝓝[≠] p.2)).exists
  exact hx' (hx.symm.trans h1.self_of_nhds)

end Causal
