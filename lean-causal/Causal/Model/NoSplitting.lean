import Causal.Model.NoSplitting.Sector
import Causal.Model.NoSplitting.Product
import Causal.CausalFlow
import Causal.CurvesExtendSecondCountable

/-!
# A globally hyperbolic spacetime which does not split

Target `T-abs-no-splitting`. **No label is marked.** Cited, after `theo:geroch`, `ETT.tex:1311–1316`:

> The first point is false for general topological spacetimes, as shown by the example of two copies of $(\RR,\leq,<)$ glued along $\RR_-$: this
> topological spacetime is globally hyperbolic and one checks that it does admit a Cauchy time function, yet it is not topologically split.

The claim is right; the example printed is not tarentin, or not Hausdorff, or not a causality, according to the reading (by hand: the audit of
Chapter 4 of the lecture notes, `lectures/ett/audit/04.json`; not proved here). Here is another example, with all the hypotheses.

**The example**: `Sector = {(t, x) : |x| ≤ max(t, 0)/2} ⊂ ℝ²`, a time-like line which opens into a sector, with the curves of speed at most `1`
drawn in it (`Causal.Model.NoSplitting.Sector`). A Cauchy surface is one point before the opening and a segment after it.

## What is proved (no `sorry` in this file)

* **`exists_not_split`**: there is a Hausdorff, second countable, metrizable, locally compact, connected space with a causality which has every
  hypothesis of the theorem of Geroch (`Causal.Causality.geroch_i_imp_ii`, `geroch_i_imp_iii`): tarentin, given by curves, without end point, globally
  hyperbolic, with measures admissible in the past and in the future; and moreover push-up and chronal neighbours in every open set. It has a Cauchy
  time function `T`, strictly increasing along `≤`, all of whose levels are Cauchy surfaces, and
  1. the Cauchy surfaces `T⁻¹(-1)` and `T⁻¹(1)` are not homeomorphic;
  2. there is no causal flow: each continuous action of `ℝ` whose orbits are causal curves has a fixed point;
  3. the space is homeomorphic to `S × ℝ` for no topological space `S`, Cauchy surface or not.
* `not_homeomorph_levels`, **`not_isCausalFlow`**, `exists_fixed_point`, **`isEmpty_homeomorph_prod`**: the three for `Sector`. The definition of a causal
  flow in the lecture notes (`lectures/ett/04-geroch.tex`) asks orbits which are causal curves, not constant; `Causality.IsCausalFlow` asks
  moreover that they be inextensible. `exists_fixed_point` excludes the first, hence the second.

So in the splitting theorem (`Causal.Causality.IsCausalFlow.exists_isCauchySplitting`) the flow cannot be replaced by the hypotheses of Geroch.

## The argument

1. One point, against a segment.
2. A causal flow gives a homeomorphism `T⁻¹(-1) × ℝ ≃ Sector`, by the library.
3. The point `(-1, 0)` cuts `Sector`, and a point cuts `S × ℝ` only if `S` is a point (`subsingleton_of_cut`). Then `Sector` would embed in `ℝ`; but two
   paths of `Sector` join `(1, -1/2)` to `(1, 1/2)`, one through `(1, 0)` and the other around it (`not_injective_of_loop`).

## Hypothesis checklist

| `theo:geroch` (`ETT.tex:1256`) | here |
|---|---|
| a topological spacetime, Hausdorff, second countable | ✓ proved |
| metrizable, locally compact | ✓ proved |
| tarentin, causally arc-connected, locally causally convex (read: strongly causal, DEC-7) | ✓ proved |
| `J⁺(p) ≠ {p}`, `J⁻(p) ≠ {p}` | ✓ proved |
| measures admissible in the future and in the past | ✓ proved, one measure for both |
| globally hyperbolic | ✓ proved |

## SCOPE (disclosed)

* `Sector` is not a manifold: its dimension is one before the opening and two after it. Nothing is said of a globally hyperbolic topological
  manifold without a causal flow.
* Items 1 and 3 are about the topology only. The levels `T⁻¹(s)`, `s ≤ 0`, are points and the others are segments: whether the Cauchy surfaces are homotopy
  equivalent in general is not studied.
* That the example printed in ETT fails is not proved here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NoSplitting

open Set TopologicalSpace Topology Filter MeasureTheory Causality

universe u

/-- The point `(-1, 0)`, before the opening. -/
noncomputable def before : Sector := ⟨(-1, 0), by rw [abs_zero]; exact width_nonneg _⟩

theorem time_before : time before = -1 := rfl

/-- `(-1, 0)` is the only point of `Sector` at the time `-1`. -/
theorem eq_before {x : Sector} (h : time x = -1) : x = before := by
  have h1 : x.1.1 = -1 := h
  have h2 := x.2
  rw [h1, width_of_nonpos (by norm_num)] at h2
  exact Subtype.ext (Prod.ext h1 (abs_nonpos_iff.1 h2))

theorem connectedSpace : ConnectedSpace Sector :=
  Function.Surjective.connectedSpace (f := ret) (fun x => ⟨incl x, ret_incl x⟩) ret.continuous

/-- **The Cauchy surfaces at the times `-1` and `1` are not homeomorphic**: one is a point, the other one is not. -/
theorem not_homeomorph_levels : IsEmpty (time ⁻¹' {-1} ≃ₜ time ⁻¹' {1}) := by
  refine ⟨fun e => ?_⟩
  have hw : width 1 = 1 / 2 := width_of_nonneg zero_le_one
  let a : time ⁻¹' {1} := ⟨⟨(1, 0), by rw [abs_zero]; exact width_nonneg _⟩, rfl⟩
  let b : time ⁻¹' {1} := ⟨⟨(1, 1 / 2), by rw [hw, abs_of_pos (by norm_num)]⟩, rfl⟩
  have h : e.symm a = e.symm b := Subtype.ext ((eq_before (e.symm a).2).trans (eq_before (e.symm b).2).symm)
  have h1 : a = b := e.symm.injective h
  have h2 : (0 : ℝ) = 1 / 2 := congrArg (fun z : time ⁻¹' {1} => z.1.1.2) h1
  norm_num at h2

/-- `Sector` has no continuous injection into the line. -/
theorem not_injective {g : Sector → ℝ} (hg : Continuous g) : ¬ Function.Injective g := by
  let α : ℝ → Sector := fun u => ret (1, u - 1 / 2)
  let β : ℝ → Sector := fun u => ret (2 - 2 * |u - 1 / 2|, u - 1 / 2)
  have hw : width 1 = 1 / 2 := width_of_nonneg zero_le_one
  have hα : ∀ u ∈ Icc (0 : ℝ) 1, (α u).1 = (1, u - 1 / 2) := fun u hu => by
    have h : |u - 1 / 2| ≤ width 1 := by rw [hw, abs_le]; constructor <;> linarith [hu.1, hu.2]
    exact Prod.ext rfl (cut_eq h)
  refine not_injective_of_loop hg (α := α) (β := β) (by fun_prop) (by fun_prop) (fun u hu v hv huv => ?_) ?_ ?_ (t := 1 / 2) ⟨by norm_num, by norm_num⟩ fun u hu h => ?_
  · have h : (α u).1 = (α v).1 := congrArg Subtype.val huv
    rw [hα u hu, hα v hv] at h
    have := congrArg Prod.snd h
    simpa using this
  · change ret _ = ret _
    congr 1
    norm_num [abs_of_neg]
  · change ret _ = ret _
    congr 1
    norm_num [abs_of_pos]
  · have h1 : (β u).1.1 = (α (1 / 2)).1.1 := congrArg time h
    have h1' : 2 - 2 * |u - 1 / 2| = 1 := h1
    have h2 : (β u).1.2 = (α (1 / 2)).1.2 := congrArg (fun z : Sector => z.1.2) h
    rw [hα _ ⟨by norm_num, by norm_num⟩] at h2
    have h3 : |u - 1 / 2| = 1 / 2 := by linarith
    have h4 : (β u).1.2 = u - 1 / 2 := cut_eq (by
      change |u - 1 / 2| ≤ width (2 - 2 * |u - 1 / 2|)
      rw [h1', hw, h3])
    rw [h4] at h2
    norm_num at h2
    rw [h2] at h3
    norm_num at h3

/-- **`Sector` is homeomorphic to `S × ℝ` for no topological space `S`.** -/
theorem isEmpty_homeomorph_prod (S : Type u) [TopologicalSpace S] : IsEmpty (S × ℝ ≃ₜ Sector) := by
  refine ⟨fun e => ?_⟩
  haveI := connectedSpace
  haveI : ConnectedSpace (S × ℝ) := e.symm.surjective.connectedSpace e.symm.continuous
  haveI : ConnectedSpace S := (Prod.fst_surjective (β := ℝ)).connectedSpace continuous_fst
  have hsub : Subsingleton S := by
    refine subsingleton_of_cut (f := time ∘ e) (p := e.symm before) (continuous_time.comp e.continuous) (fun x hx => ?_)
      ⟨e.symm (ret (-2, 0)), ?_⟩ ⟨e.symm (ret (0, 0)), ?_⟩
    · rw [Function.comp, Function.comp, e.apply_symm_apply, time_before] at hx
      exact e.eq_symm_apply.2 (eq_before hx)
    · simp only [Function.comp, e.apply_symm_apply, time_before]
      change (-2 : ℝ) < -1; norm_num
    · simp only [Function.comp, e.apply_symm_apply, time_before]
      change (-1 : ℝ) < 0; norm_num
  refine not_injective (g := fun x => (e.symm x).2) (continuous_snd.comp e.symm.continuous) fun x y hxy => ?_
  exact e.symm.injective (Prod.ext (Subsingleton.elim _ _) hxy)

/-- **`Sector` has no causal flow.** -/
theorem not_isCausalFlow (φ : Flow ℝ Sector) : ¬ causality.IsCausalFlow φ := fun hφ => by
  have hS := isCauchySurface_time (-1)
  have hK : IsCompact (time ⁻¹' {-1}) := by rw [← Icc_self]; exact isCompact_slab _ _
  have hcl := (globallyHyperbolic.isClosed_le_and_isClosed_J tarentin).2 _ hK
  obtain ⟨e⟩ := hφ.nonempty_homeomorph globallyHyperbolic.1 hS (hS.isAcausal_of_t1_secondCountable causallyArcConnected) hcl.1 hcl.2
  exact (isEmpty_homeomorph_prod _).false e

/-- **A continuous action of `ℝ` on `Sector` along causal curves has a fixed point.** The orbits are not asked to be inextensible. -/
theorem exists_fixed_point (φ : Flow ℝ Sector) (hc : ∀ x, causality.CausalCurveIn ⊤ univ fun t => φ t x) : ∃ x, ∀ t, φ t x = x := by
  by_contra h
  push Not at h
  exact not_isCausalFlow φ ⟨inextensible_of_flow hc h, h⟩

/-- **A globally hyperbolic spacetime with a clock which does not split.** All the hypotheses of the theorem of Geroch hold; two Cauchy surfaces are not
homeomorphic, each flow along causal curves has a fixed point, and the space is no product `S × ℝ`. -/
theorem exists_not_split : ∃ (M : Type) (_ : TopologicalSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M) (C : Causality M),
    (T2Space M ∧ SecondCountableTopology M ∧ MetrizableSpace M ∧ LocallyCompactSpace M ∧ ConnectedSpace M) ∧
    (C.CausallyArcConnected ∧ C.PushUp ∧ C.ChronalNeighbours ∧ C.Tarentin ∧ C.StronglyCausal ∧ C.GloballyHyperbolic) ∧
    ((∀ p, C.Jminus ⊤ {p} ≠ {p}) ∧ ∀ p, C.Jplus ⊤ {p} ≠ {p}) ∧
    (∃ μ : Measure M, C.AdmissiblePast μ ∧ C.AdmissibleFuture μ) ∧
    (∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧ (∀ s, C.IsCauchySurface (T ⁻¹' {s})) ∧
      IsEmpty (T ⁻¹' {-1} ≃ₜ T ⁻¹' {1})) ∧
    (∀ φ : Flow ℝ M, (∀ x, C.CausalCurveIn ⊤ univ fun t => φ t x) → ∃ x, ∀ t, φ t x = x) ∧
    ∀ (S : Type u) [TopologicalSpace S], IsEmpty (S × ℝ ≃ₜ M) :=
  ⟨Sector, inferInstance, inferInstance, inferInstance, causality,
    ⟨inferInstance, inferInstance, inferInstance, isRetraction.isClosedEmbedding.locallyCompactSpace, connectedSpace⟩,
    ⟨causallyArcConnected, pushUp, chronalNeighbours, tarentin, globallyHyperbolic.stronglyCausal tarentin, globallyHyperbolic⟩,
    ⟨noPast, noFuture⟩, exists_admissible,
    ⟨time, isCauchyTimeFunction_time, time_lt, isCauchySurface_time, not_homeomorph_levels⟩,
    exists_fixed_point, fun S _ => isEmpty_homeomorph_prod S⟩

end NoSplitting

end Causal
